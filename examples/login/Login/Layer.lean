-- Copyright 2026 the Provenstream authors. Licensed under the MIT License. See LICENSE.
-- SPDX-License-Identifier: MIT
import Provenstream.Interface

/-!
# Login: a layer on the core

An agent asks a person to sign in to a site. The person signs in by hand and says so. The person opens the stream,
and so is its opener.

- `login.need {stream_id, login_id, site, account, profile, tab_url, screenshot_url, task}` → `login.needed`: any
  principal asks for a sign-in. The id is new on the stream.
- `login.done {stream_id, login_id}` → `login.done`: the opener says the sign-in is done. Once per request.

No command of this layer has a `meta` field, and every field has a fixed name and a checked form, so a password, a
code or a token has no slot of its own. The proof cannot read the text of a `task` or a URL, so whoever asks must keep
secrets out of them. It cannot see a sign-in either: `login.done` is the opener's word. The memory is the notes the events make, in order: `("needed", k, requester)` and
`("done", k, "")`. A read of a stream adds `needed` (`{login_id, requester_id}`) and `done`.
-/

namespace Login
open Provenstream Provenstream.Layer Provenstream.Wire

/-- A printable character: no space, no control character. -/
def printable (c : Char) : Bool := 32 < c.val && c.val != 127

/-- One line of text: not empty, at most `n` characters, no control character. Spaces are fine. -/
def line (n : Nat) (s : String) : Bool :=
  !s.isEmpty && s.length ≤ n && s.all (fun (c : Char) => 32 ≤ c.val && c.val != 127)

/-- One word: not empty, at most `n` characters, printable, no space. -/
def word (n : Nat) (s : String) : Bool := !s.isEmpty && s.length ≤ n && s.all printable

/-- A URL: a scheme, `://` and something after it; printable; at most 2048 characters. -/
def validUrl (s : String) : Bool :=
  word 2048 s &&
  match s.splitOn "://" with
  | [scheme, rest] => !scheme.isEmpty && !rest.isEmpty
  | _ => false

/-- The hex digits of a pin. -/
def isLowerHex (c : Char) : Bool := ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- The characters before the first `&`. -/
def beforeAmp : List Char → List Char
  | [] => []
  | c :: cs => if c == '&' then [] else c :: beforeAmp cs

/-- The URL carries a sha256 pin: 64 lower-case hex digits after `#sha256=`, up to `&` or the end. The proof sees
the pin's form only, never the bytes. -/
def pinned (u : String) : Bool :=
  match u.toList.dropWhile (· != '#') with
  | '#' :: 's' :: 'h' :: 'a' :: '2' :: '5' :: '6' :: '=' :: rest =>
    let h := beforeAmp rest
    h.length == 64 && h.all isLowerHex
  | _ => false

def siteKind : Kind := .text "site" (word 253)
def accountKind : Kind := .text "account" (word 320)
def profileKind : Kind := .text "profile" (line 128)
def urlKind : Kind := .text "url" validUrl
def pinnedUrlKind : Kind := .text "pinned_url" (fun s => validUrl s && pinned s)
def taskKind : Kind := .text "task" (line 300)

inductive LoginCommand where
  | need (stream login : Id) (site account profile tabUrl screenshotUrl task : String)
  | done (stream login : Id)
  deriving DecidableEq

inductive LoginEvent where
  | needed (actor stream login : Id) (site account profile tabUrl screenshotUrl task : String)
  | done (actor stream login : Id)
  deriving DecidableEq

/-- A note a login event makes: what (`needed`, `done`), the request, and whom (the requester, or `""`). -/
abbrev Note := String × String × String

def notes : LoginEvent → List Note
  | .needed a _ k _ _ _ _ _ _ => [("needed", k, a)]
  | .done _ _ k => [("done", k, "")]

/-- The memory's step: the event's notes, appended. -/
def addNotes (st : List Note) (e : LoginEvent) : List Note := st ++ notes e

/-- Some note says `what` of request `k`. -/
def noted (w : List Note) (what k : String) : Bool := w.any fun n => n.1 == what && n.2.1 == k

/-- The requests some note says `what` of, in order. -/
def itemsOf (w : List Note) (what : String) : List String := w.filterMap fun n => if n.1 == what then some n.2.1 else none

/-- The request and requester of each `needed` note, as `{login_id, requester_id}`. -/
def neededJ (w : List Note) : J :=
  .arr (w.filterMap fun n => if n.1 == "needed" then some (.obj [("login_id", .str n.2.1), ("requester_id", .str n.2.2)]) else none)

def notesToJ (st : List Note) : J := .arr (st.map fun (f, k, q) => .arr [.str f, .str k, .str q])

def notesFromJ : J → Except String (List Note)
  | .arr xs => xs.mapM fun
    | .arr [.str f, .str k, .str q] => .ok (f, k, q)
    | _ => .error "state: expected a note"
  | _ => .error "state: expected notes"

theorem notesFromJ_toJ (st : List Note) : notesFromJ (notesToJ st) = .ok st := by
  induction st with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨f, k, q⟩ := x
    simp only [notesToJ, notesFromJ, List.map_cons, List.mapM_cons] at ih ⊢
    simp [ih, bind, Except.bind, pure, Except.pure]

abbrev login : Layer where
  Cmd := LoginCommand
  Ev := LoginEvent
  toRequest
    | .needed a t k s ac p u sc tk => (a, .need t k s ac p u sc tk)
    | .done a t k => (a, .done t k)
  ofRequest
    | (a, .need t k s ac p u sc tk) => .needed a t k s ac p u sc tk
    | (a, .done t k) => .done a t k
  stream | .need t .. | .done t .. => t
  schema := [{ name := "login.need", event := "login.needed", who := some "any principal",
               fields := [("stream_id", .uuid), ("login_id", .uuid), ("site", siteKind), ("account", accountKind),
                          ("profile", profileKind), ("tab_url", urlKind), ("screenshot_url", pinnedUrlKind),
                          ("task", taskKind)] },
             { name := "login.done", event := "login.done", who := some "the stream's opener",
               fields := [("stream_id", .uuid), ("login_id", .uuid)] }]
  toVals
    | .need t k s ac p u sc tk => ("login.need", [.s t, .s k, .s s, .s ac, .s p, .s u, .s sc, .s tk])
    | .done t k => ("login.done", [.s t, .s k])
  ofVals
    | "login.need", [.s t, .s k, .s s, .s ac, .s p, .s u, .s sc, .s tk] => some (.need t k s ac p u sc tk)
    | "login.done", [.s t, .s k] => some (.done t k)
    | _, _ => none
  memory := foldMemory [] addNotes notesToJ notesFromJ notesFromJ_toJ
  readJ st := [("needed", neededJ st),
               ("done", .arr ((itemsOf st "done").map .str))]
  rules := [⟨"login_id_must_be_new", ["login.need"], fun _ w e => match e with
               | .needed _ _ k .. => !noted w "needed" k | _ => true⟩,
            ⟨"login_must_exist", ["login.done"], fun _ w e => match e with
               | .done _ _ k => noted w "needed" k | _ => true⟩,
            ⟨"only_opener_can_say_done", ["login.done"], fun v _ e => match e with
               | .done a .. => v.opener == some a | _ => true⟩,
            ⟨"login_is_done_once", ["login.done"], fun _ w e => match e with
               | .done _ _ k => !noted w "done" k | _ => true⟩]

end Login
