-- Copyright 2026 the Provenstream authors. Licensed under the MIT License. See LICENSE.
-- SPDX-License-Identifier: MIT
import Provenstream.Interface

/-!
# Rolodex: a layer on the core

One person's stakeholder rolodex, on one stream. The opener files each research or change request, asks preparers to
prepare it, and decides it. A preparer researches and publishes a preparation: the change set, named by URL. The
opener then completes the request with one of its preparations, or declines it, once. Completion is what applies a
change: whatever keeps the rolodex applies the preparation a `request.completed` names, and nothing else. The proof
cannot see that happen, and it cannot see what a URL points at.

- `request.file {stream_id, request_id, kind, meta?}` → `request.filed`: the opener files a request, its id new on the
  stream. Its kind is exactly `research`, `create`, `update`, `delete`, `merge` or `lookup`.
- `request.ask {stream_id, request_id, preparer_id, meta?}` → `request.asked`: the opener asks a principal other than
  itself to prepare the request, each once, while the request is undecided.
- `request.prepare {stream_id, request_id, preparation_url, meta?}` → `request.prepared`: an asked preparer publishes
  a preparation, while the request is undecided. A preparer may prepare again. Each preparation URL is named once on a
  request.
- `request.complete {stream_id, request_id, preparation_url, meta?}` → `request.completed`: the opener completes the
  request with a preparation an asked preparer published on it, once.
- `request.decline {stream_id, request_id, meta?}` → `request.declined`: the opener declines the request, once.

Every permission rests on the core's `v.opener`. Nobody but the opener files, asks or decides. The preparers are whom
the opener asked. The opener never prepares, so a change is always prepared by someone else and decided by the
opener. Nothing about a request follows its decision.

The memory is the notes the events make (`notes`), in order: `("request", k, kind)`, `("preparer", k, p)`,
`("preparation", k, url)`, `("completed", k, url)` and `("declined", k, "")`. A read of a stream adds `requests`
(`{request_id, kind}`), `preparers` (`{request_id, preparer_id}`), `preparations` (`{request_id, preparation_url}`),
`completed` (`{request_id, preparation_url}`) and `declined`.
-/

namespace Rolodex
open Provenstream Provenstream.Layer Provenstream.Wire

/-- A URL: a scheme, `://` and something after it; no whitespace or control character; at most 2048 characters. -/
def validUrl (s : String) : Bool :=
  s.length ≤ 2048 && s.all (fun (c : Char) => 32 < c.val && c.val != 127) &&
  match s.splitOn "://" with
  | [scheme, rest] => !scheme.isEmpty && !rest.isEmpty
  | _ => false

/-- A request's kind: exactly `research`, `create`, `update`, `delete`, `merge` or `lookup`. -/
def validKind (s : String) : Bool :=
  s == "research" || s == "create" || s == "update" || s == "delete" || s == "merge" || s == "lookup"

/-- The kind of a `preparation_url` field. -/
def urlKind : Kind := .text "url" validUrl

/-- The kind of a request's `kind` field. -/
def requestKind : Kind := .text "kind" validKind

inductive RolodexCommand where
  | file (stream request : Id) (kind : String) («meta» : Meta)
  | ask (stream request preparer : Id) («meta» : Meta)
  | prepare (stream request : Id) (preparation : String) («meta» : Meta)
  | complete (stream request : Id) (preparation : String) («meta» : Meta)
  | decline (stream request : Id) («meta» : Meta)
  deriving DecidableEq

inductive RolodexEvent where
  | filed (actor stream request : Id) (kind : String) («meta» : Meta)
  | asked (actor stream request preparer : Id) («meta» : Meta)
  | prepared (actor stream request : Id) (preparation : String) («meta» : Meta)
  | completed (actor stream request : Id) (preparation : String) («meta» : Meta)
  | declined (actor stream request : Id) («meta» : Meta)
  deriving DecidableEq

/-- A note a rolodex event makes: what (`request`, `preparer`, `preparation`, `completed`, `declined`), the request,
and a value (the kind, the preparer, the preparation URL, or `""`). -/
abbrev Note := String × String × String

def notes : RolodexEvent → List Note
  | .filed _ _ k c _ => [("request", k, c)]
  | .asked _ _ k p _ => [("preparer", k, p)]
  | .prepared _ _ k u _ => [("preparation", k, u)]
  | .completed _ _ k u _ => [("completed", k, u)]
  | .declined _ _ k _ => [("declined", k, "")]

/-- The memory's step: the event's notes, appended. -/
def addNotes (st : List Note) (e : RolodexEvent) : List Note := st ++ notes e

/-- Some note says `what` of request `k`. -/
def noted (w : List Note) (what k : String) : Bool := w.any fun n => n.1 == what && n.2.1 == k

/-- The request `k` is decided: completed or declined. -/
def decided (w : List Note) (k : String) : Bool := noted w "completed" k || noted w "declined" k

/-- The requests some note says `what` of, in order. -/
def itemsOf (w : List Note) (what : String) : List String := w.filterMap fun n => if n.1 == what then some n.2.1 else none

/-- The request and value of each note saying `what`, as `{request_id, <field>}`. -/
def pairsOf (w : List Note) (what field : String) : J :=
  .arr (w.filterMap fun n => if n.1 == what then some (.obj [("request_id", .str n.2.1), (field, .str n.2.2)]) else none)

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

abbrev rolodex : Layer where
  Cmd := RolodexCommand
  Ev := RolodexEvent
  toRequest
    | .filed a t k c m => (a, .file t k c m)
    | .asked a t k p m => (a, .ask t k p m)
    | .prepared a t k u m => (a, .prepare t k u m)
    | .completed a t k u m => (a, .complete t k u m)
    | .declined a t k m => (a, .decline t k m)
  ofRequest
    | (a, .file t k c m) => .filed a t k c m
    | (a, .ask t k p m) => .asked a t k p m
    | (a, .prepare t k u m) => .prepared a t k u m
    | (a, .complete t k u m) => .completed a t k u m
    | (a, .decline t k m) => .declined a t k m
  stream | .file t .. | .ask t .. | .prepare t .. | .complete t .. | .decline t .. => t
  schema := [{ name := "request.file", event := "request.filed", who := some "the stream's opener",
               fields := [("stream_id", .uuid), ("request_id", .uuid), ("kind", requestKind), ("meta", .metaOpt)] },
             { name := "request.ask", event := "request.asked", who := some "the stream's opener",
               fields := [("stream_id", .uuid), ("request_id", .uuid), ("preparer_id", .uuid), ("meta", .metaOpt)] },
             { name := "request.prepare", event := "request.prepared", who := some "a preparer the opener asked",
               fields := [("stream_id", .uuid), ("request_id", .uuid), ("preparation_url", urlKind),
                          ("meta", .metaOpt)] },
             { name := "request.complete", event := "request.completed", who := some "the stream's opener",
               fields := [("stream_id", .uuid), ("request_id", .uuid), ("preparation_url", urlKind),
                          ("meta", .metaOpt)] },
             { name := "request.decline", event := "request.declined", who := some "the stream's opener",
               fields := [("stream_id", .uuid), ("request_id", .uuid), ("meta", .metaOpt)] }]
  toVals
    | .file t k c m => ("request.file", [.s t, .s k, .s c, .m m])
    | .ask t k p m => ("request.ask", [.s t, .s k, .s p, .m m])
    | .prepare t k u m => ("request.prepare", [.s t, .s k, .s u, .m m])
    | .complete t k u m => ("request.complete", [.s t, .s k, .s u, .m m])
    | .decline t k m => ("request.decline", [.s t, .s k, .m m])
  ofVals
    | "request.file", [.s t, .s k, .s c, .m m] => some (.file t k c m)
    | "request.ask", [.s t, .s k, .s p, .m m] => some (.ask t k p m)
    | "request.prepare", [.s t, .s k, .s u, .m m] => some (.prepare t k u m)
    | "request.complete", [.s t, .s k, .s u, .m m] => some (.complete t k u m)
    | "request.decline", [.s t, .s k, .m m] => some (.decline t k m)
    | _, _ => none
  memory := foldMemory [] addNotes notesToJ notesFromJ notesFromJ_toJ
  readJ st := [("requests", pairsOf st "request" "kind"),
               ("preparers", pairsOf st "preparer" "preparer_id"),
               ("preparations", pairsOf st "preparation" "preparation_url"),
               ("completed", pairsOf st "completed" "preparation_url"),
               ("declined", .arr ((itemsOf st "declined").map .str))]
  rules := [⟨"only_opener_can_file", ["request.file"], fun v _ e => match e with
               | .filed a .. => v.opener == some a | _ => true⟩,
            ⟨"request_id_must_be_new", ["request.file"], fun _ w e => match e with
               | .filed _ _ k _ _ => !noted w "request" k | _ => true⟩,
            ⟨"request_must_exist", ["request.ask", "request.prepare", "request.complete", "request.decline"],
             fun _ w e => match e with
               | .asked _ _ k _ _ | .prepared _ _ k _ _ | .completed _ _ k _ _ | .declined _ _ k _ => noted w "request" k
               | _ => true⟩,
            ⟨"only_opener_can_ask", ["request.ask"], fun v _ e => match e with
               | .asked a .. => v.opener == some a | _ => true⟩,
            ⟨"only_asked_preparers_can_prepare", ["request.prepare"], fun _ w e => match e with
               | .prepared a _ k _ _ => w.contains ("preparer", k, a) | _ => true⟩,
            ⟨"only_opener_can_decide", ["request.complete", "request.decline"], fun v _ e => match e with
               | .completed a .. | .declined a .. => v.opener == some a | _ => true⟩,
            ⟨"request_must_be_undecided", ["request.ask", "request.prepare"], fun _ w e => match e with
               | .asked _ _ k _ _ | .prepared _ _ k _ _ => !decided w k | _ => true⟩,
            ⟨"preparer_must_not_be_the_opener", ["request.ask"], fun v _ e => match e with
               | .asked _ _ _ p _ => v.opener != some p | _ => true⟩,
            ⟨"preparer_is_asked_once", ["request.ask"], fun _ w e => match e with
               | .asked _ _ k p _ => !w.contains ("preparer", k, p) | _ => true⟩,
            ⟨"preparations_must_be_unique", ["request.prepare"], fun _ w e => match e with
               | .prepared _ _ k u _ => !w.contains ("preparation", k, u) | _ => true⟩,
            ⟨"request_is_decided_once", ["request.complete", "request.decline"], fun _ w e => match e with
               | .completed _ _ k _ _ | .declined _ _ k _ => !decided w k | _ => true⟩,
            ⟨"completion_must_name_a_preparation", ["request.complete"], fun _ w e => match e with
               | .completed _ _ k u _ => w.contains ("preparation", k, u) | _ => true⟩]

end Rolodex
