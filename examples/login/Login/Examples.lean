-- Copyright 2026 the Provenstream authors. Licensed under the MIT License. See LICENSE.
-- SPDX-License-Identifier: MIT
import Login.Theorems

/-!
# Worked examples: a stream of sign-in requests

Requests with the answers they get, checked at build time (`#guard`) and compiled into the engine's `--self-test`.
Every rule of the layer and the core's admission refuse something.
-/

namespace Login.Examples
open Provenstream Provenstream.Layer Login

def url : String := "https://example.org/provenstream/tree/0123456789abcdef0123456789abcdef01234567/examples/login"
def ann : Id := "a0000000-0000-4000-8000-000000000001"    -- the opener, who signs in
def agent : Id := "b0000000-0000-4000-8000-000000000002"  -- a requester
def other : Id := "c0000000-0000-4000-8000-000000000003"  -- another requester
def S : Id := "50000000-0000-7000-8000-000000000001"
def K1 : Id := "60000000-0000-7000-8000-000000000001"
def K2 : Id := "60000000-0000-7000-8000-000000000002"
def K3 : Id := "60000000-0000-7000-8000-000000000003"

def shot : String :=
  "https://blobs.example.org/b/abc#sha256=0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef&name=tab.png"

def need (k : Id) (site : String := "notes.example.org") (shotUrl : String := shot) : LoginCommand :=
  .need S k site "me@example.org" "Work" "https://notes.example.org/signin" shotUrl "Export last week's meeting notes."

abbrev Sv := login.service
def core (c : Id) (cmd : Command) (f : Fresh := []) : Sv.Req := .inl (c, cmd, f)
def lg (c : Id) (cmd : LoginCommand) (f : Fresh := []) : Sv.Req := .inr (c, cmd, f)

def story : List (Sv.Req × Option String) :=
  [ (lg agent (need K1), some "stream_must_exist"),                         -- the core's admission
    (core ann (.streamOpen url none) [S], none),                           -- position 0: Ann opens
    (lg agent (.done S K1), some "login_must_exist"),
    (lg agent (need K1), none),                                             -- position 1: a request
    (lg other (need K1), some "login_id_must_be_new"),
    (lg agent (.done S K1), some "only_opener_can_say_done"),               -- not the requester
    (lg other (.done S K1), some "only_opener_can_say_done"),
    (lg ann (.done S K2), some "login_must_exist"),
    (lg ann (.done S K1), none),                                           -- position 2: Ann signed in
    (lg ann (.done S K1), some "login_is_done_once"),
    (lg agent (need K1), some "login_id_must_be_new"),                      -- a done request stays done
    (lg other (need K2 "app.example.org"), none),                           -- position 3
    (lg ann (need K3), none),                                              -- position 4: Ann may ask too
    (core agent (.streamClose S none), some "only_opener_can_close"),
    (core ann (.streamClose S none), none),
    (lg ann (.done S K2), some "stream_must_be_open") ]                    -- nothing after a close

def answersOk : Bool :=
  let (_, answers) := Sv.run (story.map (·.1))
  answers.length == story.length &&
    (answers.zip story).all fun (x, (_, want)) =>
      match x, want with
      | .accepted _, none => true
      | .rejected r, some r' => r == r'
      | _, _ => false

#guard answersOk

def checksOk : Bool :=
  let (log, answers) := Sv.run (story.map (·.1))
  Sv.check log && (Sv.runS (Sv.init S) (story.map (·.1))).2 == answers

#guard checksOk

def everyRuleBites : Bool :=
  (login.rules.map (·.reason) ++ ["stream_must_exist", "stream_must_be_open"]).all fun r =>
    story.any fun (_, want) => want == some r

#guard everyRuleBites

/-! The field forms, through the kinds' checks. -/

#guard pinned shot
#guard !pinned "https://blobs.example.org/b/abc"
#guard !pinned "https://blobs.example.org/b/abc#sha256=0123"
#guard validUrl "https://notes.example.org/signin"
#guard !validUrl "notes.example.org"
#guard !word 320 "me @example.org"
#guard line 300 "Export last week's meeting notes."
#guard !line 300 ""

def allOk : Bool := answersOk && checksOk && everyRuleBites

end Login.Examples
