-- Copyright 2026 the Provenstream authors. Licensed under the MIT License. See LICENSE.
-- SPDX-License-Identifier: MIT
import Rolodex.Theorems

/-!
# Worked examples: a stream of rolodex requests

Requests with the answers they get, checked at build time (`#guard`) and compiled into the engine's `--self-test`.
Every rule of the layer and the core's admission refuse something.
-/

namespace Rolodex.Examples
open Provenstream Provenstream.Layer Rolodex

def url : String := "https://example.org/provenstream/tree/0123456789abcdef0123456789abcdef01234567/examples/rolodex"
def ann : Id := "a0000000-0000-4000-8000-000000000001"   -- the opener, whose rolodex it is
def ben : Id := "b0000000-0000-4000-8000-000000000002"   -- a preparer
def cy : Id := "c0000000-0000-4000-8000-000000000003"    -- another preparer
def dee : Id := "d0000000-0000-4000-8000-000000000004"   -- never asked
def S : Id := "50000000-0000-7000-8000-000000000001"
def R1 : Id := "60000000-0000-7000-8000-000000000001"
def R2 : Id := "60000000-0000-7000-8000-000000000002"
def R3 : Id := "60000000-0000-7000-8000-000000000003"
def R4 : Id := "60000000-0000-7000-8000-000000000004"
def P1 : String := "https://blobs.example.org/b/1111#sha256=1111"
def P2 : String := "https://blobs.example.org/b/2222#sha256=2222"
def P3 : String := "https://blobs.example.org/b/3333#sha256=3333"

abbrev Sv := rolodex.service
def core (c : Id) (cmd : Command) (f : Fresh := []) : Sv.Req := .inl (c, cmd, f)
def rx (c : Id) (cmd : RolodexCommand) (f : Fresh := []) : Sv.Req := .inr (c, cmd, f)

def story : List (Sv.Req × Option String) :=
  [ (rx ann (.file S R1 "research" none), some "stream_must_exist"),               -- the core's admission
    (core ann (.streamOpen url none) [S], none),                                  -- position 0
    (rx ben (.file S R1 "research" none), some "only_opener_can_file"),
    (rx ann (.file S R1 "research" none) [R2], some "fresh_ids_must_match_the_command"),
    (rx ann (.file S R1 "research" (some "Dana Example at Acme")), none),         -- position 1
    (rx ann (.file S R1 "update" none), some "request_id_must_be_new"),
    (rx ann (.ask S R3 ben none), some "request_must_exist"),
    (rx ben (.ask S R1 cy none), some "only_opener_can_ask"),
    (rx ann (.ask S R1 ann none), some "preparer_must_not_be_the_opener"),
    (rx ben (.prepare S R1 P1 none), some "only_asked_preparers_can_prepare"),    -- not yet asked
    (rx ann (.ask S R1 ben (some "please research")), none),                       -- position 2
    (rx ann (.ask S R1 ben none), some "preparer_is_asked_once"),
    (rx ann (.ask S R1 cy none), none),                                            -- position 3: any number
    (rx ben (.prepare S R3 P1 none), some "request_must_exist"),
    (rx ann (.prepare S R1 P1 none), some "only_asked_preparers_can_prepare"),    -- the opener was not asked
    (rx dee (.prepare S R1 P1 none), some "only_asked_preparers_can_prepare"),
    (rx ben (.prepare S R1 P1 (some "two records")), none),                       -- position 4
    (rx cy (.prepare S R1 P1 none), some "preparations_must_be_unique"),
    (rx ben (.prepare S R1 P2 (some "a later preparation")), none),               -- position 5: again, a new URL
    (rx ann (.complete S R3 P1 none), some "request_must_exist"),
    (rx ben (.complete S R1 P1 none), some "only_opener_can_decide"),
    (rx ben (.decline S R1 none), some "only_opener_can_decide"),
    (rx ann (.complete S R1 P3 none), some "completion_must_name_a_preparation"),
    (rx ann (.complete S R1 P2 (some "apply it")), none),                         -- position 6: decided, applied
    (rx ann (.complete S R1 P1 none), some "request_is_decided_once"),
    (rx ann (.decline S R1 none), some "request_is_decided_once"),
    (rx ann (.ask S R1 dee none), some "request_must_be_undecided"),              -- nothing about R1 follows
    (rx cy (.prepare S R1 P3 none), some "request_must_be_undecided"),
    (rx ann (.file S R2 "lookup" (some "what do we know about Acme?")), none),    -- position 7
    (rx ann (.complete S R2 P1 none), some "completion_must_name_a_preparation"), -- a preparation of R1, not R2
    (rx ann (.decline S R2 (some "not now")), none),                              -- position 8: declined unprepared
    (rx ann (.complete S R2 P1 none), some "request_is_decided_once"),
    (rx ann (.file S R4 "merge" none), none),                                     -- position 9
    (rx ann (.ask S R4 cy none), none),                                           -- position 10
    (rx cy (.prepare S R4 P1 none), none),                                        -- position 11: the same URL, another request
    (rx ann (.complete S R4 P1 none), none),                                      -- position 12
    (core ben (.streamClose S none), some "only_opener_can_close"),
    (core ann (.streamClose S none), none),
    (rx ann (.file S R3 "create" none), some "stream_must_be_open") ]             -- nothing after a close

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
  (rolodex.rules.map (·.reason) ++ ["stream_must_exist", "stream_must_be_open"]).all fun r =>
    story.any fun (_, want) => want == some r

#guard everyRuleBites

def allOk : Bool := answersOk && checksOk && everyRuleBites

end Rolodex.Examples
