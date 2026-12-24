-- Copyright 2026 the Provenstream authors. Licensed under the MIT License. See LICENSE.
-- SPDX-License-Identifier: MIT
import Trace.Theorems

/-!
# Worked examples: a stream of traces

Requests with the answers they get, checked at build time (`#guard`) and compiled into the engine's `--self-test`.
Every rule of the layer and the core's admission refuse something.
-/

namespace Trace.Examples
open Provenstream Provenstream.Layer Trace

def url : String := "https://example.org/provenstream/tree/0123456789abcdef0123456789abcdef01234567/examples/trace"
def ann : Id := "a0000000-0000-4000-8000-000000000001"   -- the opener, a person
def dis : Id := "d0000000-0000-4000-8000-000000000002"   -- the dispatcher
def g1 : Id := "10000000-0000-4000-8000-000000000001"    -- agents
def g2 : Id := "10000000-0000-4000-8000-000000000002"
def g3 : Id := "10000000-0000-4000-8000-000000000003"
def g4 : Id := "10000000-0000-4000-8000-000000000004"    -- never asked
def sm : Id := "20000000-0000-4000-8000-000000000001"    -- the summarizer
def S : Id := "50000000-0000-7000-8000-000000000001"
def R1 : Id := "60000000-0000-7000-8000-000000000001"
def R2 : Id := "60000000-0000-7000-8000-000000000002"
def Q1 : Id := "70000000-0000-7000-8000-000000000001"
def Q2 : Id := "70000000-0000-7000-8000-000000000002"
def S1 : Id := "80000000-0000-7000-8000-000000000001"
def S2 : Id := "80000000-0000-7000-8000-000000000002"
def S3 : Id := "80000000-0000-7000-8000-000000000003"

/-- A sha256 of one repeated hex digit. -/
def sha (c : Char) : String := String.ofList (List.replicate 64 c)
/-- A blob URL pinned to `sha c`. -/
def pin (c : Char) : String := "https://blobs.example.org/b/" ++ String.ofList [c] ++ "#sha256=" ++ sha c
def harness : String := "https://code.example.org/eloquentsh/tracerharness@" ++ String.ofList (List.replicate 40 'e')

def res (r : Id) : TraceCommand :=
  .resource S r (pin '1') (pin '2') none (pin '3') harness (pin '4') "max_seconds=1800" "provider_default" (pin '5') none
def req (q r : Id) : TraceCommand := .request S q r dis (sha 'c') "42" "2026-12-25T00:00:00Z" none
def recOk (q : Id) (c : Char) (src : String) : TraceCommand := .record S q "ok" (some (pin '9')) src (some (pin c)) none none

abbrev Sv := trace.service
def core (c : Id) (cmd : Command) (f : Fresh := []) : Sv.Req := .inl (c, cmd, f)
def tc (c : Id) (cmd : TraceCommand) (f : Fresh := []) : Sv.Req := .inr (c, cmd, f)

def story : List (Sv.Req × Option String) :=
  [ (tc ann (res R1), some "stream_must_exist"),                                  -- the core's admission
    (core ann (.streamOpen url none) [S], none),
    (tc dis (res R1), some "only_opener_can_declare"),
    (tc ann (res R1), none),                                                      -- the resource
    (tc ann (res R1), some "resource_id_must_be_new"),
    (tc dis (req Q1 R1), some "only_opener_can_request"),
    (tc ann (req Q1 R2), some "resource_must_exist"),
    (tc ann (req Q1 R1), none),                                                   -- the request, dispatched by dis
    (tc ann (req Q1 R1), some "request_id_must_be_new"),
    (tc dis (.ask S Q2 g1 none), some "request_must_exist"),
    (tc ann (.ask S Q1 g1 none), some "only_dispatcher_can_ask"),                 -- not even the opener
    (tc dis (.ask S Q1 g1 none), none),
    (tc dis (.ask S Q1 g1 none), some "agent_is_asked_once"),
    (tc dis (.ask S Q1 g2 none), none),
    (tc dis (.ask S Q1 g3 none), none),
    (tc g4 (.start S Q1 none), some "only_asked_agents_can_start"),
    (tc g1 (.start S Q1 none), none),
    (tc g1 (.start S Q1 none), some "agent_starts_once"),
    (tc g4 (recOk Q1 'a' "direct"), some "only_asked_agents_can_record"),
    (tc g1 (recOk Q1 'a' "direct"), none),                                        -- g1's trace, pinned aaa…
    (tc g1 (recOk Q1 'a' "direct"), some "agent_records_once"),
    (tc g2 (.record S Q1 "error" none "direct" none none none), some "result_matches_its_source"),
    (tc g2 (.record S Q1 "ok" none "none" none none none), some "ok_record_has_a_result"),
    (tc g2 (.record S Q1 "error" none "none" (some (pin 'b')) none none), none),  -- a failure, recorded
    (tc ann (.summarize S S1 Q1 sm none), some "request_must_be_closed"),
    (tc g1 (.close S Q1 none), some "only_dispatcher_or_opener_can_close"),
    (tc dis (.close S Q1 none), none),                                            -- closed
    (tc dis (.close S Q1 none), some "request_is_closed_once"),
    (tc dis (.ask S Q1 g4 none), some "request_must_be_open"),                    -- no ask after the close
    (tc g3 (recOk Q1 'c' "fallback"), none),                                      -- a late record is accepted
    (tc g1 (.summarize S S1 Q1 sm none), some "only_opener_can_summarize"),
    (tc ann (.summarize S S1 Q1 sm none), none),
    (tc ann (.summarize S S1 Q1 sm none), some "summary_id_must_be_new"),
    (tc sm (.summary S S2 (pin '7') (sha 'a') none), some "summary_must_be_asked"),
    (tc g1 (.summary S S1 (pin '7') (sha 'a') none), some "only_asked_summarizer_can_post"),
    (tc sm (.summary S S1 (pin '7') (sha 'd') none), some "summary_reads_recorded_traces"),
    (tc ann (.adopt S S1 none), some "summary_must_be_posted"),
    (tc sm (.summary S S1 (pin '7') (sha 'a' ++ "," ++ sha 'c') none), none),     -- reads g1's and g3's traces
    (tc sm (.summary S S1 (pin '8') (sha 'a') none), some "summary_is_posted_once"),
    (tc sm (.adopt S S1 none), some "only_opener_can_adopt"),
    (tc ann (.adopt S S2 none), some "summary_must_be_asked"),
    (tc ann (.adopt S S1 none), none),                                            -- adopted
    (tc ann (.summarize S S3 Q1 sm none), some "request_is_adopted_once"),
    (core ann (.streamClose S none), none),
    (tc ann (res R2), some "stream_must_be_open") ]                               -- nothing after a close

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
  (trace.rules.map (·.reason) ++ ["stream_must_exist", "stream_must_be_open"]).all fun r =>
    story.any fun (_, want) => want == some r

#guard everyRuleBites

/-- A record after its request's close is late; one before it is not. -/
def lateOk : Bool :=
  lateOf [] [("recorded", "q", "a"), ("closed", "q", ""), ("recorded", "q", "b"), ("recorded", "r", "c")] ==
    [("q", "b")]

#guard lateOk

def allOk : Bool := answersOk && checksOk && everyRuleBites && lateOk

end Trace.Examples
