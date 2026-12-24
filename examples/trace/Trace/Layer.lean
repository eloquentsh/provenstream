-- Copyright 2026 the Provenstream authors. Licensed under the MIT License. See LICENSE.
-- SPDX-License-Identifier: MIT
import Provenstream.Interface

/-!
# Trace: a layer on the core

One prompt run by many agents, and a summary of what they did. The stream's opener (a person) declares the resources
a run needs and requests a run, naming a dispatcher. The dispatcher asks agents, one ask each, and closes the request.
Each asked agent may start and records once, before or after the close. After the close, the opener asks one agent
at a time to summarize; the asked agent posts its summary once, naming the traces it read; the opener adopts one
summary per request.

- `trace.resource {stream_id, resource_id, prompt_url, system_prompt_url, library_url?, tools_url, harness_url,
  outputs_url, limits, sampling, synthesis_plan_url, meta?}` → `trace.resourced`: the opener declares everything a
  run needs, once; it never changes.
- `trace.request {stream_id, request_id, resource_id, dispatcher_id, catalog_sha256, order_seed, closes_at, meta?}` →
  `trace.requested`: the opener requests a run of a declared resource.
- `trace.ask {stream_id, request_id, agent_id, meta?}` → `trace.asked`: the dispatcher asks an agent, once per
  request, while the request is open.
- `trace.start {stream_id, request_id, meta?}` → `trace.started`: an asked agent says it began, once.
- `trace.record {stream_id, request_id, status, result_url?, result_source, trace_url?, outputs_url?, meta?}` →
  `trace.recorded`: an asked agent records once, whatever the status, before or after the close.
- `trace.close {stream_id, request_id, meta?}` → `trace.closed`: the dispatcher or the opener closes the request to
  new asks, once.
- `trace.summarize {stream_id, summary_id, request_id, agent_id, meta?}` → `trace.summary_asked`: the opener asks an
  agent to summarize a closed request that has no adopted summary.
- `trace.summary {stream_id, summary_id, summary_url, traces, meta?}` → `trace.summarized`: the asked agent posts the
  summary once; `traces` lists the sha256 pins of the traces it read, each recorded on that request.
- `trace.adopt {stream_id, summary_id, meta?}` → `trace.adopted`: the opener adopts a posted summary, one per request.

An engine cannot fetch a URL: it checks the form of each pin, never the bytes. Whoever reads a URL checks the bytes
against its pin. The engine has no clock either: `closes_at` is what the requester said, and a record is late when
it follows the request's close on the stream. A read of a stream lists the late records.

The memory is the notes the events make, in order: `("resource", r, "")`, `("request", q, r)`, `("dispatcher", q,
d)`, `("asked", q, agent)`, `("started", q, agent)`, `("recorded", q, agent)`, `("pin", q, sha256)`, `("closed", q,
"")`, `("summary", s, q)`, `("summarizer", s, agent)`, `("summarized", s, "")`, `("adopted", s, "")`. A record
with no trace URL notes the pin `""`, which no summary can name.
-/

namespace Trace
open Provenstream Provenstream.Layer Provenstream.Wire

/-! ## The forms of fields -/

/-- A URL: a scheme, `://` and something after it; no whitespace or control character; at most 2048 characters. -/
def validUrl (s : String) : Bool :=
  s.length ≤ 2048 && s.all (fun (c : Char) => 32 < c.val && c.val != 127) &&
  match s.splitOn "://" with
  | [scheme, rest] => !scheme.isEmpty && !rest.isEmpty
  | _ => false

def isLowerHex (c : Char) : Bool := ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- A sha256: 64 lowercase hex digits. -/
def validSha (s : String) : Bool := s.length == 64 && s.all isLowerHex

/-- The characters before the first `&`. -/
def beforeAmp : List Char → List Char
  | [] => []
  | c :: cs => if c == '&' then [] else c :: beforeAmp cs

/-- The sha256 a URL pins: the 64 hex digits after `#sha256=`, up to `&` or the end. -/
def pinOf (u : String) : Option String :=
  match (u.toList.dropWhile (· != '#')) with
  | '#' :: 's' :: 'h' :: 'a' :: '2' :: '5' :: '6' :: '=' :: rest =>
    let h := beforeAmp rest
    if h.length == 64 && h.all isLowerHex then some (String.ofList h) else none
  | _ => none

/-- A URL that carries a pin. -/
def validPinned (s : String) : Bool :=
  validUrl s &&
  match pinOf s with
  | some _ => true
  | none => false

/-- A harness: a URL that ends with `@` and a 40-digit commit. -/
def validHarness (s : String) : Bool :=
  let r := s.toList.reverse
  validUrl s && r.length > 41 && (r.take 40).all isLowerHex && (r.drop 40).head? == some '@'

/-- Settings carried inline (`limits`, `sampling`): 1 to 512 printable characters. -/
def validSettings (s : String) : Bool :=
  0 < s.length && s.length ≤ 512 && s.all (fun (c : Char) => 32 ≤ c.val && c.val != 127)

/-- A seed: 1 to 20 decimal digits. -/
def validSeed (s : String) : Bool := 0 < s.length && s.length ≤ 20 && s.all isDigit

/-- A time as the requester gave it, RFC 3339 in form: a date, `T`, a time and a zone. The engine never reads it. -/
def validTime (s : String) : Bool :=
  20 ≤ s.length && s.length ≤ 35 && (s.toList.drop 10).head? == some 'T' &&
  s.all (fun (c : Char) => isDigit c || c == '-' || c == ':' || c == 'T' || c == 'Z' || c == '.' || c == '+')

/-- How a run ended. -/
def validStatus (s : String) : Bool :=
  s == "ok" || s == "error" || s == "empty" || s == "budget" || s == "timeout"

/-- Where the result came from: the output file the resource names, the agent's last answer, or nowhere. -/
def validSource (s : String) : Bool := s == "direct" || s == "fallback" || s == "none"

/-- The pins a summary read: sha256s separated by commas, at least one, at most 1000. -/
def pinsOf (s : String) : List String := s.splitOn ","

def validPins (s : String) : Bool :=
  let ps := pinsOf s
  s.length ≤ 65000 && 0 < ps.length && ps.length ≤ 1000 && ps.all validSha

def pinnedKind : Kind := .text "pinned_url" validPinned
def pinnedOptKind : Kind := .textOpt "pinned_url" validPinned
def harnessKind : Kind := .text "harness_url" validHarness
def settingsKind : Kind := .text "settings" validSettings
def shaKind : Kind := .text "sha256" validSha
def seedKind : Kind := .text "seed" validSeed
def timeKind : Kind := .text "time" validTime
def statusKind : Kind := .text "status" validStatus
def sourceKind : Kind := .text "result_source" validSource
def pinsKind : Kind := .text "sha256_list" validPins

/-! ## Commands and events -/

inductive TraceCommand where
  | resource (stream res : Id) (prompt system : String) (library : Option String)
      (tools harness outputs limits sampling plan : String) («meta» : Meta)
  | request (stream req res dispatcher : Id) (catalog seed closesAt : String) («meta» : Meta)
  | ask (stream req agent : Id) («meta» : Meta)
  | start (stream req : Id) («meta» : Meta)
  | record (stream req : Id) (status : String) (result : Option String) (source : String)
      (trace outputs : Option String) («meta» : Meta)
  | close (stream req : Id) («meta» : Meta)
  | summarize (stream sum req agent : Id) («meta» : Meta)
  | summary (stream sum : Id) (url traces : String) («meta» : Meta)
  | adopt (stream sum : Id) («meta» : Meta)
  deriving DecidableEq

inductive TraceEvent where
  | resourced (actor stream res : Id) (prompt system : String) (library : Option String)
      (tools harness outputs limits sampling plan : String) («meta» : Meta)
  | requested (actor stream req res dispatcher : Id) (catalog seed closesAt : String) («meta» : Meta)
  | asked (actor stream req agent : Id) («meta» : Meta)
  | started (actor stream req : Id) («meta» : Meta)
  | recorded (actor stream req : Id) (status : String) (result : Option String) (source : String)
      (trace outputs : Option String) («meta» : Meta)
  | closed (actor stream req : Id) («meta» : Meta)
  | summaryAsked (actor stream sum req agent : Id) («meta» : Meta)
  | summarized (actor stream sum : Id) (url traces : String) («meta» : Meta)
  | adopted (actor stream sum : Id) («meta» : Meta)
  deriving DecidableEq

/-! ## The memory -/

/-- A note a trace event makes: what, a key (a resource, request or summary) and a value. -/
abbrev Note := String × String × String

/-- The pin of an optional URL, or `""` when there is none (no valid pin is empty). -/
def pinOrEmpty (u : Option String) : String := (u.bind pinOf).getD ""

def notes : TraceEvent → List Note
  | .resourced _ _ r _ _ _ _ _ _ _ _ _ _ => [("resource", r, "")]
  | .requested _ _ q r d _ _ _ _ => [("request", q, r), ("dispatcher", q, d)]
  | .asked _ _ q g _ => [("asked", q, g)]
  | .started a _ q _ => [("started", q, a)]
  | .recorded a _ q _ _ _ tr _ _ => [("recorded", q, a), ("pin", q, pinOrEmpty tr)]
  | .closed _ _ q _ => [("closed", q, "")]
  | .summaryAsked _ _ s q g _ => [("summary", s, q), ("summarizer", s, g)]
  | .summarized _ _ s _ _ _ => [("summarized", s, "")]
  | .adopted _ _ s _ => [("adopted", s, "")]

/-- The memory's step: the event's notes, appended. -/
def addNotes (st : List Note) (e : TraceEvent) : List Note := st ++ notes e

/-- Some note says `what` of key `k`. -/
def noted (w : List Note) (what k : String) : Bool := w.any fun n => n.1 == what && n.2.1 == k

/-- The value of the first note saying `what` of key `k`. -/
def valueOf (w : List Note) (what k : String) : Option String :=
  (w.find? fun n => n.1 == what && n.2.1 == k).map (·.2.2)

/-- The request a summary is about. -/
def requestOf (w : List Note) (s : String) : Option String := valueOf w "summary" s

/-- The request has an adopted summary: some adopted summary is about it. -/
def adoptedFor (w : List Note) (q : String) : Bool :=
  w.any fun n => n.1 == "adopted" && requestOf w n.2.1 == some q

/-- Every pin of `traces` is a trace recorded on request `q`. -/
def pinsRecorded (w : List Note) (q traces : String) : Bool :=
  (pinsOf traces).all fun h => w.contains ("pin", q, h)

/-- The records made after their request's close, as `(request, agent)`, in order. -/
def lateOf : List Note → List Note → List (String × String)
  | _, [] => []
  | seen, n :: ns =>
    let rest := lateOf (seen ++ [n]) ns
    if n.1 == "recorded" && noted seen "closed" n.2.1 then (n.2.1, n.2.2) :: rest else rest

def keysOf (w : List Note) (what : String) : List String := w.filterMap fun n => if n.1 == what then some n.2.1 else none

def pairsOf (w : List Note) (what k v : String) : J :=
  .arr (w.filterMap fun n => if n.1 == what then some (.obj [(k, .str n.2.1), (v, .str n.2.2)]) else none)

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

/-! ## The layer -/

abbrev trace : Layer where
  Cmd := TraceCommand
  Ev := TraceEvent
  toRequest
    | .resourced a t r p y l o h u x z n m => (a, .resource t r p y l o h u x z n m)
    | .requested a t q r d c s w m => (a, .request t q r d c s w m)
    | .asked a t q g m => (a, .ask t q g m)
    | .started a t q m => (a, .start t q m)
    | .recorded a t q s r o tr ou m => (a, .record t q s r o tr ou m)
    | .closed a t q m => (a, .close t q m)
    | .summaryAsked a t s q g m => (a, .summarize t s q g m)
    | .summarized a t s u p m => (a, .summary t s u p m)
    | .adopted a t s m => (a, .adopt t s m)
  ofRequest
    | (a, .resource t r p y l o h u x z n m) => .resourced a t r p y l o h u x z n m
    | (a, .request t q r d c s w m) => .requested a t q r d c s w m
    | (a, .ask t q g m) => .asked a t q g m
    | (a, .start t q m) => .started a t q m
    | (a, .record t q s r o tr ou m) => .recorded a t q s r o tr ou m
    | (a, .close t q m) => .closed a t q m
    | (a, .summarize t s q g m) => .summaryAsked a t s q g m
    | (a, .summary t s u p m) => .summarized a t s u p m
    | (a, .adopt t s m) => .adopted a t s m
  stream
    | .resource t .. | .request t .. | .ask t .. | .start t .. | .record t .. | .close t .. | .summarize t ..
    | .summary t .. | .adopt t .. => t
  schema := [{ name := "trace.resource", event := "trace.resourced", who := some "the stream's opener",
               fields := [("stream_id", .uuid), ("resource_id", .uuid), ("prompt_url", pinnedKind),
                          ("system_prompt_url", pinnedKind), ("library_url", pinnedOptKind), ("tools_url", pinnedKind),
                          ("harness_url", harnessKind), ("outputs_url", pinnedKind), ("limits", settingsKind),
                          ("sampling", settingsKind), ("synthesis_plan_url", pinnedKind), ("meta", .metaOpt)] },
             { name := "trace.request", event := "trace.requested", who := some "the stream's opener",
               fields := [("stream_id", .uuid), ("request_id", .uuid), ("resource_id", .uuid), ("dispatcher_id", .uuid),
                          ("catalog_sha256", shaKind), ("order_seed", seedKind), ("closes_at", timeKind),
                          ("meta", .metaOpt)] },
             { name := "trace.ask", event := "trace.asked", who := some "the request's dispatcher",
               fields := [("stream_id", .uuid), ("request_id", .uuid), ("agent_id", .uuid), ("meta", .metaOpt)] },
             { name := "trace.start", event := "trace.started", who := some "an agent the dispatcher asked",
               fields := [("stream_id", .uuid), ("request_id", .uuid), ("meta", .metaOpt)] },
             { name := "trace.record", event := "trace.recorded", who := some "an agent the dispatcher asked",
               fields := [("stream_id", .uuid), ("request_id", .uuid), ("status", statusKind),
                          ("result_url", pinnedOptKind), ("result_source", sourceKind), ("trace_url", pinnedOptKind),
                          ("outputs_url", pinnedOptKind), ("meta", .metaOpt)] },
             { name := "trace.close", event := "trace.closed", who := some "the request's dispatcher or the stream's opener",
               fields := [("stream_id", .uuid), ("request_id", .uuid), ("meta", .metaOpt)] },
             { name := "trace.summarize", event := "trace.summary_asked", who := some "the stream's opener",
               fields := [("stream_id", .uuid), ("summary_id", .uuid), ("request_id", .uuid), ("agent_id", .uuid),
                          ("meta", .metaOpt)] },
             { name := "trace.summary", event := "trace.summarized", who := some "the agent the opener asked to summarize",
               fields := [("stream_id", .uuid), ("summary_id", .uuid), ("summary_url", pinnedKind),
                          ("traces", pinsKind), ("meta", .metaOpt)] },
             { name := "trace.adopt", event := "trace.adopted", who := some "the stream's opener",
               fields := [("stream_id", .uuid), ("summary_id", .uuid), ("meta", .metaOpt)] }]
  toVals
    | .resource t r p y l o h u x z n m =>
      ("trace.resource", [.s t, .s r, .s p, .s y, .uo l, .s o, .s h, .s u, .s x, .s z, .s n, .m m])
    | .request t q r d c s w m => ("trace.request", [.s t, .s q, .s r, .s d, .s c, .s s, .s w, .m m])
    | .ask t q g m => ("trace.ask", [.s t, .s q, .s g, .m m])
    | .start t q m => ("trace.start", [.s t, .s q, .m m])
    | .record t q s r o tr ou m => ("trace.record", [.s t, .s q, .s s, .uo r, .s o, .uo tr, .uo ou, .m m])
    | .close t q m => ("trace.close", [.s t, .s q, .m m])
    | .summarize t s q g m => ("trace.summarize", [.s t, .s s, .s q, .s g, .m m])
    | .summary t s u p m => ("trace.summary", [.s t, .s s, .s u, .s p, .m m])
    | .adopt t s m => ("trace.adopt", [.s t, .s s, .m m])
  ofVals
    | "trace.resource", [.s t, .s r, .s p, .s y, .uo l, .s o, .s h, .s u, .s x, .s z, .s n, .m m] =>
      some (.resource t r p y l o h u x z n m)
    | "trace.request", [.s t, .s q, .s r, .s d, .s c, .s s, .s w, .m m] => some (.request t q r d c s w m)
    | "trace.ask", [.s t, .s q, .s g, .m m] => some (.ask t q g m)
    | "trace.start", [.s t, .s q, .m m] => some (.start t q m)
    | "trace.record", [.s t, .s q, .s s, .uo r, .s o, .uo tr, .uo ou, .m m] => some (.record t q s r o tr ou m)
    | "trace.close", [.s t, .s q, .m m] => some (.close t q m)
    | "trace.summarize", [.s t, .s s, .s q, .s g, .m m] => some (.summarize t s q g m)
    | "trace.summary", [.s t, .s s, .s u, .s p, .m m] => some (.summary t s u p m)
    | "trace.adopt", [.s t, .s s, .m m] => some (.adopt t s m)
    | _, _ => none
  memory := foldMemory [] addNotes notesToJ notesFromJ notesFromJ_toJ
  readJ st := [("resources", .arr ((keysOf st "resource").map .str)),
               ("requests", pairsOf st "request" "request_id" "resource_id"),
               ("asked", pairsOf st "asked" "request_id" "agent_id"),
               ("recorded", pairsOf st "recorded" "request_id" "agent_id"),
               ("late", .arr ((lateOf [] st).map fun (q, g) => .obj [("request_id", .str q), ("agent_id", .str g)])),
               ("closed_requests", .arr ((keysOf st "closed").map .str)),
               ("summaries", pairsOf st "summary" "summary_id" "request_id"),
               ("summarized", .arr ((keysOf st "summarized").map .str)),
               ("adopted", .arr ((keysOf st "adopted").map .str))]
  rules := [⟨"only_opener_can_declare", ["trace.resource"], fun v _ e => match e with
               | .resourced a .. => v.opener == some a | _ => true⟩,
            ⟨"resource_id_must_be_new", ["trace.resource"], fun _ w e => match e with
               | .resourced _ _ r .. => !noted w "resource" r | _ => true⟩,
            ⟨"only_opener_can_request", ["trace.request"], fun v _ e => match e with
               | .requested a .. => v.opener == some a | _ => true⟩,
            ⟨"request_id_must_be_new", ["trace.request"], fun _ w e => match e with
               | .requested _ _ q .. => !noted w "request" q | _ => true⟩,
            ⟨"resource_must_exist", ["trace.request"], fun _ w e => match e with
               | .requested _ _ _ r .. => noted w "resource" r | _ => true⟩,
            ⟨"request_must_exist", ["trace.ask", "trace.start", "trace.record", "trace.close", "trace.summarize"],
             fun _ w e => match e with
               | .asked _ _ q _ _ | .started _ _ q _ | .recorded _ _ q _ _ _ _ _ _ | .closed _ _ q _
               | .summaryAsked _ _ _ q _ _ => noted w "request" q
               | _ => true⟩,
            ⟨"only_dispatcher_can_ask", ["trace.ask"], fun _ w e => match e with
               | .asked a _ q _ _ => w.contains ("dispatcher", q, a) | _ => true⟩,
            ⟨"request_must_be_open", ["trace.ask"], fun _ w e => match e with
               | .asked _ _ q _ _ => !noted w "closed" q | _ => true⟩,
            ⟨"agent_is_asked_once", ["trace.ask"], fun _ w e => match e with
               | .asked _ _ q g _ => !w.contains ("asked", q, g) | _ => true⟩,
            ⟨"only_asked_agents_can_start", ["trace.start"], fun _ w e => match e with
               | .started a _ q _ => w.contains ("asked", q, a) | _ => true⟩,
            ⟨"agent_starts_once", ["trace.start"], fun _ w e => match e with
               | .started a _ q _ => !w.contains ("started", q, a) | _ => true⟩,
            ⟨"only_asked_agents_can_record", ["trace.record"], fun _ w e => match e with
               | .recorded a _ q _ _ _ _ _ _ => w.contains ("asked", q, a) | _ => true⟩,
            ⟨"agent_records_once", ["trace.record"], fun _ w e => match e with
               | .recorded a _ q _ _ _ _ _ _ => !w.contains ("recorded", q, a) | _ => true⟩,
            ⟨"result_matches_its_source", ["trace.record"], fun _ _ e => match e with
               | .recorded _ _ _ _ r o _ _ _ => (r == none) == (o == "none") | _ => true⟩,
            ⟨"ok_record_has_a_result", ["trace.record"], fun _ _ e => match e with
               | .recorded _ _ _ s r _ _ _ _ => s != "ok" || r != none | _ => true⟩,
            ⟨"only_dispatcher_or_opener_can_close", ["trace.close"], fun v w e => match e with
               | .closed a _ q _ => w.contains ("dispatcher", q, a) || v.opener == some a | _ => true⟩,
            ⟨"request_is_closed_once", ["trace.close"], fun _ w e => match e with
               | .closed _ _ q _ => !noted w "closed" q | _ => true⟩,
            ⟨"only_opener_can_summarize", ["trace.summarize"], fun v _ e => match e with
               | .summaryAsked a .. => v.opener == some a | _ => true⟩,
            ⟨"summary_id_must_be_new", ["trace.summarize"], fun _ w e => match e with
               | .summaryAsked _ _ s _ _ _ => !noted w "summary" s | _ => true⟩,
            ⟨"request_must_be_closed", ["trace.summarize"], fun _ w e => match e with
               | .summaryAsked _ _ _ q _ _ => noted w "closed" q | _ => true⟩,
            ⟨"request_is_adopted_once", ["trace.summarize", "trace.adopt"], fun _ w e => match e with
               | .summaryAsked _ _ _ q _ _ => !adoptedFor w q
               | .adopted _ _ s _ => match requestOf w s with
                 | some q => !adoptedFor w q
                 | none => true
               | _ => true⟩,
            ⟨"summary_must_be_asked", ["trace.summary", "trace.adopt"], fun _ w e => match e with
               | .summarized _ _ s _ _ _ | .adopted _ _ s _ => noted w "summary" s | _ => true⟩,
            ⟨"only_asked_summarizer_can_post", ["trace.summary"], fun _ w e => match e with
               | .summarized a _ s _ _ _ => w.contains ("summarizer", s, a) | _ => true⟩,
            ⟨"summary_is_posted_once", ["trace.summary"], fun _ w e => match e with
               | .summarized _ _ s _ _ _ => !noted w "summarized" s | _ => true⟩,
            ⟨"summary_reads_recorded_traces", ["trace.summary"], fun _ w e => match e with
               | .summarized _ _ s _ p _ => match requestOf w s with
                 | some q => pinsRecorded w q p
                 | none => true
               | _ => true⟩,
            ⟨"only_opener_can_adopt", ["trace.adopt"], fun v _ e => match e with
               | .adopted a .. => v.opener == some a | _ => true⟩,
            ⟨"summary_must_be_posted", ["trace.adopt"], fun _ w e => match e with
               | .adopted _ _ s _ => noted w "summarized" s | _ => true⟩]

end Trace
