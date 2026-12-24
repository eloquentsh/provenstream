-- Copyright 2026 the Provenstream authors. Licensed under the MIT License. See LICENSE.
-- SPDX-License-Identifier: MIT
import Trace.Layer

/-!
# The trace layer's guarantees

Each holds of every valid log of the layer (`ValidX`), and follows from the rules that held when its events were
accepted (`ValidX.holdsNamed`) and from the core's opener (`v.opener`). Only the opener declares, requests, asks for
summaries and adopts them (`declared_by_opener`, `requested_by_opener`, `summary_asked_by_opener`,
`adopted_by_opener`); only an asked agent records, once (`recorded_by_asked_agent`, `recorded_once`); and no agent is
asked after its request is closed (`no_ask_after_close`).
-/

namespace Trace
open Provenstream Provenstream.Layer

/-! ## What the memory reads: the notes of the stream's trace events -/

theorem foldl_addNotes (past : List TraceEvent) (st : List Note) : past.foldl addNotes st = st ++ past.flatMap notes := by
  induction past generalizing st with
  | nil => simp
  | cons e es ih => simp [ih, addNotes, List.append_assoc]

/-- What the layer's rules read of the stream's trace events is their notes, in order. -/
@[simp] theorem read_notes (past : List TraceEvent) : past.foldl addNotes [] = past.flatMap notes := by
  simp [foldl_addNotes]

/-- A note of the stream's trace events is a note of a trace event of that stream in the log. -/
theorem mem_notes_evs {log : trace.XLog} {t : Id} {n : Note} (h : n ∈ (evs log t).flatMap notes) :
    ∃ e, .inr e ∈ log ∧ trace.evStream e = t ∧ n ∈ notes e := by
  obtain ⟨e, he, hn⟩ := List.mem_flatMap.mp h
  exact ⟨e, (mem_evs.mp he).1, (mem_evs.mp he).2, hn⟩

/-- An `asked` note was made by a `trace.ask` of that request and agent. -/
theorem asked_note {e : TraceEvent} {q g : String} (h : ("asked", q, g) ∈ notes e) :
    ∃ a t m, e = .asked a t q g m := by
  cases e <;> simp_all [notes]

/-! ## The opener's commands -/

/-- **Only the opener declares resources.** -/
theorem declared_by_opener {pre post : trace.XLog} {a t r : Id} {p y : String} {l : Option String}
    {o h' u x z n : String} {m : Meta}
    (h : ValidX (pre ++ .inr (.resourced a t r p y l o h' u x z n m) :: post)) : Past.opener (cores pre) t = some a := by
  have := h.holdsNamed "only_opener_can_declare"
  dsimp only at this
  simpa using this

/-- **Only the opener requests runs.** -/
theorem requested_by_opener {pre post : trace.XLog} {a t q r d : Id} {c s w : String} {m : Meta}
    (h : ValidX (pre ++ .inr (.requested a t q r d c s w m) :: post)) : Past.opener (cores pre) t = some a := by
  have := h.holdsNamed "only_opener_can_request"
  dsimp only at this
  simpa using this

/-- **Only the opener asks for a summary.** -/
theorem summary_asked_by_opener {pre post : trace.XLog} {a t s q g : Id} {m : Meta}
    (h : ValidX (pre ++ .inr (.summaryAsked a t s q g m) :: post)) : Past.opener (cores pre) t = some a := by
  have := h.holdsNamed "only_opener_can_summarize"
  dsimp only at this
  simpa using this

/-- **Only the opener adopts a summary.** -/
theorem adopted_by_opener {pre post : trace.XLog} {a t s : Id} {m : Meta}
    (h : ValidX (pre ++ .inr (.adopted a t s m) :: post)) : Past.opener (cores pre) t = some a := by
  have := h.holdsNamed "only_opener_can_adopt"
  dsimp only at this
  simpa using this

/-! ## Asks and records -/

/-- **No ask after the close**: when an agent is asked, its request has not been closed. -/
theorem no_ask_after_close {pre post : trace.XLog} {a t q g : Id} {m : Meta}
    (h : ValidX (pre ++ .inr (.asked a t q g m) :: post)) : noted ((evs pre t).flatMap notes) "closed" q = false := by
  have := h.holdsNamed "request_must_be_open"
  dsimp only at this
  simpa using this

/-- **Only an asked agent records**: before every `trace.record` by `a` on request `q`, the request's dispatcher
asked `a`. -/
theorem recorded_by_asked_agent {pre post : trace.XLog} {a t q : Id} {s : String} {r : Option String} {o : String}
    {tr ou : Option String} {m : Meta}
    (h : ValidX (pre ++ .inr (.recorded a t q s r o tr ou m) :: post)) :
    ∃ d m', (.inr (TraceEvent.asked d t q a m') : trace.XEv) ∈ pre := by
  have := h.holdsNamed "only_asked_agents_can_record"
  dsimp only at this
  simp only [read_notes, Commands.evStream_mk] at this
  obtain ⟨e, hm, hs, hn⟩ := mem_notes_evs (List.contains_iff_mem.mp this)
  obtain ⟨d, t', m', rfl⟩ := asked_note hn
  simp only [Commands.evStream_mk] at hs
  subst hs
  exact ⟨d, m', hm⟩

/-- **An agent records once per request.** -/
theorem recorded_once {pre post : trace.XLog} {a t q : Id} {s : String} {r : Option String} {o : String}
    {tr ou : Option String} {m : Meta}
    (h : ValidX (pre ++ .inr (.recorded a t q s r o tr ou m) :: post)) :
    ((evs pre t).flatMap notes).contains ("recorded", q, a) = false := by
  have := h.holdsNamed "agent_records_once"
  dsimp only at this
  simpa using this

end Trace
