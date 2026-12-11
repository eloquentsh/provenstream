-- Copyright 2026 the Provenstream authors. Licensed under the MIT License. See LICENSE.
-- SPDX-License-Identifier: MIT
import Login.Layer

/-!
# The login layer's guarantees

Each holds of every valid log of the layer (`ValidX`). Each follows from the rules that held when its events were
accepted (`ValidX.holdsNamed`), and from the core's opener (`v.opener`). Only the opener says a request is done
(`done_by_opener`). A done names a request raised earlier on the stream (`done_was_needed`). A request id is raised
once (`needed_once`), and a request is done once (`done_once`).
-/

namespace Login
open Provenstream Provenstream.Layer

/-! ## What the memory reads: the notes of the stream's login events -/

theorem foldl_addNotes (past : List LoginEvent) (st : List Note) : past.foldl addNotes st = st ++ past.flatMap notes := by
  induction past generalizing st with
  | nil => simp
  | cons e es ih => simp [ih, addNotes, List.append_assoc]

/-- What the layer's rules read of the stream's login events is their notes, in order. -/
@[simp] theorem read_notes (past : List LoginEvent) : past.foldl addNotes [] = past.flatMap notes := by
  simp [foldl_addNotes]

/-- A note of the stream's login events is a note of a login event of that stream in the log. -/
theorem mem_notes_evs {log : login.XLog} {t : Id} {n : Note} (h : n ∈ (evs log t).flatMap notes) :
    ∃ e, .inr e ∈ log ∧ login.evStream e = t ∧ n ∈ notes e := by
  obtain ⟨e, he, hn⟩ := List.mem_flatMap.mp h
  exact ⟨e, (mem_evs.mp he).1, (mem_evs.mp he).2, hn⟩

theorem noted_iff {w : List Note} {what k : String} : noted w what k = true ↔ ∃ q, (what, k, q) ∈ w := by
  simp only [noted, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨f, k', q⟩, hm, rfl, rfl⟩; exact ⟨q, hm⟩
  · rintro ⟨q, hm⟩; exact ⟨_, hm, rfl, rfl⟩

/-- A `needed` note was made by a `login.needed` event, and names its requester. -/
theorem needed_note {e : LoginEvent} {k q : String} (h : ("needed", k, q) ∈ notes e) :
    ∃ t s ac p u sc tk, e = .needed q t k s ac p u sc tk := by
  cases e <;> simp_all [notes]

/-! ## Who says done -/

/-- **Only the opener says a request is done**: every `login.done` in a valid log is by the stream's opener. -/
theorem done_by_opener {pre post : login.XLog} {a t k : Id}
    (h : ValidX (pre ++ .inr (.done a t k) :: post)) : Past.opener (cores pre) t = some a := by
  have := h.holdsNamed "only_opener_can_say_done"
  dsimp only at this
  simpa using this

/-- **A done names a raised request**: before every `login.done` of `k`, some principal raised `k` on the same
stream. -/
theorem done_was_needed {pre post : login.XLog} {a t k : Id}
    (h : ValidX (pre ++ .inr (.done a t k) :: post)) :
    ∃ r s ac p u sc tk, (.inr (LoginEvent.needed r t k s ac p u sc tk) : login.XEv) ∈ pre := by
  have := h.holdsNamed "login_must_exist"
  dsimp only at this
  simp only [read_notes] at this
  have hn : noted ((evs pre t).flatMap notes) "needed" k = true := by simpa using this
  obtain ⟨q, hq⟩ := noted_iff.mp hn
  obtain ⟨e, hm, hs, hn'⟩ := mem_notes_evs hq
  obtain ⟨t', s, ac, p, u, sc, tk, rfl⟩ := needed_note hn'
  simp only [Commands.evStream_mk] at hs
  subst hs
  exact ⟨q, s, ac, p, u, sc, tk, hm⟩

/-! ## Each step once -/

/-- **A request id is raised once**: its id is new on the stream when it is raised. -/
theorem needed_once {pre post : login.XLog} {a t k : Id} {s ac p u sc tk : String}
    (h : ValidX (pre ++ .inr (.needed a t k s ac p u sc tk) :: post)) :
    noted ((evs pre t).flatMap notes) "needed" k = false := by
  have := h.holdsNamed "login_id_must_be_new"
  dsimp only at this
  simpa using this

/-- **A request is done once**: before every `login.done` of `k`, the stream had no done of `k`. -/
theorem done_once {pre post : login.XLog} {a t k : Id}
    (h : ValidX (pre ++ .inr (.done a t k) :: post)) :
    noted ((evs pre t).flatMap notes) "done" k = false := by
  have := h.holdsNamed "login_is_done_once"
  dsimp only at this
  simpa using this

/-! ## The core's guarantees, here -/

/-- Only the opener closes a stream of logins (`Layer.ValidX.close_by_opener`). -/
theorem login_close_by_opener {pre post : login.XLog} {a t : Id} {m : Meta}
    (h : ValidX (pre ++ .inl (Event.streamClosed a t m) :: post)) : Past.opener (cores pre) t = some a :=
  h.close_by_opener

/-- Nothing, of the core or of the layer, is appended to a stream after its close (`Layer.ValidX.close_final`). -/
theorem login_close_final {pre mid post : login.XLog} {a t : Id} {m : Meta} {x : login.XEv}
    (h : ValidX (pre ++ .inl (Event.streamClosed a t m) :: mid ++ x :: post)) : streamX x ≠ t := h.close_final

end Login
