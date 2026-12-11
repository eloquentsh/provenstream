-- Copyright 2026 the Provenstream authors. Licensed under the MIT License. See LICENSE.
-- SPDX-License-Identifier: MIT
import Rolodex.Layer

/-!
# The rolodex layer's guarantees

Each holds of every valid log of the layer (`ValidX`), and follows from the rules that held when its events were
accepted (`ValidX.holdsNamed`), from the core's opener (`v.opener`), and from the core's theorems through `h.cores`.
Every permission rests on the opener: nobody files, asks or decides but the opener (`filed_by_opener`,
`asked_by_opener`, `completed_by_opener`, `declined_by_opener`), only the asked prepare (`prepared_by_asked_preparer`),
the opener never prepares (`preparer_ne_opener`), a completion names a preparation an asked preparer published
(`completion_names_a_preparation`), and nothing about a request follows its decision (`decision_final`).
-/

namespace Rolodex
open Provenstream Provenstream.Layer

/-! ## What the memory reads: the notes of the stream's rolodex events -/

theorem foldl_addNotes (past : List RolodexEvent) (st : List Note) :
    past.foldl addNotes st = st ++ past.flatMap notes := by
  induction past generalizing st with
  | nil => simp
  | cons e es ih => simp [ih, addNotes, List.append_assoc]

/-- What the layer's rules read of the stream's rolodex events is their notes, in order. -/
@[simp] theorem read_notes (past : List RolodexEvent) : past.foldl addNotes [] = past.flatMap notes := by
  simp [foldl_addNotes]

/-- A note of the stream's rolodex events is a note of a rolodex event of that stream in the log. -/
theorem mem_notes_evs {log : rolodex.XLog} {t : Id} {n : Note} (h : n ∈ (evs log t).flatMap notes) :
    ∃ e, .inr e ∈ log ∧ rolodex.evStream e = t ∧ n ∈ notes e := by
  obtain ⟨e, he, hn⟩ := List.mem_flatMap.mp h
  exact ⟨e, (mem_evs.mp he).1, (mem_evs.mp he).2, hn⟩

theorem noted_iff {w : List Note} {what k : String} : noted w what k = true ↔ ∃ q, (what, k, q) ∈ w := by
  simp only [noted, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨f, k', q⟩, hm, rfl, rfl⟩; exact ⟨q, hm⟩
  · rintro ⟨q, hm⟩; exact ⟨_, hm, rfl, rfl⟩

/-! What each kind of note says of the event that made it. -/

theorem request_note {e : RolodexEvent} {k q : String} (h : ("request", k, q) ∈ notes e) :
    ∃ a t m, e = .filed a t k q m := by
  cases e <;> simp_all [notes]

theorem preparer_note {e : RolodexEvent} {k q : String} (h : ("preparer", k, q) ∈ notes e) :
    ∃ a t m, e = .asked a t k q m := by
  cases e <;> simp_all [notes]

theorem preparation_note {e : RolodexEvent} {k q : String} (h : ("preparation", k, q) ∈ notes e) :
    ∃ a t m, e = .prepared a t k q m := by
  cases e <;> simp_all [notes]

theorem completed_note {e : RolodexEvent} {k q : String} (h : ("completed", k, q) ∈ notes e) :
    ∃ a t m, e = .completed a t k q m := by
  cases e <;> simp_all [notes]

theorem declined_note {e : RolodexEvent} {k q : String} (h : ("declined", k, q) ∈ notes e) :
    ∃ a t m, e = .declined a t k m := by
  cases e <;> simp_all [notes]

/-! ## Who files, who asks, who decides -/

/-- **Nobody files a request but the opener**: every `request.file` in a valid log is by the stream's opener. -/
theorem filed_by_opener {pre post : rolodex.XLog} {a t k : Id} {c : String} {m : Meta}
    (h : ValidX (pre ++ .inr (.filed a t k c m) :: post)) : Past.opener (cores pre) t = some a := by
  have := h.holdsNamed "only_opener_can_file"
  dsimp only at this
  simpa using this

/-- **Nobody asks for a preparation but the opener**: every `request.ask` in a valid log is by the stream's opener,
so every preparer was named by the opener. -/
theorem asked_by_opener {pre post : rolodex.XLog} {a t k p : Id} {m : Meta}
    (h : ValidX (pre ++ .inr (.asked a t k p m) :: post)) : Past.opener (cores pre) t = some a := by
  have := h.holdsNamed "only_opener_can_ask"
  dsimp only at this
  simpa using this

/-- **Only the opener completes**: every `request.complete` in a valid log is by the stream's opener. Completion is
what applies a change, so only the opener's decision applies one. -/
theorem completed_by_opener {pre post : rolodex.XLog} {a t k : Id} {u : String} {m : Meta}
    (h : ValidX (pre ++ .inr (.completed a t k u m) :: post)) : Past.opener (cores pre) t = some a := by
  have := h.holdsNamed "only_opener_can_decide"
  dsimp only at this
  simpa using this

/-- **Only the opener declines**: every `request.decline` in a valid log is by the stream's opener. -/
theorem declined_by_opener {pre post : rolodex.XLog} {a t k : Id} {m : Meta}
    (h : ValidX (pre ++ .inr (.declined a t k m) :: post)) : Past.opener (cores pre) t = some a := by
  have := h.holdsNamed "only_opener_can_decide"
  dsimp only at this
  simpa using this

/-- **The opener never prepares**: every `request.ask` names a preparer other than the stream's opener. -/
theorem preparer_ne_opener {pre post : rolodex.XLog} {a t k p : Id} {m : Meta}
    (h : ValidX (pre ++ .inr (.asked a t k p m) :: post)) : Past.opener (cores pre) t ≠ some p := by
  have := h.holdsNamed "preparer_must_not_be_the_opener"
  dsimp only at this
  simpa using this

/-- An ask of `k` of `p` in a valid log was made by the stream's opener, as the log before it says. -/
theorem ask_by_opener {pre post : rolodex.XLog} {o t k p : Id} {m' : Meta}
    (h : ValidX (pre ++ post)) (hm : (.inr (RolodexEvent.asked o t k p m') : rolodex.XEv) ∈ pre) :
    Past.opener (cores pre) t = some o := by
  obtain ⟨p1, p2, rfl⟩ := List.append_of_mem hm
  have hv : ValidX (p1 ++ .inr (RolodexEvent.asked o t k p m') :: (p2 ++ post)) := by
    simpa [List.append_assoc] using h
  have ho := asked_by_opener hv
  simpa [cores] using opener_stays ho (cores (.inr (RolodexEvent.asked o t k p m') :: p2))

/-! ## The asked prepare, and a completion names a preparation -/

/-- **Only the asked prepare**: before every `request.prepare` by `a` on request `k`, the stream's opener asked `a` to
prepare it. -/
theorem prepared_by_asked_preparer {pre post : rolodex.XLog} {a t k : Id} {u : String} {m : Meta}
    (h : ValidX (pre ++ .inr (.prepared a t k u m) :: post)) :
    ∃ o m', (.inr (RolodexEvent.asked o t k a m') : rolodex.XEv) ∈ pre ∧ Past.opener (cores pre) t = some o := by
  have := h.holdsNamed "only_asked_preparers_can_prepare"
  dsimp only at this
  simp only [read_notes, Commands.evStream_mk] at this
  obtain ⟨e, hm, hs, hn⟩ := mem_notes_evs (List.contains_iff_mem.mp this)
  obtain ⟨o, t', m', rfl⟩ := preparer_note hn
  simp only [Commands.evStream_mk] at hs
  subst hs
  exact ⟨o, m', hm, ask_by_opener h hm⟩

/-- **A completion names a preparation**: before every `request.complete` of request `k` with `u`, an asked preparer
`b` published the preparation `u` on `k`, and the opener had asked `b`. What a completion applies is always what a
preparer the opener asked prepared. -/
theorem completion_names_a_preparation {pre post : rolodex.XLog} {a t k : Id} {u : String} {m : Meta}
    (h : ValidX (pre ++ .inr (.completed a t k u m) :: post)) :
    ∃ b m', (.inr (RolodexEvent.prepared b t k u m') : rolodex.XEv) ∈ pre ∧
      ∃ o m'', (.inr (RolodexEvent.asked o t k b m'') : rolodex.XEv) ∈ pre ∧ Past.opener (cores pre) t = some o := by
  have := h.holdsNamed "completion_must_name_a_preparation"
  dsimp only at this
  simp only [read_notes, Commands.evStream_mk] at this
  obtain ⟨e, hm, hs, hn⟩ := mem_notes_evs (List.contains_iff_mem.mp this)
  obtain ⟨b, t', m', rfl⟩ := preparation_note hn
  simp only [Commands.evStream_mk] at hs
  subst hs
  refine ⟨b, m', hm, ?_⟩
  obtain ⟨p1, p2, rfl⟩ := List.append_of_mem hm
  have hv : ValidX (p1 ++ .inr (RolodexEvent.prepared b t' k u m') :: (p2 ++ .inr (.completed a t' k u m) :: post)) := by
    simpa [List.append_assoc] using h
  obtain ⟨o, m'', hm2, ho⟩ := prepared_by_asked_preparer hv
  refine ⟨o, m'', List.mem_append_left _ hm2, ?_⟩
  simpa [cores] using opener_stays ho (cores (.inr (RolodexEvent.prepared b t' k u m') :: p2))

/-- **The preparer of a completion is not the opener**: the preparation a completion names was published by someone
other than the opener who completes it. -/
theorem completion_preparer_ne_opener {pre post : rolodex.XLog} {a t k : Id} {u : String} {m : Meta}
    (h : ValidX (pre ++ .inr (.completed a t k u m) :: post)) :
    ∃ b m', (.inr (RolodexEvent.prepared b t k u m') : rolodex.XEv) ∈ pre ∧ Past.opener (cores pre) t ≠ some b := by
  obtain ⟨b, m', hp, o, m'', ha, ho⟩ := completion_names_a_preparation h
  refine ⟨b, m', hp, ?_⟩
  obtain ⟨p1, p2, rfl⟩ := List.append_of_mem ha
  have hv : ValidX (p1 ++ .inr (RolodexEvent.asked o t k b m'') :: (p2 ++ .inr (.completed a t k u m) :: post)) := by
    simpa [List.append_assoc] using h
  have hne := preparer_ne_opener hv
  have ho1 := asked_by_opener hv
  have hsame : Past.opener (cores (p1 ++ .inr (RolodexEvent.asked o t k b m'') :: p2)) t = some o := by
    simpa [cores] using opener_stays ho1 (cores (.inr (RolodexEvent.asked o t k b m'') :: p2))
  rw [hsame]
  rw [ho1] at hne
  exact hne

/-! ## Each step once, in order -/

/-- A request is filed at most once per stream: its id is new when it is filed. -/
theorem filed_once {pre post : rolodex.XLog} {a t k : Id} {c : String} {m : Meta}
    (h : ValidX (pre ++ .inr (.filed a t k c m) :: post)) :
    noted ((evs pre t).flatMap notes) "request" k = false := by
  have := h.holdsNamed "request_id_must_be_new"
  dsimp only at this
  simpa using this

/-- Whatever is said of a request after its filing names a filed request: the request of every `request.ask`,
`request.prepare`, `request.complete` and `request.decline` was filed earlier on the same stream. -/
theorem request_filed {pre post : rolodex.XLog} {x : RolodexEvent} {t k : Id}
    (h : ValidX (pre ++ .inr x :: post)) (hs : rolodex.evStream x = t)
    (hk : match x with
      | .asked _ _ k' _ _ | .prepared _ _ k' _ _ | .completed _ _ k' _ _ | .declined _ _ k' _ => k' = k
      | .filed .. => False) :
    ∃ a c m, (.inr (RolodexEvent.filed a t k c m) : rolodex.XEv) ∈ pre := by
  subst hs
  have := h.holdsNamed "request_must_exist"
  dsimp only at this
  simp only [read_notes] at this
  have hn : noted ((evs pre (rolodex.evStream x)).flatMap notes) "request" k = true := by
    cases x <;> simp_all
  obtain ⟨q, hq⟩ := noted_iff.mp hn
  obtain ⟨e, hm, hs', hn'⟩ := mem_notes_evs hq
  obtain ⟨a, t', m, rfl⟩ := request_note hn'
  simp only [Commands.evStream_mk] at hs'
  subst hs'
  exact ⟨a, q, m, hm⟩

/-- A preparer is asked at most once per request. -/
theorem asked_once {pre post : rolodex.XLog} {a t k p : Id} {m : Meta}
    (h : ValidX (pre ++ .inr (.asked a t k p m) :: post)) :
    ∀ b m', (.inr (RolodexEvent.asked b t k p m') : rolodex.XEv) ∉ pre := by
  have := h.holdsNamed "preparer_is_asked_once"
  dsimp only at this
  simp only [read_notes, Commands.evStream_mk, Bool.not_eq_true'] at this
  intro b m' hm
  have hx : ((evs pre t).flatMap notes).contains ("preparer", k, p) = true :=
    List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨_, mem_evs.mpr ⟨hm, rfl⟩, by simp [notes]⟩)
  rw [hx] at this
  exact Bool.noConfusion this

/-- A preparation URL is published at most once per request, so a completion names exactly one preparation. -/
theorem prepared_once {pre post : rolodex.XLog} {a t k : Id} {u : String} {m : Meta}
    (h : ValidX (pre ++ .inr (.prepared a t k u m) :: post)) :
    ∀ b m', (.inr (RolodexEvent.prepared b t k u m') : rolodex.XEv) ∉ pre := by
  have := h.holdsNamed "preparations_must_be_unique"
  dsimp only at this
  simp only [read_notes, Commands.evStream_mk, Bool.not_eq_true'] at this
  intro b m' hm
  have hx : ((evs pre t).flatMap notes).contains ("preparation", k, u) = true :=
    List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨_, mem_evs.mpr ⟨hm, rfl⟩, by simp [notes]⟩)
  rw [hx] at this
  exact Bool.noConfusion this

/-! ## A decision is final -/

/-- The request a rolodex event is about. -/
def item : RolodexEvent → Id
  | .filed _ _ k _ _ | .asked _ _ k _ _ | .prepared _ _ k _ _ | .completed _ _ k _ _ | .declined _ _ k _ => k

/-- Whether a rolodex event decides its request: a completion or a declining. -/
def decides : RolodexEvent → Bool
  | .completed .. | .declined .. => true
  | _ => false

/-- A decision's note says its request is decided. -/
theorem decided_of_decides {d : RolodexEvent} (hd : decides d = true) {w1 w2 : List Note} :
    decided (w1 ++ notes d ++ w2) (item d) = true := by
  cases d <;> simp_all [decides, decided, item, noted, notes]

/-- **A request is decided once**: before every `request.complete` or `request.decline` of `k`, `k` was not
decided. -/
theorem decided_once {pre post : rolodex.XLog} {d : RolodexEvent} (hd : decides d = true)
    (h : ValidX (pre ++ .inr d :: post)) : decided ((evs pre (rolodex.evStream d)).flatMap notes) (item d) = false := by
  have := h.holdsNamed "request_is_decided_once"
  dsimp only at this
  cases d <;> simp_all [decides, item]

/-- No rolodex event about a request is accepted once the stream's notes say the request is filed and decided: not a
filing (`request_id_must_be_new`), not an ask or a preparation (`request_must_be_undecided`), and not another
decision (`request_is_decided_once`). -/
theorem no_event_once_decided {pre post : rolodex.XLog} {x : RolodexEvent}
    (h : ValidX (pre ++ .inr x :: post))
    (hex : noted ((evs pre (rolodex.evStream x)).flatMap notes) "request" (item x) = true)
    (hdec : decided ((evs pre (rolodex.evStream x)).flatMap notes) (item x) = true) : False := by
  cases x with
  | filed a t k c m =>
    have := h.holdsNamed "request_id_must_be_new"
    dsimp only at this
    simp_all [item]
  | asked a t k p m =>
    have := h.holdsNamed "request_must_be_undecided"
    dsimp only at this
    simp_all [item]
  | prepared a t k u m =>
    have := h.holdsNamed "request_must_be_undecided"
    dsimp only at this
    simp_all [item]
  | completed a t k u m =>
    have := h.holdsNamed "request_is_decided_once"
    dsimp only at this
    simp_all [item]
  | declined a t k m =>
    have := h.holdsNamed "request_is_decided_once"
    dsimp only at this
    simp_all [item]

/-- A decision was accepted: its request was filed, as the notes before it say. -/
theorem decision_admitted {pre post : rolodex.XLog} {d : RolodexEvent} (hd : decides d = true)
    (h : ValidX (pre ++ .inr d :: post)) :
    noted ((evs pre (rolodex.evStream d)).flatMap notes) "request" (item d) = true := by
  have h1 := h.holdsNamed "request_must_exist"
  dsimp only at h1
  simp only [read_notes] at h1
  cases d <;> simp only [decides, Bool.false_eq_true] at hd <;> (simp only [item] at h1 ⊢; exact h1)

/-- **A decision is final**: after a request is completed or declined, no rolodex event about it is accepted on the
stream (`no_event_once_decided`). -/
theorem decision_final {pre mid post : rolodex.XLog} {d x : RolodexEvent} (hd : decides d = true)
    (h : ValidX (pre ++ .inr d :: mid ++ .inr x :: post))
    (hs : rolodex.evStream x = rolodex.evStream d) (hk : item x = item d) : False := by
  -- `::` binds tighter than `++`: `h` is on `(pre ++ .inr d :: mid) ++ .inr x :: post`
  have hd' : ValidX (pre ++ .inr d :: (mid ++ .inr x :: post)) := by simpa [List.append_assoc] using h
  have hw : (evs (pre ++ .inr d :: mid) (rolodex.evStream x)).flatMap notes =
      (evs pre (rolodex.evStream d)).flatMap notes ++ notes d ++ (evs mid (rolodex.evStream d)).flatMap notes := by
    rw [hs]; simp [evs_append, evs_cons_inr, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hex := decision_admitted hd hd'
  refine no_event_once_decided h ?_ ?_ <;> rw [hw, hk]
  · simp only [noted, List.any_append, Bool.or_eq_true]; exact Or.inl (Or.inl (by simpa [noted] using hex))
  · exact decided_of_decides hd

/-! ## The core's guarantees, here -/

/-- Only the opener closes a rolodex stream (`Layer.ValidX.close_by_opener`). -/
theorem rolodex_close_by_opener {pre post : rolodex.XLog} {a t : Id} {m : Meta}
    (h : ValidX (pre ++ .inl (Event.streamClosed a t m) :: post)) : Past.opener (cores pre) t = some a :=
  h.close_by_opener

/-- Nothing, of the core or of the layer, is appended to a stream after its close (`Layer.ValidX.close_final`). -/
theorem rolodex_close_final {pre mid post : rolodex.XLog} {a t : Id} {m : Meta} {x : rolodex.XEv}
    (h : ValidX (pre ++ .inl (Event.streamClosed a t m) :: mid ++ x :: post)) : streamX x ≠ t := h.close_final

end Rolodex
