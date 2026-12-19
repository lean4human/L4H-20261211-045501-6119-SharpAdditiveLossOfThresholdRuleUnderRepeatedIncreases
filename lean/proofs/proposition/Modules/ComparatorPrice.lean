import Mathlib
import SessionFactors

open ConstantRun SessionFactors PhaseArithmetic

namespace ComparatorPrice

abbrev MarkedCall := ℝ × Bool × Bool

private def original (call : MarkedCall) : ℝ × Bool :=
  (call.1, call.2.1)

private def refined (call : MarkedCall) : ℝ × Bool :=
  (call.1, call.2.1 || call.2.2)

private def addedResets (calls : List MarkedCall) : ℕ :=
  (calls.filter fun call => call.2.2).length

private theorem step_bounds {K gap : ℝ} {small large : ℝ × ℝ}
    (hK : 0 ≤ K) (call : MarkedCall) (hRate : 0 ≤ call.1)
    (hLarge : 0 ≤ large.1) (hRent : small.1 ≤ large.1)
    (hTotal : small.2 ≤ large.2 + gap) :
    let smallNext := comparatorStep K small (refined call)
    let largeNext := comparatorStep K large (original call)
    0 ≤ largeNext.1 ∧ smallNext.1 ≤ largeNext.1 ∧
      smallNext.2 ≤ largeNext.2 + gap + (if call.2.2 then K else 0) := by
  rcases call with ⟨rate, wasReset, addReset⟩
  cases wasReset <;> cases addReset <;>
    simp [comparatorStep, original, refined] at hRate ⊢ <;>
    (repeat' apply And.intro) <;>
    linarith only [hRate, hLarge, hRent, hTotal, hK]

/-- Inserting resets at marked calls increases the total by at most one
reset price for every mark, even when there is already a reset there. -/
theorem fold_bounds {K gap : ℝ} {small large : ℝ × ℝ}
    (hK : 0 ≤ K) (calls : List MarkedCall) (hRates : ∀ call ∈ calls, 0 ≤ call.1)
    (hLarge : 0 ≤ large.1) (hRent : small.1 ≤ large.1)
    (hTotal : small.2 ≤ large.2 + gap) :
    let smallEnd := (calls.map refined).foldl (comparatorStep K) small
    let largeEnd := (calls.map original).foldl (comparatorStep K) large
    0 ≤ largeEnd.1 ∧ smallEnd.1 ≤ largeEnd.1 ∧
      smallEnd.2 ≤ largeEnd.2 + gap + (addedResets calls : ℝ) * K := by
  induction calls generalizing small large gap with
  | nil => simpa [addedResets] using ⟨hLarge, hRent, hTotal⟩
  | cons call calls ih =>
    have hRate := hRates call List.mem_cons_self
    have hTail : ∀ step ∈ calls, 0 ≤ step.1 := fun step hs => hRates step (List.mem_cons_of_mem _ hs)
    obtain ⟨hLargeNext, hRentNext, hTotalNext⟩ := step_bounds hK call hRate hLarge hRent hTotal
    have hStep := ih hTail hLargeNext hRentNext
      (show _ ≤ _ + (gap + if call.2.2 then K else 0) from by linarith only [hTotalNext])
    have hCount : (addedResets (call :: calls) : ℝ) * K =
        (if call.2.2 then K else 0) + (addedResets calls : ℝ) * K := by
      unfold addedResets
      cases hMark : call.2.2 <;> simp [hMark, add_mul, add_comm]
    simp only [List.map_cons, List.foldl_cons] at hStep ⊢
    rw [hCount]
    exact ⟨hStep.1, hStep.2.1, by linarith only [hStep.2.2]⟩

private noncomputable def markRunEnds : List (ℝ × Bool) → List MarkedCall
  | [] => []
  | call :: rest =>
    let mark := match rest with
      | [] => true
      | next :: _ => decide (call.1 < next.1)
    (call.1, call.2, mark) :: markRunEnds rest

private theorem map_original (calls : List (ℝ × Bool)) :
    (markRunEnds calls).map original = calls := by
  induction calls with
  | nil => rfl
  | cons call rest ih => simp [markRunEnds, original, ih]

private theorem mark_end_count (call : ℝ × Bool) (rest : List (ℝ × Bool)) :
    let rates := (call :: rest).map Prod.fst
    addedResets (markRunEnds (call :: rest)) =
      1 + ((rates.zip rates.tail).filter fun pair => decide (pair.1 < pair.2)).length := by
  induction rest generalizing call with
  | nil => simp [addedResets, markRunEnds]
  | cons next rest ih =>
    have hTail := ih next
    change addedResets (markRunEnds (next :: rest)) = _ at hTail
    have hRec :
        addedResets (markRunEnds (call :: next :: rest)) =
          (if call.1 < next.1 then 1 else 0) + addedResets (markRunEnds (next :: rest)) := by
      by_cases h : call.1 < next.1 <;> simp [addedResets, markRunEnds, h, Nat.add_comm]
    dsimp only
    rw [hRec, hTail]
    by_cases h : call.1 < next.1 <;> simp [h, Nat.add_comm]

private theorem map_fst_zip_of_length {α β : Type*} {xs : List α} {ys : List β}
    (h : ys.length = xs.length) : (xs.zip ys).map Prod.fst = xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [ih h]

noncomputable def refinedCalls (xs : List ℝ) (rs : List Bool) : List (ℝ × Bool) :=
  (markRunEnds (xs.zip rs)).map refined

/-- Force a reset at the last call of every fixed-rate run and discard the
opening reset. The cost increase is at most one reset price per run. -/
theorem run_end_budget {K : ℝ} (hK : 0 ≤ K) {P : ℕ} {xs : List ℝ}
    (hSession : isSession P xs) (first : Bool) {rs : List Bool}
    (hlen : rs.length = xs.length) :
    ((refinedCalls xs rs).foldl (comparatorStep K) (0, 0)).2 ≤
      comparatorCost K xs first rs + (P : ℝ) * K := by
  obtain ⟨hNonempty, hRate, _, hP⟩ := hSession
  let calls := xs.zip rs
  let marked := markRunEnds calls
  have hR : calls.map Prod.fst = xs := map_fst_zip_of_length hlen
  have hOriginal : marked.map original = calls := map_original calls
  have hRates : ∀ call ∈ marked, 0 ≤ call.1 := by
    intro call hcall
    have hMem := List.mem_map_of_mem (f := original) hcall
    rw [hOriginal] at hMem
    have hFst := List.mem_map_of_mem (f := Prod.fst) hMem
    change call.1 ∈ calls.map Prod.fst at hFst
    rw [hR] at hFst
    exact hRate _ hFst
  have hCount : addedResets marked = P := by
    cases hCalls : calls with
    | nil =>
      rw [hCalls, List.map_nil] at hR
      exact False.elim (hNonempty hR.symm)
    | cons call rest =>
      have h := mark_end_count call rest
      change addedResets (markRunEnds (call :: rest)) = _ at h
      rw [hCalls] at hR
      rw [hR] at h
      simpa only [marked, hCalls, hP] using h
  have hInit : (0 : ℝ) ≤ (if first then K else 0) + 0 := by cases first <;> simp [hK]
  have result := (fold_bounds hK marked hRates (small := (0, 0))
    (large := (0, if first then K else 0)) (gap := 0) le_rfl le_rfl hInit).2.2
  rw [hOriginal, hCount, add_zero] at result
  exact result

private def closesOnChange : List (ℝ × Bool) → Prop
  | [] => True
  | call :: rest =>
    match rest with
    | [] => call.2 = true
    | next :: _ => (call.2 = false → call.1 = next.1) ∧ closesOnChange rest

private theorem refined_rates (calls : List (ℝ × Bool)) :
    ((markRunEnds calls).map refined).map Prod.fst = calls.map Prod.fst := by
  induction calls with
  | nil => rfl
  | cons call rest ih => simp [markRunEnds, refined, ih]

private theorem marked_closed (calls : List (ℝ × Bool))
    (hOrdered : ∀ pair ∈ (calls.map Prod.fst).zip (calls.map Prod.fst).tail, pair.1 ≤ pair.2) :
    closesOnChange ((markRunEnds calls).map refined) := by
  induction calls with
  | nil => trivial
  | cons call rest ih =>
    cases rest with
    | nil => simp [markRunEnds, refined, closesOnChange]
    | cons next rest =>
      have hHead : call.1 ≤ next.1 := hOrdered (call.1, next.1) (by simp)
      have hTail : ∀ pair ∈ ((next :: rest).map Prod.fst).zip ((next :: rest).map Prod.fst).tail,
          pair.1 ≤ pair.2 := by
        intro pair hp
        exact hOrdered pair (List.mem_cons_of_mem _ hp)
      change ((call.2 || decide (call.1 < next.1)) = false → call.1 = next.1) ∧
        closesOnChange ((markRunEnds (next :: rest)).map refined)
      refine ⟨fun h => le_antisymm hHead (le_of_not_gt ?_), ih hTail⟩
      intro hlt
      simp [hlt] at h

private inductive ClosedRuns : List (ℝ × Bool) → Prop
  | nil : ClosedRuns []
  | run (rate : ℝ) (lengthBeforeReset : ℕ) {rest : List (ℝ × Bool)} :
    ClosedRuns rest →
      ClosedRuns (List.replicate lengthBeforeReset (rate, false) ++ (rate, true) :: rest)

private theorem prepend_no_reset {calls : List (ℝ × Bool)} (h : ClosedRuns calls)
    {rate : ℝ} (hRate : calls.head?.map Prod.fst = some rate) :
    ClosedRuns ((rate, false) :: calls) := by
  cases h with
  | nil => simp at hRate
  | run a n hRest =>
    have he : a = rate := by cases n <;> simpa [List.replicate_succ] using hRate
    subst rate
    exact ClosedRuns.run a (n + 1) hRest

private theorem closed_runs (calls : List (ℝ × Bool)) (h : closesOnChange calls) : ClosedRuns calls := by
  induction calls with
  | nil => exact .nil
  | cons call rest ih =>
    rcases call with ⟨rate, reset⟩
    cases reset
    · cases rest with
      | nil => simp [closesOnChange] at h
      | cons next rest =>
        have hh : (false = false → rate = next.1) ∧ closesOnChange (next :: rest) := h
        exact prepend_no_reset (ih hh.2) (congrArg some (hh.1 rfl).symm)
    · have hTail : closesOnChange rest := by
        cases rest with
        | nil => trivial
        | cons next rest => exact h.2
      exact .run rate 0 (ih hTail)

noncomputable def totalPrice (K : ℝ) (prices : List (ℝ × ℕ)) : ℝ :=
  (prices.map fun p => stationaryPrice K p.1 p.2).sum

private theorem prices_of_closed {calls : List (ℝ × Bool)} (h : ClosedRuns calls) (K : ℝ) :
    ∃ prices : List (ℝ × ℕ),
      prices.map Prod.fst = calls.map Prod.fst ∧
      (∀ p ∈ prices, 0 < p.2) ∧
      ∀ start : ℝ, (calls.foldl (comparatorStep K) (0, start)).2 = start + totalPrice K prices := by
  induction h with
  | nil => exact ⟨[], rfl, by simp, by simp [totalPrice]⟩
  | @run rate n rest _ ih =>
    obtain ⟨prices, hRates, hLength, hCost⟩ := ih
    let block := List.replicate (n + 1) (rate, n + 1)
    refine ⟨block ++ prices, ?_, ?_, ?_⟩
    · simp only [block, List.map_append, List.map_replicate, List.map_cons, hRates]
      rw [List.replicate_add, List.replicate_one, List.append_assoc, List.singleton_append]
    · intro p hp
      rcases List.mem_append.mp hp with hb | ht
      · rw [(List.mem_replicate.mp hb).2]
        omega
      · exact hLength p ht
    · intro start
      rw [List.foldl_append, comparator_no_reset_run]
      simp [comparatorStep]
      rw [hCost]
      unfold totalPrice
      simp only [block, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
        nsmul_eq_mul, Nat.cast_succ]
      have hNonzero : (n : ℝ) + 1 ≠ 0 := by positivity
      unfold stationaryPrice triangular
      simp only [Nat.cast_succ]
      field_simp [hNonzero]
      ring

/-- The refined comparator charges each call its fixed-rate phase price.
The selected phase lengths form a positive list aligned with the input. -/
theorem refined_prices {P : ℕ} {xs : List ℝ} (hSession : isSession P xs) {rs : List Bool}
    (hlen : rs.length = xs.length) (K : ℝ) :
    ∃ prices : List (ℝ × ℕ),
      prices.map Prod.fst = xs ∧ (∀ p ∈ prices, 0 < p.2) ∧
      ((refinedCalls xs rs).foldl (comparatorStep K) (0, 0)).2 = totalPrice K prices := by
  let calls := xs.zip rs
  have hRates : calls.map Prod.fst = xs := map_fst_zip_of_length hlen
  have hOrdered : ∀ pair ∈ (calls.map Prod.fst).zip (calls.map Prod.fst).tail, pair.1 ≤ pair.2 := by
    rw [hRates]
    exact hSession.2.2.1
  have hClosed := closed_runs _ (marked_closed calls hOrdered)
  obtain ⟨prices, hs, hLen, hCost⟩ := prices_of_closed hClosed K
  rw [refined_rates, hRates] at hs
  exact ⟨prices, hs, hLen, by simpa only [refinedCalls, calls, zero_add] using hCost 0⟩

end ComparatorPrice
