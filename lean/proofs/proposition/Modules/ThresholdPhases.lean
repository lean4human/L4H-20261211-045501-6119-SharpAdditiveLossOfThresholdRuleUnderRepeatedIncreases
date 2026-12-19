import Mathlib
import PhaseRates

open PhaseArithmetic ConstantRun SessionFactors ComparatorPrice PhaseRates

namespace ThresholdPhases

private theorem rent_append_last (rates : List ℝ) (a : ℝ) :
    noResetRent (rates ++ [a]) = noResetRent rates + rates.sum + a := by
  induction rates with
  | nil => simp [noResetRent]
  | cons b rest ih =>
    simp only [List.cons_append, noResetRent, List.length_append, List.length_cons,
      List.length_nil, List.sum_cons, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

private theorem below_threshold {K : ℝ} (rates : List ℝ)
    (hRates : ∀ a ∈ rates, 0 ≤ a) (hBelow : noResetRent rates < K) (start : ℝ) :
    rates.foldl (thresholdStep K) (0, 0, start) =
      (rates.sum, noResetRent rates, start + noResetRent rates) := by
  induction rates using List.reverseRecOn with
  | nil => simp [noResetRent]
  | append_singleton rates a ih =>
    have hSum : 0 ≤ rates.sum :=
      List.sum_nonneg (fun x hx => hRates x (List.mem_append_left _ hx))
    have ha := hRates a (List.mem_append_right _ (List.mem_singleton_self a))
    rw [rent_append_last] at hBelow
    have hBefore : noResetRent rates < K := by linarith only [hBelow, ha, hSum]
    rw [List.foldl_append, ih (fun x hx => hRates x (List.mem_append_left _ hx)) hBefore,
      rent_append_last]
    have hTest : ¬ K ≤ noResetRent rates + (rates.sum + a) := by linarith only [hBelow]
    simp only [List.foldl_cons, List.foldl_nil, thresholdStep, hTest, ite_false,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero, Prod.mk.injEq]
    exact ⟨trivial, by ring, by ring⟩

private theorem uses_reset {K : ℝ} (rates : List ℝ)
    (hNonempty : rates ≠ []) (hRates : ∀ a ∈ rates, 0 ≤ a)
    (hBefore : noResetRent rates.dropLast < K) (hAt : K ≤ noResetRent rates) (start : ℝ) :
    rates.foldl (thresholdStep K) (0, 0, start) = (0, 0, start + (K + noResetRent rates)) := by
  let a := rates.getLast hNonempty
  have hParts : rates.dropLast ++ [a] = rates := List.dropLast_concat_getLast hNonempty
  have hR : ∀ x ∈ rates.dropLast, 0 ≤ x := fun x hx => hRates x
    (hParts ▸ List.mem_append_left [a] hx)
  conv_lhs => rw [← hParts, List.foldl_append, below_threshold _ hR hBefore start]
  rw [← hParts, rent_append_last] at hAt
  conv_rhs => rw [← hParts, rent_append_last]
  have hTest : K ≤ noResetRent rates.dropLast + (rates.dropLast.sum + a) := by
    linarith only [hAt]
  simp only [List.foldl_cons, List.foldl_nil, thresholdStep, ite_eq_left hTest, Prod.mk.injEq,
    true_and]
  ring

private theorem price_append (K : ℝ) (left right : List PricedCall) :
    totalPrice K (left ++ right) = totalPrice K left + totalPrice K right := by
  simp only [totalPrice, List.map_append, List.sum_append]

/-- Process the earliest complete threshold phase, then start again at zero
rent. If there is no reset, the whole list is the final incomplete phase. -/
theorem threshold_at_most_price {K : ℝ} (hK : 0 < K) (calls : List PricedCall)
    (hOrder : calls.Pairwise (fun p q => p.1 ≤ q.1))
    (hRates : ∀ p ∈ calls, 0 ≤ p.1) (hLength : ∀ p ∈ calls, 0 < p.2) :
    thresholdCost K (calls.map Prod.fst) ≤ totalPrice K calls := by
  generalize hm : calls.length = m
  induction m using Nat.strong_induction_on generalizing calls with
  | h m ih =>
    let rates := calls.map Prod.fst
    have hNonneg : ∀ a ∈ rates, 0 ≤ a := by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      exact hRates p hp
    by_cases hThreshold : K ≤ noResetRent rates
    · have hExists : ∃ n : ℕ, K ≤ noResetRent (rates.take n) :=
        ⟨rates.length, by simpa using hThreshold⟩
      let n := Nat.find hExists
      have hn : 0 < n := by
        by_contra! hle
        have hz : n = 0 := by omega
        have hs : K ≤ noResetRent (rates.take n) := Nat.find_spec hExists
        rw [hz, List.take_zero, noResetRent] at hs
        exact hK.not_ge hs
      have hAt : K ≤ noResetRent (rates.take n) := Nat.find_spec hExists
      have hBefore : noResetRent (rates.take (n - 1)) < K :=
        lt_of_not_ge (Nat.find_min hExists (by omega : n - 1 < n))
      have hBoundRates : n ≤ rates.length :=
        Nat.find_min' hExists (show K ≤ noResetRent (rates.take rates.length) from by simpa using hThreshold)
      have hBound : n ≤ calls.length := by simpa only [rates, List.length_map] using hBoundRates
      let firstPhase := calls.take n
      let rest := calls.drop n
      have hParts : firstPhase ++ rest = calls := List.take_append_drop _ _
      have hPrefLen : firstPhase.length = n := by simp [firstPhase, Nat.min_eq_left hBound]
      have hRestLen : rest.length < m := by
        simp only [rest, List.length_drop, hm] at *
        omega
      have hPrefRate (p : PricedCall) (hp : p ∈ firstPhase) : 0 ≤ p.1 :=
        hRates p (List.mem_of_mem_take hp)
      have hRestRate (p : PricedCall) (hp : p ∈ rest) : 0 ≤ p.1 :=
        hRates p (List.mem_of_mem_drop hp)
      have hPrefLength (p : PricedCall) (hp : p ∈ firstPhase) : 0 < p.2 :=
        hLength p (List.mem_of_mem_take hp)
      have hRestLength (p : PricedCall) (hp : p ∈ rest) : 0 < p.2 :=
        hLength p (List.mem_of_mem_drop hp)
      have hPrefOrder : firstPhase.Pairwise (fun p q => p.1 ≤ q.1) :=
        hOrder.sublist (List.take_sublist _ _)
      have hRestOrder : rest.Pairwise (fun p q => p.1 ≤ q.1) :=
        hOrder.sublist (List.drop_sublist _ _)
      have hPrefixRates : firstPhase.map Prod.fst = rates.take n := by
        simp [firstPhase, rates, List.map_take]
      have hPrefixBefore : (firstPhase.map Prod.fst).dropLast = rates.take (n - 1) := by
        rw [List.dropLast_eq_take, List.length_map, hPrefLen, hPrefixRates, List.take_take,
          Nat.min_eq_left (by omega : n - 1 ≤ n)]
      have hPos : firstPhase.map Prod.fst ≠ [] := by
        intro hNil
        have hZero := congrArg List.length hNil
        simp [hPrefLen] at hZero
        omega
      have hPhaseRate (a : ℝ) (ha : a ∈ firstPhase.map Prod.fst) : 0 ≤ a := by
        rw [hPrefixRates] at ha
        exact hNonneg a (List.mem_of_mem_take ha)
      have hPhaseBefore : noResetRent (firstPhase.map Prod.fst).dropLast < K :=
        hPrefixBefore.symm ▸ hBefore
      have hPhaseAt : K ≤ noResetRent (firstPhase.map Prod.fst) := hPrefixRates.symm ▸ hAt
      have hFirst := uses_reset (firstPhase.map Prod.fst) hPos hPhaseRate hPhaseBefore hPhaseAt 0
      have hPrice := (phase_cost hK firstPhase hPrefOrder hPrefRate hPrefLength).1
        hPhaseAt hPhaseBefore.le
      have hRest := ih rest.length hRestLen rest hRestOrder hRestRate hRestLength rfl
      have hCost := threshold_total_add K (rest.map Prod.fst) 0 0 0
        (K + noResetRent (firstPhase.map Prod.fst))
      unfold thresholdCost at hRest ⊢
      rw [← hParts, List.map_append, List.foldl_append, hFirst, zero_add]
      simp only [zero_add] at hCost
      rw [hCost, price_append]
      linarith only [hPrice, hRest]
    · have hBelow := lt_of_not_ge hThreshold
      have hNoReset := below_threshold rates hNonneg hBelow 0
      have hPrice := (phase_cost hK calls hOrder hRates hLength).2 hBelow.le
      unfold thresholdCost
      change (rates.foldl (thresholdStep K) (0, 0, 0)).2.2 ≤ totalPrice K calls
      rw [hNoReset, zero_add]
      exact hPrice

private theorem rate_chain (rates : List ℝ)
    (h : ∀ p ∈ rates.zip rates.tail, p.1 ≤ p.2) : rates.IsChain (· ≤ ·) := by
  induction rates with
  | nil => exact .nil
  | cons a rest ih =>
    cases rest with
    | nil => exact .singleton a
    | cons b rest =>
      exact List.isChain_cons_cons.mpr
        ⟨h (a, b) (by simp), ih fun p hp => h p (List.mem_cons_of_mem _ hp)⟩

/-- Compare the threshold schedule to any comparator on the same session. -/
theorem upper {K : ℝ} (hK : 0 < K) {P : ℕ} {rates : List ℝ} (hs : isSession P rates)
    (first : Bool) {resets : List Bool} (hl : resets.length = rates.length) :
    thresholdCost K rates - comparatorCost K rates first resets ≤ (P : ℝ) * K := by
  obtain ⟨prices, hPriceRates, hLength, hCost⟩ := refined_prices hs hl K
  have hOrder : prices.Pairwise (fun p q => p.1 ≤ q.1) := by
    have h := (List.isChain_iff_pairwise.mp (rate_chain rates hs.2.2.1))
    rw [← hPriceRates, List.pairwise_map] at h
    exact h
  have hRate (p : PricedCall) (hp : p ∈ prices) : 0 ≤ p.1 := by
    apply hs.2.1
    rw [← hPriceRates]
    exact List.mem_map_of_mem hp
  have hThr := threshold_at_most_price hK prices hOrder hRate hLength
  rw [hPriceRates, ← hCost] at hThr
  linarith only [hThr, run_end_budget hK.le hs first hl]

end ThresholdPhases
