import Mathlib
import ComparatorPrice

open PhaseArithmetic SessionFactors ComparatorPrice

namespace PhaseRates

abbrev PricedCall := ℝ × ℕ

private noncomputable def rentWeight (length : ℕ) : ℝ :=
  ((length : ℝ) + 1) / 2

private noncomputable def baseline (K : ℝ) (calls : List PricedCall) : ℝ :=
  (calls.map fun p => K / (p.2 : ℝ)).sum

private noncomputable def uniformPrice (K rate : ℝ) (calls : List PricedCall) : ℝ :=
  (calls.map fun p => stationaryPrice K rate p.2).sum

private theorem uniform_price_eq (K rate : ℝ) (calls : List PricedCall) :
    uniformPrice K rate calls =
      baseline K calls + rate * (calls.map fun p => rentWeight p.2).sum := by
  induction calls with
  | nil => simp [uniformPrice, baseline]
  | cons p rest ih =>
    change stationaryPrice K rate p.2 + uniformPrice K rate rest =
      (K / (p.2 : ℝ) + baseline K rest) +
        rate * (rentWeight p.2 + (rest.map fun p => rentWeight p.2).sum)
    rw [ih]
    unfold stationaryPrice rentWeight
    ring

private theorem baseline_nonneg {K : ℝ} (hK : 0 ≤ K) (calls : List PricedCall) :
    0 ≤ baseline K calls := by
  induction calls with
  | nil => exact le_rfl
  | cons p rest ih =>
    exact add_nonneg (div_nonneg hK (Nat.cast_nonneg _)) ih

private theorem sum_not_below_minimum (price : PricedCall → ℝ) (lower : ℝ)
    (calls : List PricedCall) (h : ∀ p ∈ calls, lower ≤ price p) :
    (calls.length : ℝ) * lower ≤ (calls.map price).sum := by
  induction calls with
  | nil => simp
  | cons p rest ih =>
    have hRest := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    have hHead := h p List.mem_cons_self
    simp only [List.length_cons, Nat.cast_succ, List.map_cons, List.sum_cons]
    linarith only [hHead, hRest]

private theorem positive_suffix_bound {K base : ℝ} (hK : 0 < K) (calls : List PricedCall)
    (hLen : ∀ p ∈ calls, 0 < p.2) (hBase : baseline K calls ≤ base)
    {n : ℕ} (hn : 0 < n) (hCount : calls.length = n ∨ calls.length = n + 1) :
    (K - base) / K * triangular n ≤
      (calls.map fun p => rentWeight p.2).sum - triangular calls.length := by
  let rate := K / triangular n
  have hRate : 0 < rate := div_pos hK (triangular_pos hn)
  have hPerCall (p : PricedCall) (hp : p ∈ calls) :
      stationaryPrice K rate calls.length ≤ stationaryPrice K rate p.2 := by
    rcases hCount with h | h
    · rw [h]
      exact stationaryPrice_ge hK hn (hLen p hp)
    · rw [h, show stationaryPrice K rate (n + 1) = stationaryPrice K rate n from neighbor_price_eq K hn]
      exact stationaryPrice_ge hK hn (hLen p hp)
  have hPrice := sum_not_below_minimum (fun p => stationaryPrice K rate p.2)
    (stationaryPrice K rate calls.length) calls hPerCall
  have hPos : (0 : ℝ) < calls.length := by
    exact_mod_cast (show 0 < calls.length from by rcases hCount with h | h <;> omega)
  have hEq : (calls.length : ℝ) * stationaryPrice K rate calls.length =
      K + rate * triangular calls.length := by
    unfold stationaryPrice triangular
    field_simp
  change (calls.length : ℝ) * stationaryPrice K rate calls.length ≤ uniformPrice K rate calls at hPrice
  rw [hEq, uniform_price_eq] at hPrice
  apply le_of_mul_le_mul_left ?_ hRate
  have hL : rate * ((K - base) / K * triangular n) = K - base := by
    unfold rate
    field_simp [(triangular_pos hn).ne', hK.ne']
  rw [hL, mul_sub]
  linarith only [hBase, hPrice]

private noncomputable def rentIndex (prior : Bool) (length : ℕ) : ℝ :=
  if prior then ((length - 1 : ℕ) : ℝ) else length

private noncomputable def triangleIndex (prior : Bool) (length : ℕ) : ℝ :=
  triangular (if prior then length - 1 else length)

private theorem triangle_step (prior : Bool) (length : ℕ) :
    triangleIndex prior (length + 1) =
      triangleIndex prior length + rentIndex prior (length + 1) := by
  cases prior
  · simp [triangleIndex, rentIndex, triangular, Nat.cast_succ]
    ring
  · cases length
    · norm_num [triangleIndex, rentIndex, triangular]
    · simp [triangleIndex, rentIndex, triangular, Nat.cast_succ]
      ring

private noncomputable def coefficient (γ : ℝ) (prior : Bool) (calls : List PricedCall) : ℝ :=
  (calls.map fun p => rentWeight p.2).sum - triangular calls.length -
    γ * triangleIndex prior calls.length

private theorem coefficient_step (γ : ℝ) (prior : Bool) (p : PricedCall) (calls : List PricedCall) :
    coefficient γ prior (p :: calls) =
      (rentWeight p.2 - (calls.length + 1 : ℕ) - γ * rentIndex prior (calls.length + 1)) +
        coefficient γ prior calls := by
  unfold coefficient
  simp only [List.map_cons, List.sum_cons, List.length_cons, triangle_step]
  have ht := triangle_step false calls.length
  simp only [triangleIndex, rentIndex, Bool.false_eq_true, ite_false] at ht
  rw [ht]
  ring

private theorem suffix_coefficient {K base : ℝ} (hK : 0 < K) (calls : List PricedCall)
    (hLen : ∀ p ∈ calls, 0 < p.2) (hBase : baseline K calls ≤ base) (prior : Bool) :
    0 ≤ coefficient ((K - base) / K) prior calls := by
  cases calls with
  | nil => simp [coefficient, triangleIndex, triangular]
  | cons p tail =>
    apply sub_nonneg.mpr
    have hPos : 0 < (p :: tail).length := List.length_pos_iff.mpr (List.cons_ne_nil _ _)
    cases prior
    · simpa [triangleIndex] using
        positive_suffix_bound hK (p :: tail) hLen hBase hPos (Or.inl rfl)
    · cases tail with
      | nil =>
        have hp : (1 : ℝ) ≤ p.2 := by exact_mod_cast (hLen p List.mem_cons_self)
        simp [triangleIndex, rentWeight, triangular]
        linarith only [hp]
      | cons q tail =>
        have hn : 0 < (p :: q :: tail).length - 1 := by simp
        have hCount : (p :: q :: tail).length = ((p :: q :: tail).length - 1) + 1 := by simp
        simpa [triangleIndex] using
          positive_suffix_bound hK _ hLen hBase hn (Or.inr hCount)

private noncomputable def linearDifference (γ : ℝ) (prior : Bool) (floor : ℝ) : List PricedCall → ℝ
  | [] => 0
  | p :: rest =>
    (rentWeight p.2 - (rest.length + 1 : ℕ) - γ * rentIndex prior (rest.length + 1)) *
      (p.1 - floor) + linearDifference γ prior floor rest

private theorem change_floor (γ : ℝ) (prior : Bool) (a b : ℝ) (calls : List PricedCall) :
    linearDifference γ prior a calls =
      linearDifference γ prior b calls + (b - a) * coefficient γ prior calls := by
  induction calls with
  | nil => simp [linearDifference, coefficient, triangleIndex, triangular]
  | cons p rest ih =>
    rw [linearDifference, linearDifference, coefficient_step, ih]
    ring

private theorem linear_nonneg {K base floor : ℝ} (hK : 0 < K) (prior : Bool) (calls : List PricedCall)
    (hOrder : calls.Pairwise (fun p q => p.1 ≤ q.1)) (hFloor : ∀ p ∈ calls, floor ≤ p.1)
    (hLength : ∀ p ∈ calls, 0 < p.2) (hBase : baseline K calls ≤ base) :
    0 ≤ linearDifference ((K - base) / K) prior floor calls := by
  induction calls generalizing floor with
  | nil => exact le_rfl
  | cons p rest ih =>
    have hOrder' := List.pairwise_cons.mp hOrder
    have hBase' : baseline K rest ≤ base := by
      change K / (p.2 : ℝ) + baseline K rest ≤ base at hBase
      linarith only [hBase, div_nonneg hK.le (Nat.cast_nonneg p.2)]
    have hStem := ih hOrder'.2 hOrder'.1 (fun q hq => hLength q (List.mem_cons_of_mem p hq)) hBase'
    rw [change_floor _ _ floor p.1]
    rw [linearDifference, sub_self, mul_zero, zero_add]
    exact add_nonneg hStem (mul_nonneg (sub_nonneg.mpr (hFloor p List.mem_cons_self))
      (suffix_coefficient hK (p :: rest) hLength hBase prior))

private noncomputable def phaseRent (prior : Bool) (rates : List ℝ) : ℝ :=
  noResetRent (if prior then rates.dropLast else rates)

private theorem phaseRent_cons (prior : Bool) (a : ℝ) (rest : List ℝ) :
    phaseRent prior (a :: rest) = rentIndex prior (rest.length + 1) * a +
      phaseRent prior rest := by
  cases prior
  · simp [phaseRent, rentIndex, noResetRent]
  · cases rest with
    | nil => simp [phaseRent, rentIndex, noResetRent]
    | cons b rest =>
      simp [phaseRent, rentIndex, List.dropLast_cons_of_ne_nil, noResetRent]

private theorem linear_expansion (K γ : ℝ) (prior : Bool) (calls : List PricedCall) :
    linearDifference γ prior 0 calls =
      totalPrice K calls - baseline K calls - noResetRent (calls.map Prod.fst) -
        γ * phaseRent prior (calls.map Prod.fst) := by
  induction calls with
  | nil => cases prior <;> simp [linearDifference, totalPrice, baseline, noResetRent, phaseRent]
  | cons p rest ih =>
    have hPrice : totalPrice K (p :: rest) =
        stationaryPrice K p.1 p.2 + totalPrice K rest := rfl
    have hBase : baseline K (p :: rest) = K / (p.2 : ℝ) + baseline K rest := rfl
    rw [linearDifference, ih, hPrice, hBase, List.map_cons, noResetRent, phaseRent_cons]
    simp only [List.length_map]
    unfold stationaryPrice rentWeight
    ring

private theorem noResetRent_nonneg (xs : List ℝ) (hRate : ∀ a ∈ xs, 0 ≤ a) :
    0 ≤ noResetRent xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a rest ih =>
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hRate a List.mem_cons_self))
      (ih fun b hb => hRate b (List.mem_cons_of_mem a hb))

/-- An increasing phase costs at most the sum of its call prices, both
when it first meets the reset threshold and when the session ends below it. -/
theorem phase_cost {K : ℝ} (hK : 0 < K) (calls : List PricedCall)
    (hOrder : calls.Pairwise (fun p q => p.1 ≤ q.1))
    (hRate : ∀ p ∈ calls, 0 ≤ p.1) (hLength : ∀ p ∈ calls, 0 < p.2) :
    let rates := calls.map Prod.fst
    let rent := noResetRent rates
    let prior := noResetRent rates.dropLast
    (K ≤ rent → prior ≤ K → K + rent ≤ totalPrice K calls) ∧
      (rent ≤ K → rent ≤ totalPrice K calls) := by
  let base := baseline K calls
  let γ := (K - base) / K
  have hgK : γ * K = K - base := div_mul_cancel₀ _ hK.ne'
  have hBase : 0 ≤ base := baseline_nonneg hK.le calls
  have hFull := linear_nonneg (base := base) (floor := 0) hK false calls hOrder hRate hLength le_rfl
  have hPrior := linear_nonneg (base := base) (floor := 0) hK true calls hOrder hRate hLength le_rfl
  rw [linear_expansion K] at hFull hPrior
  change 0 ≤ _ - base - _ - γ * _ at hFull hPrior
  simp only [phaseRent, Bool.false_eq_true, ite_false, ite_true] at hFull hPrior
  have hRent : 0 ≤ noResetRent (calls.map Prod.fst) := by
    apply noResetRent_nonneg
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact hRate p hp
  dsimp only
  constructor
  · intro hReset hBefore
    by_cases hγ : 0 ≤ γ
    · have := mul_le_mul_of_nonneg_left hReset hγ
      linarith only [hFull, hgK, this]
    · have := mul_le_mul_of_nonpos_left hBefore (le_of_not_ge hγ)
      linarith only [hPrior, hgK, this]
  · intro hBelow
    by_cases hγ : 0 ≤ γ
    · have := mul_nonneg hγ hRent
      linarith only [hFull, hBase, this]
    · have := mul_le_mul_of_nonpos_left hBelow (le_of_not_ge hγ)
      linarith only [hFull, hgK, hK, this]

end PhaseRates
