import Mathlib
import PhaseArithmetic
import ConstantRun
import SessionFactors

open PhaseArithmetic ConstantRun SessionFactors

namespace SharpSessions

private theorem adjacent_prepend (a b : ℝ) (tail : List ℝ) (n : ℕ) :
    let input := List.replicate (n + 1) a ++ b :: tail
    input.zip input.tail = List.replicate n (a, a) ++ (a, b) :: (b :: tail).zip tail := by
  dsimp only
  induction n with
  | zero => simp [List.replicate_succ]
  | succ n ih =>
    simpa only [List.replicate_succ, List.cons_append, List.tail_cons, List.zip_cons_cons] using
      congrArg (List.cons (a, a)) ih

private theorem prepend_session {P : ℕ} {a b : ℝ} {tail : List ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hs : isSession P (b :: tail)) (n : ℕ) :
    isSession (P + 1) (List.replicate (n + 1) a ++ b :: tail) := by
  classical
  unfold isSession at hs ⊢
  dsimp only at hs ⊢
  rcases hs with ⟨_, hPositive, hAdjacent, hCount⟩
  rw [adjacent_prepend]
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro c hc
    rw [List.mem_append] at hc
    rcases hc with h | h
    · have hEq : c = a := (List.mem_replicate.mp h).2
      exact hEq ▸ ha
    · exact hPositive c h
  · intro pair h
    simp only [List.mem_append, List.mem_cons] at h
    rcases h with h | rfl | h
    · rw [(List.mem_replicate.mp h).2]
    · exact hab.le
    · exact hAdjacent pair h
  · rw [List.filter_append, List.length_append]
    have hSame : (List.replicate n (a,a)).filter (fun p : ℝ × ℝ => decide (p.1 < p.2)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro pair h
      obtain ⟨hp, hp'⟩ := List.mem_filter.mp h
      have he : pair = (a, a) := (List.mem_replicate.mp hp).2
      subst pair
      simp at hp'
    rw [hSame]
    simp only [List.length_nil, zero_add, List.filter_cons, decide_eq_true hab, ite_true,
      List.length_cons, List.tail_cons] at hCount ⊢
    omega

private theorem rent_prepend (a : ℝ) (ys : List ℝ) (n : ℕ) :
    noResetRent (List.replicate n a ++ ys) =
      a * triangular n + (n : ℝ) * a * ys.length + noResetRent ys := by
  induction n with
  | zero => simp [triangular]
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, noResetRent, List.length_append,
      List.length_replicate, Nat.cast_succ, Nat.cast_add]
    rw [ih]
    unfold triangular
    push_cast
    ring

private theorem rate_eq (K : ℝ) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * (K / triangular n) = 2 * K / ((n : ℝ) + 1) := by
  have hPos : (0 : ℝ) < n := by exact_mod_cast hn
  unfold triangular
  field_simp

/-- There are positive increasing sessions with one tied reset in every run
whose unreset rent comes arbitrarily close to one reset price per run. -/
theorem exists_sharp_session {K : ℝ} (hK : 0 < K) (P : ℕ) (hP : 0 < P)
    (η : ℝ) (hη : 0 < η) :
    ∃ a : ℝ, ∃ tail : List ℝ, 0 < a ∧ isSession P (a :: tail) ∧
      thresholdCost K (a :: tail) = 2 * (P : ℝ) * K ∧
      noResetRent (a :: tail) < ((P : ℝ) + η) * K := by
  induction P generalizing η with
  | zero => omega
  | succ P ih =>
    by_cases hPzero : P = 0
    · subst P
      refine ⟨K, [], hK, ?_, ?_, ?_⟩
      · simp [isSession, hK.le]
      · unfold thresholdCost
        simp [thresholdStep]
        ring
      · simp only [noResetRent, List.length_nil, add_zero]
        nlinarith only [mul_pos hη hK]
    · obtain ⟨b, tail, hb, hSession, hThreshold, hRent⟩ :=
        ih (Nat.pos_of_ne_zero hPzero) (η / 2) (by positivity)
      let shorter := b :: tail
      obtain ⟨n, hn⟩ := exists_nat_gt (max (K / b) (4 * (shorter.length : ℝ) / η))
      let a := K / triangular (n + 1)
      have hDen := triangular_pos (Nat.succ_pos n)
      have hA : 0 < a := div_pos hK hDen
      have hTriangle : (n : ℝ) < triangular (n + 1) := by
        unfold triangular
        push_cast
        nlinarith [sq_nonneg (n : ℝ), show (0 : ℝ) ≤ n by positivity]
      have hRate : a < b := by
        apply (div_lt_iff₀ hDen).mpr
        have hh : K / b < triangular (n + 1) := (lt_of_le_of_lt (le_max_left _ _) hn).trans hTriangle
        have := (div_lt_iff₀ hb).mp hh
        simpa only [mul_comm] using this
      let longer := List.replicate (n + 1) a ++ shorter
      have hLongSession : isSession (P + 1) longer := prepend_session hA.le hRate hSession n
      have hLongThreshold : thresholdCost K longer = 2 * ((P + 1 : ℕ) : ℝ) * K := by
        unfold thresholdCost longer
        rw [List.foldl_append, threshold_tied_run hK]
        simp only [zero_add]
        simpa [thresholdCost, Nat.cast_succ] using
          (threshold_total_add K shorter 0 0 0 (2 * K)).trans (by
            change thresholdCost K shorter + 2 * K = _
            rw [hThreshold]
            ring)
      have hCross : ((n + 1 : ℕ) : ℝ) * a * shorter.length < η / 2 * K := by
        change _ * (K / triangular (n + 1)) * _ < _
        rw [rate_eq K (Nat.succ_pos n)]
        have hLen : 4 * (shorter.length : ℝ) / η < (n : ℝ) :=
          (le_max_right _ _).trans_lt hn
        have he := (div_lt_iff₀ hη).mp hLen
        have hN1 : 0 < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
        rw [div_mul_eq_mul_div, div_lt_iff₀ hN1, Nat.cast_succ]
        nlinarith only [mul_lt_mul_of_pos_left he hK, mul_pos hη hK]
      have hLongRent : noResetRent longer < (((P + 1 : ℕ) : ℝ) + η) * K := by
        unfold longer
        rw [rent_prepend, show a * triangular (n + 1) = K from div_mul_cancel₀ _ hDen.ne',
          Nat.cast_succ]
        change noResetRent shorter < ((P : ℝ) + η / 2) * K at hRent
        simp only [Nat.cast_succ] at hCross ⊢
        linarith only [hRent, hCross]
      refine ⟨a, List.replicate n a ++ shorter, hA, ?_, ?_, ?_⟩ <;>
        simpa only [longer, List.replicate_succ, List.cons_append] using
           (by first | exact hLongSession | exact hLongThreshold | exact hLongRent)

/-- The sharpness clause of the admitted proposition, with the displayed
fixed-rate runs and a comparator which never resets. -/
theorem sharp_loss {K : ℝ} (hK : 0 < K) {P : ℕ} (hP : 0 < P) {η : ℝ} (hη : 0 < η) :
    ∃ (xs : List ℝ) (first : Bool) (rs : List Bool),
      isSession P xs ∧ rs.length = xs.length ∧
      ((P : ℝ) - η) * K < thresholdCost K xs - comparatorCost K xs first rs := by
  obtain ⟨rate, tail, _, hSession, hThreshold, hRent⟩ := exists_sharp_session hK P hP η hη
  let xs := rate :: tail
  refine ⟨xs, false, List.replicate xs.length false, hSession, List.length_replicate, ?_⟩
  rw [no_reset_cost, show thresholdCost K xs = 2 * (P : ℝ) * K from hThreshold]
  change noResetRent xs < ((P : ℝ) + η) * K at hRent
  linarith only [hRent]

end SharpSessions
