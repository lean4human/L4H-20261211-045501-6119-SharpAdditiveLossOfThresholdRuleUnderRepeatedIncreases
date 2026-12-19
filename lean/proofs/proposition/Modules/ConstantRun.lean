import Mathlib
import PhaseArithmetic

open PhaseArithmetic

namespace ConstantRun

abbrev ThresholdState := ℝ × ℝ × ℝ

noncomputable def thresholdStep (K : ℝ) (state : ThresholdState) (increment : ℝ) : ThresholdState := by
  classical
  exact
    let rent := state.1 + increment
    let test := state.2.1 + rent
    let total := state.2.2 + rent
    if K ≤ test then (0, 0, total + K) else (rent, test, total)

noncomputable def comparatorStep (K : ℝ) (state : ℝ × ℝ) (step : ℝ × Bool) : ℝ × ℝ :=
  let rent := state.1 + step.1
  let total := state.2 + rent
  if step.2 then (0, total + K) else (rent, total)

private theorem replicate_succ_append {α : Type*} (n : ℕ) (a : α) :
    List.replicate (n + 1) a = List.replicate n a ++ [a] := by
  rw [List.replicate_add, List.replicate_one]

private theorem triangular_succ (n : ℕ) :
    triangular (n + 1) = triangular n + (n : ℝ) + 1 := by
  unfold triangular
  push_cast
  ring

private theorem triangular_zero : triangular 0 = 0 := by norm_num [triangular]

private theorem triangular_lt_succ (n : ℕ) : triangular n < triangular (n + 1) := by
  rw [triangular_succ]
  linarith [show (0 : ℝ) ≤ n by positivity]

theorem threshold_prefix {K rate initialRent initialAcc initialTotal : ℝ}
    (hRate : 0 ≤ rate) (hRent : 0 ≤ initialRent) (n : ℕ)
    (hBelow : initialAcc + n * initialRent + rate * triangular n < K) :
    (List.replicate n rate).foldl (thresholdStep K) (initialRent, initialAcc, initialTotal) =
      (initialRent + n * rate,
        initialAcc + n * initialRent + rate * triangular n,
        initialTotal + n * initialRent + rate * triangular n) := by
  induction n with
  | zero => simp [triangular_zero]
  | succ n ih =>
    have hInc : 0 ≤ initialRent + (n + 1 : ℝ) * rate := by positivity
    have hPrev : initialAcc + n * initialRent + rate * triangular n < K := by
      rw [triangular_succ, Nat.cast_succ] at hBelow
      nlinarith only [hBelow, hInc]
    rw [replicate_succ_append, List.foldl_append, ih hPrev]
    have hAcc :
        initialAcc + n * initialRent + rate * triangular n + (initialRent + n * rate + rate) =
          initialAcc + (n + 1 : ℝ) * initialRent + rate * triangular (n + 1) := by
      rw [triangular_succ]
      ring
    have hSkip :
        ¬ K ≤ initialAcc + n * initialRent + rate * triangular n + (initialRent + n * rate + rate) := by
      rw [hAcc]
      exact not_le.mpr (by simpa only [Nat.cast_succ] using hBelow)
    simp only [List.foldl_cons, List.foldl_nil, thresholdStep, hSkip, ite_false,
      Nat.cast_succ, Prod.mk.injEq]
    rw [triangular_succ]
    exact ⟨by ring, by ring, by ring⟩

/-- A run whose accumulated rent first reaches the reset price on its
last call leaves the threshold rule in the empty state. -/
theorem threshold_tied_run {K total : ℝ} (hK : 0 < K) (n : ℕ) :
    (List.replicate (n + 1) (K / triangular (n + 1))).foldl (thresholdStep K) (0, 0, total) =
      (0, 0, total + 2 * K) := by
  let rate := K / triangular (n + 1)
  have hDen := triangular_pos (Nat.succ_pos n)
  have hRate : 0 < rate := div_pos hK hDen
  have hEqual : rate * triangular (n + 1) = K := div_mul_cancel₀ _ hDen.ne'
  have hBelow : (0 : ℝ) + n * 0 + rate * triangular n < K := by
    simp only [mul_zero, add_zero, zero_add]
    rw [← hEqual]
    exact mul_lt_mul_of_pos_left (triangular_lt_succ n) hRate
  change (List.replicate (n + 1) rate).foldl (thresholdStep K) (0, 0, total) = _
  rw [replicate_succ_append, List.foldl_append, threshold_prefix hRate.le (by norm_num) n hBelow]
  have hTest : rate * triangular n + (n * rate + rate) = K := by
    rw [← hEqual, triangular_succ]
    ring
  have hCost : total + rate * triangular n + (n * rate + rate) + K = total + 2 * K := by
    linarith
  simp only [List.foldl_cons, List.foldl_nil, thresholdStep, mul_zero, add_zero, zero_add]
  rw [hTest, ite_eq_left le_rfl, hCost]

theorem comparator_no_reset_run (K rate startRent startTotal : ℝ) (n : ℕ) :
    (List.replicate n (rate, false)).foldl (comparatorStep K) (startRent, startTotal) =
      (startRent + n * rate, startTotal + n * startRent + rate * triangular n) := by
  induction n with
  | zero => simp [triangular_zero]
  | succ n ih =>
    rw [replicate_succ_append, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, comparatorStep, Bool.false_eq_true, ite_false,
      Nat.cast_succ]
    rw [triangular_succ]
    congr 1 <;> ring

end ConstantRun
