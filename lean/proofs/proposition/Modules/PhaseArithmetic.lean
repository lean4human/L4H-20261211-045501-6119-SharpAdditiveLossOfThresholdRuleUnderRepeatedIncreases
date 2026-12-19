import Mathlib

namespace PhaseArithmetic

noncomputable def triangular (length : ℕ) : ℝ := (length : ℝ) * (length + 1) / 2

noncomputable def stationaryPrice (reset rate : ℝ) (length : ℕ) : ℝ :=
  reset / (length : ℝ) + rate * (length + 1) / 2

theorem triangular_pos {k : ℕ} (hk : 0 < k) : 0 < triangular k := by
  unfold triangular
  positivity

theorem stationaryPrice_ge {K : ℝ} (hK : 0 < K) {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    stationaryPrice K (K / triangular k) k ≤ stationaryPrice K (K / triangular k) l := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  have hk1 : 0 < (k : ℝ) + 1 := by positivity
  have hDiff : (0 : ℝ) ≤ ((l : ℝ) - k) * ((l : ℝ) - k - 1) := by
    rcases le_or_gt l k with h | h
    · have hh : (l : ℝ) ≤ k := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have hh : (k : ℝ) + 1 ≤ l := by exact_mod_cast (show k + 1 ≤ l by omega)
      exact mul_nonneg (by linarith) (by linarith)
  have hFormula : stationaryPrice K (K / triangular k) l -
      stationaryPrice K (K / triangular k) k =
        K * ((l : ℝ) - k) * ((l : ℝ) - k - 1) / ((k : ℝ) * l * (k + 1)) := by
    unfold stationaryPrice triangular
    field_simp
    ring
  apply sub_nonneg.mp
  rw [hFormula]
  exact div_nonneg (by nlinarith only [mul_nonneg hK.le hDiff]) (by positivity)

theorem neighbor_price_eq (K : ℝ) {k : ℕ} (hk : 0 < k) :
    stationaryPrice K (K / triangular k) (k + 1) =
      stationaryPrice K (K / triangular k) k := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk1 : 0 < (k : ℝ) + 1 := by positivity
  unfold stationaryPrice triangular
  push_cast
  field_simp
  ring

end PhaseArithmetic
