import Target
import SharpSessions
import ThresholdPhases

open SessionFactors

theorem wishpool_solution : wishpool_target_prop := by
  change ∀ K : ℝ, 0 < K → ∀ P : ℕ, 3 ≤ P →
    (∀ (xs : List ℝ) (first : Bool) (rs : List Bool),
      isSession P xs → rs.length = xs.length →
      thresholdCost K xs - comparatorCost K xs first rs ≤ (P : ℝ) * K) ∧
    (∀ η : ℝ, 0 < η → ∃ (xs : List ℝ) (first : Bool) (rs : List Bool),
      isSession P xs ∧ rs.length = xs.length ∧
      ((P : ℝ) - η) * K < thresholdCost K xs - comparatorCost K xs first rs)
  intro K hK P hP
  exact ⟨fun _ first _ hs hl => ThresholdPhases.upper hK hs first hl,
    fun η hη => SharpSessions.sharp_loss (K := K) hK (P := P) (by omega) (η := η) hη⟩
