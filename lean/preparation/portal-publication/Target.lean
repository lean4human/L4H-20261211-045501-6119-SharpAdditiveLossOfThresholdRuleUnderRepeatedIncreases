import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    let thresholdCost := fun (K : ℝ) (xs : List ℝ) =>
      let result := xs.foldl
        (fun (state : ℝ × ℝ × ℝ) (increment : ℝ) =>
          let rent := state.1 + increment
          let test := state.2.1 + rent
          let total := state.2.2 + rent
          if K ≤ test then (0, 0, total + K) else (rent, test, total))
        (0, 0, 0)
      result.2.2
    let comparatorCost := fun (K : ℝ) (xs : List ℝ) (first : Bool) (rs : List Bool) =>
      let result := (xs.zip rs).foldl
        (fun (state : ℝ × ℝ) (step : ℝ × Bool) =>
          let rent := state.1 + step.1
          let total := state.2 + rent
          if step.2 then (0, total + K) else (rent, total))
        (0, if first then K else 0)
      result.2
    let isSession := fun (P : ℕ) (xs : List ℝ) =>
      let adjacent := xs.zip xs.tail
      xs ≠ [] ∧
        (∀ increment ∈ xs, 0 ≤ increment) ∧
        (∀ pair ∈ adjacent, pair.1 ≤ pair.2) ∧
        1 + (adjacent.filter (fun pair => decide (pair.1 < pair.2))).length = P
    let loss := fun (K : ℝ) (xs : List ℝ) (first : Bool) (rs : List Bool) =>
      thresholdCost K xs - comparatorCost K xs first rs
    ∀ K : ℝ, 0 < K → ∀ P : ℕ, 3 ≤ P →
      (∀ (xs : List ℝ) (first : Bool) (rs : List Bool),
        isSession P xs → rs.length = xs.length →
        loss K xs first rs ≤ (P : ℝ) * K) ∧
      (∀ η : ℝ, 0 < η → ∃ (xs : List ℝ) (first : Bool) (rs : List Bool),
        isSession P xs ∧ rs.length = xs.length ∧
        ((P : ℝ) - η) * K < loss K xs first rs)
