import Mathlib
import ConstantRun

namespace SessionFactors

open ConstantRun

noncomputable def thresholdCost (K : ℝ) (xs : List ℝ) :=
  (xs.foldl (thresholdStep K) (0, 0, 0)).2.2

noncomputable def comparatorCost (K : ℝ) (xs : List ℝ) (first : Bool) (rs : List Bool) :=
  ((xs.zip rs).foldl (comparatorStep K) (0, if first then K else 0)).2

noncomputable def isSession (P : ℕ) (xs : List ℝ) : Prop := by
  classical
  exact
    let adjacent := xs.zip xs.tail
    xs ≠ [] ∧
      (∀ increment ∈ xs, 0 ≤ increment) ∧
      (∀ pair ∈ adjacent, pair.1 ≤ pair.2) ∧
      1 + (adjacent.filter (fun pair => decide (pair.1 < pair.2))).length = P

noncomputable def noResetRent : List ℝ → ℝ
  | [] => 0
  | rate :: xs => (xs.length + 1 : ℕ) * rate + noResetRent xs

theorem no_reset_fold (K : ℝ) (xs : List ℝ) (rent total : ℝ) :
    ((xs.map (fun a => (a, false))).foldl (comparatorStep K) (rent, total)).2 =
      total + (xs.length : ℝ) * rent + noResetRent xs := by
  induction xs generalizing rent total with
  | nil => simp [noResetRent]
  | cons a xs ih =>
    simp only [List.map_cons, List.foldl_cons, comparatorStep, Bool.false_eq_true, ite_false]
    rw [ih]
    simp only [List.length_cons, Nat.cast_succ, noResetRent]
    ring

theorem zip_false (xs : List ℝ) :
    xs.zip (List.replicate xs.length false) = xs.map (fun a => (a, false)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.replicate_succ, ih]

theorem no_reset_cost (K : ℝ) (xs : List ℝ) :
    comparatorCost K xs false (List.replicate xs.length false) = noResetRent xs := by
  unfold comparatorCost
  rw [zip_false]
  simpa only [Bool.false_eq_true, ite_false, mul_zero, add_zero, zero_add] using
    no_reset_fold K xs 0 0

theorem threshold_total_add (K : ℝ) (xs : List ℝ) (rent acc total offset : ℝ) :
    (xs.foldl (thresholdStep K) (rent, acc, total + offset)).2.2 =
      (xs.foldl (thresholdStep K) (rent, acc, total)).2.2 + offset := by
  induction xs generalizing rent acc total with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.foldl_cons, thresholdStep]
    split
    · have hEq : total + offset + (rent + a) + K = (total + (rent + a) + K) + offset := by ring
      rw [hEq]
      exact ih _ _ _
    · have hEq : total + offset + (rent + a) = (total + (rent + a)) + offset := by ring
      rw [hEq]
      exact ih _ _ _

end SessionFactors
