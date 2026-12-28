import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
open Finset
open scoped Classical
namespace Radial605
noncomputable section
variable {A B : Type*}
/-- Send each normal u to a chosen shortest primitive neighbour v.
    nbr v is a superset of the normals charged to v. -/
theorem charging (U : Finset A) (V : Finset B)
    (pick : A → B) (nbr : B → Finset A) (weight : B → ℝ)
    (C : ℝ) (nonneg : ∀ v ∈ V, 0 ≤ weight v)
    (short : ∀ u ∈ U, pick u ∈ V)
    (reverse : ∀ u ∈ U, u ∈ nbr (pick u))
    (count : ∀ v ∈ V, ((nbr v).card : ℝ) ≤ C * weight v) :
    ∑ u ∈ U, weight (pick u) ≤ C * ∑ v ∈ V, (weight v)^2 := by
  calc
    _ = ∑ u ∈ U, ∑ v ∈ V, if pick u = v then weight v else 0 := by
      refine sum_congr rfl fun u hu => ?_
      simp [short u hu]
    _ ≤ ∑ v ∈ V, (C * (weight v)^2) := by
      rw [sum_comm]
      refine sum_le_sum fun v hv => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      have sub : U.filter (fun u => pick u = v) ⊆ nbr v := by
        intro u hu
        obtain ⟨h,e⟩ := mem_filter.mp hu
        rw [← e]; exact reverse u h
      have z : ((U.filter (fun u => pick u = v)).card : ℝ) ≤ (nbr v).card := by
        exact_mod_cast card_le_card sub
      rw [sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (z.trans (count v hv)) (nonneg v hv)
    _ = _ := (mul_sum _ _ _).symm
end
end Radial605
#print axioms Radial605.charging
