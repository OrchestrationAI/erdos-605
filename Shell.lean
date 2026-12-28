import Deletion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
open Finset Filter Topology
open scoped Classical
namespace Radial605
noncomputable section
variable {X : Type*}
def deg (w : X → X → ℝ) (S : Finset X) (x : X) := ∑ y ∈ S, w x y
def edges (w : X → X → ℝ) (S : Finset X) := (∑ x ∈ S, deg w S x) / 2
lemma deg_mono {w : X → X → ℝ} (hw : ∀ x y, 0 ≤ w x y)
    {S P : Finset X} (sub : S ⊆ P) (x : X) : deg w S x ≤ deg w P x :=
  sum_le_sum_of_subset_of_nonneg sub (fun y _ _ => hw x y)


end
end Radial605
