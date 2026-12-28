import Deletion
import Mathlib.Tactic.Positivity
namespace Radial605
open Finset
open scoped Classical
noncomputable section
def wt (x y : Point) : ℝ := if dot x y = 0 then 1 else 0
def W (S T : Finset Point) := ∑ x ∈ S, ∑ y ∈ T, wt x y
def clean (S : Finset Point) := ∀ x ∈ S, -x ∉ S
def onS (S : Finset Point) := ∀ x ∈ S, dot x x = 1
lemma sym (x y : Point) : dot x y = dot y x := by unfold dot;ring
lemma ws (x y) : wt x y = wt y x := by unfold wt;rw [sym]
lemma wn (x y) : 0 ≤ wt x y := by unfold wt;split <;> norm_num
lemma wdiag {x} (h : dot x x = 1) : wt x x = 0 := by simp [wt,h]
lemma Wsym (S T) : W S T = W T S := by
  unfold W; rw [sum_comm];exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => ws _ _
lemma Wnn (S T) : 0 ≤ W S T := sum_nonneg fun _ _ => sum_nonneg fun _ _ => wn _ _

end
end Radial605
