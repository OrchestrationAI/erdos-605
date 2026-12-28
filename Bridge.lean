import Density
namespace Circle605
open Real Finset ArithmeticFunction Radial605
open scoped Classical
noncomputable section

lemma shrink {R : ℝ} (hr : 1 ≤ R) {i : ℕ} (hi : i ∈ Icc 1 ⌊R⌋₊) :
    0 < (i:ℝ) ∧ 1 ≤ R/i ∧ R/i ≤ R := by
  obtain ⟨l,z⟩ := mem_Icc.mp hi
  have one : (1:ℝ) ≤ i := by exact_mod_cast l
  have ii : 0 < (i:ℝ) := by linarith
  have k : (i:ℝ) ≤ R := (show (i:ℝ) ≤ ⌊R⌋₊ by exact_mod_cast z).trans (Nat.floor_le (by linarith))
  exact ⟨ii,(le_div_iff₀ ii).mpr (by linarith),(div_le_iff₀ ii).mpr (by nlinarith)⟩

theorem star_space (f : Point → ℝ) (R A B : ℝ) (hr : 1 ≤ R) (hA : 0 ≤ A)
    (raw : ∀ r : ℝ, 1 ≤ r → r ≤ R → |((locus f r 0).card:ℝ) - B*r^3| ≤ A*r^2) :
    |((visible f R 0).card:ℝ) - B*R^3 / zed 3| ≤ A*R^2*(π^2/6)+4*|B*R^3| /R^2 := by
  rw [primitive_count f R 0 (by norm_num : (0:ℝ)<1) (fun _ nv _ => oneL nv),div_one]
  refine space_transfer R (A*R^2) (B*R^3) hr (by positivity)
    (fun i => ((locus f (R/i) 0).card:ℝ)) ?_
  intro i hi
  obtain ⟨_,l,h⟩ := shrink hr hi
  simpa only [div_pow,← mul_div_assoc] using raw (R/i) l h

theorem star_weight (f g : Point → ℝ) (R A B : ℝ) (hr : 1 ≤ R) (hA : 0 ≤ A)
    (raw : ∀ r : ℝ, 1 ≤ r → r ≤ R →
      |(∑ x ∈ locus f r 0, g (ray x)/L x) - B*r^2| ≤ A*r) :
    |(∑ x ∈ visible f R 0, g (ray x)/L x) - B*R^2 / zed 3| ≤
      A*R*(π^2/6)+4*|B*R^2| /R^2 := by
  rw [primitive_weight]
  simp_rw [div_mul_eq_mul_div, mul_div_assoc]
  rw [← mul_div_assoc B, ← mul_div_assoc 4]
  refine space_transfer R (A*R) (B*R^2) hr (by positivity)
    (fun i => (∑ x ∈ locus f (R/i) 0, g (ray x)/L x) / i) ?_
  intro i hi
  obtain ⟨ii,l,h⟩ := shrink hr hi
  have e := div_le_div_of_nonneg_right (raw (R/i) l h) ii.le
  rw [show |(∑ x ∈ locus f (R/i) 0, g (ray x)/L x) - B*(R/i)^2| / i =
       |((∑ x ∈ locus f (R/i) 0, g (ray x)/L x) - B*(R/i)^2) / i| by rw [abs_div,abs_of_pos ii]] at e
  simp only [sub_div] at e
  convert e using 1 <;> first | ring1 | field_simp

theorem star_plane (f : Point → ℝ) (R : ℝ) (u : V) (p : prim u) (A area : ℝ)
    (hr : L (pick u) ≤ R) (hA : 0 ≤ A)
    (raw : ∀ r : ℝ, L (pick u) ≤ r → r ≤ R →
      |((locus f r u).card:ℝ) - area*r^2| ≤ A*r/L (pick u)) :
    |((sectionAt (visible f R 0) u).card:ℝ) - area*R^2*(6/π^2)| ≤
      A*(R/L (pick u))*(1+log (R/L (pick u))) + 2*|area| *R*L (pick u) := by
  have eq : sectionAt (visible f R 0) u = visible f R u := by
    ext x
    simp only [sectionAt,visible,mem_filter,mem_locus]
    rw [show D 0 x = 0 by simp [D]]
    tauto
  rw [eq]
  exact plane_estimate f R u _ A area (lp (pn (pick_ok (pn p)).1)) hr hA
    (pick_ok (pn p)).2.2.2 raw
end
end Circle605
#print axioms Circle605.star_space
#print axioms Circle605.star_weight
#print axioms Circle605.star_plane
