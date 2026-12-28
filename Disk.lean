import PairsEstimate
namespace Circle605
open Real Finset Radial605
open scoped Classical
noncomputable section

lemma ball_eq (r : ℝ) : visible (fun _ => 1) r 0 = normals r := by
  ext v
  constructor
  · intro h
    obtain ⟨l,p⟩ := mem_filter.mp h
    exact in_normals p (mem_locus.mp l).2.2.1
  · intro h
    obtain ⟨_,p,l⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_locus.mpr ⟨pn p,by simp [D],l,by simpa using l⟩,p⟩

/-- Exact size and minimum degree for the trimmed ball, reduced to the
ordinary disk count and the bracketing inequalities for the two radii. -/
theorem disk_selection (n : ℕ) (H R Q A : ℝ) (h : 1 ≤ H) (le : H ≤ 2*Q) (rq : R ≤ Q)
    (hr : 2 ≤ R) (hl : 1 ≤ log R) (hA : 0 ≤ A) (hq : 2*Q ≤ R^2)
    (lo : #(normals R) ≤ n) (hi : (n:ℝ) + 832*Q^2*H^2 ≤ (normals Q).card)
    (rows : ∀ u ∈ trim (normals Q) H, ∀ r : ℝ, L (pick u) ≤ r → r ≤ R →
      |((locus (fun _ => 1) r u).card:ℝ) - (π/L u)*r^2| ≤ A*r/L (pick u)) :
    ∃ P : Finset Point, #P = n ∧ onS P ∧ ∀ x ∈ P,
      (6/π)*R^2/Q - (2*A + 4*π)*R*log R/H - 54*H^3 ≤ deg wt P x := by
  obtain ⟨S,c,t,a,b⟩ := select_ball n H R Q h le rq lo hi
  refine ⟨dirs S,c,t,degree_bound h (by linarith) a b (6/π) (2*A+4*π)
    (by positivity) (by positivity) ?_⟩
  intro u hu
  obtain ⟨_,p,l⟩ := mem_filter.mp (mem_filter.mp (b hu)).1
  obtain ⟨s,_,sq,_⟩ := pick_ok (pn p)
  have z := lp (pn p)
  have sm := oneL (pn s)
  have ll : L (pick u) ≤ R := by nlinarith
  have w : |π/L u| * L (pick u)^2 ≤ 2*π := by
    rw [abs_of_pos (by positivity : 0 < π/L u),div_mul_eq_mul_div,div_le_iff₀ z]
    linarith only [mul_le_mul_of_nonneg_left sq pi_pos.le]
  have e := (star_plane (fun _ => 1) R u p A (π/L u) ll hA (rows u (b hu))).trans
      (clean_error hr hl sm hA pi_pos.le w)
  rw [ball_eq,show π/L u*R^2*(6/π^2) = 6/π*R^2/L u by field_simp] at e
  rw [div_eq_mul_inv _ (L (pick u))]
  linarith only [(abs_le.mp e).1]
end
end Circle605
#print axioms Circle605.disk_selection
