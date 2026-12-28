import Bridge
namespace Circle605
open Real Finset Radial605
open scoped Classical
noncomputable section

/-- Eliminate the shortest-vector and area terms in the inversion error. -/
lemma clean_error {R b A G W : ℝ} (hr : 2 ≤ R) (hl : 1 ≤ log R) (hb : 1 ≤ b)
    (hA : 0 ≤ A) (hG : 0 ≤ G) (hw : |W| *b^2 ≤ 2*G) :
    A*(R/b)*(1+log (R/b)) + 2*|W| *R*b ≤ (2*A+4*G)*R*log R*b⁻¹ := by
  have bp : 0 < b := by linarith
  have rp : 0 < R := by linarith
  have ll := Real.log_le_log (show 0 < R/b by positivity) (show R/b ≤ R by
    rw [div_le_iff₀ bp]; nlinarith)
  have k := mul_le_mul_of_nonneg_left (show 1+log (R/b) ≤ 2*log R by linarith)
    (show 0 ≤ A*(R/b) by positivity)
  have e : 2*|W| *R*b ≤ 4*G*R/b := by
    rw [le_div_iff₀ bp]
    linarith only [mul_le_mul_of_nonneg_right hw rp.le]
  have t := mul_le_mul_of_nonneg_left hl (show 0 ≤ 4*G*R/b by positivity)
  simp only [div_eq_mul_inv] at k e t ⊢
  linarith only [k,e,t]

/-- g is section area (before dividing by π). The inputs concern all lattice
points, without a primitivity constraint or a pair count. -/
theorem radial_pairs (f g : Point → ℝ) (R A B G J : ℝ) (hr : 2 ≤ R)
    (hl : 1 ≤ log R) (hA : 0 ≤ A) (hG : 0 ≤ G) (hB : 0 ≤ B)
    (area : ∀ u ∈ visible f R 0, |g (ray u)| ≤ G)
    (rows : ∀ u ∈ visible f R 0, ∀ r : ℝ, L (pick u) ≤ r → r ≤ R →
      |((locus f r u).card:ℝ) - (g (ray u)/L u)*r^2| ≤ A*r/L (pick u))
    (space : ∀ r : ℝ, 1 ≤ r → r ≤ R →
      |(∑ x ∈ locus f r 0, g (ray x)/L x) - J*r^2| ≤ B*r) :
    |edges wt (dirs (visible f R 0)) - ((6/π^2)*(J/zed 3)/2)*R^4| ≤
      832*(2*A+4*G)*R^3*√R*log R + ((6/π^2)*(B*(π^2/6)+4*|J|)/2)*R^3 := by
  have rp : 0 < R := by linarith
  have one : 1 ≤ R := by linarith
  have t : primitiveSet (visible f R 0) := fun _ h => (mem_filter.mp h).2
  have len : ∀ u ∈ visible f R 0, L u ≤ R :=
    fun _ h => (mem_locus.mp (mem_filter.mp h).1).2.2.1
  refine aggregate _ t R (6/π^2) (2*A+4*G) (B*(π^2/6)+4*|J|) (J/zed 3)
    (fun u => g (ray u)) one (by positivity) (by positivity) len ?_ ?_
  · intro u hu
    have p := t u hu
    obtain ⟨s,_,sq,_⟩ := pick_ok (pn p)
    have b := oneL (pn s)
    have l : L (pick u) ≤ R := by nlinarith [len u hu]
    have w : |g (ray u)/L u| * L (pick u)^2 ≤ 2*G := by
      have z := lp (pn p)
      rw [abs_div,abs_of_pos z,div_mul_eq_mul_div,div_le_iff₀ z]
      linarith only [mul_le_mul_of_nonneg_left sq (abs_nonneg (g (ray u))),
        mul_le_mul_of_nonneg_right (area u hu) z.le]
    have c := (star_plane f R u p A (g (ray u)/L u) l hA (rows u hu)).trans
      (clean_error hr hl b hA hG w)
    simpa only [mul_comm,mul_left_comm,mul_assoc] using c
  · have e := star_weight f g R B J one hB space
    rw [abs_mul,abs_of_nonneg (sq_nonneg R),← mul_assoc,mul_div_cancel_right₀ _ (by positivity : R^2 ≠ 0)] at e
    rw [show J/zed 3*R^2 = J*R^2/zed 3 by ring]
    exact e.trans (by linarith only [mul_le_mul_of_nonneg_left one (abs_nonneg J)])
end
end Circle605
#print axioms Circle605.radial_pairs
