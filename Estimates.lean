import Trimming
namespace Circle605
open Real Finset Radial605
open scoped Classical
noncomputable section

/-- A finite-radius inequality. g can encode a direction-dependent section area.
The only error inputs here are the uniform primitive plane estimate and
the weighted 3D estimate. -/
theorem aggregate (T : Finset V) (t : primitiveSet T) (R a A B G : ℝ) (g : V → ℝ)
    (hr : 1 ≤ R) (ha : 0 ≤ a) (hA : 0 ≤ A) (h : ∀ v ∈ T, L v ≤ R)
    (plane : ∀ u ∈ T, |(#(sectionAt T u):ℝ) - a*R^2*(g u/L u)| ≤
      A*R*log R*(L (pick u))⁻¹)
    (space : |(∑ u ∈ T, g u/L u) - G*R^2| ≤ B*R) :
    |edges wt (dirs T) - (a*G/2)*R^4| ≤
      832*A*R^3*√R*log R + (a*B/2)*R^3 := by
  have p := log_nonneg hr
  have rp : 0 < R := by linarith
  have main : |2*edges wt (dirs T) - a*R^2*∑ u ∈ T, g u/L u| ≤
      A*R*log R * (1664*R^2*√R) := by
    rw [pair_count t,mul_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum plane).trans ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (short_sum T R hr (fun v hv => ⟨t v hv,h v hv⟩))
      (by positivity)
  have s := abs_le.mp space
  have l := abs_le.mp main
  have b : 0 ≤ a*R^2 := by positivity
  apply abs_le.mpr
  constructor <;> linarith only [l,mul_le_mul_of_nonneg_left s.1 b,mul_le_mul_of_nonneg_left s.2 b]

lemma normal_card {H : ℝ} (h : 1 ≤ H) : ((normals H).card : ℝ) ≤ 27*H^3 := by
  have k : #(normals H) ≤ (2*⌊H⌋₊+1)^3 :=
    (card_le_card (filter_subset _ _)).trans (box_size _).le
  have e : ((normals H).card:ℝ) ≤ (2*(⌊H⌋₊:ℝ)+1)^3 := by exact_mod_cast k
  refine e.trans ?_
  rw [show (27:ℝ)*H^3 = (3*H)^3 by ring]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le (by linarith : 0 ≤ H)]) _

theorem trim_ball (H R : ℝ) (h : 1 ≤ H) (le : H ≤ 2*R) :
    ((normals R).card:ℝ) ≤ (↑(dirs (trim (normals R) H)).card:ℝ) + 832*R^2*H^2 := by
  rw [dirs_size (by exact fun v hv => (mem_filter.mp (mem_filter.mp hv).1).2.1)]
  exact trim_loss _ _ _ (by linarith) le fun v hv => (mem_filter.mp hv).2.2

theorem select_ball (n : ℕ) (H R Q : ℝ) (h : 1 ≤ H) (le : H ≤ 2*Q) (rq : R ≤ Q)
    (lo : #(normals R) ≤ n) (hi : (n:ℝ) + 832*Q^2*H^2 ≤ (normals Q).card) :
    ∃ S : Finset V, #(dirs S) = n ∧ onS (dirs S) ∧
      trim (normals R) H ⊆ S ∧ S ⊆ trim (normals Q) H := by
  have sub : trim (normals R) H ⊆ trim (normals Q) H := by
    intro v hv
    obtain ⟨x,y⟩ := mem_filter.mp hv
    obtain ⟨_,p,r⟩ := mem_filter.mp x
    exact mem_filter.mpr ⟨in_normals p (r.trans rq),y⟩
  have big : n ≤ #(trim (normals Q) H) := by
    have l := trim_loss (normals Q) H Q (by linarith) le (fun v hv => (mem_filter.mp hv).2.2)
    exact_mod_cast (show (n:ℝ) ≤ (↑(trim (normals Q) H).card:ℝ) by linarith)
  obtain ⟨S,a,b,c⟩ := exists_subsuperset_card_eq sub ((card_le_card (filter_subset _ _)).trans lo) big
  have p : primitiveSet S := fun v hv => (mem_filter.mp (mem_filter.mp (b hv)).1).2.1
  exact ⟨S,(dirs_size p).trans c,dirs_unit p,a,b⟩

theorem degree_bound {S : Finset V} {H R Q : ℝ} (h : 1 ≤ H) (rq : 1 ≤ R)
    (lo : trim (normals R) H ⊆ S) (hi : S ⊆ trim (normals Q) H)
    (a A : ℝ) (ha : 0 ≤ a) (hA : 0 ≤ A)
    (plane : ∀ u ∈ S, a*R^2/L u - A*R*log R/L (pick u) ≤ (#(sectionAt (normals R) u):ℝ)) :
    ∀ x ∈ dirs S, a*R^2/Q - A*R*log R/H - 54*H^3 ≤ deg wt (dirs S) x := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  have ps : primitiveSet S := fun v hv => (mem_filter.mp (mem_filter.mp (hi hv)).1).2.1
  have t : primitiveSet (normals R) := fun v hv => (mem_filter.mp hv).2.1
  obtain ⟨f,g⟩ := trim_degree t (ps u hu) (hi hu)
  have sub : sectionAt (trim (normals R) H) u ⊆ sectionAt S u := filter_subset_filter _ lo
  have c : (#(sectionAt (normals R) u):ℝ) ≤ (#(sectionAt S u):ℝ)+2*(normals H).card :=
    by exact_mod_cast g.trans (Nat.add_le_add_right (card_le_card sub) _)
  have e : L u ≤ Q := (mem_filter.mp (mem_filter.mp (hi hu)).1).2.2
  have l := div_le_div_of_nonneg_left (show 0 ≤ a*R^2 by positivity) (lp (pn (ps u hu))) e
  have lr := log_nonneg rq
  have z := div_le_div_of_nonneg_left (show 0 ≤ A*R*log R by positivity)
    (by linarith : 0 < H) f.le
  rw [direction_count ps (ps u hu)]
  linarith only [l,z,c,normal_card h,plane u hu]
end
end Circle605
#print axioms Circle605.aggregate
#print axioms Circle605.degree_bound
