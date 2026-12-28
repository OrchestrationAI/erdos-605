import DegreeFour
import BallDegree

namespace GreatCircles
open Circle605 Radial605 Real Filter Topology Finset
open scoped Classical
noncomputable section

def distance (x y : Point) := Real.sqrt (dot (x-y) (x-y))
def neighbours (P : Finset Point) (x : Point) :=
  P.filter fun y => x ≠ y ∧ distance x y = Real.sqrt 2
def pairs (P : Finset Point) : ℝ := (∑ x ∈ P, ((neighbours P x).card : ℝ)) / 2
def gamma : ℝ := (6/π)/alpha^((1:ℝ)/3)
def err (n : ℕ) := |actualDisk.loss| * (Real.log n / (n:ℝ)^((1:ℝ)/9))^((3:ℝ)/4)

lemma distance_iff {x y : Point} (a : dot x x = 1) (b : dot y y = 1) :
    (x ≠ y ∧ distance x y = Real.sqrt 2) ↔ dot x y = 0 := by
  have sub : dot (x-y) (x-y) = 2 - 2*dot x y := by
    simp only [dot,Prod.fst_sub, Prod.snd_sub] at *
    linear_combination a + b
  constructor
  · rintro ⟨_,d⟩
    have q : 0 ≤ dot (x-y) (x-y) := by
      unfold dot
      exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
    have u := Real.sq_sqrt q
    unfold distance at d
    rw [d,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at u
    linarith
  · intro h
    exact ⟨by rintro rfl; linarith, by simp [distance,sub,h]⟩

lemma neighbour_count {P : Finset Point} (p : onS P) {x} (hx : x ∈ P) :
    ((neighbours P x).card : ℝ) = deg wt P x := by
  calc
    _ = ∑ _y ∈ neighbours P x, (1 : ℝ) := by simp
    _ = _ := by
      rw [neighbours,Finset.sum_filter,deg]
      apply Finset.sum_congr rfl
      intro y hy
      simp only [distance_iff (p x hx) (p y hy), wt]


/-- At arbitrarily large radii the full ball has a vertex with exactly
four other points at Euclidean distance sqrt 2. -/
theorem degree_four (B : ℝ) :
    ∃ R > B, onS (dirs (normals R)) ∧
      ∃ x ∈ dirs (normals R), (neighbours (dirs (normals R)) x).card = 4 := by
  obtain ⟨R,hR,x,hx,q⟩ := four_unbounded B
  have sph : onS (dirs (normals R)) :=
    dirs_unit (fun _ h => (mem_filter.mp h).2.1)
  refine ⟨R,hR,sph,x,hx,?_⟩
  exact_mod_cast (neighbour_count sph hx).trans q

theorem vanishing : Tendsto err atTop (𝓝 0) := by
  have v := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/9)).tendsto_div_nhds_zero
  have p := (v.rpow_const (p:=(3:ℝ)/4) (Or.inr (by norm_num))).const_mul |actualDisk.loss|
  rw [Real.zero_rpow (by norm_num : (3:ℝ)/4 ≠ 0), mul_zero] at p
  exact p.comp tendsto_natCast_atTop_atTop

theorem simultaneous :
    ∀ᶠ n : ℕ in atTop, ∃ P : Finset Point, #P = n ∧ onS P ∧
      (∀ x ∈ P, (gamma-err n)*(n:ℝ)^((1:ℝ)/3) ≤ ((neighbours P x).card : ℝ)) ∧
      (gamma-err n)/2*(n:ℝ)^((4:ℝ)/3) ≤ pairs P := by
  filter_upwards [ball_degree_n, eventually_ge_atTop 1] with n h hn
  obtain ⟨P,hc,hs,hd⟩ := h
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have lg : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have he : err n*(n:ℝ)^((1:ℝ)/3) =
      |actualDisk.loss| * (n:ℝ)^((1:ℝ)/4)*(Real.log n)^((3:ℝ)/4) := by
    rw [err, Real.div_rpow lg (by positivity), ← Real.rpow_mul np.le,
      show (1:ℝ)/9*(3/4) = 1/12 by norm_num,
      show (1:ℝ)/3 = 1/4 + 1/12 by norm_num, Real.rpow_add np]
    field_simp
  have hdeg (x) (hx : x ∈ P) :
      (gamma-err n)*(n:ℝ)^((1:ℝ)/3) ≤ ((neighbours P x).card : ℝ) := by
    rw [neighbour_count hs hx, sub_mul, he, gamma, ← cb_id]
    exact hd x hx
  refine ⟨P,hc,hs,hdeg,?_⟩
  have u := sum_le_sum hdeg
  rw [sum_const,nsmul_eq_mul,hc] at u
  rw [pairs,show (4:ℝ)/3 = 1+1/3 by norm_num,Real.rpow_add np, Real.rpow_one]
  linarith only [u]

theorem erdos605 : ∃ f : ℕ → ℝ, Tendsto f atTop atTop ∧
    ∀ᶠ n : ℕ in atTop, ∃ P : Finset Point, #P = n ∧ onS P ∧ f n*n ≤ pairs P := by
  have gp : 0 < gamma := by unfold gamma; exact div_pos (by positivity) (Real.rpow_pos_of_pos alpha_pos _)
  refine ⟨fun n => gamma/4*(n:ℝ)^((1:ℝ)/3), ?_, ?_⟩
  · exact ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  filter_upwards [simultaneous, vanishing.eventually (gt_mem_nhds (show 0 < gamma/2 by positivity)),
    eventually_ge_atTop 1] with n h he hn
  obtain ⟨P,hc,hs,_,hp⟩ := h
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine ⟨P,hc,hs,le_trans ?_ hp⟩
  rw [show (4:ℝ)/3 = 1+1/3 by norm_num,Real.rpow_add np, Real.rpow_one]
  have e : err n < gamma/2 := he
  linarith only [mul_le_mul_of_nonneg_right (show gamma/4 ≤ (gamma-err n)/2 by linarith)
    (show 0 ≤ (n:ℝ)*(n:ℝ)^((1:ℝ)/3) by positivity)]
end
end GreatCircles

#check GreatCircles.erdos605
#print axioms GreatCircles.erdos605
#check GreatCircles.simultaneous
#print axioms GreatCircles.simultaneous
#check GreatCircles.vanishing
#print axioms GreatCircles.vanishing
#check GreatCircles.distance_iff
#print axioms GreatCircles.distance_iff
#check GreatCircles.neighbour_count
#print axioms GreatCircles.neighbour_count
#check Circle605.ball_degree_n
#print axioms Circle605.ball_degree_n
#check Circle605.cb_id
#print axioms Circle605.cb_id
#check Circle605.disk_discrepancy
#print axioms Circle605.disk_discrepancy
#check Circle605.ball_discrepancy
#print axioms Circle605.ball_discrepancy
#check Circle605.attain
#print axioms Circle605.attain
#check Circle605.rayinj
#print axioms Circle605.rayinj

#check Circle605.four_section
#print axioms Circle605.four_section
#check Circle605.four_degree
#print axioms Circle605.four_degree
#check Circle605.four_even
#print axioms Circle605.four_even
#check Circle605.four_unbounded
#print axioms Circle605.four_unbounded
#check GreatCircles.degree_four
#print axioms GreatCircles.degree_four
