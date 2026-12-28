import Bracket
namespace Circle605
open Real Finset Radial605 Filter Topology
open scoped Classical
noncomputable section

def rad (a : ℝ) (n : ℕ) := ((n:ℝ)/a)^((1:ℝ)/3)
def cutScale (r : ℝ) := (r * log r)^((1:ℝ)/4)
lemma eventually_cut (k : ℝ) (hk : 0 < k) :
    ∀ᶠ r : ℝ in atTop, 1 ≤ cutScale r ∧ (cutScale r)^4 = r*log r ∧
      16 ≤ r ∧ 1 ≤ log (r/2) ∧ k*(cutScale r)^2 ≤ r/2 ∧ cutScale r ≤ r := by
  have half : Tendsto (fun r : ℝ => r/2) atTop atTop := by
    simp_rw [div_eq_inv_mul]; exact tendsto_id.const_mul_atTop (by norm_num)
  have h0 : Tendsto (fun r : ℝ => log r/r) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have c : 0 < min (1:ℝ) (1/(4*k^2)) := by positivity
  filter_upwards [eventually_ge_atTop (16:ℝ), (tendsto_log_atTop.comp half).eventually_ge_atTop 1,
    h0.eventually (gt_mem_nhds c)] with r big lg sm
  have rp : 0 < r := by linarith
  have r1 : 1 ≤ r := by linarith
  have ll : 1 ≤ log r := le_trans lg (Real.log_le_log (by linarith : 0 < r/2) (by linarith))
  have pos := one_le_mul_of_one_le_of_one_le r1 ll
  have hh : 1 ≤ cutScale r := Real.one_le_rpow pos (by norm_num)
  have eq : (cutScale r)^4 = r*log r := by
    unfold cutScale
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ r*log r)];norm_num
  refine ⟨hh,eq,big,lg,?_,?_⟩
  · have u := (div_lt_div_iff₀ rp (by positivity : 0 < 4*k^2)).mp (lt_min_iff.mp sm).2
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [mul_lt_mul_of_pos_left u rp,congrArg (fun z => k^2*z) eq]
  · have u := (div_lt_iff₀ rp).mp (lt_min_iff.mp sm).1
    apply le_of_sq_le_sq _ rp.le
    have q : cutScale r ^ 2 ≤ cutScale r ^ 4 := by
      exact pow_le_pow_right₀ hh (by decide)
    nlinarith

theorem attain {a : ℝ} (h : Disks a) :
    ∀ᶠ n : ℕ in atTop, ∃ P : Finset Point, #P = n ∧ onS P ∧ ∀ x ∈ P,
      (6/π)*rad a n - h.loss*(rad a n*log (rad a n))^((3:ℝ)/4) ≤ deg wt P x := by
  have p := h.pos
  have r0 : Tendsto (fun n : ℕ => (n:ℝ)/a) atTop atTop := by
    simp_rw [div_eq_inv_mul]
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have inf : Tendsto (rad a) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp r0
  filter_upwards [inf.eventually (eventually_cut h.shift h.shift_pos)] with n hn
  obtain ⟨hh,eq,big,lg,small,hr⟩ := hn
  have sz : (n:ℝ) = a*(rad a n)^3 := by
    unfold rad
    rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ n/a)]
    norm_num; field_simp
  have e : (rad a n*log (rad a n))^((3:ℝ)/4) = cutScale (rad a n)^3 := by
    have pos : 0 ≤ rad a n*log (rad a n) :=
      mul_nonneg (by linarith) (log_nonneg (by linarith))
    unfold cutScale
    rw [← Real.rpow_mul_natCast pos];congr 1;norm_num
  rw [e]
  exact trim_sharp h n _ _ sz hh eq big lg small hr
end
end Circle605
#print axioms Circle605.attain
