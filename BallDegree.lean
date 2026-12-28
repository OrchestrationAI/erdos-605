import BallProof
namespace Circle605
open Real Finset Radial605 Filter Topology intervalIntegral
open scoped Classical
noncomputable section

lemma zeta3pos : 0 < zed 3 := by
  exact (Real.summable_one_div_nat_pow.mpr (show 1 < 3 by decide)).tsum_pos
    (fun n => by positivity) 1 (by norm_num)
def alpha := (4*π/3)/zed 3
lemma alpha_pos : 0 < alpha := div_pos (by positivity) zeta3pos
def coeffBall := 6/zed 3 / alpha^((4:ℝ)/3)
lemma cbpos : 0 < coeffBall := div_pos (div_pos (by norm_num) zeta3pos) (rpow_pos_of_pos alpha_pos _)

def actualDisk : Disks alpha where
  A := 8
  B := 22+π
  ha := by norm_num
  hb := by positivity
  pos := alpha_pos
  vol := rfl
  rows := disk_discrepancy
  volume := ball_discrepancy

theorem ball_degree :
    ∀ᶠ n : ℕ in atTop, ∃ P : Finset Point, #P = n ∧ onS P ∧ ∀ x ∈ P,
      (6/π)*rad alpha n - actualDisk.loss*(rad alpha n*log (rad alpha n))^((3:ℝ)/4)
        ≤ deg wt P x := attain actualDisk

lemma cb_id : 4/3*coeffBall = (6/π)/alpha^((1:ℝ)/3) := by
  have a := alpha_pos
  have z := zeta3pos
  have e : alpha^((4:ℝ)/3) = alpha * alpha^((1:ℝ)/3) := by
    rw [show (4:ℝ)/3 = 1+1/3 by norm_num,Real.rpow_add a,Real.rpow_one]
  unfold coeffBall
  rw [e]
  have v : alpha*zed 3 = 4*π/3 := div_mul_cancel₀ _ z.ne'
  field_simp
  linarith

lemma alpha_one : 1 ≤ alpha := by
  have z := zeta3pos
  have u : zed 3 ≤ zed 2 := by
    apply Summable.tsum_le_tsum _ (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3))
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    intro i
    cases i with
    | zero => simp
    | succ n =>
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by push_cast;linarith) (by decide : 2 ≤ 3))
  rw [show zed 2 = π^2/6 from hasSum_zeta_two.tsum_eq] at u
  rw [alpha,le_div_iff₀ z]
  have pp : π ≤ 4 := by
    have e := chord_sum (R:=1) (h:=1) one_pos one_pos
    norm_num [interval,show Icc (-1:ℤ) 1 = {-1,0,1} by ext i; simp;omega,chord] at e
    linarith [abs_le.mp e]
  nlinarith [pi_pos]

theorem ball_degree_n :
    ∀ᶠ n : ℕ in atTop, ∃ P : Finset Point, #P = n ∧ onS P ∧ ∀ x ∈ P,
      4/3*coeffBall*(n:ℝ)^((1:ℝ)/3) -
        |actualDisk.loss| *(n:ℝ)^((1:ℝ)/4)*(log n)^((3:ℝ)/4) ≤ deg wt P x := by
  filter_upwards [ball_degree,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop alpha)] with n hn na
  obtain ⟨P,hp,hs,h⟩ := hn
  refine ⟨P,hp,hs,fun x hx => le_trans ?_ (h x hx)⟩
  have ap := alpha_pos
  have r1 : 1 ≤ rad alpha n := Real.one_le_rpow (by rw [le_div_iff₀ ap];simpa using na) (by norm_num)
  have rx : rad alpha n ≤ (n:ℝ)^((1:ℝ)/3) :=
    Real.rpow_le_rpow (by positivity) (div_le_self (by positivity) alpha_one) (by norm_num)
  have np := ap.trans_le na
  have rn : rad alpha n ≤ n :=
    rx.trans (Real.rpow_le_self_of_one_le (alpha_one.trans na) (by norm_num))
  have prod : 0 ≤ rad alpha n*log (rad alpha n) :=
    mul_nonneg (by linarith) (log_nonneg r1)
  have t := Real.rpow_le_rpow prod (mul_le_mul rx (Real.log_le_log (by linarith) rn)
    (log_nonneg r1) (by positivity)) (by norm_num : (0:ℝ) ≤ 3/4)
  rw [Real.mul_rpow (by positivity) (log_nonneg (r1.trans rn)),
    ← Real.rpow_mul np.le,show (1:ℝ)/3*(3/4) = 1/4 by norm_num] at t
  have eq : 4/3*coeffBall*(n:ℝ)^((1:ℝ)/3) = 6/π*rad alpha n := by
    rw [cb_id,rad,Real.div_rpow np.le ap.le];ring
  rw [eq,mul_assoc |actualDisk.loss|]
  exact sub_le_sub_left (mul_le_mul (le_abs_self _) t (Real.rpow_nonneg prod _) (abs_nonneg _)) _
end
end Circle605
#print axioms Circle605.ball_degree_n
