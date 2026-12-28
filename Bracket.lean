import Disk
namespace Circle605
open Real Finset Radial605 Filter Topology
open scoped Classical
noncomputable section

structure Disks (a : ℝ) where
  A : ℝ
  B : ℝ
  ha : 0 ≤ A
  hb : 0 ≤ B
  pos : 0 < a
  vol : (4*π/3)/zed 3 = a
  rows : ∀ u : V, prim u → ∀ r : ℝ, L (pick u) ≤ r →
    |((locus (fun _ => 1) r u).card:ℝ) - (π/L u)*r^2| ≤ A*r/L (pick u)
  volume : ∀ r : ℝ, 1 ≤ r →
    |((locus (fun _ => 1) r 0).card:ℝ) - (4*π/3)*r^3| ≤ B*r^2

variable {a : ℝ} (h : Disks a)

def Disks.err : ℝ := h.B*(π^2/6)+4*|4*π/3|
def Disks.shift : ℝ := (h.err+832)/a
lemma Disks.err_nn : 0 ≤ h.err := by unfold Disks.err; have := h.hb;positivity
lemma Disks.shift_pos : 0 < h.shift := div_pos (by linarith [h.err_nn]) h.pos
lemma Disks.id_shift : a*h.shift = h.err+832 := mul_div_cancel₀ _ h.pos.ne'

lemma ball_count (R : ℝ) (p : 1 ≤ R) :
    |((normals R).card:ℝ) - a*R^3| ≤ h.err*R^2 := by
  have rp : 0 < R := by linarith
  have u := star_space (fun _ => 1) R h.B (4*π/3) p h.hb (fun y l _ => h.volume y l)
  rw [ball_eq,show 4*π/3*R^3/zed 3 = a*R^3 by rw [← h.vol];ring,
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ R^3)] at u
  refine u.trans ?_
  rw [show 4*(|4*π/3| *R^3)/R^2 = 4*|4*π/3| *R by field_simp]
  unfold Disks.err
  linarith only [mul_le_mul_of_nonneg_left (show R ≤ R^2 by nlinarith) (abs_nonneg (4*π/3))]

theorem bracket (n : ℕ) (H r R Q : ℝ) (sz : (n:ℝ) = a*r^3) (hh : 1 ≤ H)
    (hl : 1 ≤ R) (low : R = r-h.shift*H^2) (high : Q = r+h.shift*H^2) :
    #(normals R) ≤ n ∧ (n:ℝ)+832*Q^2*H^2 ≤ (normals Q).card := by
  have ha := h.pos
  have hk := h.shift_pos
  have ls : R ≤ r := by rw [low];simp only [sub_le_self_iff];positivity
  have qs : r ≤ Q := by rw [high];simp only [le_add_iff_nonneg_right];positivity
  have b : h.err ≤ h.err*H^2 :=
    le_mul_of_one_le_right h.err_nn (by nlinarith)
  constructor
  · suffices ((normals R).card:ℝ) ≤ n by exact_mod_cast this
    rw [sz]
    have m : (r-R)*R^2 ≤ r^3-R^3 := by
      linarith only [show 0 ≤ (r-R)*(r^2+r*R) from mul_nonneg (by linarith) (by nlinarith)]
    have t : a*(r-R) = (h.err+832)*H^2 := by rw [low,← h.id_shift];ring
    have u : h.err ≤ a*(r-R) := by rw [t];nlinarith
    linarith only [(abs_le.mp (ball_count h R hl)).2,mul_le_mul_of_nonneg_left m ha.le,
      mul_le_mul_of_nonneg_right u (sq_nonneg R)]
  · rw [sz]
    have m : (Q-r)*Q^2 ≤ Q^3-r^3 := by
      linarith only [show 0 ≤ (Q-r)*(r^2+r*Q) from mul_nonneg (by linarith) (by nlinarith)]
    have t : a*(Q-r) = (h.err+832)*H^2 := by rw [high,← h.id_shift];ring
    have u : h.err+832*H^2 ≤ a*(Q-r) := by rw [t];linarith
    linarith only [(abs_le.mp (ball_count h Q (by linarith))).1,mul_le_mul_of_nonneg_left m ha.le,
      mul_le_mul_of_nonneg_right u (sq_nonneg Q)]

def Disks.loss : ℝ := 3*(6/π)*h.shift+(2*h.A+4*π)+54

theorem trim_sharp (n : ℕ) (H r : ℝ) (sz : (n:ℝ) = a*r^3) (hh : 1 ≤ H)
    (eq : H^4 = r*log r) (big : 16 ≤ r) (lg : 1 ≤ log (r/2))
    (small : h.shift*H^2 ≤ r/2) (hr : H ≤ r) :
    ∃ P : Finset Point, #P = n ∧ onS P ∧ ∀ x ∈ P,
      (6/π)*r - h.loss*H^3 ≤ deg wt P x := by
  let R := r-h.shift*H^2
  let Q := r+h.shift*H^2
  have k := h.shift_pos
  have d : 0 ≤ h.shift*H^2 := by positivity
  have m : r/2 ≤ R := by unfold R;linarith
  have l : R ≤ r := by unfold R;linarith
  have q : r ≤ Q := by unfold Q;linarith
  have qp : 0 < Q := by linarith
  have le : 2*Q ≤ R^2 := by unfold Q;nlinarith
  have t := bracket h n H r R Q sz hh (by linarith) rfl rfl
  have ll := lg.trans (Real.log_le_log (by linarith) m)
  obtain ⟨P,c,p,b⟩ := disk_selection n H R Q h.A hh (by linarith) (by linarith)
    (by linarith) ll h.ha le t.1 t.2
    (fun u hu y hy _ => h.rows u (mem_filter.mp (mem_filter.mp hu).1).2.1 y hy)
  refine ⟨P,c,p,fun x hx => le_trans ?_ (b x hx)⟩
  have ratio : (6/π)*(r-3*h.shift*H^3) ≤ (6/π)*R^2/Q := by
    rw [le_div_iff₀ qp,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have lhs : r-3*h.shift*H^3 ≤ r-3*h.shift*H^2 := by
      linarith only [mul_le_mul_of_nonneg_left (show H^2 ≤ H^3 by
        nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg H)]) k.le]
    refine (mul_le_mul_of_nonneg_right lhs qp.le).trans ?_
    unfold R Q
    linarith only [sq_nonneg (h.shift*H^2)]
  have error : (2*h.A+4*π)*R*log R/H ≤ (2*h.A+4*π)*H^3 := by
    rw [div_le_iff₀ (by linarith : 0 < H),mul_assoc,mul_assoc,← pow_succ,eq]
    have := h.ha
    exact mul_le_mul_of_nonneg_left (mul_le_mul l (Real.log_le_log (by linarith) l)
      (by linarith) (by linarith)) (by positivity)
  unfold Disks.loss
  linarith only [ratio,error]
end
end Circle605
#print axioms Circle605.trim_sharp
