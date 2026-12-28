import DiskProof
namespace Circle605
open Real Finset Radial605 Filter Topology intervalIntegral
open scoped Classical
noncomputable section

def pole : V := (1,0,0)
lemma ppole : prim pole := ⟨pole, by simp [D,pole]⟩

lemma slice_test {R : ℝ} (rp : 0 ≤ R) (x : V) :
    x ∈ filled 0 R ↔ x.1 ∈ interval R ∧ (0,x.2) ∈ filled pole (chord R 1 x.1) := by
  rw [in_fill rp,in_fill (show 0 ≤ chord R 1 x.1 by unfold chord;positivity),iv_iff]
  simp only [D,pole,Prod.fst_zero,Prod.snd_zero,zero_mul,mul_zero,add_zero,true_and]
  have eq : L x ^2 = (x.1:ℝ)^2 + L (0,x.2)^2 := by
    rw [l2,l2];simp [D];ring
  rw [← sq_le_sq₀ (ls x) rp,eq,← sq_le_sq₀ (abs_nonneg _) rp,sq_abs,chord,one_mul]
  constructor
  · intro h
    exact ⟨by linarith [sq_nonneg (L (0,x.2))],Real.le_sqrt_of_sq_le (by linarith)⟩
  · rintro ⟨l,h⟩
    have k := pow_le_pow_left₀ (ls _) h 2
    rw [sq_sqrt (sub_nonneg.mpr l)] at k
    linarith

lemma slice_enum {R : ℝ} (rp : 0 ≤ R) :
    ((filled 0 R).card:ℝ) = ∑ j ∈ interval R, ((filled pole (chord R 1 j)).card:ℝ) := by
  have maps : Set.MapsTo (fun x : V => x.1) ↑(filled 0 R) ↑(interval R) :=
    fun x hx => ((slice_test rp x).mp hx).1
  rw [card_eq_sum_card_fiberwise maps,Nat.cast_sum]
  refine sum_congr rfl fun j hj => ?_
  congr 1
  apply card_bij (fun x _ => (0,x.2))
  · intro x hx
    obtain ⟨p,eq⟩ := mem_filter.mp hx
    obtain ⟨_,l⟩ := (slice_test rp x).mp p
    rwa [eq] at l
  · intro x hx y hy e
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) (Prod.mk.inj e).2
  · intro x hx
    have q := ((in_fill (show 0 ≤ chord R 1 j by unfold chord;positivity)).mp hx).1
    simp [pole,D] at q
    have m : ((0,x.2):V) = x := Prod.ext q.symm rfl
    refine ⟨(j,x.2),mem_filter.mpr ⟨(slice_test rp _).mpr ⟨hj,?_⟩,rfl⟩,m⟩
    change ((0,x.2):V) ∈ _
    rwa [m]

lemma chord_square {R : ℝ} {j : ℤ} (_p : 0 ≤ R) (m : j ∈ interval R) :
    chord R 1 j ^ 2 = R^2-(j:ℝ)^2 := by
  have u := pow_le_pow_left₀ (abs_nonneg _) (iv_iff.mp m) 2
  rw [sq_abs] at u
  simp only [chord,one_mul,sq_sqrt (sub_nonneg.mpr u)]

lemma parabola {R : ℝ} (p : 0 ≤ R) :
    |(∑ j ∈ interval R, chord R 1 j ^ 2) - 4/3*R^3| ≤ R^2 := by
  let f := fun x : ℝ => max (R^2-x^2) 0
  have s := sample_error f p (by unfold f;fun_prop) (by intro x;simp [f])
    (fun x hx y _ l => max_le_max (sub_le_sub_left (pow_le_pow_left₀ hx l 2) _) le_rfl)
    (fun x hx => max_eq_right (sub_nonpos.mpr (pow_le_pow_left₀ p hx 2)))
  have eq : (∫ x in -R..R, f x) = 4/3*R^3 := by
    calc
      _ = ∫ x in -R..R, R^2-x^2 := by
        apply integral_congr
        rw [Set.uIcc_of_le (by linarith)]
        intro x hx
        exact max_eq_left (sub_nonneg.mpr (sq_le_sq.mpr
          ((abs_le.mpr hx).trans (le_abs_self _))))
      _ = _ := by
        rw [integral_sub (by exact intervalIntegrable_const) (by exact (continuous_id.pow 2).intervalIntegrable _ _),
          integral_const,smul_eq_mul,integral_pow];norm_num;ring
  have e : ∑ j ∈ interval R, chord R 1 j ^ 2 = ∑ j ∈ interval R, f j := by
    refine sum_congr rfl fun j hj => ?_
    have v := chord_square p hj
    exact v.trans (max_eq_left (v ▸ sq_nonneg (chord R 1 j))).symm
  rw [e,← eq]
  simpa [f,sq_nonneg] using s

theorem ball_discrepancy (R : ℝ) (p : 1 ≤ R) :
    |((locus (fun _ => 1) R 0).card:ℝ)-(4*π/3)*R^3| ≤ (22+π)*R^2 := by
  have rp : 0 ≤ R := by linarith
  let A := ∑ j ∈ interval R, chord R 1 j ^ 2
  have v : |((filled 0 R).card:ℝ)-π*A| ≤ 21*R^2 := by
    unfold A
    rw [slice_enum rp,mul_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ interval R, 7*R := by
        refine sum_le_sum fun j hj => ?_
        have t := filled_disk ppole (show 0 ≤ chord R 1 j by unfold chord;positivity)
        rw [show L pole = 1 by simp [pole,L,D],div_one] at t
        have d := oneL (pn (pick_ok (pn ppole)).1)
        have y : chord R 1 j ≤ R := Real.sqrt_le_iff.mpr ⟨rp,sub_le_self _ (sq_nonneg _)⟩
        exact t.trans (by rw [← le_sub_iff_add_le,div_le_iff₀ (by linarith : 0 < L (pick pole))]
                          nlinarith [mul_le_mul_of_nonneg_left d (show 0 ≤ 7*R-1 by linarith)])
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        nlinarith [mul_le_mul_of_nonneg_right (iv_size rp) rp]
  have b := mul_le_mul_of_nonneg_left (parabola rp) pi_pos.le
  rw [← abs_of_pos pi_pos, ← abs_mul,abs_of_pos pi_pos,mul_sub] at b
  rw [filled_size,abs_le] at v
  rw [abs_le] at b ⊢
  unfold A at v
  constructor <;> linarith [show 1 ≤ R^2 by nlinarith]
end
end Circle605
#print axioms Circle605.ball_discrepancy
