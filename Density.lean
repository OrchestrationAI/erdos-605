import Reciprocal
namespace Circle605
open Real Finset ArithmeticFunction Radial605
noncomputable section

theorem mu_estimate (k N : ℕ) (hk : k=2 ∨ k=3) (hN : 1 ≤ N)
    (F G : ℕ → ℝ) (main : ℝ)
    (err : ∀ i ∈ Icc 1 N, |F i - main/(i:ℝ)^k| ≤ G i) :
    |(∑ i ∈ Icc 1 N, (moebius i:ℝ)*F i) - main / zed k| ≤
      (∑ i ∈ Icc 1 N, G i) + |main|/(N:ℝ)^(k-1) := by
  let M := ∑ i ∈ Icc 1 N, coeff k i
  refine (abs_sub_le _ (main*M) _).trans (add_le_add ?_ ?_)
  · unfold M; rw [mul_sum,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i hi
    unfold coeff
    rw [show (moebius i:ℝ)*F i - main*((moebius i:ℝ)/i^k) =
        (moebius i:ℝ)*(F i-main/(i:ℝ)^k) by ring,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (mu_bound _)).trans (err i hi)
  · rw [div_eq_mul_inv,← mul_sub,abs_mul]
    simpa [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_left (mu_tail k N hk hN) (abs_nonneg main)

theorem plane_estimate (f : Point → ℝ) (R : ℝ) (u : V) (b A area : ℝ)
    (hb : 0 < b) (hr : b ≤ R) (hA : 0 ≤ A)
    (minv : ∀ v : V, v ≠ 0 → D u v = 0 → b ≤ L v)
    (row : ∀ r : ℝ, b ≤ r → r ≤ R →
      |((locus f r u).card:ℝ) - area*r^2| ≤ A*r/b) :
    |((visible f R u).card:ℝ) - area*R^2*(6/π^2)| ≤
      A*(R/b)*(1+log (R/b)) + 2*|area| *R*b := by
  let N := ⌊R/b⌋₊
  have rp : 0 < R := by linarith
  have x : 1 ≤ R/b := (le_div_iff₀ hb).mpr (by linarith)
  have p : 1 ≤ N := Nat.le_floor x
  have e := mu_estimate 2 N (.inl rfl) p (fun i => ((locus f (R/i) u).card:ℝ))
    (fun i => A*(R/b)*(i:ℝ)⁻¹) (area*R^2) (by
      intro i hi
      obtain ⟨l,z⟩ := mem_Icc.mp hi
      have one : (1:ℝ) ≤ i := by exact_mod_cast l
      have ii : 0 < (i:ℝ) := by linarith
      have k : (i:ℝ) ≤ R/b := (show (i:ℝ) ≤ N by exact_mod_cast z).trans (Nat.floor_le (by positivity))
      have a := row (R/i) (by rw [le_div_iff₀ ii]; rw [le_div_iff₀ hb] at k; nlinarith)
        (by rw [div_le_iff₀ ii]; nlinarith)
      convert a using 1 <;> first | ring1 | field_simp)
  have z2 : zed 2 = π^2/6 := hasSum_zeta_two.tsum_eq
  rw [z2,div_eq_mul_inv,inv_div,← mul_sum] at e
  rw [primitive_count _ _ _ hb minv]
  refine e.trans (add_le_add ?_ ?_)
  · have sum : ∑ i ∈ Icc 1 N, (i:ℝ)⁻¹ ≤ 1+log (R/b) := by
      simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
        harmonic_floor_le_one_add_log (R/b) x
    exact mul_le_mul_of_nonneg_left sum (by positivity)
  · have lo : R/b < (N:ℝ)+1 := Nat.lt_floor_add_one _
    have h1 : (1:ℝ) ≤ N := by exact_mod_cast p
    have np : (0:ℝ) < N := by linarith
    have aux : R ≤ 2*(N:ℝ)*b := (div_le_iff₀ hb).mp (by linarith)
    rw [abs_mul,abs_of_nonneg (sq_nonneg R)]
    norm_num
    rw [div_le_iff₀ np]
    linarith only [mul_le_mul_of_nonneg_left aux (show 0 ≤ |area| *R by positivity)]

lemma sumsq (N : ℕ) : (∑ d ∈ Icc 1 N, 1/(d:ℝ)^2) ≤ π^2/6 :=
  by
    rw [← hasSum_zeta_two.tsum_eq]
    exact hasSum_zeta_two.summable.sum_le_tsum _ (fun i _ => by positivity)

theorem space_transfer (R A B : ℝ) (hr : 1 ≤ R) (hA : 0 ≤ A)
    (F : ℕ → ℝ)
    (localErr : ∀ i ∈ Icc 1 ⌊R⌋₊, |F i - B/(i:ℝ)^3| ≤ A/(i:ℝ)^2) :
    |(∑ i ∈ Icc 1 ⌊R⌋₊, (moebius i:ℝ)*F i) - B / zed 3| ≤ A*(π^2/6)+4*|B|/R^2 := by
  have p : 1 ≤ ⌊R⌋₊ := Nat.le_floor hr
  have z := mu_estimate 3 _ (.inr rfl) p F _ B localErr
  refine z.trans (add_le_add ?_ ?_)
  · simpa only [mul_sum,mul_one_div] using mul_le_mul_of_nonneg_left (sumsq ⌊R⌋₊) hA
  · have l := Nat.lt_floor_add_one R
    have h : (1:ℝ) ≤ ⌊R⌋₊ := by exact_mod_cast p
    have t : R^2 ≤ 4*(⌊R⌋₊:ℝ)^2 := by nlinarith
    norm_num
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left t (abs_nonneg B)]
end
end Circle605
#print axioms Circle605.plane_estimate
#print axioms Circle605.space_transfer
