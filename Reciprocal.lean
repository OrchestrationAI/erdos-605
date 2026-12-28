import RadialSum
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.ZetaValues
import Mathlib.NumberTheory.Harmonic.Bounds
namespace Circle605
open ArithmeticFunction Real Finset Filter Topology
noncomputable section

def coeff (k n : ℕ) : ℝ := (moebius n : ℝ) / (n:ℝ)^k
def zed (k : ℕ) := ∑' n : ℕ, (1:ℝ)/(n:ℝ)^k
lemma mu_hasSum (k : ℕ) (hk : 1 < k) : HasSum (coeff k) (zed k)⁻¹ := by
  have h : 1 < (k:ℂ).re := by simpa using (show (1:ℝ) < k by exact_mod_cast hk)
  have nz : (k:ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have u := LSeries_one_mul_Lseries_moebius h
  have e : LSeries 1 k = (zed k:ℂ) := by
    unfold zed LSeries
    rw [Complex.ofReal_tsum]
    apply tsum_congr;intro n
    rw [LSeries.term_of_ne_zero' nz, Complex.cpow_natCast]
    simp
  rw [e] at u
  have j := (LSeriesSummable_moebius_iff.mpr h).LSeriesHasSum
  have ee : LSeries (fun n => (moebius n:ℂ)) k = (zed k:ℂ)⁻¹ :=
    eq_inv_of_mul_eq_one_right u
  rw [ee] at j
  apply Complex.hasSum_ofReal.mp
  rw [Complex.ofReal_inv]
  change HasSum (LSeries.term _ _) _ at j
  refine j.congr_fun (fun n => ?_)
  rw [LSeries.term_of_ne_zero' nz,Complex.cpow_natCast]
  simp [coeff]

lemma mu_bound (n : ℕ) : |(moebius n:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=n))

lemma mu_tail (k N : ℕ) (hk : k=2 ∨ k=3) (hN : 1 ≤ N) :
    |(∑ i ∈ Icc 1 N, coeff k i) - (zed k)⁻¹| ≤ 1/(N:ℝ)^(k-1) := by
  let s := fun n => ∑ i ∈ range (n+1), coeff k i
  have eq : ∑ i ∈ Icc 1 N, coeff k i = s N := by
    have m : range (N+1) = insert 0 (Icc 1 N) := by ext; simp;omega
    unfold s;rw [m,sum_insert (by simp)];simp [coeff]
  have step (n : ℕ) (hn : 1 ≤ n) :
      |coeff k (n+1)| ≤ 1/(n:ℝ)^(k-1) - 1/((n:ℝ)+1)^(k-1) := by
    unfold coeff;rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ ((n+1:ℕ):ℝ)^k)]
    refine (div_le_div_of_nonneg_right (mu_bound _) (by positivity)).trans ?_
    have h : (0:ℝ) < n := by positivity
    rw [Nat.cast_add_one]
    rcases hk with rfl|rfl <;> norm_num <;> field_simp <;> nlinarith
  have tail (n : ℕ) (hn : N ≤ n) : |s N - s n| ≤ 1/(N:ℝ)^(k-1)-1/(n:ℝ)^(k-1) := by
    induction n,hn using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      have e : s (i+1) = s i + coeff k (i+1) := sum_range_succ _ _
      rw [e,← sub_sub,Nat.cast_add_one]
      exact (abs_sub _ _).trans (by linarith [step i (hN.trans hi)])
  rw [eq]
  have lim : Tendsto s atTop (𝓝 (zed k)⁻¹) :=
    (mu_hasSum k (by omega)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine le_of_tendsto ((tendsto_const_nhds (x:=s N)).sub lim).abs ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (tail n hn).trans (sub_le_self _ (by positivity))

lemma mu_two (N : ℕ) (hN : 1 ≤ N) :
    |(∑ i ∈ Icc 1 N, coeff 2 i) - 6/π^2| ≤ 1/(N:ℝ) := by
  have e : zed 2 = π^2/6 := hasSum_zeta_two.tsum_eq
  simpa [e,inv_div] using mu_tail 2 N (.inl rfl) hN
end
end Circle605
#print axioms Circle605.mu_two
#print axioms Circle605.mu_tail
