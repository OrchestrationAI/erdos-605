import Attain
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
namespace Circle605
open Real Finset Radial605 Filter Topology intervalIntegral
open scoped Classical
noncomputable section

lemma symm_sum (F : ℝ → ℝ) (e : ∀ x, F (-x) = F x) (n : ℕ) :
    ∑ j ∈ Icc (-(n:ℤ)) (n:ℤ), F j = F 0 + 2*∑ i ∈ range n, F ((i:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have eq : Icc (-((n+1:ℕ):ℤ)) ((n+1:ℕ):ℤ) =
        insert (-((n+1:ℕ):ℤ)) (insert ((n+1:ℕ):ℤ) (Icc (-(n:ℤ)) (n:ℤ))) := by
      ext; simp;omega
    rw [eq,sum_insert (by simp;omega),sum_insert (by simp),ih,sum_range_succ]
    push_cast
    rw [e];ring

lemma sample_error (F : ℝ → ℝ) {T : ℝ} (p : 0 ≤ T) (cf : Continuous F)
    (e : ∀ x, F (-x) = F x) (anti : AntitoneOn F (Set.Ici 0))
    (stop : ∀ x, T ≤ x → F x = 0) :
    |(∑ j ∈ interval T, F j) - ∫ x in -T..T, F x| ≤ F 0 := by
  let n := ⌊T⌋₊
  have up : T ≤ (n:ℝ)+1 := (Nat.lt_floor_add_one T).le
  have a : AntitoneOn F (Set.Icc 0 (0+((n+1:ℕ):ℝ))) := anti.mono Set.Icc_subset_Ici_self
  have hi := a.integral_le_sum
  have lo := a.sum_le_integral
  simp only [Nat.cast_add,Nat.cast_one,zero_add] at hi lo
  rw [sum_range_succ'] at hi
  rw [sum_range_succ] at lo
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,stop _ up,add_zero] at hi lo
  have zero : (∫ x in T..(n:ℝ)+1, F x) = 0 := by
    calc
      _ = ∫ _x in T..(n:ℝ)+1, (0:ℝ) := by
        apply integral_congr; rw [Set.uIcc_of_le up];exact fun x hx => stop x hx.1
      _ = 0 := by simp
  have ne := integral_comp_neg (a:=0) (b:=T) F
  simp only [e,neg_zero] at ne
  have u := integral_add_adjacent_intervals (cf.intervalIntegrable (-T) 0)
    (cf.intervalIntegrable 0 T) (μ:=MeasureTheory.volume)
  have v := integral_add_adjacent_intervals (cf.intervalIntegrable 0 T)
    (cf.intervalIntegrable T ((n:ℝ)+1)) (μ:=MeasureTheory.volume)
  rw [interval,← Int.natCast_floor_eq_floor p,symm_sum F e]
  change |F 0 + 2*∑ i ∈ range n, F ((i:ℝ)+1) - _| ≤ _
  rw [abs_le]
  constructor <;> linarith only [hi,lo,zero,ne,u,v]

def chord (R h x : ℝ) := √(R^2-(h*x)^2)

lemma chord_sum {R h : ℝ} (r : 0 < R) (p : 0 < h) :
    |(∑ j ∈ interval (R/h), chord R h j) - π*R^2/(2*h)| ≤ R := by
  have e : ∀ x, chord R h (-x) = chord R h x := by intro x;simp [chord]
  have a : AntitoneOn (chord R h) (Set.Ici 0) := by
    intro x hx y _ le
    exact sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ (mul_nonneg p.le hx)
      (mul_le_mul_of_nonneg_left le p.le) 2) _)
  have s : ∀ x, R/h ≤ x → chord R h x = 0 := by
    intro x hx
    exact sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ r.le
      ((div_le_iff₀ p).mp hx |>.trans_eq (mul_comm _ _)) 2))
  have z := sample_error (chord R h) (by positivity : 0 ≤ R/h)
    (by unfold chord; fun_prop) e a s
  have sc (x : ℝ) : chord R h x = R*√(1-((h/R)*x)^2) := by
    unfold chord
    rw [show R^2-(h*x)^2 = R^2*(1-((h/R)*x)^2) by field_simp,
        Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq r.le]
  have v : (∫ x in -(R/h)..R/h, chord R h x) = π*R^2/(2*h) := by
    simp_rw [sc]
    rw [integral_const_mul, integral_comp_mul_left (fun x => √(1-x^2)) (by positivity : h/R ≠ 0),
      mul_neg, show h/R*(R/h)=1 by field_simp, integral_sqrt_one_sub_sq,smul_eq_mul]
    field_simp
  rw [v,show chord R h 0 = R by simp [chord,Real.sqrt_sq r.le]] at z
  exact z
end
end Circle605
