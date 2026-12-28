import Estimates
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
namespace Circle605
open Real Finset Radial605 ArithmeticFunction
open scoped Classical
noncomputable section

def content (v : V) := Int.gcd (Int.gcd v.1 v.2.1) v.2.2
def scale (d : ℕ) (v : V) : V := ((d:ℤ)*v.1,(d:ℤ)*v.2.1,(d:ℤ)*v.2.2)

lemma multiple {v : V} {d : ℕ} : d ∣ content v ↔ ∃ w, scale d w = v := by
  constructor
  · intro h
    have f := Int.natCast_dvd_natCast.mpr h
    have k := dvd_trans f (Int.gcd_dvd_left _ _)
    obtain ⟨x,hx⟩ := dvd_trans k (Int.gcd_dvd_left _ _)
    obtain ⟨y,hy⟩ := dvd_trans k (Int.gcd_dvd_right _ _)
    obtain ⟨z,hz⟩ := dvd_trans f (Int.gcd_dvd_right _ _)
    exact ⟨(x,y,z),Prod.ext hx.symm (Prod.ext hy.symm hz.symm)⟩
  · rintro ⟨w,rfl⟩
    exact Int.dvd_gcd (Int.dvd_coe_gcd (dvd_mul_right _ _) (dvd_mul_right _ _))
      (dvd_mul_right _ _)

lemma prim_content {v : V} : prim v ↔ content v = 1 := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨w,hw⟩ := multiple.mp (dvd_refl (content v))
    have k : (content v:ℤ) ∣ (1:ℤ) := by
      refine ⟨D w z,?_⟩
      have e : D (scale (content v) w) z = (content v:ℤ)*D w z := by simp [scale,D];ring
      rw [hw,hz] at e;exact e
    exact Nat.eq_one_of_dvd_one (by exact_mod_cast k)
  · intro h
    let d : ℤ := Int.gcd v.1 v.2.1
    have eq : d = v.1 * Int.gcdA v.1 v.2.1 + v.2.1 * Int.gcdB v.1 v.2.1 := Int.gcd_eq_gcd_ab _ _
    obtain ⟨s,t,e⟩ := bezout d v.2.2 h
    refine ⟨(Int.gcdA v.1 v.2.1*s,Int.gcdB v.1 v.2.1*s,t),?_⟩
    simp only [D];linear_combination e - s*eq

lemma content_pos {v : V} (h : v ≠ 0) : 0 < content v := by
  by_contra! z
  obtain ⟨w,hw⟩ := multiple.mp (dvd_refl (content v))
  rw [show content v = 0 by omega] at hw
  simp [scale] at hw
  exact h hw.symm
lemma scl (d : ℕ) (v : V) : L (scale d v) = d * L v := by
  have eq : D (scale d v) (scale d v) = (d:ℤ)^2 * D v v := by simp [D,scale];ring
  unfold L;rw [eq];push_cast
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
lemma scaleD (d : ℕ) (v u : V) : D u (scale d v) = (d:ℤ)*D u v := by simp [scale,D];ring
lemma ray_scale {d : ℕ} (p : 0 < d) (v : V) : ray (scale d v) = ray v := by
  have hd : (d:ℝ) ≠ 0 := by positivity
  simp only [ray,scl]
  simp only [scale,Int.cast_mul,Int.cast_natCast,mul_div_mul_left _ _ hd]
lemma scale_inj {d : ℕ} (hd : 0 < d) : Function.Injective (scale d) := by
  intro u v e
  have hp : (d:ℤ) ≠ 0 := by positivity
  simp only [scale,Prod.mk.injEq,mul_right_inj' hp] at e
  exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)

lemma muSum (m : ℕ) : (∑ d ∈ m.divisors, (moebius d:ℝ)) =
    if m = 1 then 1 else 0 := by
  have e : (∑ d ∈ m.divisors, moebius d) = if m = 1 then 1 else 0 := by
    rw [← coe_mul_zeta_apply,moebius_mul_coe_zeta,ArithmeticFunction.one_apply]
  exact_mod_cast e

theorem inversion (T : Finset V) (N : ℕ) (w : V → ℝ)
    (h : ∀ x ∈ T, x ≠ 0 ∧ content x ≤ N) :
    (∑ x ∈ T with prim x, w x) =
    ∑ d ∈ Icc 1 N, (moebius d:ℝ) * ∑ x ∈ T with d ∣ content x, w x := by
  have f (x) (hx : x ∈ T) :
      (∑ d ∈ Icc 1 N with d ∣ content x, (moebius d:ℝ)) = if prim x then 1 else 0 := by
    have pos := content_pos (h x hx).1
    have eq : (Icc 1 N).filter (fun d => d ∣ content x) = (content x).divisors := by
      ext d
      rw [mem_filter,mem_Icc,Nat.mem_divisors]
      exact ⟨fun k => ⟨k.2,pos.ne'⟩,fun k => ⟨⟨Nat.pos_of_dvd_of_pos k.1 pos,
        (Nat.le_of_dvd pos k.1).trans (h x hx).2⟩,k.1⟩⟩
    rw [eq,muSum,prim_content];split <;> simp_all
  simp only [sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm (s:=Icc 1 N)]
  refine sum_congr rfl fun x hx => ?_
  have g := congrArg (fun y : ℝ => y*w x) (f x hx)
  simpa only [sum_filter,sum_mul,ite_mul,one_mul,zero_mul] using g.symm
end
end Circle605
#print axioms Circle605.inversion
