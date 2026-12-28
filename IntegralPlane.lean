import Deletion
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

namespace Circle605
open Finset Real Radial605
open scoped Classical
noncomputable section
abbrev V := ℤ × ℤ × ℤ
def D (x y : V) := x.1*y.1+x.2.1*y.2.1+x.2.2*y.2.2
def X (a b : V) : V :=
  (a.2.1*b.2.2-a.2.2*b.2.1, a.2.2*b.1-a.1*b.2.2, a.1*b.2.1-a.2.1*b.1)
def mix (a b : V) (i j : ℤ) : V :=
  (i*a.1+j*b.1,i*a.2.1+j*b.2.1,i*a.2.2+j*b.2.2)
def prim (a : V) := ∃ z, D a z = 1
def L (a : V) := √(D a a : ℝ)
lemma dsym (a b) : D a b = D b a := by unfold D;ring
lemma dm (a b c i j) : D a (mix b c i j) = i*D a b+j*D a c := by
  simp [D,mix];ring
lemma dpos {a : V} (h : a ≠ 0) : 0 < D a a := by
  simp only [D]
  by_contra! bad
  have f (x y z : ℤ) (hh : x*x+y*y+z*z ≤ 0) : x = 0 := by
    by_contra e
    nlinarith [sq_pos_of_ne_zero e,sq_nonneg y,sq_nonneg z]
  exact h (Prod.ext (f _ _ _ bad) (Prod.ext (f _ a.1 a.2.2 (by linarith))
    (f _ a.1 a.2.1 (by linarith))))
lemma dnn (a) : 0 ≤ D a a := by unfold D; nlinarith [sq_nonneg a.1,sq_nonneg a.2.1,sq_nonneg a.2.2]
lemma pn {a} (h : prim a) : a ≠ 0 := by
  obtain ⟨z,hz⟩ := h
  rintro rfl
  simp [D] at hz
lemma l2 (a) : (L a)^2 = D a a := Real.sq_sqrt (by exact_mod_cast dnn a)
lemma lp {a} (h : a ≠ 0) : 0 < L a := Real.sqrt_pos.mpr (by exact_mod_cast dpos h)
lemma ls (a) : 0 ≤ L a := Real.sqrt_nonneg _
lemma aux_perp {u : V} (hu : u ≠ 0) :
    ∃ a : V, a ≠ 0 ∧ D u a = 0 ∧ D a a ≤ D u u := by
  by_cases e : u.1 = 0 ∧ u.2.1 = 0
  · refine ⟨(u.2.2,0,0),?_,?_,?_⟩
    · intro h; exact hu (Prod.ext e.1 (Prod.ext e.2 (congrArg Prod.fst h)))
    · simp [D,e.1]
    · simp [D,e.1,e.2]
  · refine ⟨(-u.2.1,u.1,0),?_,?_,?_⟩
    · simp; tauto
    · simp [D];ring
    · simp [D];nlinarith [sq_nonneg u.2.2]

lemma bezout (x y : ℤ) (h : Int.gcd x y = 1) : ∃ s t : ℤ, x*s+y*t = 1 := by
  exact ⟨_,_,(Int.gcd_eq_gcd_ab x y).symm.trans (by simp [h])⟩

lemma primitive_shortest {a u : V} (ha : a ≠ 0) (hp : D u a = 0)
    (hm : ∀ v : V, v ≠ 0 → D u v = 0 → D a a ≤ D v v) : prim a := by
  let d : ℤ := Int.gcd a.1 a.2.1
  let g : ℤ := Int.gcd d a.2.2
  obtain ⟨x,hx⟩ : g ∣ a.1 := dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left _ _)
  obtain ⟨y,hy⟩ : g ∣ a.2.1 := dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
  obtain ⟨z,hz⟩ : g ∣ a.2.2 := Int.gcd_dvd_right _ _
  have ng : g ≠ 0 := by
    intro f; rw [f,zero_mul] at hx hy hz; exact ha (Prod.ext hx (Prod.ext hy hz))
  have nv : (x,y,z) ≠ (0 : V) := by
    intro f
    simp at f
    simp [f.1,f.2.1,f.2.2] at hx hy hz
    exact ha (Prod.ext hx (Prod.ext hy hz))
  have hv : D u (x,y,z) = 0 := by
    apply (mul_eq_zero.mp (show g*D u (x,y,z) = 0 by
      simp only [D,hx,hy,hz] at hp ⊢;linarith)).resolve_left ng
  have h := hm _ nv hv
  have eq : D a a = g^2 * D (x,y,z) (x,y,z) := by simp only [D,hx,hy,hz];ring
  have pos : 0 ≤ g := Int.natCast_nonneg _
  have one : g = 1 := by
    by_contra bad
    have two : 2 ≤ g := by omega
    nlinarith [mul_pos (show 0 < g^2-1 by nlinarith) (dpos nv)]
  have dd : d = a.1 * Int.gcdA a.1 a.2.1 + a.2.1 * Int.gcdB a.1 a.2.1 := Int.gcd_eq_gcd_ab _ _
  have gg : g = d * Int.gcdA d a.2.2 + a.2.2 * Int.gcdB d a.2.2 := Int.gcd_eq_gcd_ab _ _
  refine ⟨(Int.gcdA a.1 a.2.1 * Int.gcdA d a.2.2,
    Int.gcdB a.1 a.2.1 * Int.gcdA d a.2.2, Int.gcdB d a.2.2),?_⟩
  simp only [D]
  linear_combination one - gg - (Int.gcdA d a.2.2)*dd

lemma shortest {u : V} (hu : u ≠ 0) : ∃ a, prim a ∧ D u a = 0 ∧
    ∀ v : V, v ≠ 0 → D u v = 0 → D a a ≤ D v v := by
  obtain ⟨p,np,pp,_⟩ := aux_perp hu
  have e : ∃ n : ℕ, ∃ a : V, a ≠ 0 ∧ D u a = 0 ∧ (D a a).toNat = n := ⟨_,p,np,pp,rfl⟩
  obtain ⟨a,na,pa,ea⟩ := Nat.find_spec e
  have h (v : V) (nv : v ≠ 0) (pv : D u v = 0) : D a a ≤ D v v := by
    have := Nat.find_min' e (m:=(D v v).toNat) ⟨v,nv,pv,rfl⟩
    have := dpos na
    have := dpos nv
    omega
  exact ⟨a,primitive_shortest na pa h,pa,h⟩
end
end Circle605
