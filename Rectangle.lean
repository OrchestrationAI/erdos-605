import Coprime
import Rays
namespace Circle605
open Real Finset
open scoped Classical
noncomputable section
def side (m : ℕ) (s : ℝ) := ⌊((m:ℝ)-1)/(2*s)⌋₊
lemma allowance {m : ℕ} {s : ℝ} (hs : 0 < s) (h : 2*s ≤ (m:ℝ)-1) :
    2*s*side m s ≤ (m:ℝ)-1 ∧ (m:ℝ)-1 ≤ 4*s*side m s := by
  have one : 1 ≤ ((m:ℝ)-1)/(2*s) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hi : 1 ≤ side m s := Nat.le_floor one
  have p : (1:ℝ) ≤ side m s := by exact_mod_cast hi
  have l : (side m s : ℝ) ≤ ((m:ℝ)-1)/(2*s) := Nat.floor_le (by linarith)
  have u : ((m:ℝ)-1)/(2*s) < (side m s:ℝ)+1 := Nat.lt_floor_add_one _
  have f := (div_lt_iff₀ (by positivity : 0 < 2*s)).mp u
  have g := (le_div_iff₀ (by positivity : 0 < 2*s)).mp l
  constructor <;> nlinarith

lemma width {m : ℕ} {s t : ℝ} (hs : 8 ≤ s) (ht : s ≤ t)
    (prod : 3*(s*t)^2 ≤ 4*(3*(m:ℝ)^2)) :
    32 ≤ m ∧ 2*t ≤ (m:ℝ)-1 ∧
      (m:ℝ)-2 ≤ 24*(4*(#(good (side m s) (side m t)):ℝ)) := by
  have mul : s*t ≤ 2*m := by nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  have p : (32:ℝ) ≤ m := by nlinarith
  have st : 2*t ≤ (m:ℝ)-1 := by nlinarith
  refine ⟨by exact_mod_cast p,st,?_⟩
  let A := side m s
  let B := side m t
  have cs : (m:ℝ)-1 ≤ 4*s*A := (allowance (by linarith : 0 < s) (by linarith : 2*s ≤ (m:ℝ)-1)).2
  have ct : (m:ℝ)-1 ≤ 4*t*B := (allowance (by linarith : 0 < t) st).2
  have h : (A:ℝ)*B ≤ 3*(#(good A B):ℝ) := by exact_mod_cast coprime_count A B
  apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ) by linarith)
  change (m:ℝ)*_ ≤ (m:ℝ)*(24*(4*(#(good A B):ℝ)))
  linarith only [mul_le_mul cs ct (by linarith) (by linarith),
    mul_le_mul_of_nonneg_right mul (show 0 ≤ (A:ℝ)*B by positivity),
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) m)]

def sg (n : ℕ) (b : Bool) : ℤ := if b then n else -(n:ℤ)
lemma sa (n : ℕ) (b : Bool) : |(sg n b:ℝ)| = n := by cases b <;> simp [sg]
lemma se {n k : ℕ} {b c : Bool} (p : 1 ≤ n) (e : sg n b = sg k c) : n=k ∧ b=c := by
  cases b <;> cases c <;> simp [sg] at * <;> omega

abbrev Code := (ℕ × ℕ) × Bool × Bool
def codes (A B : ℕ) : Finset Code := good A B ×ˢ ((univ : Finset Bool) ×ˢ (univ : Finset Bool))
def gen (a b : V) (p : Code) := mix a b (sg p.1.1 p.2.1) (sg p.1.2 p.2.2)
lemma dec {A B : ℕ} {p : Code} (h : p ∈ codes A B) :
    (1 ≤ p.1.1 ∧ p.1.1 ≤ A) ∧ (1 ≤ p.1.2 ∧ p.1.2 ≤ B) ∧ Nat.Coprime p.1.1 p.1.2 := by
  obtain ⟨t,c⟩ := mem_filter.mp (mem_product.mp h).1
  exact ⟨mem_Icc.mp (mem_product.mp t).1,mem_Icc.mp (mem_product.mp t).2,c⟩
lemma gen_inj {a b u : V} {A B : ℕ} (pu : prim u) (ab : X a b = u) :
    Set.InjOn (gen a b) ↑(codes A B) := by
  obtain ⟨z,hz⟩ := pu
  intro p hp q _ eq
  obtain ⟨f,g⟩ := mixed_coords hz ab (sg p.1.1 p.2.1) (sg p.1.2 p.2.2)
  obtain ⟨f',g'⟩ := mixed_coords hz ab (sg q.1.1 q.2.1) (sg q.1.2 q.2.2)
  unfold gen at eq
  rw [eq,f'] at f
  rw [eq,g'] at g
  obtain ⟨r,s,_⟩ := dec hp
  obtain ⟨i,j⟩ := se r.1 f.symm
  obtain ⟨k,l⟩ := se s.1 g.symm
  exact Prod.ext (Prod.ext i k) (Prod.ext j l)
lemma gen_prim {a b u : V} {A B : ℕ} (pu : prim u) (ab : X a b = u)
    {p : Code} (hp : p ∈ codes A B) : prim (gen a b p) := by
  apply mixed_primitive pu ab
  obtain ⟨_,_,c⟩ := dec hp
  change Nat.gcd _ _ = 1 at c
  change Nat.gcd (sg _ _).natAbs (sg _ _).natAbs = 1
  cases p.2.1 <;> cases p.2.2 <;> simpa [sg] using c
end
end Circle605
