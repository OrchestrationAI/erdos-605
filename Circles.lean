import Survive
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Real Finset Radial605
open scoped Classical
namespace Circle605
noncomputable section
def curve (i : ℕ) : V := (1,20+(i:ℤ),(20+(i:ℤ))^2)
lemma curve_safe (i : ℕ) : safe (curve i) := by
  intro v hv eq
  obtain ⟨b,nv,_⟩ := mem_filter.mp hv
  obtain ⟨a,c,_⟩ := boxed.mp b
  have ab : -(8:ℤ) ≤ v.1 ∧ v.1 ≤ 8 := by simpa using abs_le.mp a
  have := abs_le.mp c
  let t := 20+(i:ℤ)
  change v.1*1 + v.2.1*t + v.2.2*t^2 = 0 at eq
  have ht : 20 ≤ t := by unfold t;omega
  have h1 : v.2.1*t ≤ 8*t := mul_le_mul_of_nonneg_right (by omega) (by omega)
  have h2 : -8*t ≤ v.2.1*t := mul_le_mul_of_nonneg_right (by omega) (by omega)
  have h3 : v.2.2 = 0 := by
    rcases lt_trichotomy v.2.2 0 with l|l|l
    · have := mul_le_mul_of_nonneg_right (show v.2.2 ≤ -1 by omega) (sq_nonneg t)
      nlinarith [sq_nonneg (t-10)]
    · exact l
    · have := mul_le_mul_of_nonneg_right (show 1 ≤ v.2.2 by omega) (sq_nonneg t)
      nlinarith [sq_nonneg (t-10)]
  rw [h3,zero_mul,add_zero,mul_one] at eq
  have y : v.2.1 = 0 := by
    rcases lt_trichotomy v.2.1 0 with l|l|l
    · have := mul_le_mul_of_nonneg_right (show v.2.1 ≤ -1 by omega) (by omega : 0 ≤ t);omega
    · exact l
    · have := mul_le_mul_of_nonneg_right (show 1 ≤ v.2.1 by omega) (by omega : 0 ≤ t);omega
  rw [y,zero_mul,add_zero] at eq
  exact nv (Prod.ext eq (Prod.ext y h3))

def pool (m : ℕ) := (kept m).image ray
theorem abundant (n : ℕ) : ∃ m, n ≤ #(pool m) := by
  have inj : Function.Injective (ray ∘ curve) := by
    have cp (i : ℕ) : prim (curve i) := ⟨(1,0,0),by simp [curve,D]⟩
    intro i j e
    have h := rayinj (cp i) (cp j) e
    simpa [curve] using congrArg (fun z : V => z.2.1) h
  refine ⟨(20+n)^2,?_⟩
  have sub : (range n).image (ray ∘ curve) ⊆ pool ((20+n)^2) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    refine mem_image_of_mem ray (mem_filter.mpr ⟨?_,⟨(1,0,0),by simp [curve,D]⟩,curve_safe i⟩)
    have h : (i:ℤ) < n := by exact_mod_cast mem_range.mp hi
    rw [boxed]
    simp only [curve,abs_one,abs_of_nonneg (show (0:ℤ) ≤ 20+i by omega),abs_of_nonneg (sq_nonneg (20+(i:ℤ)))]
    push_cast
    exact ⟨by nlinarith,by nlinarith, pow_le_pow_left₀ (by omega) (by omega) _⟩
  simpa only [card_image_of_injective _ inj,card_range] using card_le_card sub

lemma initial (n : ℕ) : ∃ (m : ℕ) (S : Finset Point), S.card = n ∧
    pool (m-1) ⊆ S ∧ S ⊆ pool m := by
  let m := Nat.find (abundant n)
  have h : n ≤ #(pool m) := Nat.find_spec (abundant n)
  have s : pool (m-1) ⊆ pool m := by
    apply image_mono
    intro u hu
    obtain ⟨bu,pu⟩ := mem_filter.mp hu
    obtain ⟨a,b,c⟩ := boxed.mp bu
    exact mem_filter.mpr ⟨boxed.mpr ⟨by omega,by omega,by omega⟩,pu⟩
  have q : #(pool (m-1)) ≤ n := by
    by_cases e : m=0
    · have z : kept 0 = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro u hu
        obtain ⟨b,p,_⟩ := mem_filter.mp hu
        obtain ⟨x,y,w⟩ := boxed.mp b
        simp at x y w
        exact pn p (Prod.ext x (Prod.ext y w))
      simp [e,pool,z]
    · exact (not_le.mp (Nat.find_min (abundant n) (show m-1 < m by omega))).le
  obtain ⟨S,a,b,c⟩ := exists_subsuperset_card_eq s q h
  exact ⟨m,S,c,a,b⟩

def dist2 (x y : Point) := (x.1-y.1)^2+(x.2.1-y.2.1)^2+(x.2.2-y.2.2)^2
def C₀ : ℝ := 2*(forbidden.card:ℝ)+1
/-- All n, with a fixed additive constant, for the actual trimmed collection of rays. -/
theorem circles (n : ℕ) :
    ∃ (m : ℕ) (S : Finset Point), S.card = n ∧ pool (m-1) ⊆ S ∧ S ⊆ pool m ∧
      ∀ x ∈ S, dot x x = 1 ∧
        (n:ℝ)^((1:ℝ)/3)/48 - C₀ ≤ (#(S.filter fun y => dist2 x y = 2):ℝ) := by
  obtain ⟨m,S,s,l,r⟩ := initial n
  have bound : n ≤ (2*m+1)^3 := by
    rw [← s,← box_size]
    exact (card_le_card r).trans (card_image_le.trans (card_le_card (filter_subset _ _)))
  have t : (n:ℝ)^((1:ℝ)/3) ≤ 2*m+1 := by
    apply (show Odd 3 by decide).strictMono_pow.le_iff_le.mp
    rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ n)]
    norm_num
    exact_mod_cast bound
  refine ⟨m,S,s,l,r,?_⟩
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (r hx)
  have ux := unitray (mem_filter.mp hu).2.1
  refine ⟨ux,?_⟩
  have sub : neighbors u S ⊆ S.filter (fun y => dist2 (ray u) y = 2) := by
    intro y hy
    obtain ⟨h,g⟩ := mem_filter.mp hy
    obtain ⟨v,hv,e⟩ := mem_image.mp (r h)
    have vy := unitray (mem_filter.mp hv).2.1
    rw [e] at vy
    have zero : dot (ray u) y = 0 := by
      have f : dot (ray u) y = dot (emb u) y / L u := by
        simp [dot,ray,emb,add_div,div_mul_eq_mul_div]
      rw [f,g,zero_div]
    refine mem_filter.mpr ⟨h,?_⟩
    unfold dot at zero ux vy
    unfold dist2
    linarith only [zero,ux,vy]
  have cc : (#(neighbors u S):ℝ) ≤ (#(S.filter fun y => dist2 (ray u) y = 2):ℝ) :=
    by exact_mod_cast card_le_card sub
  unfold C₀
  linarith only [survive hu S l,t,cc]
end
end Circle605
#print axioms Circle605.circles
