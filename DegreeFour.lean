import Trimming
/-!
A boundary obstruction in the untrimmed primitive ball.
The coordinate-plane lemma works for every coprime pair with b positive.
-/
namespace Circle605
open Finset Radial605
open scoped Classical
noncomputable section

private lemma inside {x y : V} : L x ≤ L y ↔ D x x ≤ D y y := by
  have eq : (L x)^2 ≤ (L y)^2 ↔ L x ≤ L y := by
    constructor
    · intro h
      nlinarith [ls x, ls y]
    · intro h
      nlinarith [ls x, ls y]
  rw [l2,l2] at eq
  exact eq.symm.trans (by norm_cast)

theorem four_section (a b i j : ℤ) (hb : 0 < b) (bez : a*i + b*j = 1) :
    sectionAt (normals (L (a,b,0))) (a,b,0) =
      ({(0,0,1),(0,0,-1),(-b,a,0),(b,-a,0)} : Finset V) := by
  ext ⟨x,y,z⟩
  simp only [sectionAt, normals, mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨_,p,h⟩,perp⟩
    have hh := inside.mp h
    simp [D] at hh perp
    let t := i*y-j*x
    have hx : x = -b*t := by
      dsimp [t]
      linear_combination i*perp - x*bez
    have hy : y = a*t := by
      dsimp [t]
      linear_combination j*perp - y*bez
    by_cases ht : t = 0
    · rw [ht,mul_zero] at hx hy
      subst x; subst y
      obtain ⟨w,hw⟩ := p
      simp [D] at hw
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hw with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    have he : (a*a+b*b)*(t^2-1) + z*z ≤ 0 := by
      rw [hx,hy] at hh
      linarith only [hh]
    have pos : 0 < a*a+b*b := by nlinarith [sq_nonneg a]
    have ge : 1 ≤ t^2 := by have := sq_pos_of_ne_zero ht; omega
    have hz : z = 0 := by
      nlinarith [mul_nonneg pos.le (sub_nonneg.mpr ge)]
    have ht2 : t^2 = 1 := by
      by_contra bad
      have g : 0 < t^2 - 1 := by omega
      nlinarith [mul_pos pos g,sq_nonneg z]
    rcases sq_eq_one_iff.mp ht2 with eq|eq
    · right; right; left; rw [hx,hy,hz,eq,mul_one,mul_one]
    · right; right; right; rw [hx,hy,hz,eq]; simp
  · have go (v : V) (w : V) (pr : D v w = 1) (le : D v v ≤ D (a,b,0) (a,b,0))
        (pe : D (a,b,0) v = 0) :
        (v ∈ box ⌊L (a,b,0)⌋₊ ∧ prim v ∧ L v ≤ L (a,b,0)) ∧ D (a,b,0) v = 0 :=
      ⟨mem_filter.mp (in_normals ⟨w,pr⟩ (inside.mpr le)),pe⟩
    have one : 1 ≤ a*a+b*b := by nlinarith [sq_nonneg a]
    rintro (e|e|e|e) <;> rw [e]
    · exact go (0,0,1) (0,0,1) (by norm_num [D]) (by simpa [D] using one) (by simp [D])
    · exact go (0,0,-1) (0,0,-1) (by norm_num [D]) (by simpa [D] using one) (by simp [D])
    · apply go _ (-j,i,0) <;> simp [D] <;> linarith
    · apply go _ (j,-i,0) <;> simp [D] <;> linarith

theorem four_degree (a b i j : ℤ) (hb : 0 < b) (bez : a*i + b*j = 1) :
    ray (a,b,0) ∈ dirs (normals (L (a,b,0))) ∧
    deg wt (dirs (normals (L (a,b,0)))) (ray (a,b,0)) = 4 := by
  have pr : prim (a,b,0) := ⟨(i,j,0),by simpa [D] using bez⟩
  have pp : primitiveSet (normals (L (a,b,0))) := fun _ h => (mem_filter.mp h).2.1
  refine ⟨mem_image.mpr ⟨_,in_normals pr le_rfl,rfl⟩,?_⟩
  rw [direction_count pp pr, four_section a b i j hb bez]
  have h1 : -b ≠ b := by omega
  simp [Finset.card_insert_of_notMem, h1]

/-- The Pythagorean example, at integer radii. -/
theorem four_even (m : ℤ) (hm : 2 ≤ m) (ev : Even m) :
    prim (m^2-1,2*m,0) ∧ L (m^2-1,2*m,0) = (m:ℝ)^2+1 ∧
    ray (m^2-1,2*m,0) ∈ dirs (normals ((m:ℝ)^2+1)) ∧
    deg wt (dirs (normals ((m:ℝ)^2+1))) (ray (m^2-1,2*m,0)) = 4 := by
  obtain ⟨j,hj⟩ := ev
  have h : (m^2-1)*(-1)+2*m*j=1 := by rw [hj];ring
  have len : L (m^2-1,2*m,0) = (m:ℝ)^2+1 := by
    have t := l2 (m^2-1,2*m,0)
    simp [D] at t
    nlinarith only [t,ls (m^2-1,2*m,0),sq_nonneg (m:ℝ)]
  refine ⟨⟨(-1,j,0),by simpa [D] using h⟩,len,?_⟩
  rw [← len]
  exact four_degree _ _ _ _ (by omega) h

theorem four_unbounded (B : ℝ) :
    ∃ R > B, ∃ x ∈ dirs (normals R), deg wt (dirs (normals R)) x = 4 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (|B|+1)
  have h2 : 2 ≤ (n:ℤ)+(n:ℤ) := by
    have hn1 : 1 < (n:ℝ) := by linarith [abs_nonneg B]
    have g : 1 < n := by exact_mod_cast hn1
    omega
  obtain ⟨_,_,mem,deg4⟩ := four_even _ h2 ⟨n,rfl⟩
  refine ⟨_,?_,_,mem,deg4⟩
  push_cast
  nlinarith [le_abs_self B,abs_nonneg B]
end
end Circle605

