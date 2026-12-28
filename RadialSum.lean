import Mobius
namespace Circle605
open Real Finset Radial605 ArithmeticFunction
open scoped Classical
noncomputable section

/-- f is normalized here by the maximum radius, so the outer cap is R.
u = 0 gives the three-dimensional count. -/
def locus (f : Point → ℝ) (R : ℝ) (u : V) :=
  (box ⌊R⌋₊).filter fun x => x ≠ 0 ∧ D u x = 0 ∧ L x ≤ R ∧ L x ≤ R*f (ray x)
def visible (f : Point → ℝ) (R : ℝ) (u : V) := (locus f R u).filter prim

lemma mem_locus {f R u x} : x ∈ locus f R u ↔
    x ≠ 0 ∧ D u x = 0 ∧ L x ≤ R ∧ L x ≤ R*f (ray x) := by
  rw [locus,mem_filter,and_iff_right_of_imp]
  intro h
  have a {j : ℤ} (e : |(j:ℝ)| ≤ L x) : |j| ≤ (⌊R⌋₊:ℤ) := by
    have z : j.natAbs ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using e.trans h.2.2.1)
    simpa using (Int.ofNat_le.mpr z)
  obtain ⟨q,r,s⟩ := coords x
  exact boxed.mpr ⟨a q,a r,a s⟩

lemma scale_locus {f R u d x} (p : 0 < d) :
    scale d x ∈ locus f R u ↔ x ∈ locus f (R/d) u := by
  have pp : (0:ℝ) < d := by positivity
  have nd : (d:ℤ) ≠ 0 := by positivity
  have h : scale d x ≠ 0 ↔ x ≠ 0 := by
    rw [← (scale_inj p).ne_iff (x:=x) (y:=0)]
    simp [scale]
  rw [mem_locus,mem_locus,h,scaleD,scl,ray_scale p,mul_eq_zero,or_iff_right nd,
    le_div_iff₀ pp,div_mul_eq_mul_div,le_div_iff₀ pp,mul_comm _ (d:ℝ)]

lemma rescaled (f : Point → ℝ) (R : ℝ) (u : V) (d : ℕ) (hd : 0 < d) :
    ((locus f R u).filter fun x => d ∣ content x) =
    (locus f (R/d) u).image (scale d) := by
  ext x;rw [mem_filter,mem_image,multiple]
  constructor
  · rintro ⟨p,y,rfl⟩;exact ⟨y,(scale_locus hd).mp p,rfl⟩
  · rintro ⟨y,p,rfl⟩;exact ⟨(scale_locus hd).mpr p,y,rfl⟩

lemma cut_off (f : Point → ℝ) (R : ℝ) (u : V) {b : ℝ} (hb : 0 < b)
    (short : ∀ y : V, y ≠ 0 → D u y = 0 → b ≤ L y) :
    ∀ x ∈ locus f R u, x ≠ 0 ∧ content x ≤ ⌊R/b⌋₊ := by
  intro x hx
  have nz := (mem_locus.mp hx).1
  obtain ⟨y,e⟩ := multiple.mp (dvd_refl (content x))
  have hy := mem_locus.mp ((scale_locus (content_pos nz)).mp (e.symm ▸ hx :
    scale (content x) y ∈ locus f R u))
  have z := (le_div_iff₀ (show (0:ℝ) < content x by exact_mod_cast content_pos nz)).mp
    ((short y hy.1 hy.2.1).trans hy.2.2.1)
  exact ⟨nz,Nat.le_floor ((le_div_iff₀ hb).mpr (by rwa [mul_comm]))⟩

theorem primitive_count (f : Point → ℝ) (R : ℝ) (u : V) {b : ℝ} (hb : 0 < b)
    (short : ∀ y : V, y ≠ 0 → D u y = 0 → b ≤ L y) :
    ((visible f R u).card:ℝ) =
      ∑ d ∈ Icc 1 ⌊R/b⌋₊, (moebius d:ℝ) * (locus f (R/d) u).card := by
  have e := inversion _ _ (fun _ => 1) (cut_off f R u hb short)
  simp only [sum_const,nsmul_eq_mul,mul_one] at e
  refine e.trans (sum_congr rfl fun d hd => ?_)
  rw [rescaled _ _ _ d (mem_Icc.mp hd).1,card_image_of_injective _ (scale_inj (mem_Icc.mp hd).1)]

theorem primitive_weight (f g : Point → ℝ) (R : ℝ) :
    (∑ x ∈ visible f R 0, g (ray x) / L x) =
    ∑ d ∈ Icc 1 ⌊R⌋₊, (moebius d:ℝ)/d * ∑ x ∈ locus f (R/d) 0, g (ray x)/L x := by
  have h := cut_off f R 0 (show (0:ℝ) < 1 by norm_num) (fun _ n _ => oneL n)
  rw [div_one] at h
  refine (inversion _ _ (fun x => g (ray x)/L x) h).trans ?_
  apply sum_congr rfl
  intro d hd
  have p : 0 < d := (mem_Icc.mp hd).1
  rw [rescaled f R 0 d p,sum_image (scale_inj p).injOn,mul_sum,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [ray_scale p,scl];ring
end
end Circle605
#print axioms Circle605.primitive_count
#print axioms Circle605.primitive_weight
