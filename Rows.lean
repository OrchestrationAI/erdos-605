import Rays
namespace Circle605
open Real Finset
open scoped Classical
noncomputable section

lemma oneL {x : V} (hx : x ≠ 0) : 1 ≤ L x := by
  have q : (1:ℝ) ≤ D x x := by exact_mod_cast (show (1:ℤ) ≤ D x x from dpos hx)
  nlinarith [l2 x,ls x]

lemma area_le (x y : V) : L (X x y) ≤ L x * L y := by
  have e : (D (X x y) (X x y):ℝ) ≤ (D x x:ℝ)*D y y := by
    exact_mod_cast (show D (X x y) (X x y) ≤ D x x * D y y by linarith [gram x y,sq_nonneg (D x y)])
  have l : (L (X x y))^2 ≤ (L x * L y)^2 := by rw [mul_pow,l2,l2,l2];exact e
  nlinarith [ls (X x y),mul_nonneg (ls x) (ls y)]

lemma expand {u z a b x : V} (ab : X a b = u) (uz : D u z = 1) (ux : D u x = 0) :
    mix a b (D (X b z) x) (D (X z a) x) = x := by
  have id : mix a b (D (X b z) x) (D (X z a) x) = mix x z (D (X a b) z) (-D (X a b) x) := by
    simp only [D,X,mix,Prod.mk.injEq]
    exact ⟨by ring,by ring,by ring⟩
  rw [id,ab,uz,ux];simp [mix]

lemma coeff_area (a b : V) (i j : ℤ) :
    L (X (mix a b i j) b) = |(i:ℝ)| * L (X a b) ∧
    L (X a (mix a b i j)) = |(j:ℝ)| * L (X a b) := by
  have eq (v w : V) (k : ℤ) (h : D v v = k^2 * D w w) : L v = |(k:ℝ)| *L w := by
    have e : L v ^ 2 = (|(k:ℝ)| *L w)^2 := by
      rw [mul_pow,sq_abs,l2,l2,h];push_cast;rfl
    nlinarith [ls v,mul_nonneg (abs_nonneg (k:ℝ)) (ls w)]
  constructor <;> apply eq <;> simp only [D,X,mix] <;> ring

def interval (t : ℝ) := Icc (-⌊t⌋) ⌊t⌋
lemma int_bound {t : ℝ} (ht : 1 ≤ 2*t) : (#(interval t):ℝ) ≤ 4*t := by
  have h : (0:ℤ) ≤ ⌊t⌋ := Int.floor_nonneg.mpr (by linarith)
  rw [interval,Int.card_Icc]
  rw [← Int.cast_natCast (R:=ℝ),Int.toNat_of_nonneg (by omega)]
  push_cast;linarith [Int.floor_le t]
lemma int_mem {t : ℝ} {k : ℤ} (h : |(k:ℝ)| ≤ t) : k ∈ interval t := by
  have l : |k| ≤ ⌊t⌋ := Int.le_floor.mpr (by simpa using h)
  exact mem_Icc.mpr (abs_le.mp l)

theorem plane_bound (u : V) (pu : prim u) (R : ℝ) (ur : L u ≤ 2*R)
    (T : Finset V) (h : ∀ x ∈ T, L x ≤ R ∧ D u x = 0) :
    (T.card:ℝ) ≤ 32*R^2*(L u)⁻¹ := by
  obtain ⟨a,b,pa,_,_,ab,le,pr,_⟩ := reduced (pn pu)
  have lu := lp (pn pu)
  have la := oneL (pn pa)
  have rp : 0 < R := by linarith
  have mul : L a * L b ≤ 2*L u := by nlinarith
  let I := interval (R * L b / L u)
  let J := interval (L a * R / L u)
  obtain ⟨z,hz⟩ := pu
  let f := fun p : ℤ × ℤ => mix a b p.1 p.2
  have sub : T ⊆ (I ×ˢ J).image f := by
    intro x hx
    obtain ⟨l,p⟩ := h x hx
    have e := expand ab hz p
    refine mem_image.mpr ⟨(D (X b z) x,D (X z a) x),?_,e⟩
    have v := coeff_area a b (D (X b z) x) (D (X z a) x)
    rw [e,ab] at v
    exact mem_product.mpr ⟨int_mem ((le_div_iff₀ lu).mpr
        (v.1.ge.trans ((area_le x b).trans (mul_le_mul_of_nonneg_right l (ls b))))),
      int_mem ((le_div_iff₀ lu).mpr
        (v.2.ge.trans ((area_le a x).trans (mul_le_mul_of_nonneg_left l (ls a)))))⟩
  have c : (T.card:ℝ) ≤ (I.card:ℝ)*J.card := by
    exact_mod_cast ((card_le_card sub).trans (card_image_le.trans (card_product I J).le))
  have i : (I.card:ℝ) ≤ 4*(R*L b/L u) := int_bound (by field_simp; nlinarith)
  have j : (J.card:ℝ) ≤ 4*(L a*R/L u) := int_bound (by field_simp; nlinarith)
  refine c.trans ((mul_le_mul i j (by positivity) ((Nat.cast_nonneg _).trans i)).trans ?_)
  field_simp
  linarith
end
end Circle605
#print axioms Circle605.plane_bound
