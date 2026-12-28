import IntegralPlane
namespace Circle605
open Real
noncomputable section

lemma crossDot (a b z : V) : D (X a b) z = D a (X b z) := by simp [D,X];ring
lemma left (a b : V) : D a (X a b) = 0 := by simp [D,X];ring
lemma right (a b : V) : D b (X a b) = 0 := by simp [D,X];ring
lemma gram (a b : V) : D a a * D b b = D (X a b) (X a b) + D a b ^ 2 := by
  simp [D,X];ring

lemma reduce (x d : ℤ) (hd : 0 < d) : ∃ k : ℤ, 2*|x+k*d| ≤ d := by
  let y := 2*x+d
  have e := Int.emod_add_mul_ediv y (2*d)
  have l := Int.emod_nonneg y (by omega : 2*d ≠ 0)
  have u := Int.emod_lt_of_pos y (by omega : 0 < 2*d)
  refine ⟨-(y/(2*d)),?_⟩
  have t : 2*(x+-(y/(2*d))*d) = y%(2*d)-d := by
    have : y = 2*x+d := rfl
    linarith
  rcases le_total 0 (x+-(y/(2*d))*d) with h|h
  · rw [abs_of_nonneg h];omega
  · rw [abs_of_nonpos h];omega

lemma basis {u a : V} (ha : prim a) (hp : D u a = 0) :
    ∃ b, D u b = 0 ∧ X a b = u ∧ 2*|D a b| ≤ D a a := by
  obtain ⟨k,hk⟩ := reduce (D a (X u (Classical.choose ha))) _ (dpos (pn ha))
  let z := Classical.choose ha
  have hz : D a z = 1 := Classical.choose_spec ha
  refine ⟨mix (X u z) a 1 k,?_,?_,?_⟩
  · rw [dm,left,hp];ring
  · have eq : X a (mix (X u z) a 1 k) =
        mix u z (D a z) (-D u a) := by
      simp only [D,X,mix,Prod.mk.injEq]; exact ⟨by ring,by ring,by ring⟩
    rw [eq,hz,hp]
    simp [mix]
  · rw [dm,one_mul];exact hk

theorem reduced {u : V} (hu : u ≠ 0) :
    ∃ a b, prim a ∧ D u a = 0 ∧ D u b = 0 ∧ X a b = u ∧
      L a ≤ L b ∧ 3*(L a*L b)^2 ≤ 4*(L u)^2 ∧
      ∀ v : V, v ≠ 0 → D u v = 0 → L a ≤ L v := by
  obtain ⟨a,pa,ha,hmin⟩ := shortest hu
  obtain ⟨b,hb,ab,q⟩ := basis pa ha
  have nb : b ≠ 0 := by rintro rfl;apply hu;rw [← ab];simp [X]
  have ml (v : V) (nv : v ≠ 0) (pv : D u v = 0) : L a ≤ L v :=
    Real.sqrt_le_sqrt (by exact_mod_cast hmin v nv pv)
  refine ⟨a,b,pa,ha,hb,ab,ml b nb hb,?_,ml⟩
  have k := gram a b
  rw [ab] at k
  have d := mul_le_mul_of_nonneg_left (hmin b nb hb) (dnn a)
  have f := pow_le_pow_left₀ (by positivity : 0 ≤ 2*|D a b|) q 2
  rw [mul_pow,sq_abs] at f
  rw [mul_pow,l2,l2,l2]
  exact_mod_cast (show 3*(D a a * D b b) ≤ 4*D u u by linarith)

lemma mixed_primitive {a b u : V} (pu : prim u) (ab : X a b = u)
    {i j : ℤ} (cop : Int.gcd i j = 1) : prim (mix a b i j) := by
  obtain ⟨z,hz⟩ := pu
  obtain ⟨s,t,st⟩ := bezout i j cop
  have e : D a (X b z) = 1 := by rw [← crossDot,ab,hz]
  have f : D b (X z a) = 1 := by rw [← crossDot,dsym,← crossDot,ab,hz]
  refine ⟨mix (X b z) (X z a) s t,?_⟩
  rw [dsym,dm,dsym,dm,dsym _ b,dm,e,left,right,f];linarith

lemma mixed_coords {a b u z : V} (hz : D u z = 1) (ab : X a b = u) (i j : ℤ) :
    D (X b z) (mix a b i j) = i ∧ D (X z a) (mix a b i j) = j := by
  constructor
  · rw [dm,dsym,← crossDot,ab,hz,dsym _ b,left];ring
  · rw [dm,dsym,right,dsym _ b,← crossDot,dsym,← crossDot,ab,hz];ring
end
end Circle605
