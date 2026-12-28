import Reduction
namespace Circle605
open Radial605 Real Finset
open scoped Classical
noncomputable section

def emb (x : V) : Point := (x.1,x.2.1,x.2.2)
def ray (x : V) : Point := (x.1/L x,x.2.1/L x,x.2.2/L x)
lemma embdot (a b) : dot (emb a) (emb b) = D a b := by simp [D,emb,dot]
lemma embcross (a b) : cross (emb a) (emb b) = emb (X a b) := by simp [X,emb,cross]
lemma raydot (a b) : dot (emb a) (ray b) = (D a b:ℝ)/L b := by
  simp [dot,emb,ray,D,add_div,mul_div_assoc]
lemma unitray {x} (p : prim x) : dot (ray x) (ray x) = 1 := by
  have h : 0 < L x := lp (pn p)
  have eq : dot (ray x) (ray x) = (D x x:ℝ)/(L x)^2 := by
    simp [dot,D,ray];field_simp
  rw [eq,← l2,div_self (by positivity)]

lemma rayinj {a b : V} (pa : prim a) (pb : prim b) (e : ray a = ray b) : a=b := by
  have le {x y : V} (px : prim x) (py : prim y) (eq : ray x = ray y) : L x ≤ L y := by
    obtain ⟨z,hz⟩ := px
    have f := congrArg (dot (emb z)) eq
    rw [raydot,raydot,dsym z x,hz,Int.cast_one] at f
    have h := lp (pn (show prim x from ⟨z,hz⟩))
    have g := lp (pn py)
    have h1 : L y = (D z y : ℝ) * L x := by field_simp at f;linarith
    have l : 0 < (D z y : ℝ) := pos_of_mul_pos_left (h1 ▸ g) h.le
    have l1 : (1:ℝ) ≤ D z y := by
      have : 0 < D z y := by exact_mod_cast l
      exact_mod_cast (show (1:ℤ) ≤ D z y by omega)
    nlinarith
  have he := le_antisymm (le pa pb e) (le pb pa e.symm)
  have h := (lp (pn pb)).ne'
  simp only [ray,he,Prod.mk.injEq,div_left_inj₀ h,Int.cast_inj] at e
  exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)

def box (m : ℕ) := (Icc (-(m:ℤ)) m) ×ˢ ((Icc (-(m:ℤ)) m) ×ˢ (Icc (-(m:ℤ)) m))
lemma boxed {m : ℕ} {x : V} : x ∈ box m ↔
    |x.1| ≤ (m:ℤ) ∧ |x.2.1| ≤ (m:ℤ) ∧ |x.2.2| ≤ (m:ℤ) := by
  simp only [box,mem_product,mem_Icc,abs_le]
lemma box_size (m : ℕ) : #(box m) = (2*m+1)^3 := by
  have c : #(Icc (-(m:ℤ)) m) = 2*m+1 := by rw [Int.card_Icc];omega
  simp only [box,card_product,c];ring
lemma box_len {x m} (h : x ∈ box m) : (L x)^2 ≤ 3*(m:ℝ)^2 := by
  obtain ⟨a,b,c⟩ := boxed.mp h
  have f {i : ℤ} (hi : |i| ≤ (m:ℤ)) : i*i ≤ (m:ℤ)^2 := by
    have u := pow_le_pow_left₀ (abs_nonneg i) hi 2
    rwa [sq_abs,sq i] at u
  rw [l2]
  exact_mod_cast (show D x x ≤ 3*(m:ℤ)^2 by unfold D;linarith [f a,f b,f c])

lemma coords (x : V) : |(x.1:ℝ)| ≤ L x ∧ |(x.2.1:ℝ)| ≤ L x ∧ |(x.2.2:ℝ)| ≤ L x := by
  have eq := l2 x
  simp only [D,Int.cast_mul,Int.cast_add] at eq
  have := ls x
  have f (a b c : ℝ) (he : (L x)^2 = a*a+b*b+c*c) : |a| ≤ L x := by
    nlinarith [sq_abs a,sq_nonneg b,sq_nonneg c,abs_nonneg a]
  exact ⟨f _ _ _ eq,f _ x.1 x.2.2 (by linarith),f _ x.1 x.2.1 (by linarith)⟩
lemma short_box {x} {m : ℕ} (h : L x ≤ (m:ℝ)) : x ∈ box m := by
  obtain ⟨a,b,c⟩ := coords x
  exact boxed.mpr ⟨by exact_mod_cast a.trans h, by exact_mod_cast b.trans h, by exact_mod_cast c.trans h⟩
def forbidden := (box 8).filter fun v => v ≠ 0 ∧ D v v < 64
def safe (u : V) := ∀ v ∈ forbidden, D v u ≠ 0
lemma small_mem {v : V} (nv : v ≠ 0) (h : L v < 8) : v ∈ forbidden := by
  have c : (D v v:ℝ) < 64 := by nlinarith [l2 v,ls v]
  exact mem_filter.mpr ⟨short_box (by simpa using h.le),nv, by exact_mod_cast c⟩

lemma min_safe {u a} (s : safe u) (na : a ≠ 0) (e : D u a = 0) : 8 ≤ L a := by
  by_contra! bad
  exact s a (small_mem na bad) ((dsym a u).trans e)

lemma transverse {u} (s : safe u) (v) (hv : v ∈ forbidden) : X u v ≠ 0 := by
  obtain ⟨_,nv,len⟩ := mem_filter.mp hv
  obtain ⟨w,nw,pw,hw⟩ := aux_perp nv
  have lt : L w < 8 := by
    have l : (D w w:ℝ) < 64 := by exact_mod_cast hw.trans_lt len
    nlinarith [l2 w]
  intro par
  have id : D v v * D u w - D v u * D v w = D (X u v) (X w v) := by
    simp only [D,X];ring
  rw [pw,par] at id
  have e : D v v * D u w = 0 := by simpa [D] using id
  exact s w (small_mem nw lt) ((dsym w u).trans ((mul_eq_zero.mp e).resolve_left (dpos nv).ne'))
end
end Circle605
