import Rectangle
namespace Circle605
open Real Finset Radial605
open scoped Classical
noncomputable section

def kept (m : ℕ) := (box m).filter fun v => prim v ∧ safe v
lemma mixed_bound {a b : V} {m : ℕ} (hs : 8 ≤ L a) (ht : L a ≤ L b)
    (st : 2*L b ≤ (m:ℝ)-1) (p : Code) (hp : p ∈ codes (side m (L a)) (side m (L b))) :
    gen a b p ∈ box (m-1) := by
  obtain ⟨r,s,_⟩ := dec hp
  have f := (allowance (by linarith : 0 < L a) (by linarith : 2*L a ≤ (m:ℝ)-1)).1
  have g := (allowance (by linarith : 0 < L b) st).1
  have v {x y : ℤ} (ax : |(x:ℝ)| ≤ L a) (by' : |(y:ℝ)| ≤ L b) :
      |sg p.1.1 p.2.1*x + sg p.1.2 p.2.2*y| ≤ ((m-1:ℕ):ℤ) := by
    have k : 1 ≤ m := by exact_mod_cast (by linarith : (1:ℝ) ≤ m)
    have i : (p.1.1:ℝ) ≤ side m (L a) := by exact_mod_cast r.2
    have j : (p.1.2:ℝ) ≤ side m (L b) := by exact_mod_cast s.2
    have l : |(sg p.1.1 p.2.1:ℝ)*x + (sg p.1.2 p.2.2:ℝ)*y| ≤ ((m-1:ℕ):ℝ) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,sa,sa,Nat.cast_sub k,Nat.cast_one]
      linarith only [f,g,mul_le_mul i ax (abs_nonneg _) (by positivity),
        mul_le_mul j by' (abs_nonneg _) (by positivity)]
    exact_mod_cast l
  obtain ⟨a1,a2,a3⟩ := coords a
  obtain ⟨b1,b2,b3⟩ := coords b
  exact boxed.mpr ⟨v a1 b1,v a2 b2,v a3 b3⟩

theorem many_before {u : V} {m : ℕ} (h : u ∈ kept m) :
    ∃ T : Finset V, (m:ℝ)-2 ≤ 24*(T.card:ℝ) ∧
      ∀ x ∈ T, prim x ∧ x ∈ box (m-1) ∧ D u x = 0 := by
  obtain ⟨hu,pu,su⟩ := mem_filter.mp h
  obtain ⟨a,b,pa,ha,hb,ab,le,pr,_⟩ := reduced (pn pu)
  have la := min_safe su (pn pa) ha
  obtain ⟨_,st,c⟩ := width la le (pr.trans (by linarith [box_len hu]))
  let G := codes (side m (L a)) (side m (L b))
  refine ⟨G.image (gen a b),?_,?_⟩
  · rw [card_image_of_injOn (gen_inj pu ab)]
    simp only [codes,card_product,card_univ,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [c]
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact ⟨gen_prim pu ab hp,mixed_bound la le st p hp,by simp [gen,dm,ha,hb]⟩

def neighbors (u : V) (S : Finset Point) := S.filter fun y => dot (emb u) y = 0

theorem survive {u : V} {m : ℕ} (hu : u ∈ kept m) (S : Finset Point)
    (early : (kept (m-1)).image ray ⊆ S) :
    (m:ℝ)-2 ≤ 24*((#(neighbors u S):ℝ)+2*forbidden.card) := by
  obtain ⟨T,c,h⟩ := many_before hu
  have s := (mem_filter.mp hu).2.2
  have inj : Set.InjOn ray ↑T := fun x hx y hy => rayinj (h x hx).1 (h y hy).1
  let W := forbidden.image emb
  have keep := deletion (T.image ray) W (emb u) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact unitray (h x hx).1) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [raydot,(h x hx).2.2];simp) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [embcross,embdot]
    exact_mod_cast (dpos (transverse s x hx)).ne')
  have sub : ((T.image ray).filter fun x => ∀ v ∈ W, dot v x ≠ 0) ⊆ neighbors u S := by
    intro y hy
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨px,bx,ox⟩ := h x hx
    have sx : safe x := by
      intro v hv e
      apply hy' (emb v) (mem_image_of_mem emb hv)
      rw [raydot,e];simp
    exact mem_filter.mpr ⟨early (mem_image_of_mem ray (mem_filter.mpr ⟨bx,px,sx⟩)),
      by rw [raydot,ox];simp⟩
  rw [card_image_of_injOn inj] at keep
  have l : #T ≤ #(neighbors u S) + 2*forbidden.card := keep.trans
    (Nat.add_le_add (card_le_card sub) (Nat.mul_le_mul_left 2 card_image_le))
  exact c.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast l) (by norm_num))
end
end Circle605
#print axioms Circle605.survive
