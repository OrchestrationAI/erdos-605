import Short
import Circles
import Balance
import Shell
open Finset Real Radial605
open scoped Classical
namespace Circle605
noncomputable section

def sectionAt (T : Finset V) (u : V) := T.filter fun v => D u v = 0
def trim (T : Finset V) (H : ℝ) := T.filter fun u => ∀ v ∈ normals H, D v u ≠ 0
def dirs (T : Finset V) := T.image ray
def primitiveSet (T : Finset V) := ∀ u ∈ T, prim u
lemma inj_on {T} (t : primitiveSet T) : Set.InjOn ray ↑T := fun x hx y hy => rayinj (t x hx) (t y hy)
lemma dirs_size {T} (t : primitiveSet T) : #(dirs T) = #T := card_image_of_injOn (inj_on t)
lemma dirs_unit {T} (t : primitiveSet T) : onS (dirs T) := by
  intro x hx
  obtain ⟨u,h,rfl⟩ := mem_image.mp hx
  exact unitray (t _ h)
lemma ray_pair {u v : V} (pu : prim u) (pv : prim v) :
    dot (ray u) (ray v) = 0 ↔ D u v = 0 := by
  have eq : dot (ray u) (ray v) = dot (emb u) (ray v) / L u := by
    simp [dot,ray,emb,add_div,div_mul_eq_mul_div]
  rw [eq,raydot,div_eq_zero_iff,or_iff_left (lp (pn pu)).ne',div_eq_zero_iff,
    or_iff_left (lp (pn pv)).ne',Int.cast_eq_zero]

lemma direction_count {T} (t : primitiveSet T) {u} (pu : prim u) :
    deg wt (dirs T) (ray u) = (#(sectionAt T u):ℝ) := by
  rw [deg,dirs,sum_image (inj_on t)]
  unfold sectionAt
  rw [← sum_boole]
  exact sum_congr rfl fun v hv => by simp only [wt,ray_pair pu (t _ hv)]

lemma pair_count {T} (t : primitiveSet T) :
    2*edges wt (dirs T) = ∑ u ∈ T, (#(sectionAt T u):ℝ) := by
  unfold edges
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  conv_lhs => arg 1; unfold dirs
  rw [sum_image (inj_on t)]
  exact sum_congr rfl fun u hu => direction_count t (t u hu)

theorem trim_loss (T : Finset V) (H R : ℝ) (h : 0 ≤ H) (le : H ≤ 2*R)
    (r : ∀ x ∈ T, L x ≤ R) :
    (T.card:ℝ) ≤ (↑(trim T H).card:ℝ) + 832 * R^2 * H^2 := by
  have sub : T \ trim T H ⊆ (normals H).biUnion (sectionAt T) := by
    intro x hx
    obtain ⟨u,n⟩ := mem_sdiff.mp hx
    simp only [trim,mem_filter,u,true_and] at n
    push Not at n
    obtain ⟨v,hv,p⟩ := n
    exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨u,p⟩⟩
  have z : #T ≤ #(trim T H) + ∑ v ∈ normals H, #(sectionAt T v) := by
    have c := (card_le_card sub).trans card_biUnion_le
    have := card_sdiff_add_card_eq_card (show trim T H ⊆ T from filter_subset _ _)
    omega
  have c : (T.card:ℝ) ≤ (↑(trim T H).card:ℝ) + ∑ v ∈ normals H, (#(sectionAt T v):ℝ) :=
    by exact_mod_cast z
  refine c.trans (add_le_add_right ?_ _)
  calc
    _ ≤ ∑ v ∈ normals H, (32*R^2*H)*((L v)⁻¹^2) := by
      apply sum_le_sum
      intro v hv
      obtain ⟨_,p,l⟩ := mem_filter.mp hv
      have pos := lp (pn p)
      refine (plane_bound v p R (l.trans le) _ (fun x hx =>
        ⟨r x (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)).trans ?_
      have := mul_le_mul_of_nonneg_left l (sq_nonneg R)
      field_simp;linarith
    _ ≤ 832 * R^2 * H^2 := by
      rw [← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left (weight_sq h) (show 0 ≤ 32*R^2*H by positivity)]

lemma perpendicular_short {v : V} (pv : prim v) : ∃ w, prim w ∧ D v w = 0 ∧ L w ≤ L v := by
  obtain ⟨x,nx,e,d⟩ := aux_perp (pn pv)
  obtain ⟨p,q,_,s⟩ := pick_ok (pn pv)
  exact ⟨_,p,q,(s x nx e).trans (Real.sqrt_le_sqrt (by exact_mod_cast d))⟩

lemma trim_transverse {T H u} (hu : u ∈ trim T H) {v} (hv : v ∈ normals H) :
    X u v ≠ 0 := by
  obtain ⟨_,pv,le⟩ := mem_filter.mp hv
  obtain ⟨w,pw,z,l⟩ := perpendicular_short pv
  intro e
  have id : D v v * D u w - D v u * D v w = D (X u v) (X w v) := by
    simp only [D,X];ring
  rw [z,e] at id
  have f : D v v * D u w = 0 := by simpa [D] using id
  exact (mem_filter.mp hu).2 w (in_normals pw (l.trans le))
    ((dsym w u).trans ((mul_eq_zero.mp f).resolve_left (dpos (pn pv)).ne'))

theorem trim_degree {T H} (t : primitiveSet T) {u U} (p : prim u) (hu : u ∈ trim U H) :
    H < L (pick u) ∧
    #(sectionAt T u) ≤ #(sectionAt (trim T H) u) + 2 * #(normals H) := by
  obtain ⟨pa,e,_,_⟩ := pick_ok (pn p)
  refine ⟨lt_of_not_ge (fun l => (mem_filter.mp hu).2 _ (in_normals pa l)
    ((dsym _ _).trans e)),?_⟩
  let B := (normals H).image emb
  have s : primitiveSet (sectionAt T u) := fun x hx => t x (mem_filter.mp hx).1
  have w := deletion (dirs (sectionAt T u)) B (emb u) (dirs_unit s) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [raydot,(mem_filter.mp hx).2];simp) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [embcross,embdot]
    exact_mod_cast (dpos (trim_transverse hu hx)).ne')
  rw [dirs_size s] at w
  refine w.trans (Nat.add_le_add (le_trans (card_le_card ?_) (card_image_le
    (f:=ray) (s:=sectionAt (trim T H) u))) (Nat.mul_le_mul_left 2 card_image_le))
  intro y hy
  obtain ⟨hy,safe'⟩ := mem_filter.mp hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨xT,ox⟩ := mem_filter.mp hx
  refine mem_image_of_mem ray (mem_filter.mpr ⟨mem_filter.mpr ⟨xT,?_⟩,ox⟩)
  intro v hv e
  apply safe' (emb v) (mem_image_of_mem emb hv)
  rw [raydot,e];simp
end
end Circle605
#print axioms Circle605.trim_loss
#print axioms Circle605.trim_degree
