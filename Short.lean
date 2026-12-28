import Rows
import Charging
namespace Circle605
open Real Finset Radial605
open scoped Classical
noncomputable section
lemma box_step (m : ℕ) : box m ⊆ box (m+1) := by
  intro v hv
  rw [boxed] at hv ⊢
  push_cast;omega
lemma outside (m : ℕ) (v : V) (hv : v ∉ box m) : (m:ℝ)+1 ≤ L v := by
  by_contra! bad
  have c := coords v
  have small {j : ℤ} (a : |(j:ℝ)| ≤ L v) : |j| ≤ (m:ℤ) := by
    have : |j| < (m:ℤ)+1 := by exact_mod_cast (a.trans_lt bad)
    omega
  exact hv (boxed.mpr ⟨small c.1,small c.2.1,small c.2.2⟩)

lemma weight_sum (m : ℕ) : (∑ v ∈ box m, (L v)⁻¹^2) ≤ 26*m := by
  induction m with
  | zero =>
    have z : box 0 = {0} := by
      ext ⟨x,y,z⟩;simp [boxed]
    simp [z,L,D]
  | succ n ih =>
    let U := box (n+1) \ box n
    have sz : (U.card:ℝ) ≤ 26*((n:ℝ)+1)^2 := by
      have eq : U.card + (2*n+1)^3 = (2*(n+1)+1)^3 := by
        rw [← box_size,← box_size];exact card_sdiff_add_card_eq_card (box_step n)
      have eq' : (U.card:ℝ) + (2*n+1:ℝ)^3 = (2*((n:ℝ)+1)+1)^3 := by exact_mod_cast eq
      nlinarith
    have s : (∑ v ∈ U, (L v)⁻¹^2) ≤ 26 := by
      calc
        _ ≤ ∑ _v ∈ U, ((n:ℝ)+1)⁻¹^2 := by
          refine sum_le_sum fun v hv => pow_le_pow_left₀ (inv_nonneg.mpr (ls v))
            (by simpa only [one_div] using one_div_le_one_div_of_le (by positivity) (outside n v (mem_sdiff.mp hv).2)) 2
        _ ≤ 26 := by rw [sum_const,nsmul_eq_mul];field_simp;linarith
    have g := sum_sdiff (f:=fun v => (L v)⁻¹^2) (box_step n)
    unfold U at s
    rw [Nat.cast_succ];linarith only [ih,g,s]

def normals (H : ℝ) := (box ⌊H⌋₊).filter fun v => prim v ∧ L v ≤ H
lemma in_normals {v H} (p : prim v) (h : L v ≤ H) : v ∈ normals H := by
  have c := coords v
  have l {j : ℤ} (q : |(j:ℝ)| ≤ L v) : |j| ≤ (⌊H⌋₊:ℤ) := by
    have : j.natAbs ≤ ⌊H⌋₊ := Nat.le_floor (by simpa using q.trans h)
    simpa using (Int.ofNat_le.mpr this)
  exact mem_filter.mpr ⟨boxed.mpr ⟨l c.1,l c.2.1,l c.2.2⟩,p,h⟩
lemma weight_sq {H : ℝ} (h : 0 ≤ H) :
    (∑ v ∈ normals H, (L v)⁻¹^2) ≤ 26*H := by
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
    ((weight_sum _).trans ?_)
  exact mul_le_mul_of_nonneg_left (Nat.floor_le h) (by norm_num)

def pick (u : V) : V := if h : u=0 then 0 else (reduced h).choose
lemma pick_ok {u} (nu : u ≠ 0) : prim (pick u) ∧ D u (pick u) = 0 ∧ L (pick u)^2 ≤ 2*L u ∧
    ∀ v : V, v ≠ 0 → D u v = 0 → L (pick u) ≤ L v := by
  rw [pick,dite_eq_right nu]
  obtain ⟨b,pa,hp,_,_,le,pr,t⟩ := (reduced nu).choose_spec
  have p := oneL (pn pa)
  have q := ls u
  have l : L (reduced nu).choose * L b ≤ 2*L u := by nlinarith
  exact ⟨pa,hp,by nlinarith,t⟩

theorem short_sum (T : Finset V) (R : ℝ) (hr : 1 ≤ R)
    (h : ∀ v ∈ T, prim v ∧ L v ≤ R) :
    (∑ u ∈ T, (L (pick u))⁻¹) ≤ 1664 * R^2 * √R := by
  let H := 2*√R
  have pos : 0 ≤ R := by linarith
  have hr' : H ≤ 2*R := by unfold H;nlinarith [Real.sq_sqrt pos]
  have sh (u) (hu : u ∈ T) : pick u ∈ normals H := by
    obtain ⟨p,_,f,_⟩ := pick_ok (pn (h u hu).1)
    apply in_normals p
    unfold H
    nlinarith [(h u hu).2,Real.sq_sqrt pos,Real.sqrt_nonneg R]
  let nbr := fun v => T.filter fun u => D v u = 0
  have h1 (u) (hu : u ∈ T) : u ∈ nbr (pick u) :=
    mem_filter.mpr ⟨hu,(dsym _ _).trans (pick_ok (pn (h u hu).1)).2.1⟩
  have h2 (v) (hv : v ∈ normals H) : ((nbr v).card:ℝ) ≤ 32*R^2*(L v)⁻¹ := by
    obtain ⟨_,p,le⟩ := mem_filter.mp hv
    exact plane_bound _ p R (le.trans hr') _ (fun u hu =>
      ⟨(h u (mem_filter.mp hu).1).2,(mem_filter.mp hu).2⟩)
  have z := charging T (normals H) pick nbr (fun v => (L v)⁻¹) (32*R^2)
    (fun v _ => inv_nonneg.mpr (ls _)) sh h1 h2
  refine z.trans ((mul_le_mul_of_nonneg_left (weight_sq (H:=H) (by unfold H;positivity))
    (by positivity : 0 ≤ 32*R^2)).trans ?_)
  unfold H;exact le_of_eq (by ring)
end
end Circle605
#print axioms Circle605.short_sum
