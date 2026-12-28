import Slices
namespace Circle605
open Real Finset Radial605 Filter Topology intervalIntegral
open scoped Classical
noncomputable section

def filled (u : V) (r : ℝ) := insert (0:V) (locus (fun _ => 1) r u)
lemma in_fill {u x : V} {r : ℝ} (p : 0 ≤ r) :
    x ∈ filled u r ↔ D u x = 0 ∧ L x ≤ r := by
  rw [filled,mem_insert,mem_locus,mul_one]
  by_cases h : x = 0
  · subst x; simp [D,L,p]
  · simp [h]
lemma filled_size (u : V) (r : ℝ) :
    ((filled u r).card:ℝ) = ((locus (fun _ => 1) r u).card:ℝ)+1 := by
  rw [filled,card_insert_of_notMem (by simp [mem_locus])]
  push_cast;rfl
lemma iv_iff {t : ℝ} {k : ℤ} : k ∈ interval t ↔ |(k:ℝ)| ≤ t := by
  refine ⟨fun h => ?_,int_mem⟩
  have v : |k| ≤ ⌊t⌋ := abs_le.mpr (mem_Icc.mp h)
  simpa using Int.le_floor.mp v
lemma iv_size {t : ℝ} (p : 0 ≤ t) : ((interval t).card:ℝ) ≤ 2*t+1 := by
  have h := Int.floor_nonneg.mpr p
  rw [interval,Int.card_Icc,← Int.cast_natCast (R:=ℝ),Int.toNat_of_nonneg (by omega)]
  push_cast;linarith [Int.floor_le t]
def segment (c t : ℝ) := Icc ⌈c-t⌉ ⌊c+t⌋
lemma seg_err (c t : ℝ) (p : 0 ≤ t) :
    |((segment c t).card:ℝ)-2*t| ≤ 1 := by
  have a := Int.ceil_lt_add_one (c-t)
  have b := Int.lt_floor_add_one (c+t)
  have nn : ⌈c-t⌉ ≤ ⌊c+t⌋ + 1 := by
    apply Int.ceil_le.mpr;push_cast;linarith
  rw [segment,Int.card_Icc,← Int.cast_natCast (R:=ℝ),Int.toNat_of_nonneg (by omega)]
  push_cast;rw [abs_le];constructor <;> linarith [Int.le_ceil (c-t),Int.floor_le (c+t)]

def centre (a b : V) (j : ℤ) : ℝ := -((j:ℝ)*D a b)/(L a)^2

lemma coord_sq {a b u : V} (ab : X a b = u) (ap : 0 < L a) (i j : ℤ) :
    L (mix a b i j)^2 = (L a * ((i:ℝ) - centre a b j))^2 +
      (L u/L a * (j:ℝ))^2 := by
  have form : L (mix a b i j)^2 = (i:ℝ)^2*L a^2+2*i*j*D a b+(j:ℝ)^2*L b^2 := by
    rw [l2,l2,l2];simp only [D,mix];push_cast;ring
  have g : L a^2*L b^2 = L u^2+(D a b:ℝ)^2 := by
    rw [l2,l2,l2,← ab];exact_mod_cast gram a b
  rw [form]
  unfold centre
  field_simp
  linear_combination (j:ℝ)^2*g

lemma row_test {a b u : V} (ab : X a b = u) (ap : 0 < L a) (up : 0 < L u)
    {R : ℝ} (rp : 0 ≤ R) (i j : ℤ) :
    L (mix a b i j) ≤ R ↔ j ∈ interval (R/(L u/L a)) ∧
    i ∈ segment (centre a b j) (chord R (L u/L a) j / L a) := by
  have hp := div_pos up ap
  rw [← sq_le_sq₀ (ls _) rp,coord_sq ab ap,iv_iff,le_div_iff₀ hp,mul_comm |(j:ℝ)|,
    ← abs_of_pos hp,← abs_mul]
  rw [abs_of_pos hp,segment,mem_Icc,Int.ceil_le,Int.le_floor]
  rw [show (centre a b j - chord R (L u/L a) j/L a ≤ i ∧
    (i:ℝ) ≤ centre a b j + chord R (L u/L a) j/L a) ↔
    |(i:ℝ)-centre a b j| ≤ chord R (L u/L a) j/L a by rw [abs_le]; constructor <;> rintro ⟨x,y⟩ <;> constructor <;> linarith]
  rw [le_div_iff₀ ap,mul_comm |(i:ℝ)-centre a b j| (L a),← abs_of_pos ap,← abs_mul,abs_of_pos ap]
  rw [← sq_le_sq₀ (abs_nonneg _) rp,sq_abs]
  constructor
  · intro h
    have k := (le_add_of_nonneg_left (sq_nonneg _)).trans h
    refine ⟨k,Real.le_sqrt_of_sq_le ?_⟩
    rw [sq_abs];linarith
  · rintro ⟨k,h⟩
    have z := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,chord,Real.sq_sqrt (sub_nonneg.mpr k)] at z
    linarith
end
end Circle605
