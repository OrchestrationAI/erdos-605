import RowDisk
namespace Circle605
open Real Finset Radial605 Filter Topology intervalIntegral
open scoped Classical
noncomputable section

lemma row_enum {u a b z : V} (hz : D u z = 1) (ab : X a b = u)
    (ua : D u a = 0) (ub : D u b = 0) (ap : 0 < L a) (up : 0 < L u)
    {R : ℝ} (rp : 0 ≤ R) :
    ((filled u R).card:ℝ) = ∑ j ∈ interval (R/(L u/L a)),
       ((segment (centre a b j) (chord R (L u/L a) j / L a)).card:ℝ) := by
  have maps : Set.MapsTo (D (X z a)) ↑(filled u R) ↑(interval (R/(L u/L a))) := by
    intro x hx
    obtain ⟨d,l⟩ := (in_fill rp).mp hx
    rw [← expand ab hz d] at l
    exact ((row_test ab ap up rp _ _).mp l).1
  rw [card_eq_sum_card_fiberwise maps,Nat.cast_sum]
  refine sum_congr rfl fun j hj => ?_
  congr 1
  symm
  apply card_bij (fun i _ => mix a b i j)
  · intro i hi
    exact mem_filter.mpr ⟨(in_fill rp).mpr ⟨by rw [dm,ua,ub];ring,
      (row_test ab ap up rp i j).mpr ⟨hj,hi⟩⟩,(mixed_coords hz ab i j).2⟩
  · intro i _ k _ eq
    rw [← (mixed_coords hz ab i j).1,eq,(mixed_coords hz ab k j).1]
  · intro x hx
    obtain ⟨m,eq⟩ := mem_filter.mp hx
    obtain ⟨d,l⟩ := (in_fill rp).mp m
    have ex := expand ab hz d
    rw [eq] at ex
    rw [← ex] at l
    exact ⟨_,((row_test ab ap up rp _ _).mp l).2,ex⟩

lemma filled_disk {u : V} (pu : prim u) {R : ℝ} (rp : 0 ≤ R) :
    |((filled u R).card:ℝ) - (π/L u)*R^2| ≤ 6*R/L (pick u)+1 := by
  let a := pick u
  obtain ⟨pa,ua,red,_⟩ := pick_ok (pn pu)
  obtain ⟨b,ub,ab,_⟩ := basis pa ua
  have ap : 0 < L a := lp (pn pa)
  have up := lp (pn pu)
  obtain ⟨z,hz⟩ := pu
  let h := L u/L a
  have hp : 0 < h := div_pos up ap
  let J := interval (R/h)
  have eq := row_enum hz ab ua ub ap up rp
  let y := ∑ j ∈ J, chord R h j
  have err : |((filled u R).card:ℝ) - (2/L a)*y| ≤ (J.card:ℝ) := by
    rw [eq,show y = ∑ j ∈ J, chord R h j from rfl,mul_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ J, (1:ℝ) := by
        refine sum_le_sum fun j _ => ?_
        rw [show (2/L a)*chord R h j = 2*(chord R h j/L a) by ring]
        exact seg_err _ _ (div_nonneg (sqrt_nonneg _) ap.le)
      _ = _ := by simp
  have ct : (J.card:ℝ) ≤ 4*R/L a+1 := by
    refine (iv_size (div_nonneg rp hp.le)).trans ?_
    unfold h;gcongr
    field_simp
    change L a ^ 2 ≤ 2 * L u at red
    nlinarith [mul_le_mul_of_nonneg_left red rp]
  have v : |y-π*R^2/(2*h)| ≤ R := by
    rcases rp.eq_or_lt with rfl|p
    · simp [y,J,interval,chord]
    exact chord_sum p hp
  have w := mul_le_mul_of_nonneg_left v (show 0 ≤ 2/L a by positivity)
  rw [← abs_of_pos (show 0 < 2/L a by positivity),← abs_mul,abs_of_pos (show 0 < 2/L a by positivity),
    mul_sub, show 2/L a*(π*R^2/(2*h)) = π/L u*R^2 by unfold h;field_simp] at w
  change |((filled u R).card:ℝ) - (π/L u)*R^2| ≤ 6*R/L a+1
  have s := abs_sub_le ((filled u R).card:ℝ) (2/L a*y) (π/L u*R^2)
  simp only [div_eq_mul_inv] at s err ct w ⊢
  linarith only [s,err,ct,w]

theorem disk_discrepancy (u : V) (pu : prim u) (r : ℝ) (pr : L (pick u) ≤ r) :
    |((locus (fun _ => 1) r u).card:ℝ) - π/L u*r^2| ≤ 8*r/L (pick u) := by
  have p := lp (pn (pick_ok (pn pu)).1)
  have b := filled_disk pu (p.le.trans pr)
  rw [filled_size,abs_le] at b
  have e : 1 ≤ r / L (pick u) := (le_div_iff₀ p).mpr (by simpa using pr)
  simp only [div_eq_mul_inv] at b e ⊢
  rw [abs_le];constructor <;> linarith
end
end Circle605
#print axioms Circle605.disk_discrepancy
