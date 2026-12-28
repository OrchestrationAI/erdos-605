import IntegralPlane
namespace Circle605
open Finset
open scoped Classical
noncomputable section

def rect (A B : ℕ) := Icc 1 A ×ˢ Icc 1 B
def good (A B : ℕ) := (rect A B).filter fun t => Nat.Coprime t.1 t.2
lemma rc (A B : ℕ) : #(rect A B) = A*B := by simp [rect,Nat.card_Icc]

lemma oneStep (A B i : ℕ) :
    ((A/(i+2):ℕ):ℝ) * ((B/(i+2):ℕ):ℝ) ≤
    (A:ℝ) * B * (2/(2*i+3:ℝ) - 2/(2*i+5:ℝ)) := by
  have h : ((A/(i+2):ℕ):ℝ) * (i+2:ℝ) ≤ A := by exact_mod_cast Nat.div_mul_le_self A (i+2)
  have g : ((B/(i+2):ℕ):ℝ) * (i+2:ℝ) ≤ B := by exact_mod_cast Nat.div_mul_le_self B (i+2)
  have u := mul_le_mul h g (by positivity) (by positivity)
  field_simp
  linarith only [u, show 0 ≤ ((A/(i+2):ℕ):ℝ) * ((B/(i+2):ℕ):ℝ) by positivity]

lemma telescoping (A B n : ℕ) :
    (∑ i ∈ range n, ((A/(i+2):ℕ):ℝ) * ((B/(i+2):ℕ):ℝ)) ≤
      (A:ℝ)*B*(2/3 - 2/(2*n+3:ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ,show 2*((n:ℝ)+1)+3=2*n+5 by ring]
    linarith only [ih,oneStep A B n]

theorem coprime_count (A B : ℕ) : A*B ≤ 3 * #(good A B) := by
  let bad := (rect A B).filter fun t => ¬ Nat.Coprime t.1 t.2
  let S := fun i => (rect (A/(i+2)) (B/(i+2))).image
    (fun t => ((i+2)*t.1,(i+2)*t.2))
  have sub : bad ⊆ (range A).biUnion S := by
    intro t ht
    obtain ⟨h,hc⟩ := mem_filter.mp ht
    obtain ⟨a,b⟩ := mem_product.mp h
    obtain ⟨pa,ma⟩ := mem_Icc.mp a
    obtain ⟨pb,mb⟩ := mem_Icc.mp b
    let d := Nat.gcd t.1 t.2
    have pos : 0 < d := Nat.gcd_pos_of_pos_left _ pa
    have big : d ≠ 1 := hc
    obtain ⟨x,hx⟩ : d ∣ t.1 := Nat.gcd_dvd_left _ _
    obtain ⟨y,hy⟩ : d ∣ t.2 := Nat.gcd_dvd_right _ _
    have dl := Nat.le_of_dvd pa (show d ∣ t.1 from ⟨_,hx⟩)
    refine mem_biUnion.mpr ⟨d-2,mem_range.mpr (by omega),?_⟩
    unfold S
    rw [show d-2+2=d by omega]
    refine mem_image.mpr ⟨(x,y),mem_product.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,mem_Icc.mpr ⟨?_,?_⟩⟩,
      Prod.ext hx.symm hy.symm⟩
    · change 1 ≤ x; by_contra! bad; rw [show x=0 by omega,mul_zero] at hx;omega
    · exact (Nat.le_div_iff_mul_le pos).mpr (by dsimp;rw [mul_comm,← hx];exact ma)
    · change 1 ≤ y; by_contra! bad; rw [show y=0 by omega,mul_zero] at hy;omega
    · exact (Nat.le_div_iff_mul_le pos).mpr (by dsimp;rw [mul_comm,← hy];exact mb)
  have q : #bad ≤ ∑ i ∈ range A, A/(i+2)*(B/(i+2)) := by
    refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun i _ => ?_))
    exact card_image_le.trans (rc ..).le
  have eq : #(good A B) + #bad = A*B :=
    (card_filter_add_card_filter_not (s:=rect A B) (fun t => Nat.Coprime t.1 t.2)).trans (rc A B)
  have t := telescoping A B A
  have nn : 0 ≤ (A:ℝ)*B*(2/(2*A+3:ℝ)) := by positivity
  have qq : (#bad:ℝ) ≤ ∑ i ∈ range A, ((A/(i+2):ℕ):ℝ) * ((B/(i+2):ℕ):ℝ) := by exact_mod_cast q
  have g : 3 * #bad ≤ 2*(A*B) := by
    exact_mod_cast (show 3*(#bad:ℝ) ≤ 2*((A:ℝ)*B) by linarith only [qq,t,nn])
  omega
end
end Circle605
#print axioms Circle605.coprime_count
