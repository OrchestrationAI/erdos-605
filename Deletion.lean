import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Radial605
open Finset
open scoped Classical
noncomputable section
abbrev Point := ℝ × ℝ × ℝ
def dot (a b : Point) := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2
def cross (a b : Point) : Point :=
  (a.2.1*b.2.2-a.2.2*b.2.1, a.2.2*b.1-a.1*b.2.2, a.1*b.2.1-a.2.1*b.1)
theorem parallel {a b x : Point} (ha : dot a x = 0) (hb : dot b x = 0) :
    cross (cross a b) x = 0 := by
  simp only [dot] at *
  apply Prod.ext
  · change (a.2.2*b.1-a.1*b.2.2)*x.2.2-(a.1*b.2.1-a.2.1*b.1)*x.2.1 = 0
    linear_combination b.1 * ha - a.1 * hb
  apply Prod.ext
  · simp [cross]; linear_combination b.2.1 * ha - a.2.1 * hb
  · simp [cross]; linear_combination b.2.2 * ha - a.2.2 * hb

lemma gram {w x y : Point} (hx : cross w x = 0) : dot w w * dot x y = dot w x * dot w y := by
  have d : dot (cross w x) (cross w y) = 0 := by rw [hx]; simp [dot]
  simp only [dot,cross] at *
  linear_combination d

theorem antipodes {a b x y : Point} (h : dot (cross a b) (cross a b) ≠ 0)
    (xx : dot x x = 1) (yy : dot y y = 1)
    (ax : dot a x = 0) (bx : dot b x = 0) (ay : dot a y = 0) (by' : dot b y = 0) :
    x = y ∨ x = -y := by
  have H := parallel ax bx
  have r := gram (y := x) H
  have t := gram (y := y) (parallel ay by')
  have u := gram (y := y) H
  rw [xx,mul_one] at r
  rw [yy,mul_one] at t
  have sq : dot x y ^ 2 = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h)
    rw [← mul_pow, u, mul_pow,mul_one,pow_two (dot (cross a b) x),pow_two (dot (cross a b) y),← r,← t,pow_two]
  rw [sq_eq_one_iff] at sq
  simp only [dot] at xx yy sq
  rcases sq with eq|eq
  · left
    have z : (x.1-y.1)^2 + (x.2.1-y.2.1)^2 + (x.2.2-y.2.2)^2 = 0 := by linarith
    have a1 := sq_nonneg (x.1-y.1)
    have a2 := sq_nonneg (x.2.1-y.2.1)
    have a3 := sq_nonneg (x.2.2-y.2.2)
    have q (j k : ℝ) (e : (j-k)^2 = 0) : j = k := sub_eq_zero.mp (sq_eq_zero_iff.mp e)
    exact Prod.ext (q _ _ (by linarith)) (Prod.ext (q _ _ (by linarith)) (q _ _ (by linarith)))
  · right
    have z : (x.1+y.1)^2 + (x.2.1+y.2.1)^2 + (x.2.2+y.2.2)^2 = 0 := by linarith
    have a1 := sq_nonneg (x.1+y.1)
    have a2 := sq_nonneg (x.2.1+y.2.1)
    have a3 := sq_nonneg (x.2.2+y.2.2)
    have q (j k : ℝ) (e : (j+k)^2 = 0) : j = -k := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp e)
    exact Prod.ext (q _ _ (by linarith)) (Prod.ext (q _ _ (by linarith)) (q _ _ (by linarith)))

theorem deletion (S B : Finset Point) (u : Point)
    (unit : ∀ x ∈ S, dot x x = 1) (circle : ∀ x ∈ S, dot u x = 0)
    (distinct : ∀ v ∈ B, dot (cross u v) (cross u v) ≠ 0) :
    S.card ≤ (S.filter fun x => ∀ v ∈ B, dot v x ≠ 0).card + 2 * B.card := by
  induction B using Finset.induction_on generalizing S with
  | empty => simp
  | @insert v B hv ih =>
    let A := S.filter fun x => dot v x ≠ 0
    have old : ∀ x ∈ A, x ∈ S := fun _ h => (mem_filter.mp h).1
    have h := ih A (fun x h => unit _ (old x h)) (fun x h => circle _ (old x h))
      (fun t ht => distinct t (mem_insert_of_mem ht))
    have bound : (S \ A).card ≤ 2 := by
      by_cases H : (S \ A).Nonempty
      · obtain ⟨y,hy⟩ := H
        have aux (x) (hx : x ∈ S \ A) : x ∈ S ∧ dot v x = 0 := by
          obtain ⟨m,n⟩ := mem_sdiff.mp hx
          exact ⟨m,by simpa [A,m] using n⟩
        have sub : S \ A ⊆ ({y,-y} : Finset Point) := by
          intro x hx
          obtain ⟨m,e⟩ := aux x hx
          obtain ⟨n,f⟩ := aux y hy
          simp only [mem_insert,mem_singleton]
          exact antipodes (distinct v (mem_insert_self _ _)) (unit x m) (unit y n)
            (circle x m) e (circle y n) f
        exact (card_le_card sub).trans (by simpa using (card_insert_le y ({-y} : Finset Point)))
      · simp [not_nonempty_iff_eq_empty.mp H]
    have sz := card_sdiff_add_card_eq_card (show A ⊆ S from fun _ h => old _ h)
    have eq : (S.filter fun x => ∀ t ∈ insert v B, dot t x ≠ 0) =
        (A.filter fun x => ∀ t ∈ B, dot t x ≠ 0) := by
      ext; simp [A,and_assoc]
    rw [eq,card_insert_of_notMem hv]; omega
end
end Radial605
#print axioms Radial605.deletion
