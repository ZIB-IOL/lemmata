module

public import Lemmata.TspBounds.TspKit.PrismMarkField

@[expose] public section

namespace Lemmata.TspBounds

/-! A finite sign test reads one rounded mark at a time. Summing
over the six positions commutes with conditioning on the list name. -/
noncomputable section
namespace Prism.Strata
open TspKit Finset TspCount Real
open Typical (Arc Switch Row Route Twists)
open Weave (Name name_card)
open Link (Grid bin Marks)
open Histogram (testSign)
open scoped BigOperators Classical
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {l n : ℕ}

abbrev Palette := Grid → Bool
abbrev Painted (l : ℕ) := Kind l × Palette
def color (c : Palette) (x : ℝ) := testSign c (bin x)
def paint (z : Kinds l n) (c : Name n → Palette) : Data (Painted l) n :=
  fun i => (z i,c i)

namespace Plan
variable (p : Plan)
def survey : Question (Painted l) := fun a b d =>
  ∑ i, color (a i).2 (p.mark i (Scalar.label ∘ Prod.fst ∘ a) (Scalar.label ∘ Prod.fst ∘ b) d)

lemma survey_abs (a : Core (Painted l)) (b d) : |p.survey a b d| ≤ 6 := by
  have he (c x) : |color c x| ≤ 1 := by unfold color testSign;split <;> norm_num
  exact (abs_sum_le_sum_abs _ univ).trans ((sum_le_sum (s := univ) (fun _ _ => he _ _)).trans
    (by norm_num))

lemma real_count (D : Draw l n) (y) (z : Kinds l n) (c : Name n → Palette) :
    (∑ i, ∑ j : Arc (5*l), color (c i) (p.field D y z (i,j))) =
      Test.debit p.survey D y (paint z c) + 2*l*(∑ i, color (c i) 0) := by
  have he := p.distribute_marks D y z (fun i => color (c i.1))
  rw [Fintype.sum_prod_type] at he
  simp only [outer_name,inner_name,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat,← mul_sum] at he
  exact he

variable [NeZero n]
lemma ideal_count (z : Kinds l n) (c : Name n → Palette) :
    10*l * (∑ i, 𝔼 q, color (c i) (p.incoming (Scalar.label ∘ z) (Scalar.label (z i)) q)) =
      4*l*n*Test.center p.survey (paint z c) + 2*l*(∑ i, color (c i) 0) := by
  let w := Scalar.label ∘ z
  let F (i : Fin 6) (j : Name n) (a : Core (Name n)) := 𝔼 b : Rim (Name n), 𝔼 d,
    color (c j) (p.mark i (w ∘ a) (w ∘ b) d)
  let G (j : Name n) (i : Fin 6) :=
    𝔼 a : Core (Name n), 𝔼 b : Rim (Name n), 𝔼 d,
      color (c j) (p.mark i (pin w (w j) i a) (w ∘ b) d)
  have he (i) : (𝔼 a, F i (a i) a) = 𝔼 j, G j i := by
    rw [resample i (F i)]
    simp only [F,G,pin_eq]
  have hc : Test.center p.survey (paint z c) = ∑ i, 𝔼 j, G j i := by
    simp only [Test.center,survey,expect_sum_comm]
    exact sum_congr rfl fun i _ => he i
  have hh : Test.center p.survey (paint z c) = 6 * (𝔼 j, 𝔼 i, G j i) := by
    rw [hc,← expect_sum_comm,mul_expect]
    refine expect_congr rfl fun j _ => ?_
    rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
    push_cast;ring
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hx (j) : (𝔼 q, color (c j) (p.incoming w (w j) q)) =
      0.2 * color (c j) 0 + 0.8 * (𝔼 i, G j i) := p.incoming_mean w (w j) (color (c j))
  change 10*l * (∑ i, 𝔼 q, color (c i) (p.incoming w (w i) q)) = _
  rw [hh,Fintype.expect_eq_sum_div_card (ι := Name n),name_card]
  simp only [hx,sum_add_distrib,← mul_sum,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring



def shades (z : Kinds l n) (m : Marks (5*l) n) (i : Name n) : Palette :=
  Histogram.witness (Link.marked m i) (p.reference (Scalar.label ∘ z) (Scalar.label (z i)))

variable [NeZero l]
theorem distance_eq (D : Draw l n) (y) (z : Kinds l n) :
    10*(l:ℝ) * Link.diff p (Scalar.label ∘ z) (p.field D y z) =
      let c := p.shades z (p.field D y z)
      Test.debit p.survey D y (paint z c) - 4*l*n*Test.center p.survey (paint z c) := by
  let m := p.field D y z
  let w := Scalar.label ∘ z
  let c := p.shades z m
  have he (i) : 10*(l:ℝ)*Histogram.distance (Link.marked m i) (p.reference w (w i)) =
      (∑ j, color (c i) (m (i,j))) - 10*(l:ℝ)*(𝔼 q, color (c i) (p.incoming w (w i) q)) := by
    rw [← Histogram.duality,mul_sub]
    congr 1
    rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,Nat.cast_mul,Nat.cast_mul,
       Nat.cast_ofNat,Nat.cast_ofNat]
    have hl := Nat.cast_ne_zero (R := ℝ) |>.mpr (NeZero.ne l)
    change 10*(l:ℝ)*((∑ j, color (c i) (m (i,j)))/(2*(5*l))) = _
    field_simp
    ring
  change 10*(l:ℝ) * (∑ i, Histogram.distance (Link.marked m i) (p.reference w (w i))) =
      Test.debit p.survey D y (paint z c) - 4*l*n*Test.center p.survey (paint z c)
  rw [mul_sum]
  simp only [he,sum_sub_distrib,← mul_sum]
  have hr := p.real_count D y z c
  have hi := p.ideal_count z c
  unfold m w
  simp only [Function.comp_apply]
  linarith only [hr,hi]

end Plan
end Prism.Strata
