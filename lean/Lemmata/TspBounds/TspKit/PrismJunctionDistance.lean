module

public import Lemmata.TspBounds.TspKit.PrismJunctionGrid
public import Lemmata.TspBounds.TspKit.HistogramDual

@[expose] public section

namespace Lemmata.TspBounds

/-! Comparing the two independent draws with the ideal incoming marks
costs at most eight times the empirical L¹ distance. -/
noncomputable section
namespace Prism.Strata
open TspKit Finset TspCount
open scoped BigOperators
set_option maxHeartbeats 1300000
namespace Link
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

def eval (x y : Bool → Grid) := loss (read (x false)) (read (x true))
  (read (y false)) (read (y true))

lemma eval_abs (x y) : |eval x y| ≤ 2 :=
  abs_loss (read_abs _) (read_abs _) (read_abs _) (read_abs _)

omit [Nonempty I] in
lemma eval_cost (m : I → Grid) :
    (𝔼 x : Bool → I, 𝔼 y : Bool → I, eval (m ∘ x) (m ∘ y)) = cost (read ∘ m) := by
  let f (z : I × I) (w : I × I) := eval (m ∘ stitch z) (m ∘ stitch w)
  have he (x : Bool → I) :
      (𝔼 y : Bool → I, eval (m ∘ x) (m ∘ y)) = 𝔼 w, eval (m ∘ x) (m ∘ stitch w) :=
    Fintype.expect_equiv stitch.symm _ _ fun y => by rw [Equiv.apply_symm_apply]
  simp_rw [he]
  refine Eq.trans (Fintype.expect_equiv stitch.symm _ (fun z => 𝔼 w, f z w)
    (fun x => by simp only [f,Equiv.apply_symm_apply])) ?_
  simp only [mean_pair,f]
  rfl

lemma cost_compare (x : I → Grid) (y : J → Grid) :
    cost (read ∘ x) ≤ cost (read ∘ y) + 8*Histogram.distance x y := by
  let F (z : (Grid × Grid) × (Grid × Grid)) :=
    loss (read z.1.1) (read z.1.2) (read z.2.1) (read z.2.2)
  have he := (Histogram.controls 2 x y).prod.prod F (fun z =>
    abs_loss (read_abs _) (read_abs _) (read_abs _) (read_abs _))
  simp only [mean_pair,F,Prod.map_apply] at he
  rw [show (2:ℝ)*(2*(2*Histogram.distance x y)) = 8*Histogram.distance x y by ring] at he
  exact he

end Link

namespace Plan
open Link
variable {L : Type} [Fintype L] [Nonempty L] {p : Plan} {w : L → Scalar.Label}

def reference (p : Plan) (w : L → Scalar.Label) (v : Scalar.Label) : Source L → Grid :=
  bin ∘ p.incoming w v

lemma Ready.rounded (hp : p.Ready w) (v) : Link.cost (Link.read ∘ p.reference w v) ≤ p.junction v := by
  have he (i) : (Link.read ∘ p.reference w v) (turn i) = -(Link.read ∘ p.reference w v) i := by
    change Link.round (p.incoming w v (turn i)) = -Link.round (p.incoming w v i)
    rw [incoming_neg,round_neg]
  have hh (i) : |(Link.read ∘ p.reference w v) i| ≤ |p.incoming w v i| :=
    (grid _ (p.incoming_abs _ _ _)).1
  have hu := ideal_loss (m := Link.read ∘ p.reference w v) (fun _ => read_abs _) turn he
  have hb (i) := pow_le_pow_left₀ (abs_nonneg _) (hh i) 2
  simp only [sq_abs] at hb
  have ht := expect_le_expect (s := univ) (fun i _ => hb i)
  rw [hp.incoming_sq] at ht
  exact hu.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (expect_nonneg fun _ _ => sq_nonneg _) ht 2) (by norm_num))

end Plan
end Prism.Strata
