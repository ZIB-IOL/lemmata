module

public import Lemmata.TspBounds.TspKit.PrismReadout
public import Lemmata.TspBounds.TspKit.PrismGrid

@[expose] public section

namespace Lemmata.TspBounds

/-! Partition the ordered-word expectation into histogram fibers.
Coverage follows from pairwise disjointness and the checked counts. -/
noncomputable section
namespace Prism.Tensor.Pack
open TspKit Finset Radix
open scoped BigOperators
set_option maxHeartbeats 1300000
abbrev I := Fin 1716
abbrev Index := I × J
abbrev Table := I → Checked

irreducible_def fiber (R : Table) (k : Index) := batch (R k.1).code k.2
def count (R : Table) (k : Index) := number (R k.1) k.2
def exponent (R : Table) (k : Index) (p : Law A) (q : Law C) :=
  DigitWord.mon 8 (R k.1).code p.p * DigitWord.mon 4 (codes k.2) q.p
def weightAt (p : Law A) (q : Law C) (z : Input) :=
  Law.mass (fun _ => p) z.1 * Law.mass (fun _ => q) z.2
def target (z : Input) := 2/15*score (T ∘ z.1) (U ∘ z.2)
def expected (R : Table) (p : Law A) (q : Law C) (f : Index → ℝ) :=
  ∑ k, exponent R k p q * (count R k * f k)
structure Covers (R : Table) : Prop where
  inj : Function.Injective (fun i => (R i).code)
  card : ∑ k, count R k = 32768000

variable {R : Table}
lemma fiber_spec {k z} (hz : z ∈ fiber R k) :
    typeT z = (R k.1).code ∧ typeC z = k.2 := by
  rw [fiber_def,batch,mem_filter] at hz
  exact hz.2

lemma Covers.disjoint (h : Covers R) :
    (↑(univ : Finset Index) : Set Index).PairwiseDisjoint (fiber R) := by
  apply pairwiseDisjoint_iff.mpr
  intro a _ b _ hab
  obtain ⟨z,hz⟩ := hab
  rw [mem_inter] at hz
  have ha := fiber_spec hz.1
  have hb := fiber_spec hz.2
  exact Prod.ext (h.inj (ha.1.symm.trans hb.1)) (ha.2.symm.trans hb.2)

lemma Covers.sum {M : Type} [AddCommMonoid M] (h : Covers R) (F : Input → M) :
    ∑ z, F z = ∑ k, ∑ z ∈ fiber R k, F z := by
  have he : (univ.biUnion (fiber R)) = univ := by
    refine eq_univ_of_card _ ?_
    rw [card_biUnion h.disjoint,input_card,← h.card]
    simp only [fiber_def,← number_eq,count]
  exact (congrArg (fun s : Finset Input => ∑ z ∈ s, F z) he.symm).trans (sum_biUnion h.disjoint)

lemma exponent_nn (k p q) : 0 ≤ exponent R k p q :=
  mul_nonneg (DigitWord.mon_nn (Law.nn _) _ _) (DigitWord.mon_nn (Law.nn _) _ _)

lemma on_fiber (p q) {k z} (hz : z ∈ fiber R k) :
    weightAt p q z = exponent R k p q := by
  have ht := (fiber_spec hz).1
  have hc := (fiber_spec hz).2
  rw [exponent,← ht,← hc,typeT,typeC,rimIndex_code,
    DigitWord.mon_eq (by decide : 6 < 8),DigitWord.mon_eq (by decide : 3 < 4)]
  rfl

lemma Covers.average (h : Covers R) (p q) (F : Input → ℝ) :
    (∑ z, weightAt p q z * F z) =
    ∑ k, exponent R k p q * ∑ z ∈ fiber R k, F z := by
  rw [h.sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro z hz
  rw [on_fiber (R := R) (k := k) (z := z) p q hz]

lemma Covers.constant (h : Covers R) (p q) (c : ℝ) :
    expected R p q (fun _ => c) = c := by
  have he := h.average p q (fun _ => c)
  simp only [sum_const,nsmul_eq_mul,fiber_def,← number_eq] at he
  refine he.symm.trans ?_
  simp only [weightAt,Fintype.sum_prod_type,← sum_mul,← mul_sum,Law.mass_total,one_mul]

lemma identity (p q) :
    2/15 * polynomial T U p q = ∑ z, weightAt p q z * target z := by
  rw [polynomial,Fintype.sum_prod_type]
  simp only [Law.iid,Law.eval,mul_sum,weightAt,target]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

end Prism.Tensor.Pack
