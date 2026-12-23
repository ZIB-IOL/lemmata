module

public import Lemmata.TspBounds.TspKit.HistogramPairs
public import Lemmata.TspBounds.TspKit.PrismRouteBatch
public import Lemmata.TspBounds.TspKit.PrismShortTangent

@[expose] public section

namespace Lemmata.TspBounds

/-! A local test on two pins in each of two permuted pools. The shuffle
inequality is uniform in the test and in the nonidentical input weights. -/
noncomputable section
namespace Prism.Strata.Short
open TspKit Finset TspCount Real Histogram
open Typical (Arc Inner index)
open scoped BigOperators
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {k : ℕ} {A : Type}

abbrev Four (A : Type) := (A × A) × A × A

def block (v : Arc k → A) (i : Fin k) := (v (index k (i,false)),v (index k (i,true)))
def together (v w : Arc k → A) (i : Fin k) := (block v i,block w i)
def blocks (k : ℕ) (A : Type) : (Arc k → A) ≃ (Fin k → A × A) :=
  ((Equiv.arrowCongr (index k).symm (Equiv.refl A)).trans (Equiv.curry _ _ _)).trans
    (Equiv.piCongrRight fun _ => stitch.symm)
def bundle (k : ℕ) (A : Type) :
    (Arc k → A) × (Arc k → A) ≃ (Fin k → Four A) :=
  (Equiv.prodCongr (blocks k A) (blocks k A)).trans
    (Equiv.arrowProdEquivProdArrow _ _ _).symm
def all (F : Four A → ℝ) (v w : Arc k → A) := ∏ i, F (together v w i)
def single [Fintype A] (F : Four A → ℝ) (a b c d : A → ℝ) :=
  ∑ z : Four A, F z * (a z.1.1*b z.1.2) * (c z.2.1*d z.2.2)
def side (K : Arc k → A → ℝ) (i : Fin k) (t : Bool) := K (index k (i,t))

lemma sequence_eq (K : Arc k → A → ℝ) (v : Arc k → A) :
    sequence K v = ∏ i, side K i false (block v i).1 * side K i true (block v i).2 := by
  rw [Histogram.sequence,← Equiv.prod_comp (index k),Fintype.prod_prod_type]
  exact prod_congr rfl fun i _ => by rw [Fintype.prod_bool,mul_comm];rfl

variable [Fintype A]

lemma twice_blocks (K L : Arc k → A → ℝ) (F : Four A → ℝ) :
    twice (all F) K L =
      ∏ i, single F (side K i false) (side K i true) (side L i false) (side L i true) := by
  let f (i : Fin k) (z : Four A) :=
    F z * (side K i false z.1.1*side K i true z.1.2) *
      (side L i false z.2.1*side L i true z.2.2)
  change _ = ∏ i, ∑ z, f i z
  rw [Fintype.prod_sum f,← Equiv.sum_comp (bundle k A),Fintype.sum_prod_type,twice]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  rw [sequence_eq,sequence_eq,all,← prod_mul_distrib,← prod_mul_distrib]
  rfl

theorem two_pools [NeZero k] [DecidableEq A] {F : Four A → ℝ}
    {K L : Arc k → A → ℝ} (hk : ∀ i a, 0 ≤ K i a) (hl : ∀ i a, 0 ≤ L i a)
    (hf : ∀ z, 0 ≤ F z) :
    (𝔼 σ : Inner k, ∏ i, single F
      (side (K ∘ σ false) i false) (side (K ∘ σ false) i true)
      (side (L ∘ σ true) i false) (side (L ∘ σ true) i true)) ≤
      (((2*(k:ℝ)+1)^Fintype.card A)^2) *
        (single F (Histogram.column K) (Histogram.column K) (Histogram.column L) (Histogram.column L))^k := by
  have he := random_pair hk hl (F := all F) (fun _ _ => prod_nonneg fun _ _ => hf _)
  simp only [twice_blocks,side,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,prod_const,card_univ] at he
  rw [Fintype.expect_equiv stitch.symm _ (fun σ : Equiv.Perm (Arc k) × Equiv.Perm (Arc k) =>
      twice (all F) (K ∘ σ.1) (L ∘ σ.2)) (fun σ => by rw [twice_blocks];rfl),mean_pair]
  simp only [twice_blocks,side]
  exact he

end Prism.Strata.Short
