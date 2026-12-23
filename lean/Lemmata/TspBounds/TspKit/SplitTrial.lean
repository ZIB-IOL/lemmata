module

public import Lemmata.TspBounds.TspKit.Replacement
public import Lemmata.TspBounds.Common.Chain

@[expose] public section

namespace Lemmata.TspBounds

/-! A packet can have two classes of positions, each filled by its
own shuffle. A product statistic on the packets costs one histogram
factor per class compared to sampling with replacement. -/
noncomputable section
namespace TspKit.Histogram
open Finset TspCount
open scoped BigOperators
set_option synthInstance.maxSize 4096
variable {I A B J L V : Type} [DecidableEq I] [Fintype I] [DecidableEq A] [Fintype A]
  [DecidableEq B] [Fintype B] [DecidableEq J] [Fintype J] [DecidableEq L] [Fintype L]
  [DecidableEq V] [Fintype V]

def across (F : (A → V) → (B → V) → ℝ) (x : I × A → V) (y : I × B → V) :=
  ∏ i : I, F (fun a => x (i,a)) (fun b => y (i,b))

def extra (I A B V : Type) [Fintype I] [Fintype A] [Fintype B] [Fintype V] :=
  ((Fintype.card (I × A):ℝ)+1)^Fintype.card V *
  ((Fintype.card (I × B):ℝ)+1)^Fintype.card V

omit [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq V] [Fintype V]
  [Fintype A] [Fintype B] in
lemma across_nn (F : (A → V) → (B → V) → ℝ) (hp : ∀ a b, 0 ≤ F a b)
    (x : I × A → V) (y : I × B → V) : 0 ≤ across F x y :=
  prod_nonneg fun _ _ => hp _ _

omit [DecidableEq J] [DecidableEq L] [DecidableEq V] [Fintype V] in
lemma joint (F : (A → V) → (B → V) → ℝ) (w : J → V) (v : L → V) (I : Type)
    [DecidableEq I] [Fintype I] :
    (𝔼 x : I × A → J, 𝔼 y : I × B → L, across F (w ∘ x) (v ∘ y)) =
    (𝔼 a : A → J, 𝔼 b : B → L, F (w ∘ a) (v ∘ b))^Fintype.card I := by
  let g (z : (A → J) × (B → L)) := F (w ∘ z.1) (v ∘ z.2)
  let e : (I × A → J) × (I × B → L) ≃ (I → (A → J) × (B → L)) :=
    (Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.curry _ _ _)).trans
      (Equiv.arrowProdEquivProdArrow I (fun _ => A → J) (fun _ => B → L)).symm
  have he := mean_prod (fun (_ : I) => g)
  rw [prod_const,card_univ,mean_pair g] at he
  refine Eq.trans ?_ he
  rw [← mean_pair (fun z : (I × A → J) × (I × B → L) => across F (w ∘ z.1) (v ∘ z.2))]
  exact Fintype.expect_equiv e _ _ fun _ => rfl

theorem two_draws [Nonempty J] [Nonempty L] (ha : Fintype.card (I × A) = Fintype.card J)
    (hb : Fintype.card (I × B) = Fintype.card L) (F : (A → V) → (B → V) → ℝ)
    (hp : ∀ a b, 0 ≤ F a b) (w : J → V) (v : L → V) :
    (𝔼 z : (I × A ≃ J) × (I × B ≃ L), across F (w ∘ z.1) (v ∘ z.2)) ≤
    extra I A B V * (𝔼 a : A → J, 𝔼 b : B → L, F (w ∘ a) (v ∘ b))^Fintype.card I := by
  let R (x) := 𝔼 y : I × B ≃ L, across F x (v ∘ y)
  have hr (x : I × A → V) : 0 ≤ R x := expect_nonneg fun _ _ => across_nn F hp _ _
  rw [mean_pair,← joint F w v I,extra,mul_assoc]
  refine (replacement ha R hr w).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [mul_expect]
  exact expect_le_expect fun x _ => replacement hb (across F (w ∘ x)) (across_nn F hp _) v

omit [DecidableEq J] [DecidableEq L] [DecidableEq V] [Fintype V] in
lemma uniform_names [Nonempty J] [Nonempty L] {U : Type} [Fintype U]
    (F : (A → V) → (B → V) → ℝ) (z : U → V) :
    (𝔼 a : A → U × J, 𝔼 b : B → U × L, F (z ∘ Prod.fst ∘ a) (z ∘ Prod.fst ∘ b)) =
    𝔼 a : A → U, 𝔼 b : B → U, F (z ∘ a) (z ∘ b) := by
  let e := Equiv.arrowProdEquivProdArrow A (fun _ => U) (fun _ => J)
  let d := Equiv.arrowProdEquivProdArrow B (fun _ => U) (fun _ => L)
  let f (a : (A → U) × (A → J)) (b : (B → U) × (B → L)) := F (z ∘ a.1) (z ∘ b.1)
  have he (a : A → U × J) :
      (𝔼 b : B → U × L, F (z ∘ Prod.fst ∘ a) (z ∘ Prod.fst ∘ b)) = 𝔼 b, f (e a) b :=
    Fintype.expect_equiv d _ _ fun _ => rfl
  simp_rw [he]
  rw [Fintype.expect_equiv e _ (fun a => 𝔼 b, f a b) (fun _ => rfl),mean_pair]
  simp only [f,mean_pair,Fintype.expect_const]

end TspKit.Histogram
