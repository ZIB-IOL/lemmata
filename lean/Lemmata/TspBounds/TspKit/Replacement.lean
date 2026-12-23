module

public import Lemmata.TspBounds.TspKit.Frequencies

@[expose] public section

namespace Lemmata.TspBounds

/-! A random permutation of labeled contacts can be replaced by
independent draws at polynomial cost for every nonnegative statistic.
The labels may be arbitrary and the two index types may differ. -/
noncomputable section
namespace TspKit.Histogram
open Finset
open scoped BigOperators
variable {I J A : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
  [DecidableEq A] [Fintype A]

omit [DecidableEq I] [DecidableEq J] [Fintype A] in
lemma matched {v : I → A} {w : J → A} (h : hist v = hist w) :
    ∃ e : I ≃ J, w ∘ e = v := by
  let f (a : A) : {i // v i = a} ≃ {j // w j = a} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype,hist] using congrFun h a)
  refine ⟨((Equiv.sigmaFiberEquiv v).symm.trans (Equiv.sigmaCongrRight f)).trans
    (Equiv.sigmaFiberEquiv w),?_⟩
  funext i
  exact (f (v i) ⟨i,rfl⟩).property

lemma orbit (F : (I → A) → ℝ) (w : J → A)
    (x : I → J) (hx : x ∈ fiber w (hist w)) :
    (𝔼 π : Equiv.Perm I, F (w ∘ x ∘ π)) = 𝔼 σ : I ≃ J, F (w ∘ σ) := by
  obtain ⟨e,he⟩ := matched (mem_filter.mp hx).2
  refine Fintype.expect_equiv (Equiv.equivCongr (Equiv.refl I) e) _ _ fun π => ?_
  exact congrArg F (congrArg (fun z : I → A => z ∘ π) he.symm)

omit [Fintype A] [DecidableEq A] [DecidableEq J] in
lemma unchanged (F : (I → A) → ℝ) (w : J → A) (π : Equiv.Perm I) :
    (∑ x : I → J, F (w ∘ x ∘ π)) = ∑ x : I → J, F (w ∘ x) := by
  exact Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl J)) _ _ (fun _ => rfl)

theorem replacement [Nonempty J] (hc : Fintype.card I = Fintype.card J)
    (F : (I → A) → ℝ) (hF : ∀ x, 0 ≤ F x) (w : J → A) :
    (𝔼 σ : I ≃ J, F (w ∘ σ)) ≤
      ((Fintype.card I:ℝ)+1)^Fintype.card A * (𝔼 x : I → J, F (w ∘ x)) := by
  let S := fiber (I := I) w (hist w)
  let v := 𝔼 σ : I ≃ J, F (w ∘ σ)
  have he : (S.card:ℝ)*v ≤ ∑ x : I → J, F (w ∘ x) := by
    calc
      _ = ∑ x ∈ S, 𝔼 π : Equiv.Perm I, F (w ∘ x ∘ π) := by
        rw [← nsmul_eq_mul,← sum_const]
        exact sum_congr rfl fun x hx => (orbit F w x hx).symm
      _ ≤ ∑ x : I → J, 𝔼 π : Equiv.Perm I, F (w ∘ x ∘ π) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => expect_nonneg fun _ _ => hF _
      _ = _ := by
        rw [← expect_sum_comm]
        simp_rw [unchanged F w]
        exact Fintype.expect_const _
  have hn : (Fintype.card (I → J):ℝ) ≤ ((Fintype.card I:ℝ)+1)^Fintype.card A * S.card := by
    exact_mod_cast area w hc
  change v ≤ _
  rw [Fintype.expect_eq_sum_div_card (fun x : I → J => F (w ∘ x)),← mul_div_assoc,
    le_div_iff₀ (by positivity),mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_right hn (show 0 ≤ v from expect_nonneg fun _ _ => hF _)) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end TspKit.Histogram
