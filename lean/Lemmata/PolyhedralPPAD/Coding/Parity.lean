module

public import Lemmata.PolyhedralPPAD.Coding.CodeHull
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Local even-parity laws for the geometric profile in prop:cone.
An explicit distribution on pairs avoids a separate integrality argument.
For m coordinates of total mass S, the edge ij has weight
(pᵢ + pⱼ − S/(m−1))/(m−2). Each edge is counted in both orders. -/

open Finset
noncomputable section
namespace Lemmata.PolyhedralPPAD.Coding.Parity

variable {J : Type} [Fintype J] [DecidableEq J]

def bitLaw (p : ℝ) (x : ZMod 2) : ℝ := if x = 0 then 1 - p else p

lemma bitLaw_prob {p : ℝ} (h : 0 ≤ p) (h' : p ≤ 1) : IsProb (bitLaw p) := by
  refine ⟨fun x => by unfold bitLaw; split <;> linarith,?_⟩
  rw [show (univ : Finset (ZMod 2)) = {0,1} by decide,sum_pair (by decide)]
  simp [bitLaw]

def edge (p : J → ℝ) (i j : J) : ℝ :=
  if i = j then 0 else
    (p i + p j - (∑ a, p a) / (Fintype.card J - 1)) / (Fintype.card J - 2)

lemma edge_symm (p : J → ℝ) (i j : J) : edge p i j = edge p j i := by
  unfold edge
  simp only [eq_comm (a := i), add_comm (p i)]

lemma edge_nonneg (p : J → ℝ) (hm : 3 ≤ Fintype.card J)
    (h : ∀ i j, p i ≤ 2 * p j) (i j : J) : 0 ≤ edge p i j := by
  have hn : (3 : ℝ) ≤ Fintype.card J := by exact_mod_cast hm
  by_cases hij : i = j
  · simp [edge,hij]
  have hx (a : J) : p a + (if a = i then p j else 0) + (if a = j then p i else 0)
      ≤ p i + p j := by
    by_cases hi : a = i
    · simp [hi,hij]
    by_cases hj : a = j
    · simp [hj,Ne.symm hij,add_comm]
    simp [hi,hj]
    linarith [h a i,h a j]
  have hs := sum_le_sum (s := univ) (fun a _ => hx a)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul] at hs
  rw [edge,ite_eq_right (fun h => (hij h).elim)]
  apply div_nonneg _ (by linarith)
  rw [sub_nonneg,div_le_iff₀ (by linarith)]
  linarith

lemma edge_total (p : J → ℝ) (hm : 3 ≤ Fintype.card J) (i : J) :
    ∑ j, edge p i j = p i := by
  have hn : (3 : ℝ) ≤ Fintype.card J := by exact_mod_cast hm
  let t := (∑ a, p a) / (Fintype.card J - 1)
  have ht : t * (Fintype.card J - 1) = ∑ a, p a := div_mul_cancel₀ _ (by linarith)
  have he (j : J) : edge p i j = (p i + p j - t -
      (if j = i then p i + p i - t else 0)) / (Fintype.card J - 2) := by
    by_cases h : j = i <;> simp [edge,h,eq_comm (a := i),t]
  simp only [he,← sum_div,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    sum_ite_eq',mem_univ,ite_true]
  rw [div_eq_iff (by linarith)]
  linarith

def pairWord (ij : J × J) (a : J) : ZMod 2 :=
  (if a = ij.1 then 1 else 0) + (if a = ij.2 then 1 else 0)

lemma pair_even (ij : J × J) : ∑ a, pairWord ij a = 0 := by
  simp [pairWord,sum_add_distrib,show (1 : ZMod 2) + 1 = 0 by decide]

lemma pair_marginal (p : J → ℝ) (hm : 3 ≤ Fintype.card J) (a : J) :
    ∑ ij : J × J, edge p ij.1 ij.2 / 2 * (if 1 = pairWord ij a then 1 else 0) = p a := by
  have he (i j : J) : edge p i j / 2 * (if 1 = pairWord (i,j) a then 1 else 0) =
      (if i = a then edge p a j / 2 else 0) + (if j = a then edge p a i / 2 else 0) := by
    by_cases hi : i = a
    · subst i
      by_cases hj : j = a
      · subst j; simp [edge]
      simp [pairWord,hj,Ne.symm hj]
    by_cases hj : j = a
    · subst j; simp [pairWord,hi,Ne.symm hi,edge_symm p i a]
    simp [pairWord,hi,hj,Ne.symm hi,Ne.symm hj]
  rw [Fintype.sum_prod_type]
  simp only [he,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  rw [sum_comm]
  simp only [sum_ite_eq',mem_univ,ite_true,← sum_div,edge_total p hm]
  ring

/-- A law supported on the zero word and words of weight two. -/
theorem local_law (p : J → ℝ) (hm : 3 ≤ Fintype.card J)
    (hs : ∑ i, p i ≤ 1) (h : ∀ i j, p i ≤ 2 * p j) :
    (fun i => bitLaw (p i)) ∈ hull {w : J → ZMod 2 | ∑ a, w a = 0} := by
  let l : Option (J × J) → ℝ := fun o => o.elim (1 - (∑ i, p i) / 2)
    (fun ij => edge p ij.1 ij.2 / 2)
  let w : Option (J × J) → J → ZMod 2 := fun o => o.elim 0 pairWord
  let v := ∑ k, l k • word (w k)
  have hv : v ∈ hull {w : J → ZMod 2 | ∑ a, w a = 0} := by
    refine ⟨_,inferInstance,l,w,?_,?_,?_,rfl⟩
    · rintro (_|ij)
      · change 0 ≤ 1 - _ / 2; linarith
      exact div_nonneg (edge_nonneg p hm h _ _) (by norm_num)
    · rw [Fintype.sum_option,Fintype.sum_prod_type]
      simp only [l,Option.elim,← sum_div,edge_total p hm]
      ring
    · rintro (_|ij)
      · simp [w]
      exact pair_even ij
  suffices he : (fun i => bitLaw (p i)) = v from he.symm ▸ hv
  funext i a
  have hi : v i 1 = p i := by
    unfold v
    rw [mix_apply,Fintype.sum_option]
    simp only [l,w,Option.elim,Pi.zero_apply,one_ne_zero,ite_false,mul_zero,zero_add]
    exact pair_marginal p hm i
  have hsum := (hull_isProb hv i).2
  rw [show (univ : Finset (ZMod 2)) = {0,1} by decide,sum_pair (by decide),hi] at hsum
  rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) a with rfl | rfl
  · simp only [bitLaw,ite_true]; linarith
  · simp [bitLaw,hi]

end Lemmata.PolyhedralPPAD.Coding.Parity
