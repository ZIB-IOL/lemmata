module

public import Lemmata.TspBounds.TspKit.TypicalCharacter

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! No nonconstant row mask has both a small switch boundary and
even list projection. In particular a zero boundary implies that
the cubic multigraph is connected in the cut formulation. -/
noncomputable section
namespace Typical
open Finset TspCount TspKit
open FixedHost.Rank (Cube chi sign chi_empty chi_sq cube_uniform)
open Weave (Color Name name_card)
variable {k n d t K : ℕ} {w : Wiring k n} {S : Finset (Row k n)}

def evenLists (w : Wiring k n) (S : Finset (Row k n)) : Prop :=
  ∀ v : Cube (Name n), chi S (linear w fun j => v j.1) = 1

lemma evenLists.compl (h : evenLists w S) : evenLists w Sᶜ := by
  intro v
  have hh := total_linear w (fun j => v j.1)
  have he (y) : chi Sᶜ (linear w y) * chi S (linear w y) = chi univ (linear w y) := by
    rw [chi,chi,chi,← prod_union (disjoint_compl_left),show Sᶜ ∪ S = univ by ext; simp; tauto]
  simpa only [h v,mul_one,hh] using he (fun j => v j.1)

lemma evenLists.quiet (h : evenLists w S) (v : Name n) :
    ¬ Odd ((Packet.slots Color S).filter fun z => names w z = v).card := by
  have he := h (fun a => decide (a = v))
  rw [incidence] at he
  have hh (j : Slot k n) : sign (decide ((source w j).1 = v)) =
      (if names w j = v then -1 else 1 : ℝ) := by
    by_cases h : names w j = v <;> simp [sign,show (source w j).1 = names w j from rfl,h]
  simp only [hh,← prod_filter,prod_const] at he
  intro ho
  have ht := ho.neg_one_pow (α := ℝ)
  linarith

lemma Regular.short (r : Regular w d t K) (hs : 2*S.card ≤ 4*k*n)
    (hu : support w S ≤ d) (he : evenLists w S) : S = ∅ := by
  by_contra hb
  have hh : S.card ≤ 2*t := le_of_not_gt fun h => hu.not_gt (r.expand S h.le hs)
  obtain ⟨v,hv⟩ := r.sparse S (nonempty_iff_ne_empty.mpr hb) hh (Packet.slots Color S)
    (Subset.refl _) (Packet.card_slots (by simp [Color] : Fintype.card Color = 3) S).ge
  exact he.quiet v hv

lemma Regular.extreme (r : Regular w d t K) (hu : support w S ≤ d) (he : evenLists w S) :
    S = ∅ ∨ S = univ := by
  rcases le_total (2*S.card) (4*k*n) with hl|hl
  · exact Or.inl (r.short hl hu he)
  have hc : 2*Sᶜ.card ≤ 4*k*n := by rw [card_compl,Fintype.card_fin]; omega
  have hh := r.short hc ((support_compl w S).trans_le hu) he.compl
  exact Or.inr (by simpa using congrArg (fun x : Finset (Row k n) => xᶜ) hh)

lemma Regular.linked (r : Regular w d t K) (h : boundary w S = ∅) :
    S = ∅ ∨ S = univ := by
  have hz : support w S = 0 := card_eq_zero.mpr h
  refine r.extreme (by rw [hz]; exact Nat.zero_le _) ?_
  intro v; rw [on_boundary,h,chi_empty]

lemma distinguish {I : Type} [Fintype I] [DecidableEq I] {A B : Finset I}
    (h : ∀ y, chi A y = chi B y) : A = B := by
  open scoped symmDiff in
    have hz : A ∆ B = ∅ := by
      by_contra hh
      have he := cube_uniform (A ∆ B).card (A ∆ B) hh le_rfl
      simp only [id_eq,← FixedHost.Rank.chi_diff,h,chi_sq,Fintype.expect_const] at he
      norm_num at he
    simpa using hz

end Typical
