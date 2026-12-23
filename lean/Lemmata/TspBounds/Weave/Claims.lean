module

public import Lemmata.TspBounds.Weave.Exits

@[expose] public section

namespace Lemmata.TspBounds

/-! Every nonempty family of claimants has a boundary edge. Peel the
incident claimant. No surviving claimant can touch that same edge. -/
noncomputable section
namespace Weave
open Finset TspCount TspCount.Road
open TspWeighted (odd odd_false odd_add)
variable {J E F : Type} [DecidableEq J] [Fintype E] {k : ℕ}

def fund (G : Road (End J) E) (m : E → ℕ) (L : Finset J) :=
  univ.filter fun e => 0 < m e ∧ ((G.src e).1 ∈ L ∨ (G.dst e).1 ∈ L)

lemma enough (G : Road (End J) E) (m : E → ℕ) (L : Finset J)
    (h : ∀ M ⊆ L, M.Nonempty → ∃ e, 0 < m e ∧ boundary G M e) :
    L.card ≤ (fund G m L).card := by
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    rcases L.eq_empty_or_nonempty with hem|hne
    · simp [hem]
    obtain ⟨e,he,hb⟩ := h L Subset.rfl hne
    obtain ⟨i,hi,hu,hv⟩ : ∃ i ∈ L, e ∈ fund G m L ∧ e ∉ fund G m (L.erase i) := by
      rcases hb with ⟨hs,hd⟩|⟨hd,hs⟩
      · exact ⟨_,hs,by simp [fund,he,hs],by simp [fund,hd]⟩
      · exact ⟨_,hd,by simp [fund,he,hd],by simp [fund,hs]⟩
    have hm : fund G m (L.erase i) ⊆ fund G m L := by
      intro z hz
      obtain ⟨hz',hp,hr⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz',hp,hr.imp (mem_of_mem_erase) (mem_of_mem_erase)⟩
    have ht := card_lt_card (show fund G m (L.erase i) ⊂ fund G m L from
      ⟨hm,fun h => hv (h hu)⟩)
    have hh := ih _ (erase_ssubset hi) (fun M hM => h M (hM.trans (erase_subset _ _)))
    rw [card_erase_of_mem hi] at hh
    omega

variable {G : Road (End J) E} {H : Road (End J) F} {t : J → Bool}
  {a : Segment k J → ℕ} {r : End J → ℕ} {m : E → ℕ} {p : F → ℕ}
  [Fintype F]

lemma fund_parity (hg : Lists G) (L : Finset J)
    (hl : ∀ i ∈ L, marked G H r m p i) {e : E} (he : e ∈ fund G m L) :
    m e % 2 = 0 := by
  have hh (z) (ha : G.src e = z ∨ G.dst e = z) (hz : z.1 ∈ L) : m e % 2 = 0 := by
    have hu := G.deg_at (fun u => m u % 2) e z ha
    rw [hg.parity] at hu
    have ht : odd (G.deg m z) = false := by
      rcases z with ⟨i,b⟩
      cases b
      · exact (hl i hz).1
      · exact (hl i hz).2.1
    rw [odd_false,Nat.even_iff] at ht
    omega
  exact ((mem_filter.mp he).2.2).elim (hh _ (Or.inl rfl)) (hh _ (Or.inr rfl))

lemma funded (h : (assembly k G H t).Linked (counts a r m p)) (hg : Lists G)
    (L : Finset J) (hl : ∀ i ∈ L, marked G H r m p i) :
    (∑ e, m e % 2) + 2 * L.card ≤ ∑ e, m e := by
  classical
  have hc := enough G m L (fun M hm => crossing h hg M (fun i hi => hl i (hm hi)))
  have ht (e) : m e % 2 + (if e ∈ fund G m L then 2 else 0) ≤ m e := by
    split
    next he =>
      have hu := fund_parity hg L hl he
      have hh := (mem_filter.mp he).2.1
      omega
    omega
  have hh := sum_le_sum (s := univ) (fun e _ => ht e)
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at hh
  simp only [filter_mem_eq_inter,univ_inter] at hh
  omega

end Weave
