module

public import Lemmata.TspBounds.TspKit.Groups

@[expose] public section

namespace Lemmata.TspBounds

/-! Project a cut onto rail groups, then apply Weave's peeling lemma.
The selected positive links are even, so the parity part stays available. -/
noncomputable section
namespace TspKit
open Finset TspCount TspCount.Road
open Weave (End Segment counts boundary fund enough)
variable {J E F : Type} [DecidableEq J] [Fintype E] [Fintype F] {k : ℕ}
  {G : Road (Pin J) E} {H : Road (Pin J) F} {t : J → Bool}
  {a : Segment k J → ℕ} {r : End J → ℕ} {m : E → ℕ} {p : F → ℕ}

lemma crossing (h : (net k G H t).Linked (counts a r m p)) (hg : Links G)
    (L : Finset (J × Bool)) (hl : ∀ i ∈ L, marked G H r m p i) (hne : L.Nonempty) :
    ∃ e, 0 < m e ∧ boundary (grouped G r) L e := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨B,hb,⟨j,hj⟩,hs⟩ := hg.split i.1
  let f (u : J × Bool) := u ∈ L ∧ B u.1
  have hp (e) (he : 0 < p e) : f (group r (H.src e).1) ↔ f (group r (H.dst e).1) := by
    have hne (z) (ha : H.src e = z ∨ H.dst e = z) : ¬ f (group r z.1) := by
      intro hx
      have hh := he.trans_le (H.deg_at p e z ha)
      exact hh.ne' (silent (x := z) (hl _ hx.1)).2
    exact iff_of_false (hne _ (Or.inl rfl)) (hne _ (Or.inr rfl))
  by_contra! hn
  have hm (e) (he : 0 < m e) : f (group r (G.src e).1) ↔ f (group r (G.dst e).1) := by
    have ht := hn e he
    change ¬ ((group r (G.src e).1 ∈ L ∧ group r (G.dst e).1 ∉ L) ∨
              (group r (G.dst e).1 ∈ L ∧ group r (G.src e).1 ∉ L)) at ht
    have h₁ : B (group r (G.src e).1).1 ↔ B (group r (G.dst e).1).1 := hs e
    unfold f
    tauto
  have hc := projected h f hm hp i (j,false)
  rw [marked_self (hl i hi)] at hc
  exact hj (hc.mp ⟨hi,hb⟩).2

lemma fund_parity (hg : Links G) (L : Finset (J × Bool))
    (hl : ∀ i ∈ L, marked G H r m p i) {e : E} (he : e ∈ fund (grouped G r) m L) :
    m e % 2 = 0 := by
  have hh (z) (ha : G.src e = z ∨ G.dst e = z) (hz : group r z.1 ∈ L) : m e % 2 = 0 := by
    have hu := G.deg_at (fun u => m u % 2) e z ha
    rw [hg.parity,(silent (x := z) (hl _ hz)).1] at hu
    exact Nat.eq_zero_of_le_zero hu
  exact ((mem_filter.mp he).2.2).elim (hh _ (Or.inl rfl)) (hh _ (Or.inr rfl))

lemma funded (h : (net k G H t).Linked (counts a r m p)) (hg : Links G)
    (L : Finset (J × Bool)) (hl : ∀ i ∈ L, marked G H r m p i) :
    (∑ e, m e % 2) + 2 * L.card ≤ ∑ e, m e := by
  classical
  have hc := enough (grouped G r) m L (fun M hm => crossing h hg M (fun i hi => hl i (hm hi)))
  have ht (e) : m e % 2 + (if e ∈ fund (grouped G r) m L then 2 else 0) ≤ m e := by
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

end TspKit
