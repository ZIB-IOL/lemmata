module

public import Lemmata.TspBounds.TspKit.VariablePrice

@[expose] public section

namespace Lemmata.TspBounds

/-! Payment of marked groups for nonuniform check prices. Part of the
check cost pays for individual pin incidences. The rest buys a support
graph. Every cut of unpaid groups meets a support edge or an even short
link. One group can be exempted when there is no outside group. -/
noncomputable section
namespace TspKit.Tariff
open Finset TspCount TspCount.Road
open Weave (End Segment counts total part_le boundary fund enough)
variable {J E F : Type} [DecidableEq J] [Fintype E] {k : ℕ}
  {G : Road (Pin J) E} {H : Road (Pin J) F} {t : J → Bool}
  {a : Segment k J → ℕ} {r : End J → ℕ} {m : E → ℕ} {p q : F → ℕ}
  {z : Pin J → ℕ}

/-- The retained check edges must preserve the cuts of those pins
whose incidences have not yet been paid. -/
def Preserves (H : Road (Pin J) F) (p q : F → ℕ) (z : Pin J → ℕ) : Prop :=
  ∀ f : Pin J → Prop, (∀ x, f x → z x = 0) → H.Stable q f → H.Stable p f

def supply (G : Road (Pin J) E) (m : E → ℕ) (z : Pin J → ℕ) (x : Pin J) :=
  G.deg m x % 2 + z x

def need (G : Road (Pin J) E) (r : End J → ℕ) (m : E → ℕ) (z : Pin J → ℕ)
    (u : J × Bool) :=
  claim (total (supply G m z) (u.1,false)) (total (supply G m z) (u.1,true))
    (total r u.1) u.2

instance (u : J × Bool) : Decidable (need G r m z u) := by unfold need; infer_instance

def keep (m : E → ℕ) (e : E) := if 0 < m e ∧ m e % 2 = 0 then 1 else 0

omit [Fintype E] in
lemma keep_le (m : E → ℕ) (e : E) : m e % 2 + 2 * keep m e ≤ m e := by
  unfold keep
  split <;> omega

lemma still {x : Pin J} (h : need G r m z (group r x.1)) :
    G.deg m x % 2 = 0 ∧ z x = 0 := by
  have he : total (supply G m z) x.1 = 0 := by
    rcases x with ⟨⟨i,b⟩,d⟩
    by_cases hr : total r i = 0 <;> cases b <;>
      simp [need,group,claim,hr] at h ⊢ <;> tauto
  have hx := part_le (supply G m z) x
  unfold supply at hx he
  omega

lemma fixed {u : J × Bool} (h : need G r m z u) : group r u = u := by
  rcases u with ⟨i,b⟩
  cases b
  · simp [group]
  simp [need,claim] at h
  simp [group,h.2]

lemma short_parity (hg : Links G) {x : Pin J} (h : need G r m z (group r x.1))
    (e : E) (he : G.src e = x ∨ G.dst e = x) : m e % 2 = 0 := by
  have hh := G.deg_at (fun u => m u % 2) e x he
  rw [hg.parity,(still h).1] at hh
  exact Nat.eq_zero_of_le_zero hh

lemma exits (h : (net k G H t).Linked (counts a r m p)) (hg : Links G)
    (hh : Preserves H p q z) (i : J) (L : Finset (J × Bool))
    (hl : ∀ j ∈ L, need G r m z j) (ho : (i,false) ∉ L) (hne : L.Nonempty) :
    ∃ e, 0 < Sum.elim (keep m) q e ∧ boundary (grouped (G.join H) r) L e := by
  obtain ⟨u,hu⟩ := hne
  let f (x : Pin J) := group r x.1 ∈ L
  by_contra! hn
  have hm (e : E) (he : 0 < m e) : f (G.src e) ↔ f (G.dst e) := by
    by_cases ha : m e % 2 = 0
    · have hp : 0 < Sum.elim (keep m) q (.inl e) := by simp [keep,he,ha]
      have ht := hn _ hp
      change ¬ ((f (G.src e) ∧ ¬ f (G.dst e)) ∨ (f (G.dst e) ∧ ¬ f (G.src e))) at ht
      tauto
    exact iff_of_false
      (fun h₁ => ha (short_parity hg (hl _ h₁) e (Or.inl rfl)))
      (fun h₁ => ha (short_parity hg (hl _ h₁) e (Or.inr rfl)))
  have hp : H.Stable p f := by
    apply hh _ (fun x hx => (still (hl _ hx)).2)
    intro e he
    have ht := hn (.inr e) he
    change ¬ ((f (H.src e) ∧ ¬ f (H.dst e)) ∨ (f (H.dst e) ∧ ¬ f (H.src e))) at ht
    tauto
  have hx := projected h (fun j => j ∈ L) hm hp u (i,false)
  rw [fixed (hl u hu),show group r (i,false) = (i,false) by simp [group]] at hx
  exact ho (hx.mp hu)

variable [Fintype F] [Fintype J]

theorem fund_bound (h : (net k G H t).Linked (counts a r m p)) (hg : Links G)
    (hh : Preserves H p q z) :
    (∑ i, marks (total (supply G m z) (i,false))
      (total (supply G m z) (i,true)) (total r i)) ≤
      (∑ e, keep m e) + (∑ e, q e) + 1 := by
  classical
  let L : Finset (J × Bool) := univ.filter (need G r m z)
  have he : (∑ i, marks (total (supply G m z) (i,false))
      (total (supply G m z) (i,true)) (total r i)) = L.card := by
    have ht : ∑ u, (if need G r m z u then 1 else 0 : ℕ) = L.card := by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    rw [← ht,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool,add_comm]
    rfl
  rw [he]
  rcases L.eq_empty_or_nonempty with h₀|⟨u,hu⟩
  · simp [h₀]
  let R := L.erase (u.1,false)
  let A := grouped (G.join H) r
  let b := Sum.elim (keep m) q
  have hs : R.card ≤ (fund A b R).card := by
    apply enough
    intro M hM hne
    exact exits h hg hh u.1 M
      (fun j hj => (mem_filter.mp (mem_of_mem_erase (hM hj))).2)
      (fun hx => (mem_erase.mp (hM hx)).1 rfl) hne
  have hb : (fund A b R).card ≤ ∑ e, b e := by
    calc
      _ = ∑ _e ∈ fund A b R, (1:ℕ) := by simp
      _ ≤ ∑ e ∈ fund A b R, b e := sum_le_sum fun _ he => (mem_filter.mp he).2.1
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [Fintype.sum_sum_type] at hb
  change _ ≤ (∑ e, keep m e) + (∑ e, q e) at hb
  have hr : L.card ≤ R.card+1 := by
    by_cases ht : (u.1,false) ∈ L
    · rw [show R = L.erase (u.1,false) from rfl,card_erase_of_mem ht]; omega
    rw [show R = L.erase (u.1,false) from rfl,erase_eq_of_notMem ht]; omega
  omega

end TspKit.Tariff
