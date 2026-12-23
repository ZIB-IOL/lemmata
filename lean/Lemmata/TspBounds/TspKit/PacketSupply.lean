module

public import Lemmata.TspBounds.TspKit.PacketImage

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! A single supply theorem for packet-based constructions. The list
labels may repeat even inside a packet. Three exposed slots per active
packet rule out an even projection. Two suffice to detect a short cycle. -/
noncomputable section
namespace TspKit.Packet
open Finset TspCount FixedHost.Rank
open scoped BigOperators
variable {I A V Ω : Type} [Fintype I] [Fintype A] [DecidableEq V] [Fintype V]
  [Fintype Ω] {P L n a b d K : ℕ}

def allowance (P L K : ℕ) := 8*(reserve P L K+1)

def Sparse (w : I × A → V) (d : ℕ) : Prop :=
  ∀ S : Finset I, S.Nonempty → S.card ≤ d →
    ∀ U ⊆ slots A S, 3*S.card ≤ U.card → ∃ v, Odd (U.filter fun x => w x = v).card

omit [Fintype I] [Fintype A] [Fintype V] in
lemma repeated {w : I × A → V} {U : Finset (I × A)}
    (h : ∀ v ∈ U.image w, 2 ≤ #(U.filter fun x => w x = v)) :
    2*#(U.image w) ≤ U.card := by
  calc
    _ = ∑ _v ∈ U.image w, 2 := by simp [mul_comm]
    _ ≤ ∑ v ∈ U.image w, #(U.filter fun x => w x = v) := sum_le_sum h
    _ ≤ _ := by rw [sum_card_fiberwise_eq_card_filter]; exact card_filter_le _ _

omit [Fintype I] [Fintype V] in
lemma missing {w : I × A → V} {S : Finset I} {U : Finset (I × A)}
    (hP : Fintype.card A = P) (hu : U ⊆ slots A S)
    (h : 2*#(U.image w) ≤ U.card) :
    2*#((slots A S).image w) + U.card ≤ 2*(P*S.card) := by
  classical
  have he : #((slots A S).image w) ≤
      #(U.image w) + #((slots A S \ U).image w) := by
    conv_lhs => rw [← union_sdiff_of_subset hu,image_union]
    apply card_union_le
  have hd : #((slots A S \ U).image w) ≤ P*S.card-U.card :=
    card_image_le.trans_eq (by rw [card_sdiff_of_subset hu,card_slots hP])
  have := (card_le_card hu).trans_eq (card_slots hP S)
  omega

lemma sparse_of_risk {w : I × A → V} (hP : Fintype.card A = P) (hp : 2 ≤ P)
    (hd : P*d ≤ Fintype.card V) (hr : risk P w d < 1) : Sparse w d := by
  intro S hs hk U hu hc
  by_contra! h
  have hv : 2*#(U.image w) ≤ U.card := by
    refine repeated (fun v hv => ?_)
    obtain ⟨x,hx,he⟩ := mem_image.mp hv
    have hg : 0 < #(U.filter fun x => w x = v) := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,he⟩⟩
    obtain ⟨z,hz⟩ := Nat.not_odd_iff_even.mp (h v)
    omega
  have ht := missing hP hu hv
  have he := cutoff_eq hp S.card
  have hb : cutoff P S.card ≤ Fintype.card V := by
    exact le_trans (by omega : cutoff P S.card ≤ P*S.card) ((Nat.mul_le_mul_left P hk).trans hd)
  have hh := detected (w := w) (S := S) (by omega : #((slots A S).image w) ≤ cutoff P S.card) hb
  have ht : 1 ≤ tally w S.card (cutoff P S.card) :=
    hh.trans (single_le_sum (f := event w (cutoff P S.card)) (fun _ _ => event_nn _ _ _)
      (mem_powersetCard.mpr ⟨subset_univ S,rfl⟩))
  have hs' := card_pos.mpr hs
  have hj : S.card-1 ∈ range d := mem_range.mpr (by omega)
  have hle := single_le_sum (f := fun j => tally w (j+1) (cutoff P (j+1)))
    (fun _ _ => tally_nn _ _ _) hj
  rw [Nat.sub_add_cancel hs'] at hle
  exact hr.not_ge (ht.trans hle)

theorem supply [Nonempty Ω] {w : Ω → I × A → V} (h : Exposes n w) (hP : Fintype.card A = P)
    (hp : 2 ≤ P) (hl : 0 < L) (hn : 0 < n)
    (hi : Fintype.card I = L*n) (hv : Fintype.card V = 3*n)
    (hd : multiplier P L*d ≤ n) (hd' : P*d ≤ 3*n)
    (p : Ω → ℝ) (hp' : ∀ x, 0 ≤ p x) (hb : (𝔼 x, p x) < 1/4) (K : ℕ) :
    ∃ x, p x < 1 ∧ Sparse (w x) d ∧ small P (w x) K ≤ allowance P L K := by
  let a := (allowance P L K:ℝ)
  have ha : 0 < a := by unfold a allowance; positivity
  have hq : (𝔼 x, small P (w x) K * a⁻¹) ≤ 1/8 := by
    rw [← expect_mul,← div_eq_mul_inv,div_le_iff₀ ha]
    refine (small_bound h hP hp hn hi hv K).trans ?_
    unfold a allowance
    push_cast
    linarith
  have hm : (𝔼 x, (p x + risk P (w x) d + small P (w x) K * a⁻¹)) < 1 := by
    rw [expect_add_distrib,expect_add_distrib]
    linarith [risk_estimate h hP hp hl hn hi hv hd]
  obtain ⟨x,hx⟩ := have_small hm
  have h₁ := hp' x
  have h₂ := risk_nn P (w x) d
  have h₃ := mul_nonneg (small_nn P (w x) K) (inv_nonneg.mpr ha.le)
  refine ⟨x,by linarith,sparse_of_risk hP hp (by rw [hv]; exact hd') (by linarith),?_⟩
  have hh : small P (w x) K / a ≤ 1 := by rw [div_eq_mul_inv]; linarith
  exact (div_le_one ha).mp hh

end TspKit.Packet
