module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Prune

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
A comparison set of size exactly 2s lets all numerical comparisons use
fair bits. Choosing it after the incidence pruning costs no new union
bound for the stored error scores.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}
variable {r b : ℕ} {W : Fin r → Bank V} {A : Fin r → Family V}
  {β δ γ ρ : ℝ} {z : V}
variable {ν : ℝ} {F : Finset V}

def unready (A : Fin r → Family V) (W : Fin r → Bank V) (j : Fin r) (x : V) :=
  if x ∈ (W j).active then ∅ else omitLabel (A j) x

lemma event_eq (B : Family V) :
    event B = fun S => test (S ∈ B) := by
  funext S
  by_cases h : S ∈ B <;> simp [event,test,h]

omit [DecidableEq V] in
lemma final_union (hb : b ≤ G.card) (hsmall : (r:ℝ)*G.card*γ ≤ ν)
    (f : Finset V → Fin r → V → ℝ) (hn : ∀ F j x, 0 ≤ f F j x)
    (hh : ∀ j x, x ∈ G → layer G b (fun F => f F j x) ≤ γ) :
    ∃ F ∈ G.powersetCard b, ∀ j x, x ∈ F → f F j x ≤ ν := by
  obtain ⟨F,hF,hF'⟩ := below_mean G hb (fun F => ∑ j, ∑ x ∈ G, f F j x)
  rw [layer_sum G b univ (fun j F => ∑ x ∈ G, f F j x)] at hF'
  have hu j : layer G b (fun F => ∑ x ∈ G, f F j x) ≤ G.card*γ := by
    rw [layer_sum G b G (fun x F => f F j x)]
    exact (sum_le_sum (hh j)).trans (by rw [sum_const,nsmul_eq_mul])
  have hsum := hF'.trans (sum_le_sum fun j _ => hu j)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← mul_assoc] at hsum
  refine ⟨F,hF,?_⟩
  intro j x hx
  refine le_trans ?_ (hsum.trans hsmall)
  refine (single_le_sum (f := f F j) (fun y _ => hn F j y) ((mem_powersetCard.mp hF).1 hx)).trans ?_
  exact single_le_sum (f := fun i => ∑ y ∈ G, f F i y)
    (fun i _ => sum_nonneg (fun y _ => hn F i y)) (mem_univ j)

lemma choose_final (hb : b ≤ G.card) (hs : s ≤ b)
    (hap : ∀ j, ∀ S ∈ A j, S.card = s) (hsmall : (r:ℝ)*G.card*γ ≤ ν)
    (h : ∀ j : Fin r, ∀ x ∈ G, γ ≤ density G s (omitLabel (A j) x) → x ∈ (W j).active)
    (hp : 0 ≤ γ) :
    ∃ F ∈ G.powersetCard b, ∀ j : Fin r, ∀ x ∈ F, x ∉ (W j).active →
      ber F (1/2) (event (omitLabel (A j) x)) ≤ ν := by
  let f := fun F (j : Fin r) x => ber F (1/2) (event (unready A W j x))
  have hn (F) (j) (x) : 0 ≤ f F j x := by
    exact ber_nonneg (by norm_num) (by norm_num) fun _ _ => by unfold event; split <;> norm_num
  have hh (j) (x) (hx : x ∈ G) : layer G b (fun F => f F j x) ≤ γ := by
    have hu : ∀ S ∈ unready A W j x, S.card = s := by
      intro S hS
      unfold unready at hS
      split at hS
      · simp at hS
      · exact hap j S (mem_filter.mp hS).1
    refine le_trans (layer_mono (fun F hF =>
      coin_le_layer F (hs.trans (mem_powersetCard.mp hF).2.ge) hu)) ?_
    rw [common_mean hs hb]
    by_cases ha : x ∈ (W j).active
    · simpa [unready,ha,layer,event] using hp
    · rw [unready,ite_eq_right ha,event_eq]
      exact le_of_not_ge (fun hn => ha (h j x hx hn))
  obtain ⟨F,hF,hl⟩ := final_union hb hsmall f hn hh
  refine ⟨F,hF,?_⟩
  intro j x hx hm
  simpa only [f,unready,ite_eq_right hm] using hl j x hx

structure Ready (N F : Finset V) (a K : ℕ) (δ ρ ν : ℝ)
    (A : Fin r → Family V) (W : Fin r → Bank V) : Prop where
  load : ∀ x ∈ F, ∑ j, probUse N (W j) x ≤ δ
  small : ∀ j, ∀ x ∈ F, x ∉ (W j).active →
    ber F (1/2) (event (omitLabel (A j) x)) ≤ ν
  valid : ∀ j, (W j).Valid N F a K ((F.card.choose a:ℝ)*ρ) (A j)

structure SupportParams (n h r s a d K : ℕ) (δ γ ρ ν : ℝ) : Prop where
  large : 2*s ≤ h
  small : 2*(h-2*s)*a ≤ h
  budget : (r:ℝ)*(K*(K+1):ℕ) ≤ ((h-2*s:ℕ):ℝ)*δ
  fixed : (r:ℝ)*h*γ ≤ ν
  positive : 0 < δ
  blocks : 0 < d
  layer : 0 < s
  room : 2*(d*a+a) ≤ s
  gp : 0 < γ
  rp : 0 < ρ
  price : K/(d:ℝ) ≤ ρ/16
  tail : (n+1:ℝ)*(1/2)^K ≤ γ*ρ/16

theorem prepare [Fintype V] (p : SupportParams N.card H.card r s a d K δ γ ρ ν)
    (hn : H ⊆ N) (A : Fin r → Family V) (ha : ∀ j, ∀ S ∈ A j, S.card = s) :
    ∃ F ⊆ H, F.card = 2*s ∧ ∃ W : Fin r → Bank V, Ready N F a K δ ρ ν A W := by
  let β := ((2*s).choose a:ℝ)*ρ
  have hsup : ∀ G ⊆ H, 2*s ≤ G.card → ∀ j : Fin r, ∀ z ∈ G,
      γ ≤ density G s (omitLabel (A j) z) →
      ∃ D, Good N G a K β (omitLabel (A j) z) D := by
    intro G hg hc j z _ hm
    have hr := p.room
    have hc' : RepairParams N G s a d K γ ρ :=
      ⟨hg.trans hn,p.blocks,p.layer,by omega,by omega,p.gp,p.rp,p.price,p.tail⟩
    obtain ⟨D,hd,he⟩ := repair hc' hm
    refine ⟨D,hd,?_⟩
    rw [risk_eq N G (show a ≤ G.card by omega)]
    have hratio : (G.card.choose a:ℝ) ≤ 2*((2*s).choose a:ℝ) := by
      have hsub := card_le_card hg
      exact_mod_cast (Nat.choose_le_choose a hsub).trans
        (BranchingPrune.choose_ratio p.large le_rfl p.small)
    refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
    unfold β
    linarith [mul_le_mul_of_nonneg_right hratio p.rp.le]
  obtain ⟨W,hw,hg,hs⟩ := prune p.positive p.large p.budget hsup
  have hc : pool N H δ W ⊆ H := filter_subset _ _
  have hn' : (r:ℝ)*(pool N H δ W).card*γ ≤ ν := by
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card hc)) (by positivity)) p.gp.le) p.fixed
  obtain ⟨F,hF,hh⟩ := choose_final hg (by omega) ha hn' hs p.gp.le
  obtain ⟨hF',hcF⟩ := mem_powersetCard.mp hF
  refine ⟨F,hF'.trans hc,hcF,W,fun x hx => (mem_filter.mp (hF' hx)).2,hh,fun j => ?_⟩
  rw [hcF]
  exact (hw j).shrink hF'

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
