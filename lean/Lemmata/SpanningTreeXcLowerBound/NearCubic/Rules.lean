module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Distance

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
A deterministic rule turns any sample R into at most K additions.
The expected error is over a fresh sample and a uniform core set.
It is counted on all core sets, allowing monotone restriction later.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {γ ρ : ℝ}

omit [DecidableEq V] in
lemma density_nn (G : Finset V) (s : ℕ) (B : Family V) : 0 ≤ density G s B :=
  layer_nonneg fun _ _ => test_nn _

omit [DecidableEq V] in
lemma density_le (hs : s ≤ G.card) (B : Family V) : density G s B ≤ 1 :=
  le_trans (layer_mono (fun _ _ => test_le _)) (layer_const hs 1).le

lemma risk_nn (G : Finset V) (a : ℕ) (B : Family V) (U : Finset V) : 0 ≤ riskAt G a B U :=
  layer_nonneg fun _ _ => test_nn _

lemma risk_le (ha : a ≤ G.card) (B : Family V) (U : Finset V) : riskAt G a B U ≤ 1 :=
  le_trans (layer_mono (fun _ _ => test_le _)) (layer_const ha 1).le

def middle (G : Finset V) (a m : ℕ) (ρ : ℝ) (B : Family V) :=
  (G.powersetCard m).filter (fun U => riskAt G a B U ≤ ρ/4)

structure RepairParams (N G : Finset V) (s a d K : ℕ) (γ ρ : ℝ) : Prop where
  sub : G ⊆ N
  dp : 0 < d
  sp : 0 < s
  fits : d*a+a ≤ s
  space : 4*(s+d*a+a) ≤ 3*G.card
  gp : 0 < γ
  rp : 0 < ρ
  price : K/(d:ℝ) ≤ ρ/16
  tail : (N.card+1:ℝ)*(1/2)^K ≤ γ*ρ/16

namespace RepairParams
variable (p : RepairParams N G s a d K γ ρ)
include p

omit [DecidableEq V] in
lemma fits_layer : s + d*a + a ≤ G.card := by have := p.space; omega

omit [DecidableEq V] in
lemma tiny (h : γ ≤ density G s B) : (1/2:ℝ)^K ≤ density G s B * ρ/16 := by
  have ht := p.tail
  have h' : 0 ≤ (N.card:ℝ)*(1/2)^K := by positivity
  have := mul_le_mul_of_nonneg_right h p.rp.le
  linarith

lemma middle_mass [Fintype V] (h : γ ≤ density G s B) :
    γ/2 ≤ density G (s+d*a+a) (middle G a (s+d*a+a) ρ B) := by
  let m := s+d*a+a
  let E := middle G a m ρ B
  have hs : s ≤ m := by unfold m; omega
  have hg : m ≤ G.card := p.fits_layer
  have hρ := p.rp
  have hc : layer G m (fun U => density U s B * riskAt G a B U) ≤ density G s B * ρ/8 := by
    refine (shadow p.dp p.fits le_rfl hg B K).trans ?_
    linarith [p.tiny h,mul_le_mul_of_nonneg_left p.price (density_nn G s B)]
  have he : layer G m (fun U => density U s B*(ρ/4)) ≤
      layer G m (fun U => test (U ∈ E)*(ρ/4) + density U s B*riskAt G a B U) := by
    apply layer_mono
    intro U hu
    by_cases hm : U ∈ E
    · rw [yes hm,one_mul]
      have hle := density_le (hs.trans (mem_powersetCard.mp hu).2.ge) B
      exact le_add_of_le_of_nonneg (mul_le_of_le_one_left (by positivity) hle)
        (mul_nonneg (density_nn _ _ _) (risk_nn _ _ _ _))
    · rw [no hm,zero_mul,zero_add]
      have hr : ρ/4 ≤ riskAt G a B U :=
        le_of_not_ge (fun hh => hm (mem_filter.mpr ⟨hu,hh⟩))
      exact mul_le_mul_of_nonneg_left hr (density_nn _ _ _)
  rw [layer_post,layer_add,layer_post] at he
  have hb : layer G m (fun U => density U s B) = density G s B :=
    common_mean hs hg _
  rw [hb] at he
  change _ ≤ density G m E * (ρ/4) + _ at he
  apply le_of_mul_le_mul_right _ hρ
  change γ/2 * ρ ≤ density G m E * ρ
  linarith [mul_le_mul_of_nonneg_right h hρ.le]

end RepairParams

def used (B : Family V) := B.biUnion id
abbrev Rule (V : Type) := Finset V → Finset V

def RuleFits (K : ℕ) (B : Family V) (D : Rule V) :=
  ∀ R, (D R).card ≤ K ∧ D R ⊆ used B

lemma restrict_add {R U : Finset V} (h : U ∈ middle G a m ρ B) :
    riskAt G a B (R ∪ ((U \ R) ∩ used B)) ≤ ρ/4 := by
  refine le_trans ?_ (mem_filter.mp h).2
  apply layer_mono
  intro C _
  apply test_mono
  intro hh h'
  obtain ⟨W,hW,hc,hw⟩ := h'
  refine hh ⟨W,hW,hc,?_⟩
  intro v hv
  rcases mem_union.mp (hw hv) with hu|hc
  · refine mem_union_left _ ?_
    by_cases hm : v ∈ R
    · exact mem_union_left _ hm
    exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hu,hm⟩,
      mem_biUnion.mpr ⟨W,hW,hv⟩⟩)
  exact mem_union_right _ hc

def attempt (K : ℕ) (E B : Family V) (R : Finset V) :=
  if h : ∃ U ∈ E, (U \ R).card ≤ K then (h.choose \ R) ∩ used B else ∅

lemma attempt_fits (K : ℕ) (E B : Family V) : RuleFits K B (attempt K E B) := by
  intro R
  unfold attempt
  split
  next h => exact ⟨(card_le_card inter_subset_left).trans h.choose_spec.2,inter_subset_right⟩
  next => simp

lemma trial_risk (ha : a ≤ G.card) (hr : 0 ≤ ρ) (K : ℕ) (R : Finset V) :
    riskAt G a B (R ∪ attempt K (middle G a m ρ B) B R) ≤
      ρ/4 + test (absent (middle G a m ρ B) K R) := by
  unfold attempt
  split
  next h =>
    rw [no (show ¬absent (middle G a m ρ B) K R from fun hh => hh h),add_zero]
    exact restrict_add h.choose_spec.1
  next h =>
    rw [yes (show absent (middle G a m ρ B) K R from h)]
    exact le_add_of_nonneg_of_le (by positivity) (risk_le ha _ _)

theorem repair [Fintype V] (p : RepairParams N G s a d K γ ρ) (h : γ ≤ density G s B) :
    ∃ D : Rule V, RuleFits K B D ∧
      ber N (7/8) (fun R => riskAt G a B (R ∪ D R)) ≤ ρ/2 := by
  let m := s+d*a+a
  let E := middle G a m ρ B
  have hn : 0 < G.card := p.sp.trans_le ((by unfold m; omega : s ≤ m).trans p.fits_layer)
  have hp := p.gp
  have hr := p.rp
  have hg : γ/2 ≤ density G m E := p.middle_mass h
  have he : E.Nonempty := by
    by_contra! hz
    have hh : density G m E = 0 := by simp [density,layer,test,hz]
    linarith
  have hu := distance_tail p.sub p.fits_layer hn p.space he K
  have ha : a ≤ G.card := by have := p.fits_layer; omega
  have hf : ber N (7/8) (fun R => test (absent E K R)) ≤ ρ/4 := by
    apply le_of_mul_le_mul_left _ (show 0 < density G m E by linarith)
    have hsub : (G.card:ℝ) ≤ N.card := by exact_mod_cast card_le_card p.sub
    have hle := mul_le_mul_of_nonneg_right (add_le_add_left hsub 1)
      (by positivity : (0:ℝ) ≤ (1/2)^K)
    refine (hu.trans hle).trans (p.tail.trans ?_)
    linarith [mul_le_mul_of_nonneg_right hg hr.le,mul_pos hp hr]
  refine ⟨attempt K E B,attempt_fits _ _ _,?_⟩
  have hb := ber_mono (G := N) (p := 7/8) (by norm_num) (by norm_num)
    (fun R _ => trial_risk (B := B) (m := m) ha hr.le K R)
  have hlin := ber_lin (G := N) (7/8) 1 1 (fun _ => ρ/4) (fun R => test (absent E K R))
  simp only [one_mul,ber_const] at hlin
  exact hb.trans (hlin.le.trans (by linarith))

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
