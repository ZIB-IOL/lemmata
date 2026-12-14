module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Sum

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
All finite hypotheses used by the obstruction, including the error
of the final comparison layer. The restriction to the pool of size h
retains every column.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
open SimpleGraph
open Lemmata.SpanningTreeMinSplit (subtourSlack edgeValue Tree)
variable {n : ℕ}
open BranchingMean (peak normalized peak_nn peak_norm norm_nn norm_le peak_place supports
  support_size condition on_layer union_inter)
variable {s r k : ℕ} [NeZero k] {F H S : Finset (Fin n)}
variable {f : Left n r} {v : Right n k r} {t : Layout n k} {j : Fin r}
  {J : Finset (Pos k)} {w : Draw (Role k) F} {o : Fin n → Fin k}
  {W : Fin r → Bank (Fin n)} {N : Finset (Fin n)} {K : ℕ} {δ ρ ν τ : ℝ}
variable {h : ℕ}

structure Limits (n h s k r : ℕ) where
  q : ℕ
  d : ℕ
  K : ℕ
  δ : ℝ
  γ : ℝ
  ρ : ℝ
  ν : ℝ
  τ : ℝ
  support : SupportParams n h r s (4*k-3) d K δ γ ρ ν
  large : 4*k ≤ s
  moment : 0 < q
  room : 3 ≤ ((2*s:ℕ):ℝ)*base q
  fit : 4*(k:ℝ) ≤ ((2*s:ℕ):ℝ)*radius q k
  floor : (2:ℝ)^(4*k)*(1/4)^q ≤ τ
  load : 7/8 + 64 * cost (budget k) (base q) (2*s) 2 2 * δ ≤ 15/16
  select : expense k r (2*s) K (budget k) (2*budget k) (base q) (radius q k) ρ < 1
  small : (2:ℝ)^(4*k)*ν ≤ τ
  pos : 0 < mass s k 1
  ratio : 500*k*mass s k 2 ≤ (500*(k:ℝ)+1)*mass s k 1
  error : (r:ℝ)*((4*k-2)*τ*n) ≤ mass s k 1/4

lemma Limits.select_layout (b : Limits n h s k r) (p : Products H s f v) (hf : F.card = 2*s)
    (hr : Ready N F (4*k-3) b.K b.δ b.ρ b.ν (supports H s f) W) :
    ∃ t : Layout n k, t.pool = F ∧ Prepared H s f b.τ t W := by
  have hs := b.large
  have hk := NeZero.pos k
  have : Nonempty ↥F := Fintype.card_pos_iff.mp (by rw [Fintype.card_coe]; omega)
  have hc := counts (F := F) f b.moment (by rw [hf]; exact b.room)
    (by rw [hf]; exact b.fit) p.left p.left_le b.floor
  obtain ⟨w,o,hw⟩ := LinearLayer.select hc hr (by omega) b.support.rp.le
    (by rw [hf]; exact b.load) (by rw [hf]; exact b.select)
  exact ⟨⟨F,w,hw.inject,o⟩,rfl,hw⟩

theorem Limits.obstruction (b : Limits n H.card s k r) : ¬Represents H s k r := by
  intro h
  obtain ⟨f,v,p⟩ := normalize h
  have hb : SupportParams (univ : Finset (Fin n)).card H.card r s (4*k-3) b.d b.K b.δ b.γ b.ρ b.ν :=
    by rw [card_univ,Fintype.card_fin]; exact b.support
  obtain ⟨F,hf,hcard,W,hr⟩ := prepare hb (subset_univ H) (supports H s f) (support_size H s f)
  obtain ⟨t,rfl,ht⟩ := b.select_layout p hcard hr
  have hn : 0 ≤ b.τ := le_trans (by positivity) b.floor
  exact contradiction_of_mass b.pos b.ratio b.error
    (p.test t hf b.large hcard hr b.small hn ht)

theorem finite_lower (b : Limits n h s k r) (hh : h ≤ H.card) : ¬Represents H s k r := by
  obtain ⟨G,hg⟩ := powersetCard_nonempty.mpr hh
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hg
  subst h
  rintro ⟨u,v,hu,hv,he⟩
  exact b.obstruction ⟨u,v,hu,hv,fun t S hS => he t S (hS.trans hs)⟩

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
