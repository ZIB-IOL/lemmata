module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Prepare
public import Lemmata.SpanningTreeXcLowerBound.Sharp.Graph
public import Lemmata.SpanningTreeXcLowerBound.Sharp.Ground
public import Lemmata.SpanningTreeXcLowerBound.Sharp.Boost
public import Lemmata.SpanningTreeXcLowerBound.Sharp.Robust
public import Lemmata.SpanningTreeXcLowerBound.Sharp.Penalties
public import Lemmata.SpanningTreeXcLowerBound.Sharp.Requests
public import Lemmata.SpanningTreeXcLowerBound.Sharp.Failures
public import Lemmata.SpanningTreeXcLowerBound.Sharp.TwoLevel
public import Lemmata.SpanningTreeXcLowerBound.Sharp.Scales
public import Lemmata.SpanningTreeXcLowerBound.Sharp.Integrate
public import Lemmata.SpanningTreeXcLowerBound.Sharp.Deletion
public import Lemmata.SpanningTreeXcLowerBound.Sharp.FractionalCharge
public import Lemmata.SpanningTreeXcLowerBound.Sharp.SumCost

@[expose] public section

/-! Assemble the finite estimates. The two applications use the same prepared ground,
link scores, and penalty bound. The integral application takes the thresholds in turn
at a fixed row size; the fractional application takes the sampling rates in turn. -/
namespace Lemmata.SpanningTreeXcLowerBound.Sharp
open Lemmata.SpanningTreeMinSplit Finset
open scoped Classical
noncomputable section

variable {n r k U : ℕ} {L z p m : ℝ}

theorem prepare_cover (h : Regime n 0 L z) (hr : r ≤ n^12)
    (B : Fin r → Finset (Fin n) → Prop) :
    ∃ A X, Prepared A X L z ∧ Planted B A X z :=
  prepare h hr (fun A => find_ground h hr A rooted_graph_bound amplification delete_prob
    lower_tail prob_compl) B

lemma Regime.large (h : Regime n 0 L z) : 100 ≤ L ∧ L ≤ (n:ℝ) := by
  have hL : 100 ≤ L := (by norm_num : (100:ℝ) ≤ 10^20).trans h.hL
  have hpow : L ≤ L^100 := by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ L) (by norm_num : 1 ≤ 100)
  exact ⟨hL,hpow.trans h.hn⟩

lemma Band.parameters (h : Regime n 0 L z) (hb : Band n k L p) :
    0 < p ∧ p ≤ 1/16 ∧ k+2 < n := by
  obtain ⟨hl,hn⟩ := h.large
  have hl0 : 0 < L := by linarith
  have hp : 0 < p := pos_of_mul_pos_left (hb.hp.trans_gt ((pow_pos hl0 40).trans_le hb.hk))
    (Nat.cast_nonneg _)
  have hpow : L ≤ L^20 := by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ L) (by norm_num : 1 ≤ 20)
  have hs : p ≤ 1/16 := by nlinarith [hb.hpL]
  refine ⟨hp, hs, ?_⟩
  have : (k:ℝ)+2 < n := by nlinarith [hb.hp]
  exact_mod_cast this

private theorem total_penalty (h : Regime n 0 L z) (hb : Band n k L p)
    (A : Finset (Fin n) → Prop) (X : Finset (Fin n)) (ht : Trimmed A z) (U : ℕ) :
    spineSum X (penalty A X z p U) ≤
      10^12 * ((n:ℝ) * (U:ℝ) * (p/z)^2 + (U:ℝ)^2 * p / z^4) := by
  have hL := h.large.1
  have h1 : 1 ≤ L := by linarith
  have h5 : L ≤ L^5 := by simpa using pow_le_pow_right₀ h1 (by norm_num : 1 ≤ 5)
  have h5p : 0 < L^5 := by linarith
  have hz : 0 < z := by rw [h.hz]; positivity
  have hz1 : z ≤ 1/4 := by rw [h.hz]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hV : 4 ≤ (Fintype.card (Fin n) : ℝ)*z := by
    rw [Fintype.card_fin,h.hz,mul_one_div]
    apply (le_div_iff₀ h5p).mpr
    have hl := (pow_le_pow_right₀ h1 (by norm_num : 6 ≤ 100)).trans h.hn
    nlinarith
  obtain ⟨hp,hp1,_⟩ := Band.parameters h hb
  have he := exceptional_count (boost_single prob_rate_mono prob_union_product)
    (boost_matching prob_rate_mono prob_union_product) prob_rate_mono A hz hz1
  have hr := rich_count (boost_single prob_rate_mono prob_union_product)
    (boost_matching prob_rate_mono prob_union_product) prob_rate_mono A hz hz1 hV ht
  simpa only [Fintype.card_fin] using penalty_sum A X U hz hz1 hp hp1 he hr

private theorem requests (h : Regime n 0 L z) (hb : Band n k L p) (ht : Threshold n U L p)
    (A : Finset (Fin n) → Prop) (X : Finset (Fin n)) (b a t : Fin n) (hv : Valid X b a t) :
    prob (4*p) (Request A X z k U b a t) ≤ penalty A X z p U b a t :=
  request_bound h hb ht A X b a t hv prob_rate_mono sparse_prob prob_subset prob_insert two_level

/-- On one layer, summing over exclusion-size thresholds forces the full harmonic price. -/
theorem layer_paid (h : Regime n 0 L z) (hb : Band n k L p) (hr : (r:ℝ) ≤ (n:ℝ)^2*L)
    (A : Fin r → Finset (Fin n) → Prop) (X : Finset (Fin n)) (hx : Prepared A X L z)
    (hc : ∀ b a t, Valid X b a t → ∀ R, Fits X b a t R → R.card = k →
      ∃ i, Capture (A i) X z b a t R) : Paid n r L 1 (Real.log k - 34*Real.log L - 5) := by
  have h' : Regime n r L z := ⟨h.hL,h.hn,h.hlog,h.hz,hr⟩
  obtain ⟨D,W,hi,hu⟩ := layer_interval h hb
  refine paid_layer h hx hi ?_
  intro U hU
  have ht := hu U hU
  refine layer_sum h A X hx hr hb ht ?_ (spine_count X)
    (fun i => total_penalty h hb (A i) X (hx.trimmed i) U)
  intro b a t hv
  apply evade h' hb ht A X hx.size b a t hv (hc b a t hv)
  exact ⟨fun i => requests h hb ht (A i) X b a t hv,
    fun i => request_half h hb ht (A i) X b a t,
    fun i W hw ha hb' hs hd _ hq hq' => failure_bound h hb ht (A i) X W b a t hv hw ha hb' hs hd hq hq',
    harris_choice,fun W => slice_tilt W k,lower_tail⟩

/-- For a multicover, sum the marked-neighbor estimates over the discrete sampling rates. -/
theorem global_paid (h : Regime n 0 L z) (hm : 1 ≤ m) (hr : r ≤ n^12)
    (hr' : (r:ℝ) ≤ 2*m*(n:ℝ)^2*L) (A : Fin r → Finset (Fin n) → Prop)
    (X : Finset (Fin n)) (hx : Prepared A X L z)
    (hc : ∀ b a t, Valid X b a t → ∀ R, Fits X b a t R →
      m ≤ ∑ i, if Capture (A i) X z b a t R then (1:ℝ) else 0) :
    Paid n r L m (L - 60*Real.log L - 5) := by
  obtain ⟨D,W,hi,hb⟩ := global_interval h
  have hW := (Band.parameters h (hb W (mem_Icc.mpr ⟨hi.2.1,le_rfl⟩))).2.2
  refine paid_global h hx hm hi (by omega) ?_
  intro k hk
  have hband := hb k hk
  obtain ⟨U,ht,hu,hu'⟩ := fractional_threshold h hband
  refine global_sum h A X hx hm hr' hband ht hu hu' ?_ (spine_count X)
    (fun i => total_penalty h hband (A i) X (hx.trimmed i) U)
  intro b a t hv
  exact charge h hband ht hm hr A X hx.size b a t hv (hc b a t hv)
    (fun hb ht => requests h hb ht) (fun hb ht => failure_bound h hb ht)
    prob_rate_mono prob_insert prob_subset prob_compl

end
end Lemmata.SpanningTreeXcLowerBound.Sharp
