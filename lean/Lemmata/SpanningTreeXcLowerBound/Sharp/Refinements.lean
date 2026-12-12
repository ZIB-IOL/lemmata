module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Application
public import Lemmata.SpanningTreeXcLowerBound.Sharp.LayerTau
public import Lemmata.SpanningTreeXcLowerBound.Sharp.FractionalUpper
public import Lemmata.SpanningTreeXcLowerBound.Main

@[expose] public section

/-! The refinements, with no auxiliary estimates as hypotheses. -/
namespace Lemmata.SpanningTreeXcLowerBound
open Lemmata.SpanningTreeMinSplit Lemmata.ExtendedFormulations
open scoped Classical
noncomputable section

private def cover_of_dominated {n r : ℕ} (w : Fin r → ℝ) (P : Matrix (Subtour n) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Tree n) ℝ) (h : IsDominatedDecomposition (subtourMatrix n) w P Q) :
    FractionalCover (shallowSubtourMatrix n) (Fin r) where
  rows k := {S | 0 < P S k}
  cols k := {T | 0 < Q k T.val}
  wt := w
  nonneg := h.1
  positive k S hS T hT := (mul_pos hS hT).trans_le (h.2.2.2.1 S T.val k)
  cover := by
    intro S T hp
    change 0 < subtourMatrix n S T.val at hp
    apply le_of_mul_le_mul_right _ hp
    rw [one_mul,Finset.sum_mul]
    conv_lhs => rw [h.2.2.2.2 S T.val]
    refine Finset.sum_le_sum fun k _ => ?_
    change w k * (P S k * Q k T.val) ≤
      {k | 0 < P S k ∧ 0 < Q k T.val}.indicator w k * subtourMatrix n S T.val
    by_cases he : 0 < P S k ∧ 0 < Q k T.val
    · rw [Set.indicator_of_mem (s := {k | 0 < P S k ∧ 0 < Q k T.val}) (a := k) he]
      exact mul_le_mul_of_nonneg_left (h.2.2.2.1 S T.val k) (h.1 k)
    · rw [Set.indicator_of_notMem (s := {k | 0 < P S k ∧ 0 < Q k T.val}) (a := k) he,zero_mul]
      rcases not_and_or.mp he with hn | hn
      · rw [le_antisymm (not_lt.mp hn) (h.2.1 S k),zero_mul,mul_zero]
      · rw [le_antisymm (not_lt.mp hn) (h.2.2.1 k T.val),mul_zero,mul_zero]

private theorem rank_of_scaled {n : ℕ} {c : ℝ}
    (hc : ENNReal.ofReal c ≤ selfScaledBound (subtourMatrix n)) :
    (⌈c⌉₊ : ℕ∞) ≤ nonnegativeRank (subtourMatrix n) := by
  apply le_nonnegativeRank
  intro r F
  have hr := nonnegativeRank_le F
  have hu := (selfScaled_le_nonnegRank (subtourMatrix n)).trans
    (show (nonnegativeRank (subtourMatrix n) : ENNReal) ≤ (r : ENNReal) from by
      simpa using (ENat.toENNReal_mono hr))
  exact ENat.natCast_le_natCast.mpr (Nat.ceil_le.mpr (ENNReal.ofReal_le_natCast.mp (hc.trans hu)))

private theorem subtour_le_full (n : ℕ) :
    nonnegativeRank (subtourMatrix n) ≤ nonnegativeRank (fullSlack n) := by
  apply le_nonnegativeRank
  intro r F
  exact nonnegativeRank_le (k := r) ⟨fun l i => F.left l (.inl i), F.right,
    fun l i => F.left_nonneg l (.inl i), F.right_nonneg, fun i j => F.reconstruct (.inl i) j⟩

private theorem band_of_size {n k : ℕ} {L z : ℝ} (h : Sharp.Regime n 0 L z)
    (hk : L ^ 40 ≤ (k:ℝ)) (hu : (k:ℝ) * L ^ 20 ≤ n) : Sharp.Band n k L ((k:ℝ)/n) := by
  have hn : (0:ℝ) < n := by linarith [h.large.1,h.large.2]
  refine ⟨div_mul_cancel₀ _ hn.ne',hk,?_⟩
  rw [div_mul_eq_mul_div]
  exact (div_le_one hn).mpr hu

private theorem top_layer {n : ℕ} {L z : ℝ} (h : Sharp.Regime n 0 L z) :
    let k := ⌊(n:ℝ)/L^20⌋₊
    Sharp.Band n k L ((k:ℝ)/n) ∧ L - 20*Real.log L - 1 ≤ Real.log k := by
  obtain ⟨hl,hn⟩ := h.large
  have hn0 : (0:ℝ) < n := by linarith
  have hl0 : 0 < L := by linarith
  have h1 : 1 ≤ L := by linarith
  let x := (n:ℝ)/L^20
  have hx : 2*L^40 ≤ x := by
    apply (le_div_iff₀ (show 0 < L^20 by positivity)).mpr
    calc
      _ = 2*L^60 := by ring
      _ ≤ L^61 := by rw [pow_succ]; nlinarith [pow_nonneg hl0.le 60]
      _ ≤ (n:ℝ) := (pow_le_pow_right₀ h1 (by norm_num : 61 ≤ 100)).trans h.hn
  have hx0 : 0 < x := by dsimp [x]; positivity
  have hf : x/2 ≤ (⌊x⌋₊:ℝ) := by
    linarith [Nat.lt_floor_add_one x,one_le_pow₀ (n := 40) h1]
  refine ⟨band_of_size h ((by linarith : L^40 ≤ x/2).trans hf)
    ((le_div_iff₀ (pow_pos hl0 20)).mp (Nat.floor_le hx0.le)),?_⟩
  have he := Real.log_le_log (by positivity : 0 < x/2) hf
  dsimp only [x] at he ⊢
  rw [Real.log_div hx0.ne' (by norm_num),Real.log_div hn0.ne' (pow_ne_zero _ hl0.ne'),
    Real.log_pow,h.hlog] at he
  push_cast at he
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

/-- The leading term of the fractional cover is `choose n 2 * log n`. The lower
bound only needs trees of radius at most two; the upper bound uses all columns. -/
theorem sharp_fractional_cover : SharpFractionalCover := by
  filter_upwards [Sharp.eventually_regime, Filter.eventually_ge_atTop 3] with n h hn
  exact ⟨fun _ _ C => Sharp.fractional_lower h C, Sharp.fractional_upper n hn⟩

/-- Dominated rank-one atoms induce a fractional support cover with the same weights. -/
theorem sharp_selfScaled : SharpSelfScaled := by
  filter_upwards [Sharp.eventually_regime] with n h
  apply (selfScaled_spec.{0,0,0} (subtourMatrix n)).2
  intro r w P Q hd
  exact Sharp.fractional_lower h (cover_of_dominated w P Q hd)

/-- A stronger unrestricted bound for the nonnegative rank and extension complexity. -/
theorem sharp_rank_xc : SharpRankXc := by
  filter_upwards [sharp_selfScaled, Filter.eventually_ge_atTop 3] with n h hn
  have hs := rank_of_scaled h
  have hf := hs.trans (subtour_le_full n)
  exact ⟨hs,hf,hf.trans (rank_le_xc n hn)⟩

/-- A single row size suffices for a logarithmic improvement over dimension. -/
theorem single_layer_lower : SingleLayerLower := by
  filter_upwards [Sharp.eventually_regime] with n h
  intro k hk hu
  have hl := Sharp.one_layer h (band_of_size h hk hu)
  exact ⟨hl, hl.trans (rectangleCover_bound _)⟩

/-- In particular, take `s = floor (n^α)`. -/
theorem polynomial_layer_lower : PolynomialLayerLower := by
  intro α ha ha'
  filter_upwards [Sharp.eventually_regime,Sharp.poly_layer α ha ha'] with n h hk
  obtain ⟨k,he,hb,hlog⟩ := hk
  rw [← he]
  refine le_trans ?_ ((Sharp.one_layer h hb).trans (rectangleCover_bound _))
  exact ENat.natCast_le_natCast.mpr (Nat.ceil_mono
    (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)))

private theorem shallow_le_subtour (n s : ℕ) :
    nonnegativeRank (shallowLayerMatrix n s) ≤ nonnegativeRank (subtourMatrix n) := by
  apply le_nonnegativeRank
  intro r F
  exact nonnegativeRank_le (k := r) ⟨fun l i => F.left l i.val, fun l j => F.right l j.val,
    fun l i => F.left_nonneg l i.val, fun l j => F.right_nonneg l j.val,
    fun i j => F.reconstruct i.val j.val⟩

/-- One layer already attains the full leading lower coefficient. -/
theorem large_single_layer_lower : LargeSingleLayerLower := by
  filter_upwards [Sharp.eventually_regime, Filter.eventually_ge_atTop 3] with n h hn
  obtain ⟨hb,hlog⟩ := top_layer h
  refine ⟨le_trans ?_ (Sharp.one_layer h hb), rectangleCover_bound _, shallow_le_subtour n _,
    subtour_le_full n, rank_le_xc n hn⟩
  exact ENat.natCast_le_natCast.mpr (Nat.ceil_mono
    (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)))

/-- The quadratic bound for `τ₊` on a single layer holds for every admissible size. -/
theorem single_layer_selfScaled_upper : SingleLayerSelfScaledUpper := Sharp.layer_selfScaled_upper

end
end Lemmata.SpanningTreeXcLowerBound
