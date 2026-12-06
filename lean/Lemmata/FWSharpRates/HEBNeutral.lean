module

public import Lemmata.FWSharpRates.Cover

@[expose] public section

namespace Lemmata.FWSharpRates
open Set Filter Topology

/-- A compact annulus gives a uniform strictly positive radial increment for
any continuous limiting map that is strictly outward off the centre. -/
theorem annular_drift {F : ℝ → ℝ} {l r C ε : ℝ}
    (hc : ContinuousOn F (Icc l r)) (hε : 0 < ε)
    (hout : ∀ y ∈ Icc l r, y ≠ C → |y-C| < |F y-C|) :
    ∃ d > 0, ∀ y ∈ Icc l r, ε ≤ |y-C| → |y-C| + d ≤ |F y-C| := by
  let S := Icc l r ∩ {y : ℝ | ε ≤ |y-C|}
  let H := fun y : ℝ => |F y-C| - |y-C|
  by_cases hn : S.Nonempty
  · have hclosed : IsClosed {y : ℝ | ε ≤ |y-C|} :=
      isClosed_le continuous_const (continuous_id.sub continuous_const).abs
    have hk : IsCompact S := isCompact_Icc.inter_right hclosed
    have hcont : ContinuousOn H S :=
      (((hc.mono inter_subset_left).sub continuousOn_const).abs).sub
        ((continuousOn_id.sub continuousOn_const).abs)
    obtain ⟨z,hz,hm⟩ := hk.exists_isMinOn hn hcont
    have hz0 : z ≠ C := by
      have hh : ε ≤ |z-C| := hz.2
      rintro rfl
      simp only [sub_self,abs_zero] at hh
      linarith
    have hpos : 0 < H z := sub_pos.mpr (hout z hz.1 hz0)
    refine ⟨H z,hpos,fun y hy hrad => ?_⟩
    have hmin : H z ≤ H y := hm (show y ∈ S from ⟨hy,hrad⟩)
    dsimp only [H] at hmin ⊢
    linarith
  · exact ⟨1,by norm_num,fun y hy hrad => (hn ⟨y,hy,hrad⟩).elim⟩

/-- Bounded trapping and vanishing additive errors force convergence even
for a neutral fixed point when the limiting map is strictly outward. -/
theorem trapped_outward_tendsto {F : ℝ → ℝ} {y : ℕ → ℝ} {l r C : ℝ}
    (hc : ContinuousOn F (Icc l r)) (htrap : ∀ n, y n ∈ Icc l r)
    (hout : ∀ z ∈ Icc l r, z ≠ C → |z-C| < |F z-C|)
    (herr : Tendsto (fun n => y (n+1) - F (y n)) atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 C) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨d,hd,hdrift⟩ := annular_drift hc hε hout
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp herr (d/2) (by linarith)
  refine ⟨N,fun n hn => ?_⟩
  rw [Real.dist_eq]
  by_contra! bad
  have grow (k : ℕ) : ε + (k:ℝ)*(d/2) ≤ |y (n+k)-C| := by
    induction k with
    | zero => simpa using bad
    | succ k ih =>
      have step := hdrift (y (n+k)) (htrap _) (show ε ≤ |y (n+k)-C| by
        have hn0 : 0 ≤ (k:ℝ)*(d/2) := by positivity
        linarith)
      have err := hN (n+k) (by omega)
      rw [Real.dist_eq, sub_zero] at err
      have tri := abs_sub_le (F (y (n+k))) (y ((n+k)+1)) C
      rw [abs_sub_comm (F (y (n+k))) (y ((n+k)+1))] at tri
      rw [← Nat.add_assoc]
      push_cast
      linarith
  let M := |l| + |r| + |C|
  have hbound (j : ℕ) : |y j-C| ≤ M := by
    have b := htrap j
    apply abs_le.mpr
    dsimp only [M]
    constructor <;> linarith [b.1,b.2,le_abs_self l,neg_le_abs l,
      le_abs_self r,neg_le_abs r,le_abs_self C,neg_le_abs C,abs_nonneg r,abs_nonneg l]
  obtain ⟨k,hk⟩ := exists_nat_gt ((M-ε)/(d/2))
  have key := (div_lt_iff₀ (show 0 < d/2 by linarith)).mp hk
  linarith [grow k,hbound (n+k)]

/-- Two-step neutral tracking: bounded even iterates, their limiting
composition, and the limiting one-step update imply full convergence. -/
theorem neutral_two_step_tendsto {F H : ℝ → ℝ} {y : ℕ → ℝ} {l r C : ℝ}
    (hc : ContinuousOn H (Icc l r)) (htrap : ∀ n, y (2*n) ∈ Icc l r)
    (hout : ∀ z ∈ Icc l r, z ≠ C → |z-C| < |H z-C|)
    (herr : Tendsto (fun n => y (2*(n+1)) - H (y (2*n))) atTop (𝓝 0))
    (hF : ContinuousAt F C) (hfix : F C = C)
    (hodd : Tendsto (fun n => y (2*n+1) - F (y (2*n))) atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 C) := by
  have even := trapped_outward_tendsto (y := fun n => y (2*n)) hc htrap hout herr
  have hf := hF.tendsto.comp even
  rw [hfix] at hf
  have odd : Tendsto (fun n => y (2*n+1)) atTop (𝓝 C) := by
    simpa only [Function.comp_apply, zero_add,sub_add_cancel] using hodd.add hf
  rw [Metric.tendsto_atTop] at even odd ⊢
  intro ε hε
  obtain ⟨Ne,he⟩ := even ε hε
  obtain ⟨No,ho⟩ := odd ε hε
  refine ⟨2*(max Ne No),fun n hn => ?_⟩
  by_cases hpar : n = 2*(n/2)
  · have h := he (n/2) (by omega)
    simpa only [← hpar] using h
  · have hp : n = 2*(n/2)+1 := by omega
    have h := ho (n/2) (by omega)
    simpa only [← hp] using h

/-- For a cubic normal form, a positive residual coefficient supplies the
strict outward hypothesis, with no linear expansion factor required. -/
theorem neutral_cubic_outward {F : ℝ → ℝ} {y C k : ℝ} (hne : y ≠ C) (hk : 0 < k)
    (hF : F y = y + k*(y-C)^3) : |y-C| < |F y-C| := by
  rw [hF,show y+k*(y-C)^3-C = (y-C)*(1+k*(y-C)^2) by ring,abs_mul]
  have hz : 0 < (y-C)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hp : 0 < k*(y-C)^2 := mul_pos hk hz
  rw [abs_of_pos (by linarith : 0 < 1+k*(y-C)^2)]
  have h := mul_lt_mul_of_pos_left (by linarith : 1 < 1+k*(y-C)^2)
    (abs_pos.mpr (sub_ne_zero.mpr hne))
  simpa using h

end Lemmata.FWSharpRates
