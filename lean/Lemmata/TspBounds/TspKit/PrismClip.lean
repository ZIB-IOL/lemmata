module

public import Lemmata.TspBounds.TspKit.ShiftedTangent
public import Lemmata.TspBounds.TspKit.PrismKnots

@[expose] public section

namespace Lemmata.TspBounds

/-! Raise the internal coordinates to the smallest grid knot.
Both the paired score and the required logarithmic moment permit it. -/
noncomputable section
namespace Prism.Warp
open TspKit LogChord Shifted Tensor Tensor.Pack Real Finset
open scoped BigOperators
set_option maxHeartbeats 1300000
variable {x z : ℝ} {y : Core ℝ} {B : Rim ℝ}

def low : ℝ := 3810/100000
def clip (x : ℝ) := max low x
def kept (x : ℝ) := low ≤ x ∧ x ≤ 1
def X (x : ℝ) := 2*LogChord.inside x
def moment (x : ℝ) := H (X x)
def narrow (x : ℝ) := -15/17 ≤ x ∧ x ≤ 15/17

lemma low_pos : 0 < low := by norm_num [low]
lemma low_kept : kept low := ⟨le_rfl,by norm_num [low]⟩
lemma kept.ok (hx : kept x) : allowed x := ⟨low_pos.le.trans hx.1,hx.2⟩
lemma narrow.ok (hx : narrow x) : bounded x :=
  ⟨le_trans (by norm_num) hx.1,hx.2.trans (by norm_num)⟩
lemma clipped (hx : allowed x) : kept (clip x) :=
  ⟨le_max_left _ _,max_le low_kept.2 hx.2⟩
lemma T_kept (i) : kept (T i) := by
  have hh : ∀ i, 3810 ≤ yy i := by decide +kernel
  exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast hh i) (by norm_num),(T_ok i).2⟩
lemma U_narrow (j) : narrow (U j) := by
  have hh : ∀ j, bb j ≤ 87650 := by decide +kernel
  have he : (bb j:ℝ) ≤ 87650 := by exact_mod_cast hh j
  unfold narrow U
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (bb j)]

lemma X_range (hx : allowed x) : X x ∈ Set.Icc (0:ℝ) 1 := by
  have := hx.1
  unfold X LogChord.inside
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (x-1)]
lemma increase (hx : allowed x) (hz : allowed z) (h : x ≤ z) :
    LogChord.inside x ≤ LogChord.inside z := by
  unfold LogChord.inside
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he := mul_le_mul hx.2 hz.2 hz.1 (by norm_num : (0:ℝ) ≤ 1)
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr he)]
lemma moment_pos (hx : allowed x) : 0 < moment x := H_pos (X_range hx).1
lemma moment_clip (hx : allowed x) {p : Law A}
    (h : Dominates (moment x) (moment ∘ T) p) :
    Dominates (moment (clip x)) (moment ∘ T) p := by
  refine ⟨(moment_pos (clipped hx).ok).le,h.pos,?_⟩
  rcases le_total low x with he|he
  · rw [clip,max_eq_right he]; exact h.bound
  rw [clip,max_eq_left he,← log_le_iff_le_exp (moment_pos low_kept.ok)]
  rw [← p.const_integrate (log (moment low))]
  refine p.integrate_le fun i => log_le_log (moment_pos low_kept.ok) ?_
  simp only [Function.comp_apply,moment,H,X]
  linarith only [increase low_kept.ok (T_ok i) (T_kept i).1]

lemma means (hy : ∀ j, allowed (y j)) (hb : ∀ j, bounded (B j))
    (i : Fin 6) (hz : kept z) (h : y i ≤ z) :
    score y B ≤ score (Function.update y i z) B := by
  have hu : ∀ j, allowed (Function.update y i z j) := by
    intro j
    by_cases hj : j = i
    · subst j;rw [Function.update_self];exact hz.ok
    rw [Function.update_of_ne hj]; exact hy _
  have hp : 0 < LogChord.inside z := div_pos (low_pos.trans_le hz.1) (by positivity)
  have he : Fits (LogChord.inside (y i)) (LogChord.inside z) (LogChord.inside z) 0 :=
    ⟨div_nonneg (hy i).1 (by positivity),hp,hp,le_rfl,by norm_num,
      by simpa [blend,exp_log hp] using increase (hy i) hz.ok h⟩
  have hh := (paired_internal hy hb i).chord he
    (by simpa only [Function.update_eq_self] using sample_pos hy hb)
    (sample_pos hu hb) (sample_pos hu hb)
  simpa only [Function.update_eq_self,blend,sub_zero,one_mul,zero_mul,add_zero,avg,score] using hh

lemma clip_le (hy : ∀ j, allowed (y j)) (hb : ∀ j, bounded (B j)) :
    score y B ≤ score (clip ∘ y) B := by
  let v (s : Finset (Fin 6)) (i : Fin 6) := if i ∈ s then clip (y i) else y i
  have he (s : Finset (Fin 6)) : score y B ≤ score (v s) B := by
    induction s using Finset.induction_on with
    | empty => simp [v]
    | @insert i s hi ih =>
      have hg (j) : allowed (v s j) := by
        unfold v
        split
        · exact (clipped (hy j)).ok
        exact hy _
      have hh : v (insert i s) = Function.update (v s) i (clip (y i)) := by
        funext j
        by_cases h : j = i
        · subst j;simp [v]
        simp [v,h]
      rw [hh]
      exact ih.trans (means hg hb i (clipped (hy i)) (by simp [v,hi,clip]))
  simpa only [show v univ = clip ∘ y by funext j;simp [v]] using he univ

end Prism.Warp
