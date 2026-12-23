module

public import Lemmata.TspBounds.TspKit.PrismPredictionMean

@[expose] public section

namespace Lemmata.TspBounds

/-! Public marks for a finite population of labels. We rescale by one
factor per label, without knowing any of the short readings. -/
noncomputable section
namespace Prism.Strata
open Tensor Real Finset
open Scalar (Label)
open Prediction (H effect estimate)
open scoped BigOperators
set_option maxHeartbeats 1300000

structure Plan where
  level : Label → ℝ
  scale : Label → ℝ
  levels : ∀ v, level v ∈ Set.Icc (0:ℝ) 0.064
  scales : ∀ v, scale v ∈ Set.Icc (0:ℝ) 1
  empty : ∀ v, v.x = 0 → scale v = 0 ∧ level v = 0

namespace Plan
variable {L : Type} [Fintype L] [Nonempty L] {w : L → Label}

structure Ready (p : Plan) (w : L → Label) : Prop where
  exactLevel : ∀ v, p.scale v ^ 2 * H w v = p.level v
  cost : base w - 0.14*(𝔼 k, p.level (w k)^2) ≤ target

def blank : Plan where
  level _ := 0
  scale _ := 0
  levels _ := by norm_num
  scales _ := by norm_num
  empty _ _ := ⟨rfl,rfl⟩

def rescaled (h : Range w) : Plan where
  level := cap
  scale v := √(cap v/H w v)
  levels := cap_bounds
  scales v := by
    refine ⟨sqrt_nonneg _,sqrt_le_iff.mpr ⟨zero_le_one,?_⟩⟩
    rw [one_pow]
    rcases (Prediction.H_nn w v).eq_or_lt with he|he
    · simp [← he]
    exact (div_le_iff₀ he).mpr (by rw [one_mul];exact Prediction.conditional w h v)
  empty v hv := by simp [cap_zero hv]

theorem exists_ready (h : Enough w) : ∃ p : Plan, p.Ready w := by
  rcases h with h | ⟨hr,hh⟩
  · exact ⟨blank,fun v => by simp [blank],by simpa [blank] using h⟩
  refine ⟨rescaled hr,fun v => ?_,hh⟩
  change √(cap v / H w v) ^ 2 * H w v = cap v
  rw [sq_sqrt (div_nonneg (cap_bounds v).1 (Prediction.H_nn w v))]
  rcases (Prediction.H_nn w v).eq_or_lt with he|he
  · have hh := Prediction.conditional w hr v
    rw [← he,div_zero,zero_mul]
    exact le_antisymm (cap_bounds v).1 (hh.trans_eq he.symm)
  exact div_mul_cancel₀ _ he.ne'

variable (p : Plan)
def eta (v : Label) := 0.38*p.level v
def mark (i : Fin 6) (u : Core Label) (v : Rim Label) (d : Signs) :=
  p.scale (u i)*effect i u v d
def tilt (u : Core Label) (v : Rim Label) (d : Signs) (i : Fin 6) :=
  p.eta (u i) * p.mark i u v d

lemma eta_bounds (v : Label) : p.eta v ∈ Set.Icc (0:ℝ) 0.02432 := by
  unfold eta
  constructor <;> linarith only [(p.levels v).1,(p.levels v).2]

lemma mark_abs (i u v d) : |p.mark i u v d| ≤ 1 := by
  rw [mark,abs_mul,abs_of_nonneg (p.scales _).1]
  exact (mul_le_of_le_one_right (p.scales _).1
    (Prediction.diff_bound (freq_ok u) (Joint.new_ok _ v) _ _)).trans (p.scales _).2
lemma mark_neg (i u v d) : p.mark i u v (shift (delta i) d) = -p.mark i u v d := by
  rw [mark,effect,Prediction.diff_neg,mark,effect,mul_neg]
lemma tilt_abs (u v d i) : |p.tilt u v d i| ≤ 0.02432 := by
  rw [tilt,abs_mul,abs_of_nonneg (p.eta_bounds _).1]
  exact (mul_le_of_le_one_right (p.eta_bounds _).1 (p.mark_abs _ _ _ _)).trans (p.eta_bounds _).2



omit [Nonempty L] in
lemma mark_square (w : L → Label) (v : Label) :
    0.8 * (𝔼 i, 𝔼 a, 𝔼 b : Rim L, 𝔼 d, p.mark i (pin w v i a) (w ∘ b) d ^ 2) =
      p.scale v ^ 2 * H w v := by
  have he (i a) : pin w v i a i = v := Function.update_self _ _ _
  simp only [mark,he,mul_pow,← mul_expect,H]
  ring

omit [Nonempty L] in
lemma mark_product (w : L → Label) (v : Label) :
    0.8 * (𝔼 i, 𝔼 a, 𝔼 b : Rim L, 𝔼 d, p.mark i (pin w v i a) (w ∘ b) d *
        estimate i (pin w v i a) (w ∘ b) d) =
      p.scale v * H w v := by
  have he (i a) : pin w v i a i = v := Function.update_self _ _ _
  simp only [mark,he,mul_assoc,← mul_expect,estimate,effect,Prediction.paired_product,H]
  ring

omit [Nonempty L] in
lemma Ready.paid {p : Plan} (h : p.Ready w) (v : Label) :
    p.level v ≤ 0.8 * (𝔼 i, 𝔼 a, 𝔼 b : Rim L, 𝔼 d, p.mark i (pin w v i a) (w ∘ b) d *
        estimate i (pin w v i a) (w ∘ b) d) := by
  rw [mark_product,← h.exactLevel v]
  rw [sq]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (p.scales _).1 (p.scales _).2)
    (Prediction.H_nn _ _)

end Plan
end Prism.Strata
