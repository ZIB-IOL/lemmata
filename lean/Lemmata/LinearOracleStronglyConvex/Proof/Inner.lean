module

public import Lemmata.LinearOracleStronglyConvex.Proof.Defs
public import Mathlib.Tactic

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The estimate-sequence induction step (eq:estimate). Q is a convex
constraint such as the current halfspace. `hprox` states the ordering provided
by minimizing the upper quadratic on Q. `hprev` is the previous potential's
strong-convexity bound at z. The new lower model is the atom's exact quadratic. -/
theorem estimate_step {Q : Set E} (hc : Convex ℝ Q) (G Ψ : E → ℝ)
    (w z p grad w' : E) (hw : w ∈ Q) {A a B : ℝ} (hA : 0 ≤ A) (ha : 0 < a)
    (hweight : B*a^2 ≤ (1+A)*(A+a))
    (hp : p = (A/(A+a)) • w + (a/(A+a)) • z)
    (hprev : ∀ t ∈ Q, A*G w + (1+A)/2*‖t-z‖^2 ≤ Ψ t)
    (hconv : G p + ⟪grad,w-p⟫_ℝ ≤ G w)
    (hprox : ∀ v ∈ Q, G w' ≤ G p + ⟪grad,v-p⟫_ℝ + B/2*‖v-p‖^2)
    (t : E) (ht : t ∈ Q) :
    (A+a)*G w' ≤ Ψ t + a*(G p + ⟪grad,t-p⟫_ℝ + ‖t-p‖^2/2) := by
  have hs : 0 < A+a := by linarith
  let v := (A/(A+a)) • w + (a/(A+a)) • t
  have hsum : A/(A+a)+a/(A+a) = 1 := by rw [← add_div, div_self hs.ne']
  have hγ := div_nonneg ha.le hs.le
  have hv : v ∈ Q := hc hw ht (div_nonneg hA hs.le) hγ hsum
  have hdiff : v-p = (a/(A+a)) • (t-z) := by rw [hp]; dsimp [v]; module
  have hlin : (A+a)*⟪grad,v-p⟫_ℝ = A*⟪grad,w-p⟫_ℝ + a*⟪grad,t-p⟫_ℝ := by
    dsimp [v]; simp only [inner_sub_right,inner_add_right,real_inner_smul_right]
    field_simp; ring
  have hquad : (A+a)*B*(a/(A+a))^2 ≤ 1+A := by
    field_simp [hs.ne']; nlinarith only [hweight]
  have hquad' := mul_le_mul_of_nonneg_right hquad (sq_nonneg ‖t-z‖)
  have hnorm : ‖v-p‖^2 = (a/(A+a))^2 * ‖t-z‖^2 := by
    rw [hdiff, norm_smul,Real.norm_eq_abs,abs_of_nonneg hγ,mul_pow]
  have he := mul_le_mul_of_nonneg_left (hprox v hv) hs.le
  rw [hnorm] at he
  nlinarith only [he,hlin,hquad',hprev t ht,mul_le_mul_of_nonneg_left hconv hA,
    mul_nonneg ha.le (sq_nonneg ‖t-p‖)]

/-- The weights actually chosen in the loop satisfy the induction side
condition, and the loop length ensures √A≥8. -/
theorem stage_weights (B : ℝ) (hB : 0 < B) (i : ℕ) :
    let a := ((i:ℝ)+1)/(2*B)
    let A := (i:ℝ)*(i+1)/(4*B)
    B*a^2 ≤ (1+A)*(A+a) ∧
      let N := ⌈16*Real.sqrt B⌉₊; 64 ≤ (N:ℝ)*(N+1)/(4*B) := by
  dsimp only
  constructor
  · have hA : 0 ≤ (i:ℝ)*(i+1)/(4*B) := by positivity
    have h : B*(((i:ℝ)+1)/(2*B))^2 ≤ (i:ℝ)*(i+1)/(4*B)+((i:ℝ)+1)/(2*B) := by
      field_simp; nlinarith [show (0:ℝ) ≤ i by positivity]
    exact h.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  · let N := ⌈16*Real.sqrt B⌉₊
    have hn : 16*Real.sqrt B ≤ (N:ℝ) := Nat.le_ceil _
    have hh := (sq_le_sq₀ (by positivity : 0 ≤ 16*Real.sqrt B) (by positivity : 0 ≤ (N:ℝ))).2 hn
    apply (le_div_iff₀ (by positivity)).2
    change 64*(4*B) ≤ (N:ℝ)*(N+1)
    nlinarith [Real.sq_sqrt hB.le, show (0:ℝ) ≤ N by positivity]

/-- The active-halfspace case in the primal recovery argument: the best
segment point needs no knowledge of δ. The feasible comparison point and its
model value are constructed, not posited. -/
theorem segment_recovery (y c s u : E) {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 ≤ δ)
    (hu : y-c = ℓ • u) : ∃ θ ∈ Set.Icc (0:ℝ) 1,
      qval y (c+θ • (s-c)) ≤ ‖y-s+δ • u‖^2/2 := by
  let θ := ℓ/(ℓ+δ)
  have hd : 0 < ℓ+δ := by linarith
  have h0 : 0 ≤ θ := div_nonneg hℓ.le hd.le
  have h1 : θ ≤ 1 := (div_le_one hd).2 (by linarith)
  refine ⟨θ, ⟨h0,h1⟩, ?_⟩
  have he : (1-θ)*ℓ = θ*δ := by dsimp [θ]; field_simp; ring
  have hy : y = c + ℓ • u := by rw [← hu]; abel
  have hr : y-(c+θ • (s-c)) = θ • (y-s+δ • u) := by
    rw [hy, show c+ℓ • u-(c+θ • (s-c)) = θ • (c+ℓ • u-s) + ((1-θ)*ℓ) • u by module,he]; module
  unfold qval; rw [norm_sub_rev, hr, norm_smul,Real.norm_eq_abs, abs_of_nonneg h0]
  have hn : θ*‖y-s+δ • u‖ ≤ ‖y-s+δ • u‖ := mul_le_of_le_one_left (norm_nonneg _) h1
  exact div_le_div_of_nonneg_right ((sq_le_sq₀ (by positivity) (norm_nonneg _)).2 hn) (by norm_num)

/-- Actual sum of all stage lengths through j; in particular no uncharged
restart. h_j=D/2^j; multiplying the RHS by √(R/D) recovers √(R/h_j). -/
theorem inner_work {R D : ℝ} (hR : 0 < R) (hD : 0 < D) (hDR : D ≤ 2*R) (J : ℕ) :
    (∑ j ∈ Finset.range (J+1), (⌈16*Real.sqrt (1+(R/D)*2^j)⌉₊:ℝ)) ≤
      128*Real.sqrt (R/D)*(Real.sqrt 2)^J := by
  let b := Real.sqrt 2
  have hb : 1 ≤ b := by dsimp [b]; exact Real.one_le_sqrt.mpr (by norm_num)
  have hb' : 7/5 ≤ b := by dsimp [b]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have hb2 : b^2=2 := Real.sq_sqrt (by norm_num)
  have hratio : 1/2 ≤ R/D := (le_div_iff₀ hD).2 (by linarith)
  let t := Real.sqrt (R/D)
  have ht := Real.sq_sqrt (div_nonneg hR.le hD.le)
  change t^2 = _ at ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht1 : 1/2 ≤ t := by nlinarith
  have step (j : ℕ) : (⌈16*Real.sqrt (1+(R/D)*2^j)⌉₊:ℝ) ≤ 32*t*b^j := by
    have hb0 : (1:ℝ) ≤ b^j := one_le_pow₀ hb
    have hx : 1/2 ≤ t*b^j := by nlinarith [mul_le_mul_of_nonneg_left hb0 ht0]
    have hx2 : (t*b^j)^2=(R/D)*2^j := by rw [mul_pow,ht,← pow_mul,Nat.mul_comm j 2,pow_mul,hb2]
    have hsq : 0 ≤ 1+(R/D)*2^j := by positivity
    have hhalf : 1/2 ≤ (R/D)*2^j :=
      hratio.trans (le_mul_of_one_le_right (div_nonneg hR.le hD.le) (one_le_pow₀ (by norm_num)))
    have hs := Real.sq_sqrt hsq
    have hroot : Real.sqrt (1+(R/D)*2^j) ≤ (7/4)*(t*b^j) := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      nlinarith only [hs,hhalf,hx2]
    have hn := Nat.ceil_lt_add_one (show 0 ≤ 16*Real.sqrt (1+(R/D)*2^j) by positivity)
    nlinarith only [hn,hroot,hx]
  change _ ≤ 128*t*b^J
  induction J with
  | zero => simpa using (step 0).trans (by simp; linarith : 32*t*b^0 ≤ 128*t*b^0)
  | succ j ih =>
    rw [Finset.sum_range_succ, pow_succ b]
    have h := step (j+1)
    rw [pow_succ b] at h
    nlinarith only [ih, h, mul_le_mul_of_nonneg_left hb' (show 0 ≤ t*b^j by positivity)]
end Lemmata.LinearOracleStronglyConvex.Proof
