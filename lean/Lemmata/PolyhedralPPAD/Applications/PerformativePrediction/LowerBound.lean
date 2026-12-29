module

public import Lemmata.PolyhedralPPAD.Applications.CoupledMinMax.Transfer

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Performative prediction: the matching lower bound

Manuscript: Theorem `thm:perflower` (Section 10).

Given a polytope `P ⊆ [0,1]^ι` and a matching matrix `M` on `n = |ι|` coordinates, the hard
instance is:

* domain `X = θP × [0, D/2]²` on the coordinates `ι ⊕ Fin 2` (`dom`);
* the matching `M' = M ⊕ {(1 ← 0)}`, with one extra pair on the last two coordinates (`ext`);
* deterministic data `ξ(x) = (I + sM')x` (`datum`), loss `(α/2)‖u − ξ‖²`, so the frozen
  risk is `R_x(u) = (α/2)‖u − ξ(x)‖²` (`risk`) and the frozen gradient is
  `A_x(u) = α(u − ξ(x))` (`grad`).

Proved here:

* `gap_transfer`: the first-order error at `x = (θu, w)` dominates `αsθ²(v−u)ᵀMu` for every
  `v ∈ P`;
* `residual_bound`: `g(x) ≤ α(D + sD) r(x)` for the retrained point `T(x)` (the exact
  minimizer of `R_x` on `X`);
* `risk_ge`: `reg(x) ≥ (α/2) r(x)²`;
* `perflower_sound`: with `θ = D/(4⌈√n⌉)` and `0 < c₀`, `c₀ < ρ/128`, `2·128²·c₀ < ρ²`, each of
  the three tasks `g ≤ c₀αsD²`, `r ≤ c₀sD`, `reg ≤ c₀αs²D²` forces `gap_P(u;M) ≤ ρ` for the
  decoded `u = θ⁻¹ x|_ι ∈ P`;
* the instance facts: `datum_lipschitz` (`L ≤ 1 + s`), `datum_stretch` (`L ≥ 1 + s/3`), and
  `dom_diam` (diameter `≤ D`).
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Performative

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Source map of `M' = M ⊕ {(1 ← 0)}`. -/
def extSrc (M : Matching ι) : ι ⊕ Fin 2 → Option (ι ⊕ Fin 2)
  | .inl i => (M.src i).map Sum.inl
  | .inr j => if j = 1 then some (.inr 0) else none

/-- The extended matching `M'`. -/
def ext (M : Matching ι) : Matching (ι ⊕ Fin 2) where
  src := extSrc M
  inj := by
    rintro (i | a) (i' | a') (j | b) h h' <;>
      simp only [extSrc, Option.map_eq_some_iff, Sum.inl.injEq, reduceCtorEq, and_false,
        exists_false, Option.some.injEq, Sum.inr.injEq,
        Option.ite_none_right_eq_some] at h h'
    · obtain ⟨j0, hj0, rfl⟩ := h
      obtain ⟨j1, hj1, e⟩ := h'
      rw [M.inj i i' j0 hj0 (e ▸ hj1)]
    · rw [h.1, h'.1]
  sq_zero := by
    rintro (i | a) (j | b) h <;>
      simp only [extSrc, Option.map_eq_some_iff, Sum.inl.injEq, reduceCtorEq, and_false,
        exists_false, Option.ite_none_right_eq_some, Option.some.injEq, Sum.inr.injEq] at h ⊢
    · obtain ⟨j0, hj0, rfl⟩ := h
      simp [M.sq_zero i j0 hj0]
    · rw [← h.2]; simp

/-- Restriction to the polytope coordinates. -/
def res (x : ι ⊕ Fin 2 → ℝ) : ι → ℝ := fun i => x (.inl i)

lemma ext_apply_inl (M : Matching ι) (x : ι ⊕ Fin 2 → ℝ) (i : ι) :
    (ext M).apply x (.inl i) = M.apply (res x) i := by
  unfold Matching.apply
  simp only [ext, extSrc]
  rcases h : M.src i with _ | j <;> simp [h, res]

lemma ext_apply_inr0 (M : Matching ι) (x : ι ⊕ Fin 2 → ℝ) : (ext M).apply x (.inr 0) = 0 := by
  simp [Matching.apply, ext, extSrc]

lemma ext_apply_inr1 (M : Matching ι) (x : ι ⊕ Fin 2 → ℝ) :
    (ext M).apply x (.inr 1) = x (.inr 0) := by
  simp [Matching.apply, ext, extSrc]

/-- The domain `X = θP × [0, D/2]²`. -/
def dom (P : Set (ι → ℝ)) (θ D : ℝ) : Set (ι ⊕ Fin 2 → ℝ) :=
  {x | (∃ u ∈ P, res x = θ • u) ∧ ∀ j, 0 ≤ x (.inr j) ∧ x (.inr j) ≤ D / 2}

/-- Deterministic data `ξ(x) = (I + sM')x`. -/
def datum (M : Matching ι) (s : ℝ) (x : ι ⊕ Fin 2 → ℝ) : ι ⊕ Fin 2 → ℝ :=
  x + s • (ext M).apply x

/-- Frozen risk `R_x(u) = (α/2)‖u − ξ(x)‖²`. -/
noncomputable def risk (M : Matching ι) (α s : ℝ) (x u : ι ⊕ Fin 2 → ℝ) : ℝ :=
  α / 2 * dot (u - datum M s x) (u - datum M s x)

/-- Frozen gradient `A_x(u) = α(u − ξ(x))`. -/
def grad (M : Matching ι) (α s : ℝ) (x u : ι ⊕ Fin 2 → ℝ) : ι ⊕ Fin 2 → ℝ :=
  α • (u - datum M s x)

/-- `g(x) ≤ η`: the first-order error `max_{u∈X} ⟨A_x(x), x − u⟩` is at most `η`. -/
def FirstOrderLE (X : Set (ι ⊕ Fin 2 → ℝ)) (M : Matching ι) (α s : ℝ)
    (x : ι ⊕ Fin 2 → ℝ) (η : ℝ) : Prop :=
  ∀ u ∈ X, dot (grad M α s x x) (x - u) ≤ η

/-- `T(x)`: `p` minimizes the frozen risk on `X`. -/
def IsRetrain (X : Set (ι ⊕ Fin 2 → ℝ)) (M : Matching ι) (α s : ℝ)
    (x p : ι ⊕ Fin 2 → ℝ) : Prop :=
  p ∈ X ∧ ∀ y ∈ X, risk M α s x p ≤ risk M α s x y

/-- Decoder: `u = θ⁻¹ x|_ι`. -/
noncomputable def decode (θ : ℝ) (x : ι ⊕ Fin 2 → ℝ) : ι → ℝ := θ⁻¹ • res x

omit [DecidableEq ι] in
lemma dot_neg_left (x y : ι → ℝ) : dot (-x) y = -dot x y := by
  simp [dot, sum_neg_distrib]

omit [DecidableEq ι] in
lemma dot_sum_type (f g : ι ⊕ Fin 2 → ℝ) :
    dot f g = dot (res f) (res g) + (f (.inr 0) * g (.inr 0) + f (.inr 1) * g (.inr 1)) := by
  simp [dot, res, Fintype.sum_sum_type, Fin.sum_univ_two]

lemma decode_mem {P : Set (ι → ℝ)} {θ D : ℝ} (hθ : θ ≠ 0) {x : ι ⊕ Fin 2 → ℝ}
    (hx : x ∈ dom P θ D) : decode θ x ∈ P ∧ res x = θ • decode θ x := by
  obtain ⟨⟨u, hu, he⟩, _⟩ := hx
  have : decode θ x = u := by
    unfold decode; rw [he, smul_smul, inv_mul_cancel₀ hθ, one_smul]
  rw [this]; exact ⟨hu, he⟩

lemma dom_convex {P : Set (ι → ℝ)} (hP : Convex ℝ P) (θ D : ℝ) : Convex ℝ (dom P θ D) := by
  rintro x ⟨⟨u, hu, he⟩, hb⟩ y ⟨⟨v, hv, hf⟩, hc⟩ a b ha hb' hab
  refine ⟨⟨a • u + b • v, hP hu hv ha hb' hab, ?_⟩, fun j => ⟨?_, ?_⟩⟩
  · funext i
    have h1 := congrFun he i; have h2 := congrFun hf i
    simp only [res, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at h1 h2 ⊢
    rw [h1, h2]; ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [(hb j).1, (hc j).1]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hb j).2 ha
    have h2 := mul_le_mul_of_nonneg_left (hc j).2 hb'
    have : a * (D / 2) + b * (D / 2) = D / 2 := by rw [← add_mul, hab, one_mul]
    linarith

/-- The first-order error at `x = (θu, w)` dominates `αsθ² (v − u)ᵀ M u`. -/
theorem gap_transfer {P : Set (ι → ℝ)} (M : Matching ι) {α s θ D η : ℝ} (hθ : θ ≠ 0)
    {x : ι ⊕ Fin 2 → ℝ} (hx : x ∈ dom P θ D) (hg : FirstOrderLE (dom P θ D) M α s x η) :
    ∀ v ∈ P, α * s * θ ^ 2 * Gain M (decode θ x) v ≤ η := by
  intro v hv
  obtain ⟨hu, he⟩ := decode_mem hθ hx
  set u := decode θ x
  let y : ι ⊕ Fin 2 → ℝ := fun j => match j with
    | .inl i => θ * v i
    | .inr a => x (.inr a)
  have hy : y ∈ dom P θ D := ⟨⟨v, hv, funext fun i => by simp [y, res]⟩, fun j => hx.2 j⟩
  have h := hg y hy
  have e : dot (grad M α s x x) (x - y) = α * s * θ ^ 2 * Gain M u v := by
    have hres : res (x - y) = θ • (u - v) := by
      funext i
      have := congrFun he i
      simp only [res, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, y] at this ⊢
      rw [this]; ring
    have hg' : res (grad M α s x x) = (-(α * s * θ)) • M.apply u := by
      funext i
      have : res (ext M |>.apply x) i = M.apply (res x) i := ext_apply_inl M x i
      simp only [grad, datum, res, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
        at this ⊢
      rw [this, he, Matching.apply_smul]
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [dot_sum_type, hres, hg']
    simp only [Pi.sub_apply, y, sub_self, mul_zero, add_zero]
    unfold Gain
    rw [dot_smul_left, dot_smul_right, dot_comm, ← neg_sub u v, dot_neg_left]
    ring
  linarith

/-! ### Norm bounds on the domain -/

omit [DecidableEq ι] in
lemma dot_le_card {f : ι → ℝ} {c : ℝ} (hf : ∀ i, f i ^ 2 ≤ c) :
    dot f f ≤ Fintype.card ι * c := by
  unfold dot
  calc ∑ i, f i * f i ≤ ∑ _i : ι, c := sum_le_sum fun i _ => by rw [← sq]; exact hf i
    _ = Fintype.card ι * c := by simp

variable {P : Set (ι → ℝ)} {θ D : ℝ}

omit [DecidableEq ι] in
/-- Points of the domain have norm at most `D` when `16θ²n ≤ D²`. -/
lemma dom_norm (hP : P ⊆ cube ι) (hθD : 16 * θ ^ 2 * Fintype.card ι ≤ D ^ 2)
    {x : ι ⊕ Fin 2 → ℝ} (hx : x ∈ dom P θ D) : dot x x ≤ D ^ 2 := by
  obtain ⟨⟨u, hu, he⟩, hb⟩ := hx
  rw [dot_sum_type, he, dot_smul_left, dot_smul_right]
  have h1 : dot u u ≤ Fintype.card ι * 1 :=
    dot_le_card fun i => by nlinarith [(hP hu i).1, (hP hu i).2]
  have h0 := hb 0; have h1' := hb 1
  have hn : (0 : ℝ) ≤ Fintype.card ι := by positivity
  nlinarith [sq_nonneg θ]

omit [DecidableEq ι] in
/-- The domain has diameter at most `D` when `16θ²n ≤ D²`. -/
lemma dom_diam (hP : P ⊆ cube ι) (hθD : 16 * θ ^ 2 * Fintype.card ι ≤ D ^ 2)
    {x y : ι ⊕ Fin 2 → ℝ} (hx : x ∈ dom P θ D) (hy : y ∈ dom P θ D) :
    dot (x - y) (x - y) ≤ D ^ 2 := by
  obtain ⟨⟨u, hu, he⟩, hb⟩ := hx
  obtain ⟨⟨v, hv, hf⟩, hc⟩ := hy
  have hr : res (x - y) = θ • (u - v) := by
    funext i
    have h1 := congrFun he i; have h2 := congrFun hf i
    simp only [res, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    rw [h1, h2]; ring
  rw [dot_sum_type, hr, dot_smul_left, dot_smul_right]
  have h1 : dot (u - v) (u - v) ≤ Fintype.card ι * 1 :=
    dot_le_card fun i => by
      simp only [Pi.sub_apply]
      nlinarith [(hP hu i).1, (hP hu i).2, (hP hv i).1, (hP hv i).2]
  simp only [Pi.sub_apply]
  have := hb 0; have := hb 1; have := hc 0; have := hc 1
  have hn : (0 : ℝ) ≤ Fintype.card ι := by positivity
  nlinarith [sq_nonneg θ]

/-! ### The retrained point -/

omit [DecidableEq ι] in
/-- The minimizer of a squared distance on a convex set satisfies the projection inequality. -/
lemma vi_of_min {X : Set (ι ⊕ Fin 2 → ℝ)} (hX : Convex ℝ X) {ξ p : ι ⊕ Fin 2 → ℝ}
    (hp : p ∈ X) (hmin : ∀ y ∈ X, dot (p - ξ) (p - ξ) ≤ dot (y - ξ) (y - ξ)) :
    ∀ y ∈ X, dot (y - p) (ξ - p) ≤ 0 := by
  intro y hy
  set a := dot (y - p) (ξ - p)
  set b := dot (y - p) (y - p)
  have hb : 0 ≤ b := dot_self_nonneg _
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → 2 * t * a ≤ t ^ 2 * b := by
    intro t ht0 ht1
    have hz : (1 - t) • p + t • y ∈ X := hX hp hy (by linarith) ht0.le (by ring)
    have h := hmin _ hz
    have e : (1 - t) • p + t • y - ξ = (p - ξ) + t • (y - p) := by
      funext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e] at h
    simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right] at h
    have e2 : dot (p - ξ) (y - p) = -a := by
      simp only [a, dot, ← sum_neg_distrib]
      exact sum_congr rfl fun j _ => by simp only [Pi.sub_apply]; ring
    rw [e2, dot_comm (y - p) (p - ξ), e2] at h
    nlinarith
  by_contra hcon
  push Not at hcon
  rcases eq_or_lt_of_le hb with hb0 | hbpos
  · have := key 1 one_pos le_rfl; rw [← hb0] at this; nlinarith
  · set t := min 1 (a / b)
    have ht0 : 0 < t := lt_min one_pos (div_pos hcon hbpos)
    have ht1 : t ≤ 1 := min_le_left _ _
    have hta : t * b ≤ a := by
      have := mul_le_mul_of_nonneg_right (min_le_right 1 (a / b)) hbpos.le
      rwa [div_mul_cancel₀ _ hbpos.ne'] at this
    have := key t ht0 ht1
    nlinarith

omit [DecidableEq ι] in
lemma vi_of_retrain {X : Set (ι ⊕ Fin 2 → ℝ)} (hX : Convex ℝ X) {M : Matching ι} {α s : ℝ}
    (hα : 0 < α) {x p : ι ⊕ Fin 2 → ℝ} (hp : IsRetrain X M α s x p) :
    ∀ y ∈ X, dot (y - p) (datum M s x - p) ≤ 0 :=
  vi_of_min hX hp.1 fun y hy => by
    have := hp.2 y hy; unfold risk at this
    exact le_of_mul_le_mul_left this (by positivity)

omit [DecidableEq ι] in
lemma dot_three (ξ x p u : ι ⊕ Fin 2 → ℝ) :
    dot (x - ξ) (x - u) = dot (ξ - p) (u - p) + dot (p - x) (u - p) + dot (ξ - x) (p - x) := by
  simp only [dot, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by simp only [Pi.sub_apply]; ring

/-- `g(x) ≤ α(D + sD)·r(x)` (via `lem:projection` in the Euclidean case). -/
theorem residual_bound (hP : P ⊆ cube ι) (hPc : Convex ℝ P) (hD : 0 ≤ D)
    (hθD : 16 * θ ^ 2 * Fintype.card ι ≤ D ^ 2) (M : Matching ι) {α s : ℝ} (hα : 0 < α)
    (hs : 0 ≤ s) {x p : ι ⊕ Fin 2 → ℝ} (hx : x ∈ dom P θ D)
    (hp : IsRetrain (dom P θ D) M α s x p) :
    FirstOrderLE (dom P θ D) M α s x (α * (D + s * D) * l2 (x - p)) := by
  intro u hu
  have hvi := vi_of_retrain (dom_convex hPc θ D) hα hp u hu
  have hg : dot (grad M α s x x) (x - u) = α * dot (x - datum M s x) (x - u) := by
    unfold grad; rw [dot_smul_left]
  rw [hg, dot_three (datum M s x) x p u]
  have h2 : dot (p - x) (u - p) ≤ l2 (x - p) * D := by
    refine (dot_le_l2_mul _ _).trans ?_
    rw [l2_sub_comm p x]
    exact mul_le_mul_of_nonneg_left ((l2_le_iff hD).mpr (dom_diam hP hθD hu hp.1)) (l2_nonneg _)
  have hξ : datum M s x - x = s • (ext M).apply x := by unfold datum; abel
  have h3 : dot (datum M s x - x) (p - x) ≤ s * D * l2 (x - p) := by
    refine (dot_le_l2_mul _ _).trans ?_
    rw [hξ, l2_smul, abs_of_nonneg hs, l2_sub_comm p x]
    have : l2 ((ext M).apply x) ≤ D :=
      (Matching.l2_apply_le _ x).trans ((l2_le_iff hD).mpr (dom_norm hP hθD hx))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hs) (l2_nonneg _)
  rw [dot_comm] at hvi
  have hsum : dot (datum M s x - p) (u - p) + dot (p - x) (u - p) + dot (datum M s x - x) (p - x)
      ≤ (D + s * D) * l2 (x - p) := by linarith
  have := mul_le_mul_of_nonneg_left hsum hα.le
  linarith

/-- `reg(x) ≥ (α/2)·r(x)²`. -/
theorem risk_ge (hPc : Convex ℝ P) (M : Matching ι) {α s : ℝ} (hα : 0 < α)
    {x p : ι ⊕ Fin 2 → ℝ} (hx : x ∈ dom P θ D) (hp : IsRetrain (dom P θ D) M α s x p) :
    α / 2 * l2 (x - p) ^ 2 ≤ risk M α s x x - risk M α s x p := by
  have hvi := vi_of_retrain (dom_convex hPc θ D) hα hp x hx
  set ξ := datum M s x
  have e : dot (x - ξ) (x - ξ) = dot (x - p) (x - p) + dot (p - ξ) (p - ξ) - 2 * dot (x - p) (ξ - p) := by
    simp only [dot, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by simp only [Pi.sub_apply]; ring
  unfold risk
  rw [e, l2_sq]
  nlinarith

/-! ### Soundness of the reduction -/

omit [DecidableEq ι] in
lemma FirstOrderLE.mono {X : Set (ι ⊕ Fin 2 → ℝ)} {M : Matching ι} {α s : ℝ}
    {x : ι ⊕ Fin 2 → ℝ} {η η' : ℝ} (h : FirstOrderLE X M α s x η) (hle : η ≤ η') :
    FirstOrderLE X M α s x η' := fun u hu => (h u hu).trans hle

/-- From a first-order bound `κ·αsD²` to a gap bound `64κ` (with `D² ≤ 64θ²n`). -/
theorem gap_of_firstOrder (M : Matching ι) {α s κ : ℝ} (hα : 0 < α) (hs : 0 < s)
    (hθ : θ ≠ 0) (hn : 0 < Fintype.card ι) (hDθ : D ^ 2 ≤ 64 * θ ^ 2 * Fintype.card ι)
    (hκ : 0 ≤ κ) {x : ι ⊕ Fin 2 → ℝ} (hx : x ∈ dom P θ D)
    (hg : FirstOrderLE (dom P θ D) M α s x (κ * α * s * D ^ 2)) :
    GapLE P M (decode θ x) (64 * κ) := by
  intro v hv
  have h := gap_transfer M hθ hx hg v hv
  have hnr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have hθ2 : 0 < θ ^ 2 := by positivity
  rw [gain_eq, div_le_iff₀ hnr]
  have h' : α * s * (θ ^ 2 * Gain M (decode θ x) v) ≤ α * s * (κ * D ^ 2) := by
    linarith
  have h'' := le_of_mul_le_mul_left h' (by positivity)
  have : κ * D ^ 2 ≤ κ * (64 * θ ^ 2 * Fintype.card ι) := mul_le_mul_of_nonneg_left hDθ hκ
  nlinarith

/-- The choice `θ = D/(4⌈√n⌉)` satisfies both scale conditions. -/
lemma theta_bounds {n : ℕ} (hn : 0 < n) {D : ℝ} (hD : 0 < D) :
    16 * (D / (4 * ⌈Real.sqrt n⌉₊)) ^ 2 * n ≤ D ^ 2 ∧
      D ^ 2 ≤ 64 * (D / (4 * ⌈Real.sqrt n⌉₊)) ^ 2 * n := by
  obtain ⟨h1, h2⟩ := MinMax.ceil_sqrt_bounds hn
  set q : ℝ := ((⌈Real.sqrt n⌉₊ : ℕ) : ℝ)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : Real.sqrt n ^ 2 = n := Real.sq_sqrt hnr.le
  have hq : 0 < q := lt_of_lt_of_le (Real.sqrt_pos.mpr hnr) h1
  have hnq : (n : ℝ) ≤ q ^ 2 := by
    rw [← hs]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  constructor
  · rw [div_pow, mul_pow]
    rw [show 16 * (D ^ 2 / (4 ^ 2 * q ^ 2)) * n = D ^ 2 * (n / q ^ 2) by field_simp; ring]
    have : (n : ℝ) / q ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hnq
    nlinarith [sq_nonneg D]
  · rw [div_pow, mul_pow]
    rw [show 64 * (D ^ 2 / (4 ^ 2 * q ^ 2)) * n = D ^ 2 * (4 * n / q ^ 2) by field_simp; ring]
    have : 1 ≤ 4 * (n : ℝ) / q ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
    nlinarith [sq_nonneg D]

/-- `thm:perflower`, soundness: with `θ = D/(4⌈√n⌉)`, each of the three tasks forces a gap at
most `ρ` for the decoded point. -/
theorem perflower_sound (hP : P ⊆ cube ι) (hPc : Convex ℝ P) (M : Matching ι)
    (hn : 0 < Fintype.card ι) {ρ c₀ α s : ℝ} (hc0 : 0 < c₀) (hc1 : c₀ < ρ / 128)
    (hc2 : 2 * 128 ^ 2 * c₀ < ρ ^ 2) (hα : 0 < α) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hD : 0 < D) (hθdef : θ = D / (4 * ⌈Real.sqrt (Fintype.card ι)⌉₊))
    {x p : ι ⊕ Fin 2 → ℝ} (hx : x ∈ dom P θ D) (hp : IsRetrain (dom P θ D) M α s x p) :
    decode θ x ∈ P ∧
    (FirstOrderLE (dom P θ D) M α s x (c₀ * α * s * D ^ 2) → GapLE P M (decode θ x) ρ) ∧
    (l2 (x - p) ≤ c₀ * s * D → GapLE P M (decode θ x) ρ) ∧
    (risk M α s x x - risk M α s x p ≤ c₀ * α * s ^ 2 * D ^ 2 → GapLE P M (decode θ x) ρ) := by
  obtain ⟨hθD, hDθ⟩ := theta_bounds hn hD
  rw [← hθdef] at hθD hDθ
  have hθ : θ ≠ 0 := by
    rw [hθdef]; apply div_ne_zero hD.ne'
    have : (0 : ℝ) < ⌈Real.sqrt (Fintype.card ι)⌉₊ := by
      have h := (MinMax.ceil_sqrt_bounds hn).1
      exact lt_of_lt_of_le (Real.sqrt_pos.mpr (by exact_mod_cast hn)) h
    positivity
  have hρ : 0 < ρ := by linarith
  -- the residual case, as a function of the residual
  have hres : ∀ r, 0 ≤ r → l2 (x - p) ≤ r * s * D →
      GapLE P M (decode θ x) (64 * (2 * r)) := by
    intro r hr hl
    apply gap_of_firstOrder M hα hs0 hθ hn hDθ (by positivity) hx
    refine (residual_bound hP hPc hD.le hθD M hα hs0.le hx hp).mono ?_
    have h1 : D + s * D ≤ 2 * D := by nlinarith
    calc α * (D + s * D) * l2 (x - p) ≤ α * (2 * D) * (r * s * D) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hα.le) hl (l2_nonneg _) (by positivity)
      _ = 2 * r * α * s * D ^ 2 := by ring
  refine ⟨(decode_mem hθ hx).1, fun hg => ?_, fun hl => ?_, fun hr => ?_⟩
  · exact GapLE.mono (gap_of_firstOrder M hα hs0 hθ hn hDθ hc0.le hx hg) (by linarith)
  · exact GapLE.mono (hres c₀ hc0.le hl) (by linarith)
  · have hrg := risk_ge hPc M hα hx hp
    have hsq : l2 (x - p) ^ 2 ≤ (Real.sqrt (2 * c₀) * s * D) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have : α / 2 * l2 (x - p) ^ 2 ≤ c₀ * α * s ^ 2 * D ^ 2 := hrg.trans hr
      nlinarith
    have hl : l2 (x - p) ≤ Real.sqrt (2 * c₀) * s * D :=
      (pow_le_pow_iff_left₀ (l2_nonneg _) (by positivity) two_ne_zero).mp hsq
    refine GapLE.mono (hres _ (Real.sqrt_nonneg _) hl) ?_
    have : Real.sqrt (2 * c₀) < ρ / 128 := by
      rw [Real.sqrt_lt' (by positivity)]; nlinarith
    linarith

/-! ### The instance: sensitivity and loss constants -/

/-- The data map is `(1 + s)`-Lipschitz: `L ≤ 1 + s`. -/
theorem datum_lipschitz (M : Matching ι) {s : ℝ} (hs : 0 ≤ s) (x y : ι ⊕ Fin 2 → ℝ) :
    l2 (datum M s x - datum M s y) ≤ (1 + s) * l2 (x - y) := by
  have e : datum M s x - datum M s y = (x - y) + s • (ext M).apply (x - y) := by
    unfold datum; rw [Matching.apply_sub]; funext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e]
  refine (l2_add_le _ _).trans ?_
  rw [l2_smul, abs_of_nonneg hs]
  have := Matching.l2_apply_le (ext M) (x - y)
  nlinarith

/-- The extra pair stretches `(1,1)` by at least `1 + s/3`, so the sensitivity is `≥ 1 + s/3`. -/
theorem datum_stretch (M : Matching ι) {s : ℝ} (hs : 0 ≤ s) :
    let v : ι ⊕ Fin 2 → ℝ := fun j => match j with | .inl _ => 0 | .inr _ => 1
    dot v v = 2 ∧ (1 + s / 3) ^ 2 * dot v v ≤ dot (datum M s v) (datum M s v) := by
  intro v
  have hres : res v = 0 := funext fun i => rfl
  have h0 : datum M s v (.inr 0) = 1 := by simp [datum, ext_apply_inr0, v]
  have h1 : datum M s v (.inr 1) = 1 + s := by simp [datum, ext_apply_inr1, v]
  have hl : res (datum M s v) = 0 := by
    funext i
    simp only [res, datum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ext_apply_inl, hres,
      Matching.apply_zero]
    simp [v]
  refine ⟨?_, ?_⟩
  · rw [dot_sum_type, hres]; simp [dot, v]; norm_num
  · rw [dot_sum_type, dot_sum_type, hres, hl, h0, h1]
    simp [dot, v]
    nlinarith

omit [DecidableEq ι] in
/-- The loss `(α/2)‖u − ξ‖²` is `α`-strongly convex with `α`-Lipschitz gradient in `u` and in
the datum, so `β = α`. -/
theorem grad_constants (M : Matching ι) (α s : ℝ) (x y u u' : ι ⊕ Fin 2 → ℝ) :
    grad M α s x u - grad M α s x u' = α • (u - u') ∧
      grad M α s x u - grad M α s y u = α • (datum M s y - datum M s x) := by
  unfold grad
  constructor <;> (funext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)

end Lemmata.PolyhedralPPAD.Performative
