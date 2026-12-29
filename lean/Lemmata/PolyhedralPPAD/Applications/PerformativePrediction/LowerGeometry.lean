module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.LowerBound

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
The domain and sensitivity promises of `thm:perflower`. Both lower bounds use the
same two feasible deployments. For deterministic data, the only coupling transports
unit mass between the two data points, so the distance used here is their Euclidean
distance. All Euclidean lengths are `l2`, including on a sum of coordinate types.
-/

open Finset
noncomputable section
namespace Lemmata.PolyhedralPPAD.Performative

variable {ι : Type} {P : Set (ι → ℝ)} {θ D s α : ℝ}

/-- Assemble a deployment, leaving the two extra coordinates free. -/
def joinPoint (θ : ℝ) (u : ι → ℝ) (w : Fin 2 → ℝ) : ι ⊕ Fin 2 → ℝ :=
  Sum.elim (θ • u) w

lemma join_mem {u : ι → ℝ} (hu : u ∈ P) {w : Fin 2 → ℝ}
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ D / 2) : joinPoint θ u w ∈ dom P θ D :=
  ⟨⟨u, hu, rfl⟩, hw⟩

theorem compact_dom (hc : IsCompact P) (θ D : ℝ) : IsCompact (dom P θ D) := by
  let B := Set.pi Set.univ fun _ : Fin 2 => Set.Icc (0 : ℝ) (D / 2)
  let f := fun z : (ι → ℝ) × (Fin 2 → ℝ) => joinPoint θ z.1 z.2
  have he : dom P θ D = f '' (P ×ˢ B) := by
    ext x
    constructor
    · rintro ⟨⟨u, hu, h⟩, hw⟩
      refine ⟨(u, fun i => x (.inr i)), ⟨hu, fun i _ => hw i⟩, ?_⟩
      funext i
      cases i with
      | inl j => exact (congrFun h j).symm
      | inr j => rfl
    · rintro ⟨⟨u,w⟩, ⟨hu,hw⟩, rfl⟩
      exact join_mem hu fun i => hw i (Set.mem_univ _)
  have hf : Continuous f := by
    apply continuous_pi
    rintro (i | j)
    · change Continuous (fun z : (ι → ℝ) × (Fin 2 → ℝ) => θ * z.1 i)
      fun_prop
    · change Continuous (fun z : (ι → ℝ) × (Fin 2 → ℝ) => z.2 j)
      fun_prop
  rw [he]
  exact (hc.prod (isCompact_univ_pi fun _ => isCompact_Icc)).image hf

variable [Fintype ι]

/-- The sharper upper bound used in the proof, `D √(1/16 + 1/2) = 3D/4`. -/
theorem diameter_upper (hc : P ⊆ cube ι) (hD : 0 < D)
    (ht : 16 * θ ^ 2 * Fintype.card ι ≤ D ^ 2)
    {x y : ι ⊕ Fin 2 → ℝ} (hx : x ∈ dom P θ D) (hy : y ∈ dom P θ D) :
    l2 (x - y) ≤ 3 * D / 4 := by
  obtain ⟨⟨u, hu, eu⟩, bx⟩ := hx
  obtain ⟨⟨v, hv, ev⟩, by'⟩ := hy
  have hr : res (x - y) = θ • (u - v) := by
    change res x - res y = _
    rw [eu, ev, smul_sub]
  have hb (j : Fin 2) : (x (.inr j) - y (.inr j)) ^ 2 ≤ (D / 2) ^ 2 := by
    nlinarith [(bx j).1, (bx j).2, (by' j).1, (by' j).2]
  have h := mul_le_mul_of_nonneg_left
    (dot_self_le_of_supLE (cube_sub_supLE (hc hv) (hc hu))) (sq_nonneg θ)
  rw [l2_le_iff (by positivity), dot_sum_type, hr, dot_smul_left, dot_smul_right]
  simp only [Pi.sub_apply]
  nlinarith [hb 0, hb 1]

variable [DecidableEq ι]

/-- Opposite corners over the *same* core point give distance `D/√2` and
the exact squared expansion factor `1+s+s²/2`. -/
theorem feasible_pair (hne : P.Nonempty) (θ : ℝ) (hD : 0 < D) (M : Matching ι) (s : ℝ) :
    ∃ x ∈ dom P θ D, ∃ y ∈ dom P θ D,
      l2 (x - y) ^ 2 = D ^ 2 / 2 ∧
      l2 (datum M s x - datum M s y) ^ 2 = (1 + s + s ^ 2 / 2) * l2 (x - y) ^ 2 := by
  obtain ⟨u, hu⟩ := hne
  let x := joinPoint θ u (fun _ => D / 2)
  let y := joinPoint θ u (fun _ => 0)
  refine ⟨x, join_mem hu (fun _ => ⟨by positivity, le_rfl⟩),
    y, join_mem hu (fun _ => ⟨le_rfl, by positivity⟩), ?_⟩
  have hxy : res (x - y) = 0 := sub_self (θ • u)
  have hξ : res (datum M s x - datum M s y) = 0 := by
    funext i
    simp only [res, Pi.sub_apply, datum, Pi.add_apply, Pi.smul_apply, ext_apply_inl]
    exact sub_self _
  rw [l2_sq, l2_sq, dot_sum_type, dot_sum_type, hxy, hξ]
  simp only [Pi.sub_apply, datum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ext_apply_inr0,
    ext_apply_inr1, x, y, joinPoint, Sum.elim_inr, dot, Pi.zero_apply, zero_mul, sum_const_zero]
  constructor <;> ring

/-- The actual sensitivity on the feasible set, with `β = α`. -/
def sensitivity (X : Set (ι ⊕ Fin 2 → ℝ)) (M : Matching ι) (s : ℝ) : ℝ :=
  sInf {L : ℝ | ∀ x ∈ X, ∀ y ∈ X, l2 (datum M s x - datum M s y) ≤ L * l2 (x - y)}

theorem actual_sensitivity (hne : P.Nonempty) (θ : ℝ) (hD : 0 < D) (M : Matching ι)
    (hs : 0 ≤ s) :
    1 + s / 3 ≤ sensitivity (dom P θ D) M s ∧ sensitivity (dom P θ D) M s ≤ 1 + s := by
  let S := {L : ℝ | ∀ x ∈ dom P θ D, ∀ y ∈ dom P θ D,
    l2 (datum M s x - datum M s y) ≤ L * l2 (x - y)}
  have upper : 1 + s ∈ S := fun x _ y _ => datum_lipschitz M hs x y
  have lower : ∀ L ∈ S, 1 + s / 3 ≤ L := by
    intro L hL
    obtain ⟨x, hx, y, hy, hd, he⟩ := feasible_pair hne θ hD M s
    have hpos : 0 < l2 (x - y) := by nlinarith [l2_nonneg (x - y)]
    apply le_of_mul_le_mul_right _ hpos
    refine le_trans ?_ (hL x hx y hy)
    apply (pow_le_pow_iff_left₀ (by positivity) (l2_nonneg _) two_ne_zero).mp
    rw [he, mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  exact ⟨le_csInf ⟨_, upper⟩ lower, csInf_le ⟨_, lower⟩ upper⟩


omit [DecidableEq ι] in
/-- The exact first-order expansion. The quadratic remainder gives strong convexity. -/
theorem risk_expansion (M : Matching ι) (α s : ℝ) (x u v : ι ⊕ Fin 2 → ℝ) :
    risk M α s x v = risk M α s x u + dot (grad M α s x u) (v - u) +
      α / 2 * l2 (v - u) ^ 2 := by
  have he : v - datum M s x = (u - datum M s x) + (v - u) := by abel
  unfold risk grad
  rw [he, dot_add_left, dot_add_right, dot_add_right, dot_smul_left, l2_sq,
    dot_comm (v - u) (u - datum M s x)]
  ring

omit [DecidableEq ι] in
theorem gradient_lengths (M : Matching ι) (hα : 0 < α) (s : ℝ) (x y u v : ι ⊕ Fin 2 → ℝ) :
    l2 (grad M α s x u - grad M α s x v) = α * l2 (u - v) ∧
    l2 (grad M α s x u - grad M α s y u) = α * l2 (datum M s x - datum M s y) := by
  obtain ⟨hu, hx⟩ := grad_constants M α s x y u v
  rw [hu, hx, l2_smul, l2_smul, abs_of_pos hα, l2_sub_comm (datum M s y)]
  exact ⟨rfl, rfl⟩

omit [DecidableEq ι] in
/-- Retraining is defined everywhere, and the minimizer is unique. -/
theorem retrain_exists_unique {X : Set (ι ⊕ Fin 2 → ℝ)} (hc : IsCompact X)
    (hne : X.Nonempty) (hv : Convex ℝ X) (M : Matching ι) (hα : 0 < α)
    (s : ℝ) (x : ι ⊕ Fin 2 → ℝ) : ∃! p, IsRetrain X M α s x p := by
  have h : Continuous (risk M α s x) := by unfold risk dot; fun_prop
  obtain ⟨p, hp, hm⟩ := hc.exists_isMinOn hne h.continuousOn
  have hmin : IsRetrain X M α s x p := ⟨hp, fun y hy => hm hy⟩
  refine ⟨p, hmin, fun q hq => ?_⟩
  have hi := vi_of_retrain hv hα hmin q hq.1
  have hj := vi_of_retrain hv hα hq p hp
  have he : dot (q - p) (q - p) = 0 := by
    refine le_antisymm ?_ (dot_self_nonneg _)
    simp only [dot_sub_right, dot_sub_left] at hi hj ⊢
    linarith
  apply sub_eq_zero.mp
  funext i
  have hh := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg ((q - p) j))).mp
    he i (mem_univ _)
  simpa using hh

end Lemmata.PolyhedralPPAD.Performative
