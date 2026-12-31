module

public import Lemmata.RollingBallRegret.Unknown.UniqueGeometry
public import Lemmata.RollingBallRegret.Unknown.Maximum
public import Mathlib.Tactic

/-! Intersections of equal balls containing a compact set. A center
minimizing a linear objective gives the opposite support point of the
intersection. The proof uses the squared distance along a chord of
centers and does not require a multiplier rule. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Known.Spindle
open Filter
open scoped RealInnerProductSpace Topology
variable {n : ℕ} {S A δ : ℝ} {F G : Set (Space n)} {c d p q x : Space n}

def centers (S : ℝ) (F : Set (Space n)) : Set (Space n) :=
  {z | ∀ y ∈ F, ‖z - y‖ ≤ S}

def core (S : ℝ) (F : Set (Space n)) := centers S (centers S F)

theorem mem : x ∈ core S F ↔ ∀ c ∈ centers S F, ‖x - c‖ ≤ S := Iff.rfl

theorem subset : F ⊆ core S F :=
  fun x hx c hc => (norm_sub_rev x c).le.trans (hc x hx)

theorem mono (h : F ⊆ G) : core S F ⊆ core S G :=
  fun _ hx _ hc => hx _ (fun y hy => hc y (h hy))

theorem centers_eq : centers S F = ⋂ y ∈ F, Metric.closedBall y S := by
  ext z
  simp [centers, Metric.mem_closedBall, dist_eq_norm]

theorem convex_centers (S : ℝ) (F : Set (Space n)) : Convex ℝ (centers S F) := by
  rw [centers_eq]
  exact convex_iInter fun _ => convex_iInter fun _ => convex_closedBall _ _

theorem convex (S : ℝ) (F : Set (Space n)) : Convex ℝ (core S F) :=
  convex_centers _ _

theorem compact_centers (h₀ : 0 ∈ F) : IsCompact (centers S F) := by
  apply (isCompact_closedBall (0 : Space n) S).of_isClosed_subset
  · rw [centers_eq]
    exact isClosed_biInter fun _ _ => Metric.isClosed_closedBall
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact hz 0 h₀

theorem inside (hF : ∀ y ∈ F, ‖y‖ ≤ A) (hx : ‖x‖ ≤ S - A) : x ∈ centers S F := by
  intro y hy
  linarith [norm_sub_le x y, hF y hy]

theorem zero_center (hF : ∀ y ∈ F, ‖y‖ ≤ A) (hS : A ≤ S) : (0 : Space n) ∈ centers S F :=
  inside hF (by rw [norm_zero]; exact sub_nonneg.mpr hS)

theorem compact (hF : ∀ y ∈ F, ‖y‖ ≤ A) (hS : A ≤ S) : IsCompact (core S F) :=
  compact_centers (zero_center hF hS)

theorem bounded (h₀ : 0 ∈ F) (hF : ∀ y ∈ F, ‖y‖ ≤ A) (hS : A ≤ S)
    (hx : x ∈ core S F) : ‖x‖ ≤ A := by
  by_cases hz : x = 0
  · exact hz ▸ hF _ h₀
  let v := unitDirection x
  have hv : ‖v‖ = 1 := norm_unitDirection hz
  have hc : -((S - A) • v) ∈ centers S F := inside hF (by
    simp [norm_smul, hv, abs_of_nonneg (sub_nonneg.mpr hS)])
  have h := (real_inner_le_norm v _).trans (mul_le_mul_of_nonneg_left (hx _ hc) (norm_nonneg v))
  rw [inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hv, show ⟪v,x⟫ = ‖x‖ from inner_unitDirection hz] at h
  linarith

/-- At every other center z, its slack in the farthest constraint
can be spent moving along -q. At the minimizing center the slack vanishes. -/
theorem farthest (hf : IsCompact F) (h₀ : 0 ∈ F) (hq : ‖q‖ = 1)
    (hm : ∀ z ∈ centers S F, ⟪q,c⟫ ≤ ⟪q,z⟫) {z : Space n} (hz : z ∈ centers S F) :
    ∃ y ∈ F, S - ‖z - y‖ ≤ ⟪q,z - c⟫ := by
  obtain ⟨y,hy,hmax⟩ := hf.exists_isMaxOn ⟨_,h₀⟩
    (f := fun y => ‖z - y‖) (by fun_prop)
  refine ⟨y,hy,?_⟩
  have hzy := hz y hy
  have hc : z - (S - ‖z - y‖) • q ∈ centers S F := by
    intro w hw
    rw [sub_right_comm]
    apply (norm_sub_le ..).trans
    rw [norm_smul, hq, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hzy)]
    linarith [show ‖z - w‖ ≤ ‖z - y‖ from isMaxOn_iff.mp hmax w hw]
  have h := hm _ hc
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hq] at h
  rw [inner_sub_right]
  linarith

theorem chord (hf : IsCompact F) (h₀ : 0 ∈ F) (hq : ‖q‖ = 1)
    (hc : c ∈ centers S F) (hm : ∀ z ∈ centers S F, ⟪q,c⟫ ≤ ⟪q,z⟫)
    (hd : d ∈ centers S F) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    (1 - t) * ‖d - c‖ ^ 2 ≤ 2 * S * ⟪q,d - c⟫ := by
  let z := (1 - t) • c + t • d
  have hz : z ∈ centers S F := convex_centers S F hc hd (sub_nonneg.mpr ht') ht.le (by ring)
  obtain ⟨y,hy,hslack⟩ := farthest hf h₀ hq hm hz
  have hS := (norm_nonneg _).trans (hz y hy)
  have he : z - c = t • (d - c) := by unfold z; rw [sub_smul, one_smul, smul_sub]; abel
  rw [he, real_inner_smul_right] at hslack
  have hs : S ^ 2 - ‖z - y‖ ^ 2 ≤ 2 * S * (t * ⟪q,d - c⟫) := by
    linarith only [mul_le_mul_of_nonneg_left hslack (show 0 ≤ 2 * S by positivity),
      sq_nonneg (S - ‖z - y‖)]
  have hid : ‖z - y‖ ^ 2 + t * (1 - t) * ‖d - c‖ ^ 2 =
      (1 - t) * ‖c - y‖ ^ 2 + t * ‖d - y‖ ^ 2 := by
    rw [show z - y = (c - y) + t • (d - c) by rw [← he]; abel,
      show d - y = (c - y) + (d - c) by abel,
      norm_add_sq_real, norm_add_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  apply le_of_mul_le_mul_left _ ht
  linarith only [hid, hs, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hc y hy) 2)
    (sub_nonneg.mpr ht'), mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hd y hy) 2) ht.le]

theorem tangent (hf : IsCompact F) (h₀ : 0 ∈ F) (hq : ‖q‖ = 1)
    (hc : c ∈ centers S F) (hm : ∀ z ∈ centers S F, ⟪q,c⟫ ≤ ⟪q,z⟫) :
    c + S • q ∈ core S F := by
  intro d hd
  have hs : ‖d - c‖ ^ 2 ≤ 2 * S * ⟪q,d - c⟫ := by
    by_contra! h
    have hh : ∀ᶠ t : ℝ in 𝓝 0, 2 * S * ⟪q,d - c⟫ < (1 - t) * ‖d - c‖ ^ 2 :=
      (show Continuous (fun t : ℝ => (1 - t) * ‖d - c‖ ^ 2) by fun_prop).continuousAt
        |>.eventually_const_lt (by simpa using h)
    obtain ⟨t,ht,ht',ht''⟩ := (hh.and (gt_mem_nhds zero_lt_one)).exists_gt
    exact ht'.not_ge (chord hf h₀ hq hc hm hd ht ht''.le)
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) ((norm_nonneg _).trans (hc _ h₀))
  rw [show c + S • q - d = S • q - (d - c) by abel, norm_sub_sq_real,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hq, real_inner_smul_left]
  linarith

end Lemmata.RollingBallRegret.Known.Spindle
end
