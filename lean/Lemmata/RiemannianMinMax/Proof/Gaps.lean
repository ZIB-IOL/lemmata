module

public import Lemmata.RiemannianMinMax.Proof.Values

public section

namespace Lemmata.RiemannianMinMax.Proof

open Lemmata.Riemannian

theorem gap_decomposition : GapDecomposition := by
  intro M N X Y f p x q y hs hx hy hup hlow
  have h₁ := (hs.2.2.1 x hx).trans (le_upperValue hup hs.2.1)
  have h₂ := (lowerValue_le hlow hs.1).trans (hs.2.2.2 y hy)
  dsimp [dualityGap]
  exact ⟨by ring, by linarith only [h₁], by linarith only [h₂],
    by linarith only [h₂], by linarith only [h₁]⟩

theorem approx_saddle_iff_gap : ApproxSaddleIffGap := by
  intro M N X Y f x y ε hx hy hup hlow
  constructor
  · intro h
    unfold dualityGap
    apply sub_le_iff_le_add.mpr
    apply csSup_le (Set.Nonempty.image _ ⟨y, hy⟩)
    rintro _ ⟨b, hb, rfl⟩
    have hb' : f x b - ε ≤ lowerValue X f y := by
      apply le_csInf (Set.Nonempty.image _ ⟨x, hx⟩)
      rintro _ ⟨a, ha, rfl⟩
      linarith only [h.2.2 a ha b hb]
    linarith only [hb']
  · intro h
    refine ⟨hx, hy, fun a ha b hb => ?_⟩
    exact (sub_le_sub (le_upperValue hup hb) (lowerValue_le hlow ha)).trans h

private theorem sq_dist_le_of_lower_gap {M : Type*} {N : Type*} [MetricSpace N] {S : N → Type*}
    [∀ y, NormedAddCommGroup (S y)] [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S]
    {X : Set M} {Y : Set N} {f : M → N → ℝ} {p : M} {q y : N} {μ : ℝ}
    (hY : GConvexSet Y) (hs : IsSaddlePointOn X Y f p q) (hy : y ∈ Y) (hμ : 0 < μ)
    (hcvx : StronglyGeodesicallyConvexOn Y (fun b => -f p b) μ)
    (hlow : BddBelow ((fun a => f a y) '' X)) :
    dist y q ^ 2 ≤ 2 / μ * (f p q - lowerValue X f y) := by
  have hg := hcvx.add_le_of_isMinOn hY hs.2.1 (fun b hb => neg_le_neg (hs.2.2.2 b hb)) hy
  have hle := lowerValue_le hlow hs.1
  rw [dist_comm q y] at hg
  rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
  linarith only [hg, hle]

theorem gap_controls_distance : GapControlsDistance := by
  intro M _ T _ _ _ N _ S _ _ _ X Y f p x q y μx μy hX hY hs hx hy hμx hμy hcvx hccv hup hlow
  refine ⟨?_, sq_dist_le_of_lower_gap hY hs hy hμy hccv hlow⟩
  have hg := hcvx.add_le_of_isMinOn hX hs.1 hs.2.2.1 hx
  have hle := le_upperValue hup hs.2.1
  rw [dist_comm p x] at hg
  rw [div_mul_eq_mul_div, le_div_iff₀ hμx]
  linarith only [hg, hle]

theorem approx_min_response_distance : ApproxMinResponseDistance := by
  intro M _ T _ _ _ N _ S _ _ _ X Y f p x a q y μx μy K ε ε' hX hY hs hx hy hμx hμy
    hcx hcy ha hygap hxgap hK
  have h₁ : dist x a ^ 2 ≤ 2 * ε' / μx := by
    have hg := hcx.add_le_of_isMinOn hX ha.1 ha.2 hx
    rw [dist_comm a x] at hg
    rw [ha.lowerValue_eq] at hxgap
    rw [le_div_iff₀ hμx]
    linarith only [hg, hxgap]
  have h₂ := sq_dist_le_of_lower_gap hY hs hy hμy hcy ha.isLeast.bddBelow
  have hy' : dist y q ^ 2 ≤ 2 * ε / μy := by
    rw [div_mul_eq_mul_div] at h₂
    exact h₂.trans (div_le_div_of_nonneg_right (by linarith only [hygap]) hμy.le)
  have htri := pow_le_pow_left₀ dist_nonneg (dist_triangle x a p) 2
  have hK' := pow_le_pow_left₀ dist_nonneg hK 2
  rw [mul_pow] at hK'
  calc
    dist x p ^ 2 + dist y q ^ 2 ≤ 2 * dist x a ^ 2 + (2 * K ^ 2 + 1) * dist y q ^ 2 := by
      nlinarith only [htri, hK', sq_nonneg (dist x a - dist a p)]
    _ ≤ 4 * ε' / μx + (2 * K ^ 2 + 1) * (2 * ε / μy) := by
      have h := add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0 : ℝ) ≤ 2))
        (mul_le_mul_of_nonneg_left hy' (by positivity : 0 ≤ 2 * K ^ 2 + 1))
      convert h using 1
      ring

theorem distance_controls_gap : DistanceControlsGap := by
  intro M _ N _ X Y f p x a q y b Lx Ly Kx Ky hx hy ha hb hlx hly hKx hKy
  have hxLip : f x y - f a y ≤ (Lx : ℝ) * dist x a :=
    (le_abs_self _).trans (by simpa [Real.dist_eq] using hlx.dist_le_mul x hx a ha.1)
  have hyLip : f x b - f x y ≤ (Ly : ℝ) * dist b y :=
    (le_abs_self _).trans (by simpa [Real.dist_eq] using hly.dist_le_mul b hb.1 y hy)
  have hxa : dist x a ≤ dist x p + Kx * dist y q :=
    (dist_triangle x p a).trans (add_le_add le_rfl (dist_comm p a ▸ hKx))
  have hby : dist b y ≤ Ky * dist x p + dist y q :=
    (dist_triangle b q y).trans (add_le_add hKy (dist_comm q y).le)
  calc
    dualityGap X Y f x y ≤ (Lx : ℝ) * dist x a + (Ly : ℝ) * dist b y := by
      rw [dualityGap, ha.lowerValue_eq, hb.upperValue_eq]
      linarith only [hxLip, hyLip]
    _ ≤ (Lx : ℝ) * (dist x p + Kx * dist y q) + (Ly : ℝ) * (Ky * dist x p + dist y q) :=
      add_le_add (mul_le_mul_of_nonneg_left hxa Lx.coe_nonneg)
        (mul_le_mul_of_nonneg_left hby Ly.coe_nonneg)
    _ = _ := by ring

end Lemmata.RiemannianMinMax.Proof
