module

public import Lemmata.ThreeSpaceNine.MergeBalls
public import Lemmata.ThreeSpaceNine.SurfaceCaps
public import Mathlib.Analysis.Normed.Module.Normalize

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Metric Set
open scoped RealInnerProductSpace

/-- Cut a small Euclidean ball with nonempty open trace by the unit sphere.
The resulting chord cap has the same open and closed traces and its radius is
at most twice the ambient radius. -/
private theorem ball_trace_cap {a : Space} {r : ℝ} (hr : 0 < r) (hr' : r < 1/2)
    (ht : ∃ u : UnitSphere, (u:Space) ∈ ball a r) :
    ∃ (c : UnitSphere) (s : ℝ), 0 < s ∧ s ≤ 2*r ∧ ∀ u : UnitSphere,
      ((u:Space) ∈ ball a r ↔ u ∈ ball c s) ∧ ((u:Space) ∈ closedBall a r ↔ u ∈ closedBall c s) := by
  obtain ⟨v,hv⟩ := ht
  have hn : ∀ u : UnitSphere, ‖(u:Space)‖ = 1 := fun u => mem_sphere_zero_iff_norm.mp u.prop
  have hnorm : 1/2 < ‖a‖ := by
    have H := norm_sub_norm_le (v:Space) a
    rw [hn v,← dist_eq_norm] at H
    linarith [mem_ball.mp hv]
  have ha : a ≠ 0 := norm_pos_iff.mp (by linarith)
  let c : UnitSphere := ⟨NormedSpace.normalize a,mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize ha)⟩
  have hdist (u : UnitSphere) : dist (u:Space) a ^ 2 = (1-‖a‖)^2 + ‖a‖ * dist u c ^ 2 := by
    have he : ⟪(u:Space),a⟫ = ‖a‖ * ⟪(u:Space),(c:Space)⟫ := by
      conv_lhs => rw [← NormedSpace.norm_smul_normalize a]
      rw [real_inner_smul_right]
    rw [sphere_dist_sq,dist_eq_norm,norm_sub_sq_real,hn u,he]
    ring
  let q := (r^2-(1-‖a‖)^2)/‖a‖
  have hq : 0 < q := by
    apply div_pos _ (by linarith)
    nlinarith [hdist v,(sq_lt_sq₀ dist_nonneg hr.le).mpr (mem_ball.mp hv),
      mul_nonneg (norm_nonneg a) (sq_nonneg (dist v c))]
  have hs : (sqrt q)^2 = q := sq_sqrt hq.le
  have hrad : sqrt q ≤ 2*r := by
    apply (sq_le_sq₀ (sqrt_nonneg q) (by positivity)).mp
    rw [hs]
    apply (div_le_iff₀ (by linarith : 0 < ‖a‖)).mpr
    nlinarith [sq_nonneg (1-‖a‖),mul_nonneg (sq_nonneg r) (show 0 ≤ ‖a‖-1/2 by linarith)]
  refine ⟨c,sqrt q,sqrt_pos.mpr hq,hrad,fun u => ?_⟩
  simp only [mem_ball,mem_closedBall]
  rw [← sq_lt_sq₀ dist_nonneg hr.le,← sq_lt_sq₀ dist_nonneg (sqrt_nonneg q),
    ← sq_le_sq₀ dist_nonneg hr.le,← sq_le_sq₀ dist_nonneg (sqrt_nonneg q),hs,hdist]
  dsimp only [q]
  rw [lt_div_iff₀ (by linarith : 0 < ‖a‖),le_div_iff₀ (by linarith : 0 < ‖a‖)]
  constructor <;> constructor <;> intro H <;> linarith only [H,mul_comm (dist u c ^ 2) ‖a‖]

/-- Merge in ambient three-space, then cut the disjoint balls by the sphere.
The resulting disjoint chord caps cover the original open caps and increase
the sum of their radii by at most a factor of two. -/
theorem merge_sphere_caps (S : Finset (UnitSphere × ℝ)) (hpos : ∀ a ∈ S, 0 < a.2)
    (hsmall : ∑ a ∈ S, a.2 < 1/2) :
    ∃ T : Finset (UnitSphere × ℝ), (∀ a ∈ T, 0 < a.2) ∧
      (↑T : Set (UnitSphere × ℝ)).PairwiseDisjoint (fun a => closedBall a.1 a.2) ∧
      (⋃ a ∈ S, ball a.1 a.2) ⊆ (⋃ a ∈ T, ball a.1 a.2) ∧ ∑ a ∈ T, a.2 ≤ 2*∑ a ∈ S, a.2 := by
  classical
  let f (a : UnitSphere × ℝ) : Space × ℝ := (a.1.val,a.2)
  have hinj : Function.Injective f := fun a b he => Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (fun u : Space × ℝ => u.2) he)
  have hsum : ∑ a ∈ S.image f, a.2 = ∑ a ∈ S, a.2 := Finset.sum_image (fun _ _ _ _ he => hinj he)
  obtain ⟨B,hB,hd,hcov,hmass⟩ := merge_ball_cover spatial_enclosing_center (S.image f)
    (by intro a ha; obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha; exact hpos b hb)
  rw [hsum] at hmass
  let C := B.filter fun a => ∃ u : UnitSphere, (u:Space) ∈ ball a.1 a.2
  have hC (a) (ha : a ∈ C) := Finset.mem_filter.mp ha
  have hcap (a) (ha : a ∈ C) := ball_trace_cap (hB a (hC a ha).1)
    (((Finset.single_le_sum (f := fun b : Space × ℝ => b.2) (fun b hb => (hB b hb).le) (hC a ha).1).trans hmass).trans_lt hsmall)
    (hC a ha).2
  choose c s hs hrad he using fun a : C => hcap a a.property
  let g (a : C) : UnitSphere × ℝ := (c a,s a)
  let T := Finset.univ.image g
  refine ⟨T,?_,?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact hs i
  · intro a ha b hb hab
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    apply disjoint_left.mpr
    intro u hua hub
    exact disjoint_left.mp (hd (hC i i.property).1 (hC j j.property).1 (fun hij => hab (congrArg g (Subtype.ext hij))))
      ((he i u).2.mpr hua) ((he j u).2.mpr hub)
  · intro u hu
    obtain ⟨a,ha,hu⟩ := mem_iUnion₂.mp hu
    have hm : (u:Space) ∈ ⋃ b ∈ S.image f, ball b.1 b.2 := mem_iUnion₂.mpr ⟨f a,Finset.mem_image_of_mem f ha,hu⟩
    obtain ⟨b,hb,hub⟩ := mem_iUnion₂.mp (hcov hm)
    let i : C := ⟨b,Finset.mem_filter.mpr ⟨hb,u,hub⟩⟩
    exact mem_iUnion₂.mpr ⟨g i,Finset.mem_image_of_mem g (Finset.mem_univ _),(he i u).1.mp hub⟩
  · calc
      _ ≤ ∑ a : C, s a := Finset.sum_image_le_of_nonneg (f := Prod.snd) (g := g) (by
        intro a ha
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
        exact (hs i).le)
      _ ≤ ∑ a : C, 2*a.val.2 := Finset.sum_le_sum fun a _ => hrad a
      _ = 2*∑ a ∈ C, a.2 := by rw [← Finset.mul_sum,Finset.sum_coe_sort]
      _ ≤ _ := mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun a ha _ => (hB a ha).le)).trans hmass) (by norm_num)

end Lemmata.ThreeSpaceNine
