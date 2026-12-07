module

public import Lemmata.ThreeSpaceColorBounds.ShellWitness
public import Lemmata.ThreeSpaceNine.ComponentCover
public import Lemmata.ThreeSpaceNine.RotationFractions

/-! # Triple density overlap on the concentric spheres of an open shell

The compact component estimate adapts Pelleriti's Components argument. The
density threshold cover is local and requires color coverage only in the shell.
-/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Shell
open Lemmata.ThreeSpaceColoring Lemmata.ThreeSpaceNine Set Metric MeasureTheory Filter
open scoped ENNReal Topology Classical
noncomputable section

private theorem density_point_at_scale (A : Set Space) {a : Space} {u : ℕ → Space}
    {r : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 a)) (hr : Tendsto r atTop (𝓝[>] 0))
    (hpos : ∀ n, 0 < ballDensity A (r n) (u n)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z ∈ ball a δ, Tendsto (fun n => ballDensity A (r n) z) atTop (𝓝 1) := by
  have hn := (hu.eventually (ball_mem_nhds a (half_pos hδ))).and
    ((tendsto_nhdsWithin_iff.mp hr).1.eventually (gt_mem_nhds (half_pos hδ)))
  obtain ⟨n, hu', hr'⟩ := hn.exists
  have hsub : closedBall (u n) (r n) ⊆ ball a δ := by
    intro w hw
    have d := dist_triangle w (u n) a
    change dist w (u n) ≤ r n at hw
    change dist (u n) a < δ / 2 at hu'
    change dist w a < δ
    linarith
  have hmass : volume (A ∩ ball a δ) ≠ 0 := by
    intro h
    have hzero := measure_mono_null (inter_subset_inter_right A hsub) h
    simpa [ballDensity, measureReal_def, hzero] using hpos n
  have hV : (volume.restrict A) (ball a δ) ≠ 0 := by
    rwa [Measure.restrict_apply measurableSet_ball, inter_comm]
  obtain ⟨z, hz, hd⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hV
    ((ae_ballDensity_tendsto_one A).filter_mono (ae_mono Measure.restrict_le_self))
  exact ⟨z, hz, hd.comp hr⟩

/-- On a compact set, connected components above any positive density threshold
eventually have diameter at most 1+η, for every η>0. -/
theorem components_diameter_one_add {A : Set Space} (hA : MeasurableSet A)
    (hind : ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) {K : Set Space} (hK : IsCompact K)
    {α η : ℝ} (hα : 0 < α) (hη : 0 < η) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0)) :
    ∀ᶠ n in atTop, ∀ S ⊆ K, IsPreconnected S →
      (∀ x ∈ S, α < ballDensity A (r n) x) → ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ 1+η := by
  classical
  by_contra hf
  rw [not_eventually] at hf
  push Not at hf
  obtain ⟨f, hfmono, hbad⟩ := extraction_of_frequently_atTop hf
  choose S hSK hconn hden u hu v hv hfar using hbad
  obtain ⟨a, _, g, hgmono, hlim⟩ := hK.tendsto_subseq (fun n => hSK n (hu n))
  have hrs : Tendsto (fun n => r (f (g n))) atTop (𝓝[>] 0) :=
    (hr.comp hfmono.tendsto_atTop).comp hgmono.tendsto_atTop
  let δ := min (1/4 : ℝ) (η/4)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ ≤ 1/4 := min_le_left ..
  have hδ₂ : δ ≤ η/4 := min_le_right ..
  obtain ⟨z, hz, hzone⟩ := density_point_at_scale A hlim hrs
    (fun n => hα.trans (hden (g n) _ (hu (g n)))) hδ
  have hclose := hlim.eventually (ball_mem_nhds a hδ)
  have hlarge := hzone.eventually (lt_mem_nhds (show 1 - α < 1 by linarith))
  obtain ⟨n, hun, hzn, hrn⟩ := (hclose.and (hlarge.and (tendsto_nhdsWithin_iff.mp hrs).2)).exists
  let m := g n
  have d₁ : dist (u m) z < 1 := by
    have d := dist_triangle_right (u m) z a
    change dist (u m) a < δ at hun
    change dist z a < δ at hz
    linarith
  have near : dist (u m) z < η := by
    change dist (u m) a < δ at hun
    change dist z a < δ at hz
    linarith [dist_triangle_right (u m) z a]
  have d₂ : 1 < dist (v m) z := by
    linarith [dist_triangle_right (u m) (v m) z, hfar m]
  obtain ⟨q, hq, hqz⟩ := (hconn m).intermediate_value (hu m) (hv m)
    (f := fun x => dist x z) (by fun_prop) ⟨d₁.le, d₂.le⟩
  have hsum := ballDensity_add_le_one hA hind (show 0 < r (f m) from hrn) hqz
  have hqden := hden m q hq
  change 1 - α < ballDensity A (r (f m)) z at hzn
  linarith


private theorem local_sum {A : Fin 5 → Set Space} {x : Space} {r : ℝ} (hr : 0 < r)
    (cov : ∀ᵐ z ∂volume, z ∈ closedBall x r → ∃ i, z ∈ A i) :
    1 ≤ ∑ i, ballDensity (A i) r x := by
  let B := closedBall x r
  let S (i : Fin 5) := A i ∩ B
  have he : (⋃ i, S i) =ᵐ[volume] B := by
    filter_upwards [cov] with z hz
    apply propext
    refine ⟨fun h => (mem_iUnion.mp h).elim fun _ hx => hx.2,fun h => ?_⟩
    obtain ⟨i,hi⟩ := hz h
    exact mem_iUnion.mpr ⟨i,hi,h⟩
  have hb := ENNReal.toReal_pos (measure_closedBall_pos volume x hr).ne' measure_closedBall_lt_top.ne
  have H := measureReal_iUnion_fintype_le (μ := volume) S
  rw [measureReal_congr he] at H
  simp only [ballDensity,←Finset.sum_div]
  exact (one_le_div hb).mpr H

/-- On every sphere of radius t between 1 and 1+a, three of five independent
Borel classes have ball fractions above one tenth at a common point, uniformly
for all small radii. Only the open shell of thickness ε must be covered a.e. -/
theorem triples_on_spheres {A : Fin 5 → Set Space} (hm : ∀ i, MeasurableSet (A i))
    (hind : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1) {ε a : ℝ}
    (ha : 0 < a) (haε : a < ε) (ha1 : a ≤ 1)
    (cover : ∀ᵐ z ∂volume, |‖z‖-1| < ε → ∃ i, z ∈ A i)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0)) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (1:ℝ) (1+a), ∃ x : Space, ‖x‖ = t ∧
      3 ≤ (Finset.univ.filter (fun i => (1/10:ℝ) < ballDensity (A i) (r n) x)).card := by
  have small (i : Fin 5) := components_diameter_one_add (hm i) (hind i)
    (isCompact_closedBall (0:Space) 2) (by norm_num : (0:ℝ)<1/10) (by norm_num : (0:ℝ)<1/4) hr
  filter_upwards [eventually_all.mpr small,(tendsto_nhdsWithin_iff.mp hr).2,
    (tendsto_nhdsWithin_iff.mp hr).1.eventually (gt_mem_nhds (sub_pos.mpr haε))] with n hn hrn hrad
  intro t ht
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
  let f (u : UnitSphere) := t • (u:Space)
  have fcont : Continuous f := by dsimp [f]; fun_prop
  have normf (u) : ‖f u‖ = t := by rw [show f u = t • (u:Space) from rfl,norm_smul,Real.norm_of_nonneg htpos.le,mem_sphere_zero_iff_norm.mp u.prop,mul_one]
  let U (i : Fin 5) := {u | (1/10:ℝ) < ballDensity (A i) (r n) (f u)}
  have ho (i) : IsOpen (U i) := isOpen_lt continuous_const ((continuous_ballDensity _ hrn).comp fcont)
  have hc (u) : ∃ i, u ∈ U i := by
    by_contra! h
    have H := Finset.sum_le_sum (s := Finset.univ) (f := fun i => ballDensity (A i) (r n) (f u))
      (g := fun _ => (1/10:ℝ)) fun i _ => not_lt.mp (h i)
    have hsum := local_sum (A := A) (x := f u) hrn (by
      filter_upwards [cover] with z hz hin
      apply hz
      have hh := abs_norm_sub_norm_le z (f u)
      rw [normf] at hh
      rw [←dist_eq_norm] at hh
      change dist z (f u) ≤ r n at hin
      rw [abs_lt]
      rcases abs_le.mp (hh.trans hin) with ⟨h₁,h₂⟩
      change r n < ε-a at hrad
      constructor <;> linarith [ht.1,ht.2])
    norm_num at H
    linarith
  by_contra! h
  obtain ⟨i,S,hS,hcon,u,hu,v,hv,hd⟩ := sphere_connected_crossing U ho hc
    (fun u => by have HH := h (f u) (normf u); change (Finset.univ.filter (fun i => (1/10:ℝ)<ballDensity (A i) (r n) (f u))).card ≤ 2; omega)
  have H := hn i (f '' S) (by
    rintro _ ⟨u,_,rfl⟩
    rw [mem_closedBall_zero_iff,normf]; linarith [ht.2])
    (hcon.image f fcont.continuousOn) (by rintro _ ⟨u,hu,rfl⟩; exact hS hu)
    (f u) (mem_image_of_mem f hu) (f v) (mem_image_of_mem f hv)
  change dist (t • (u:Space)) (t • (v:Space)) ≤ _ at H
  rw [dist_smul₀,Real.norm_of_nonneg htpos.le] at H
  have hh := le_mul_of_one_le_left (dist_nonneg : 0 ≤ dist (u:Space) (v:Space)) ht.1
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]

/-- The compact annulus used to localize the overlap. -/
def annulus (a : ℝ) : Set Space := {x | |‖x‖-1| ≤ 2*a}

theorem compact_annulus (a : ℝ) : IsCompact (annulus a) := by
  apply (isCompact_closedBall (0:Space) (1+2*a)).of_isClosed_subset
  · exact isClosed_le ((continuous_norm.sub continuous_const).abs) continuous_const
  · intro x hx
    rw [mem_closedBall_zero_iff]
    change |‖x‖-1| ≤ 2*a at hx
    linarith [(abs_le.mp hx).2]

def tripleRegion (A : Fin 5 → Set Space) (r α : ℝ) : Set Space :=
  {x | 3 ≤ (Finset.univ.filter (fun i => α < ballDensity (A i) r x)).card}

private theorem thicken_overlap {A : Fin 5 → Set Space} {r : ℝ} (hr : 0 < r)
    {x : Space} (hx : x ∈ tripleRegion A r (1/10)) :
    ball x (r/140) ⊆ tripleRegion A r (1/20) := by
  intro y hy
  apply hx.trans (Finset.card_le_card ?_)
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  have H := ballDensity_dist_le (A i) hr y x
  rw [Real.dist_eq,abs_le] at H
  have D : (7/r)*dist y x < 1/20 := calc
    _ < (7/r)*(r/140) := mul_lt_mul_of_pos_left hy (by positivity)
    _ = _ := by field_simp; ring
  linarith [(Finset.mem_filter.mp hi).2,H.1]

/-- At scales r = a/(n+1), the three-label overlap occupies at least a fixed
positive multiple of r² inside a compact annulus. -/
theorem shell_triple_volume {A : Fin 5 → Set Space} (hm : ∀ i, MeasurableSet (A i))
    (hind : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1) {ε a : ℝ}
    (ha : 0 < a) (haε : a < ε) (ha1 : a ≤ 1)
    (cover : ∀ᵐ z ∂volume, |‖z‖-1| < ε → ∃ i, z ∈ A i) :
    ∀ᶠ n : ℕ in atTop, let r := a/((n:ℝ)+1)
      (a*volume.real (ball (0:Space) 1)/140^3)*r^2 ≤
        volume.real (annulus a ∩ tripleRegion A r (1/20)) := by
  let scale (n : ℕ) := a/((n:ℝ)+1)
  have htend : Tendsto scale atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun n => div_pos ha (by positivity)⟩
    simpa [scale,div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul a
  filter_upwards [triples_on_spheres hm hind ha haε ha1 cover htend] with n hn
  let r := scale n
  have hr : 0 < r := div_pos ha (by positivity)
  have hrle : r ≤ a := (div_le_self ha.le (by simp))
  let t (j : Fin (n+1)) := 1+(j.val:ℝ)*r
  have ht (j) : t j ∈ Icc (1:ℝ) (1+a) := by
    refine ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) hr.le),?_⟩
    have hj : (j.val:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast j.isLt.le
    change 1 + (j.val:ℝ)*r ≤ 1 + a
    apply add_le_add_right
    calc
      _ ≤ ((n:ℝ)+1)*r := mul_le_mul_of_nonneg_right hj hr.le
      _ = a := by dsimp [r,scale]; field_simp
  choose x hnorm htr using fun j => hn (t j) (ht j)
  let B (j : Fin (n+1)) := ball (x j) (r/140)
  have sub (j) : B j ⊆ annulus a ∩ tripleRegion A r (1/20) := by
    intro z hz
    refine ⟨?_, thicken_overlap hr (x := x j) (htr j) hz⟩
    have H := abs_norm_sub_norm_le z (x j)
    rw [←dist_eq_norm,hnorm] at H
    change dist z (x j) < r/140 at hz
    change |‖z‖-1| ≤ 2*a
    obtain ⟨h₁,h₂⟩ := abs_le.mp (H.trans hz.le)
    exact abs_le.mpr ⟨by linarith [(ht j).1], by linarith [(ht j).2]⟩
  have dis : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    have gap {i j : Fin (n+1)} (hh : i < j) : r ≤ t j-t i := by
      have hcast : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast hh
      dsimp [t]
      nlinarith [mul_le_mul_of_nonneg_right hcast hr.le]
    have H := abs_norm_sub_norm_le (x i) (x j)
    rw [←dist_eq_norm,hnorm,hnorm] at H
    have H' := H.trans (dist_triangle_left (x i) (x j) z)
    change dist z (x i) < r/140 at hi
    change dist z (x j) < r/140 at hj
    obtain ⟨h₁,h₂⟩ := abs_le.mp H'
    rcases lt_or_gt_of_ne hij with h|h <;> linarith [gap h]
  have H := measureReal_mono (μ := volume) (iUnion_subset sub)
    (measure_ne_top_of_subset inter_subset_left (compact_annulus a).measure_lt_top.ne)
  rw [measureReal_iUnion_fintype dis (fun _ => measurableSet_ball) (fun _ => measure_ball_lt_top.ne)] at H
  have vol (j) : volume.real (B j) = (r/140)^3*volume.real (ball (0:Space) 1) := by
    simp only [B,measureReal_def,Measure.addHaar_ball_of_pos volume (x j) (by positivity : 0<r/140),
      ENNReal.toReal_mul]
    simp [Space]
    exact Or.inl (by positivity)
  simp only [vol,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  convert H using 1
  dsimp [r,scale]
  push_cast
  field_simp

end
end Lemmata.ThreeSpaceColorBounds.Shell
