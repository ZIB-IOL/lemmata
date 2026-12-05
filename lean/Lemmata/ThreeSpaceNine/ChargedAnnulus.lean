module

public import Lemmata.ThreeSpaceNine.AnnulusData
public import Lemmata.ThreeSpaceNine.ChargedCaps
public import Lemmata.ThreeSpaceNine.ForestCenters

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Metric Filter Set
open scoped Topology

/-- A fixed cyclic center has unfillable annuli at arbitrarily fine scales.
Their inner radii vanish while the outer radii stay uniformly positive. -/
theorem exists_charged_annuli {C : SpherePalette 5} (no : NoRainbowCircle C.carrier)
    {α : ℝ} (hα : 0 < α) (hcut : 5*α < 1) :
    ∃ (p : UnitSphere) (a : ℝ) (D : ℕ → ChargedAnnulus C p α hcut), ¬ (persistentGraph C p).IsAcyclic ∧
      0 < a ∧ (∀ n, a < (D n).outer ∧ (D n).outer < 2*a) ∧ Tendsto (fun n => (D n).inner) atTop (𝓝 0) ∧
      Tendsto (fun n => (D n).scale) atTop atTop ∧ Summable (fun n => ∑ b ∈ (D n).caps, b.2) := by
  classical
  let L := (finite_nonforest_centers no).toFinset
  have hL (p : UnitSphere) : p ∈ L ↔ ¬ (persistentGraph C p).IsAcyclic := Set.Finite.mem_toFinset _
  choose R hR hpatch using exists_pair_patch C
  obtain ⟨δ,hδ,hcore⟩ := exists_unfillable_core_cap C hα hcut L (fun x hx => by
    by_contra hn
    exact hx ((hL x).mpr hn)) R hR hpatch
  have hsep (w : L × L) : ∀ᶠ s in 𝓝[>] (0:ℝ), w.1 ≠ w.2 → 8*s < dist w.1.val w.2.val := by
    by_cases h : w.1 = w.2
    · exact .of_forall fun _ h' => (h' h).elim
    have H := dist_pos.mpr (fun he => h (Subtype.ext he))
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (div_pos H (by norm_num : (0:ℝ) < 8)))] with s hs _
    linarith
  have hlocal (p : L) : ∀ᶠ s in 𝓝[>] (0:ℝ), s < R p.val/8 := nhdsWithin_le_nhds
    (gt_mem_nhds (div_pos (hR _) (by norm_num)))
  have htiny : ∀ᶠ s in 𝓝[>] (0:ℝ), s < 1/4 :=
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/4)).filter_mono nhdsWithin_le_nhds
  obtain ⟨a,ha,ha₁,haR,haSep⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and
    (htiny.and ((eventually_all.mpr hlocal).and (eventually_all.mpr hsep)))).exists
  let t := min (a/2) (δ/(L.card+1))
  have ht : 0 < t := lt_min (half_pos ha) (div_pos hδ (by positivity))
  let r (n : ℕ) := t*(1/2:ℝ)^n
  have hr (m) : 0 < r m := mul_pos ht (by positivity)
  have hrt (m) : r m ≤ t := mul_le_of_le_one_right ht.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hra (m) : r m < a := (hrt m).trans_lt ((min_le_left ..).trans_lt (half_lt_self ha))
  have hmass (m) : L.card*r m < δ := by
    have H := (le_div_iff₀ (show (0:ℝ) < L.card+1 by positivity)).mp ((hrt m).trans (min_le_right ..))
    nlinarith [hr m]
  have sep {p q : UnitSphere} (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : 8*a < dist p q :=
    haSep (⟨p,hp⟩,⟨q,hq⟩) (fun he => hne (congrArg Subtype.val he))
  have pick (m) : ∃ p ∈ L, ∃ D : ChargedAnnulus C p α hcut,
      D.inner = r m ∧ a < D.outer ∧ D.outer < 2*a ∧ m ≤ D.scale ∧ (∑ b ∈ D.caps, b.2) < r m/4 := by
    have H := hcore (hr m) (hmass m) (fun p hp q hq hne => by linarith [sep hp hq hne,hra m]) (div_pos (hr m) (by norm_num : (0:ℝ) < 4))
    obtain ⟨n,hm,hn⟩ := ((eventually_ge_atTop m).and H).exists
    obtain ⟨p,B,F,hp,hcharge,hb,hd,hs,hF,he,hgraph⟩ := hn
    obtain ⟨s,hband,hclear⟩ := exists_clear_level p B (fun b h => (hb b h).le)
      (s := a) (t := 2*a) (by linarith [hra m])
    refine ⟨p,hp,⟨r m,s,n,B,F,⟨hr m,(hra m).trans hband.1,by linarith [hband.2]⟩,
      hb,hd,hclear,hcharge,?_,he,?_⟩,rfl,hband.1,hband.2,hm,hs⟩
    · intro x hx hx'
      apply hF
      intro q hq hball
      by_cases he : q=p
      · exact hx.not_gt (he ▸ mem_ball.mp hball)
      · linarith [sep hp hq (Ne.symm he),dist_triangle_left p q x,mem_ball.mp hball,hband.2,hra m]
    · intro x hx
      exact hgraph p hp x (show dist x p ≤ R p/2 by linarith [haR ⟨p,hp⟩,hband.2])
  obtain ⟨p,hp,hfreq⟩ := (frequently_exists_finset (l := (atTop : Filter ℕ)) L).mp ((Eventually.of_forall pick).frequently)
  obtain ⟨f,hf,H⟩ := extraction_of_frequently_atTop hfreq
  choose D hi h₁ h₂ hscale hsum using H
  refine ⟨p,a,D,(hL p).mp hp,ha,fun n => ⟨h₁ n,h₂ n⟩,?_,tendsto_atTop_mono hscale hf.tendsto_atTop,?_⟩
  · simp only [hi,r]
    simpa only [mul_zero,Function.comp_apply] using (tendsto_const_nhds (x := t)).mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp hf.tendsto_atTop)
  · apply Summable.of_nonneg_of_le (fun n => Finset.sum_nonneg fun b hb => ((D n).positive b hb).le)
      (fun n => (hsum n).le)
    exact (((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left t).div_const 4).comp_injective hf.injective

end Lemmata.ThreeSpaceNine
