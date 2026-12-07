module

public import Lemmata.ThreeSpaceColorBounds.Polytopes
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Removing the boundary-label and measurability assumptions for convex tilings

A single translation direction is transverse to all pairwise cell intersections.
The limiting interior label is Borel and gives a proper coloring at every point.
-/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Contacts
open Lemmata.ThreeSpaceColoring Metric Set Filter MeasureTheory
open scoped ENNReal Topology Classical
noncomputable section

private theorem transverse_vector {ι : Type*} (P : ι → Set Space)
    (lf : LocallyFinite P) (full : ∀ j, (interior (P j)).Nonempty)
    (cv : ∀ j, Convex ℝ (P j)) (dis : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j))) :
    ∃ v : Space, ∀ (x : Space) (i j : ι), i ≠ j →
      ((fun t : ℝ => x+t • v) ⁻¹' (P i ∩ P j)).Subsingleton := by
  let := lf.encodable (fun j => (full j).mono interior_subset)
  let J := {a : ι × ι // a.1 ≠ a.2 ∧ (P a.1 ∩ P a.2).Nonempty}
  let H (a : J) := affineSpan ℝ (P a.val.1 ∩ P a.val.2)
  have hn (a : J) : (H a).direction ≠ ⊤ := by
    have nonempty : (H a : Set Space).Nonempty := a.prop.2.mono (subset_affineSpan ℝ _)
    rw [Ne, AffineSubspace.direction_eq_top_iff_of_nonempty nonempty]
    intro he
    have hi := ((cv _).inter (cv _)).interior_nonempty_iff_affineSpan_eq_top.mpr he
    rw [interior_inter] at hi
    exact (dis a.prop.1).inter_eq ▸ hi |>.ne_empty rfl
  have ae : ∀ᵐ v : Space ∂volume, ∀ a : J, v ∉ (H a).direction := ae_all_iff.mpr fun a =>
    measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_submodule volume _ (hn a))
  obtain ⟨v,hv⟩ := ae.exists
  refine ⟨v,fun x i j hij t ht u hu => ?_⟩
  by_contra hne
  let a : J := ⟨(i,j),hij,⟨_,ht⟩⟩
  change x+t • v ∈ P i ∩ P j at ht
  change x+u • v ∈ P i ∩ P j at hu
  have hh := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ ht) (subset_affineSpan ℝ _ hu)
  change (x+t • v) - (x+u • v) ∈ (H a).direction at hh
  rw [add_sub_add_left_eq_sub, ← sub_smul] at hh
  exact hv a (((H a).direction.smul_mem_iff (sub_ne_zero.mpr hne)).mp hh)

/-- Translating in the chosen direction eventually enters one fixed cell
interior at each point, regardless of the labels on the cell boundaries. -/
private theorem stable_interiors {ι : Type*} (P : ι → Set Space) (closed : ∀ j, IsClosed (P j))
    (cv : ∀ j, Convex ℝ (P j)) (lf : LocallyFinite P) (cover : ∀ x, ∃ j, x ∈ P j)
    (v : Space) (trans : ∀ x i j, i ≠ j → ((fun t : ℝ => x+t • v) ⁻¹' (P i ∩ P j)).Subsingleton)
    (x : Space) : ∃ j, x ∈ P j ∧ ∀ᶠ n : ℕ in atTop, x+reciprocalRadius n • v ∈ interior (P j) := by
  let y (n : ℕ) := x+reciprocalRadius n • v
  have lim : Tendsto y atTop (𝓝 x) := by
    simpa [y] using (tendsto_const_nhds (x := x)).add
      (((tendsto_nhdsWithin_iff.mp reciprocalRadius_tendsto).1).smul (tendsto_const_nhds (x := v)))
  let K := closedBall x (‖v‖+1)
  have yK (n) : y n ∈ K := by
    change dist (x+reciprocalRadius n • v) x ≤ ‖v‖+1
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (reciprocalRadius_pos n).le]
    linarith [mul_le_of_le_one_left (norm_nonneg v) (reciprocalRadius_le_one n)]
  let S := {j | (P j ∩ K).Nonempty}
  have fin : S.Finite := lf.finite_nonempty_inter_compact (isCompact_closedBall _ _)
  let := fin.fintype
  have all (n) : ∃ j : S, y n ∈ P j.val := by
    obtain ⟨j,hj⟩ := cover (y n)
    exact ⟨⟨j,y n,hj,yK n⟩,hj⟩
  obtain ⟨j,hfreq⟩ := (frequently_exists (l := (atTop : Filter ℕ))).mp (Eventually.of_forall all).frequently
  have hx : x ∈ P j.val := (closed _).mem_of_frequently_of_tendsto hfreq lim
  obtain ⟨n₀,h₀⟩ := hfreq.exists
  have fixed : ∀ᶠ n in atTop, y n ∈ P j.val := by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    let a := reciprocalRadius n / reciprocalRadius n₀
    have ha : 0 ≤ a := div_nonneg (reciprocalRadius_pos _).le (reciprocalRadius_pos _).le
    have hb : a ≤ 1 := (div_le_one (reciprocalRadius_pos _)).mpr <|
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have H := cv j.val hx h₀ (sub_nonneg.mpr hb) ha (show 1-a+a=1 by ring)
    have he : (1-a) • x+a • y n₀ = y n := by
      rw [show y n₀ = x+reciprocalRadius n₀ • v from rfl,smul_add,← add_assoc,← add_smul,smul_smul]
      simp [a,y,(reciprocalRadius_pos n₀).ne']
    exact he ▸ H
  have avoid (l : S) (hne : l ≠ j) : ∀ᶠ n in atTop, y n ∉ P l.val ∩ P j.val := by
    let B := (fun n => y n) ⁻¹' (P l.val ∩ P j.val)
    have sub : B.Subsingleton := by
      intro n hn m hm
      have hh := trans x l.val j.val (fun he => hne (Subtype.ext he)) hn hm
      change reciprocalRadius n = reciprocalRadius m at hh
      simp only [reciprocalRadius,one_div,inv_inj,add_left_inj,Nat.cast_inj] at hh
      exact hh
    obtain ⟨N,hN⟩ := (Set.Subsingleton.finite sub).bddAbove
    exact (eventually_gt_atTop N).mono fun _ hn hm => hn.not_ge (hN hm)
  have av (l : S) : ∀ᶠ n in atTop, l ≠ j → y n ∉ P l.val ∩ P j.val := by
    by_cases h : l = j
    · simp [h]
    · exact (avoid l h).mono fun _ hn _ => hn
  refine ⟨j.val,hx,?_⟩
  filter_upwards [fixed,eventually_all.mpr av] with n hn hbad
  have only (l) (hl : y n ∈ P l) : l = j.val := by
    let l' : S := ⟨l,y n,hl,yK n⟩
    by_contra h
    exact hbad l' (fun he => h (congrArg Subtype.val he)) ⟨hl,hn⟩
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [lf.iInter_compl_mem_nhds closed (y n)] with z hz
  obtain ⟨l,hl⟩ := cover z
  have hey : y n ∈ P l := by
    by_contra hy
    exact mem_iInter₂.mp hz l hy hl
  simpa [only l hey] using hl

/-- The finite list of incident cells determines each extreme point of a cell.
Consequently every cell of a locally finite convex tiling has countably many
extreme points, including when its faces are not given explicitly. -/
theorem countable_extremePoints_of_tiling {ι : Type*} (P : ι → Set Space)
    (lf : LocallyFinite P) (cv : ∀ j, Convex ℝ (P j)) (closed : ∀ j, IsClosed (P j))
    (full : ∀ j, (interior (P j)).Nonempty) (cover : ∀ x, ∃ j, x ∈ P j)
    (dis : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j))) (q : ι) :
    ((P q).extremePoints ℝ).Countable := by
  let := lf.encodable (fun j => (full j).mono interior_subset)
  let incidence (z : Space) := (lf.point_finite z).toFinset
  apply Function.Injective.countable (f := fun z : (P q).extremePoints ℝ => incidence z.val)
  intro z z' he
  change incidence z.val = incidence z'.val at he
  apply Subtype.ext
  apply Eq.symm
  have same (j : ι) (hj : z.val ∈ P j) : z'.val ∈ P j := by
    have H : j ∈ incidence z.val := (lf.point_finite _).mem_toFinset.mpr hj
    rw [he] at H
    exact (lf.point_finite _).mem_toFinset.mp H
  let N := ⋂ j, ⋂ (_ : z.val ∉ P j), (P j)ᶜ
  have hN : N ∈ 𝓝 z.val := lf.iInter_compl_mem_nhds closed z.val
  let w (t : ℝ) (u : Space) := (1+t) • u - t • z'.val
  have cont (t : ℝ) : Continuous (w t) := by dsimp [w]; fun_prop
  have limit : Tendsto (fun n => w (reciprocalRadius n) z.val) atTop (𝓝 z.val) := by
    have hr := (tendsto_nhdsWithin_iff.mp reciprocalRadius_tendsto).1
    simpa [w] using (((tendsto_const_nhds (x := (1:ℝ))).add hr).smul (tendsto_const_nhds (x := z.val))).sub
      (hr.smul (tendsto_const_nhds (x := z'.val)))
  obtain ⟨n,hn⟩ := (limit.eventually (interior_mem_nhds.mpr hN)).exists
  let t := reciprocalRadius n
  have ht : 0 < t := reciprocalRadius_pos _
  have denom : 0 < 1+t := by linarith
  let a := t/(1+t)
  let b := 1/(1+t)
  have ha : 0 < a := div_pos ht denom
  have hb : 0 < b := div_pos one_pos denom
  have hab : a+b=1 := by dsimp [a,b]; field_simp; ring
  have recover (u : Space) : a • z'.val + b • w t u = u := by
    rw [show w t u = (1+t) • u - t • z'.val from rfl,smul_sub,smul_smul,smul_smul,
      show b*(1+t)=1 by dsimp [b]; field_simp,one_smul,show b*t=a by dsimp [b,a]; ring]
    abel
  have hcl (j) : closure (interior (P j)) = P j :=
    ((cv j).closure_interior_eq_closure_of_nonempty_interior (full j)).trans (closed j).closure_eq
  have hu : ∃ᶠ u in 𝓝 z.val, u ∈ interior (P q) := mem_closure_iff_frequently.mp ((hcl q).symm ▸ z.prop.1)
  have near : ∀ᶠ u in 𝓝 z.val, w t u ∈ N :=
    ((cont t).continuousAt.eventually (isOpen_interior.mem_nhds hn)).mono fun _ h => interior_subset h
  have hw : w t z.val ∈ P q := by
    apply (closed q).mem_of_frequently_of_tendsto _ (cont t).continuousAt
    apply hu.mp
    filter_upwards [near] with u huN hui
    obtain ⟨j,hj⟩ := cover (w t u)
    have hzj : z.val ∈ P j := by
      by_contra h
      exact mem_iInter₂.mp huN j h hj
    have hp : u ∈ P j := recover u ▸ cv j (same j hzj) hj ha.le hb.le hab
    have hqj : q = j := by
      by_contra h
      have hd := (dis h).closure_right isOpen_interior
      rw [hcl j] at hd
      exact Set.disjoint_left.mp hd hui hp
    exact hqj ▸ hj
  exact z.prop.2 z'.prop.1 hw ⟨a,b,ha,hb,hab,recover z.val⟩

/-- An arbitrary proper coloring constant on the cell interiors of a locally
finite, full-dimensional, closed convex tiling of Euclidean three-space needs
at least ten colors. Boundary labels may be completely arbitrary. -/
theorem ten_for_convex_tiling {ι : Type*} {k : ℕ} (c : Space → Fin k) (hc : Proper c)
    (P : ι → Set Space) (label : ι → Fin k) (lf : LocallyFinite P)
    (cv : ∀ j, Convex ℝ (P j)) (closed : ∀ j, IsClosed (P j))
    (full : ∀ j, (interior (P j)).Nonempty) (cover : ∀ x, ∃ j, x ∈ P j)
    (dis : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j)))
    (inside : ∀ j, ∀ z ∈ interior (P j), c z = label j) : 10 ≤ k := by
  obtain ⟨v,hv⟩ := transverse_vector P lf full cv dis
  let y (x : Space) (n : ℕ) := x+reciprocalRadius n • v
  choose cell memcell eventual using stable_interiors P closed cv lf cover v hv
  let d (x : Space) := label (cell x)
  have agree (x) : ∀ᶠ n in atTop, c (y x n) = d x := (eventual x).mono fun n hn => inside _ _ hn
  have proper : Proper d := by
    intro x z hxz he
    obtain ⟨n,hx,hz⟩ := ((agree x).and (agree z)).exists
    exact hc (y x n) (y z n) (by simpa [y] using hxz) (hx.trans (he.trans hz.symm))
  let O (i : Fin k) := ⋃ j : {j // label j = i}, interior (P j.val)
  have ho (i) : IsOpen (O i) := isOpen_iUnion fun _ => isOpen_interior
  have hm : Measurable d := by
    apply measurable_to_countable'
    intro i
    have eq : d ⁻¹' {i} = ⋃ N : ℕ, ⋂ n ≥ N, (fun x => y x n) ⁻¹' O i := by
      ext x
      simp only [mem_preimage,mem_singleton_iff,mem_iUnion,mem_iInter]
      constructor
      · intro hi
        apply eventually_atTop.mp
        exact (eventual x).mono fun n hn => mem_iUnion.mpr ⟨⟨cell x,hi⟩,hn⟩
      · intro hx
        have hO : ∀ᶠ n in atTop, y x n ∈ O i := eventually_atTop.mpr hx
        obtain ⟨n,hn,hh⟩ := (hO.and (agree x)).exists
        obtain ⟨j,hj⟩ := mem_iUnion.mp hn
        exact hh.symm.trans ((inside _ _ hj).trans j.prop)
    rw [eq]
    exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      (ho i).measurableSet.preimage (measurable_id.add_const _)
  apply ten_for_cell_coloring d hm proper P label lf cv closed
    (countable_extremePoints_of_tiling P lf cv closed full cover dis) full _ (fun x => ⟨cell x,memcell x,rfl⟩)
  intro j x hx
  have lim : Tendsto (y x) atTop (𝓝 x) := by
    simpa [y] using (tendsto_const_nhds (x := x)).add
      (((tendsto_nhdsWithin_iff.mp reciprocalRadius_tendsto).1).smul (tendsto_const_nhds (x := v)))
  obtain ⟨n,hn,hn'⟩ := ((agree x).and (lim.eventually (isOpen_interior.mem_nhds hx))).exists
  exact hn.symm.trans (inside _ _ hn')

end
end Lemmata.ThreeSpaceColorBounds.Contacts
