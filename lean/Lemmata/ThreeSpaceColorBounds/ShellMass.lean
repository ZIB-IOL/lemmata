module

public import Lemmata.ThreeSpaceColorBounds.ShellBelt
public import Lemmata.ThreeSpaceNine.PersistentFaces

/-! # Color mass on unit spheres through a thin shell -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Shell
open Lemmata.ThreeSpaceColoring Lemmata.ThreeSpaceNine MeasureTheory MeasureTheory.Measure Metric Set Filter Asymptotics
open scoped ENNReal Topology Classical
noncomputable section

/-- Pelleriti's local moment estimate applies to one Borel independent set.
To reuse the palette formulation, complete its complement by an ambient palette. -/
theorem single_set_moment {A : Set Space} (hm : MeasurableSet A)
    (hind : ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) {K : Set Space} (hK : IsCompact K) :
    (fun r => ∫ x in K, ballDensity A r x * sphereAverage A x ^ 2)
      =o[𝓝[>] (0:ℝ)] (fun r => r^2) := by
  obtain ⟨c,hc⟩ := ordinary_fifteen
  obtain ⟨C⟩ := cores_of_arbitrary_coloring c hc
  let F : Fin 16 → Set Space := Fin.cases A (fun j => C.carrier j \ A)
  let D : ColorClasses 16 := {
    carrier := F
    measurable := Fin.cases hm (fun j => (C.measurable j).diff hm)
    independent := Fin.cases hind (fun j x hx y hy => C.independent j x hx.1 y hy.1)
    cover := C.cover.mono fun x ⟨i,hi⟩ => by
      by_cases hx : x ∈ A
      · exact ⟨0,hx⟩
      · exact ⟨i.succ,hi,hx⟩
    disjoint := by
      intro i j
      induction i using Fin.cases <;> induction j using Fin.cases
      · simp
      · intro _
        exact Set.disjoint_left.mpr fun _ h h' => h'.2 h
      · intro _
        exact Set.disjoint_left.mpr fun _ h h' => h.2 h'
      · rename_i i j
        intro h
        exact (C.disjoint (fun he => h (congrArg Fin.succ he))).mono sdiff_subset sdiff_subset }
  exact weighted_sphere_mass_littleO D 0 hK

private theorem ae_sections {A : Fin 5 → Set Space} (hm : ∀ i, MeasurableSet (A i)) {ε : ℝ}
    (cover : ∀ᵐ z ∂volume, |‖z‖-1| < ε → ∃ i, z ∈ A i) :
    ∀ᵐ (x : Space) ∂volume, ∀ᵐ (u : UnitSphere) ∂surface,
      |‖x+(u:Space)‖-1| < ε → ∃ i, u ∈ sectionClass (A i) x := by
  apply (ae_ae_comm ?_).mpr
  · exact .of_forall fun u => (eventually_add_right_iff volume (u:Space)).mpr cover
  · let f (p : Space × UnitSphere) := p.1 + (p.2:Space)
    have hf : Continuous f := continuous_fst.add (continuous_subtype_val.comp continuous_snd)
    change MeasurableSet {p | |‖f p‖-1| < ε → ∃ i, f p ∈ A i}
    simp_rw [imp_iff_not_or,ofPred_or,ofPred_exists]
    exact ((isOpen_lt ((hf.norm.sub continuous_const).abs) continuous_const).measurableSet.compl).union
      (MeasurableSet.iUnion fun i => (hm i).preimage hf.measurable)

/-- With at most two available labels, a proper walk has equal endpoint
labels after every even number of steps. -/
private theorem odd_forces_triple {n : ℕ} (f : ℕ → Fin 5) (close : f (2*n+1) = f 0)
    (adj : ∀ j < 2*n+1, f j ≠ f (j+1)) (s : Finset (Fin 5)) (hs : s.card = 3) :
    ∃ j ≤ 2*n+1, f j ∈ s := by
  by_contra! h
  let t := Finset.univ \ s
  have ht : t.card = 2 := by simp [t,Finset.card_sdiff_of_subset (Finset.subset_univ _),hs]
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp ht
  have choices (j) (hj : j ≤ 2*n+1) : f j = a ∨ f j = b := by
    have H : f j ∈ t := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h j hj⟩
    simpa [he] using H
  have even (k) (hk : k ≤ n) : f (2*k) = f 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have h₀ := choices (2*k) (by omega)
      have h₁ := choices (2*k+1) (by omega)
      have h₂ := choices (2*(k+1)) (by omega)
      have e₁ := adj (2*k) (by omega)
      have e₂ := adj (2*k+1) (by omega)
      rw [← ih (by omega)]
      rw [show 2*(k+1) = 2*k+1+1 by omega] at h₂ ⊢
      grind
  exact adj (2*n) (by omega) ((even n le_rfl).trans close.symm)

private theorem rotated_walk_hits {s : Finset (Fin 5)} (hs : s.card = 3) {n : ℕ}
    (u : ℕ → UnitSphere) (closed : u (2*n+1)=u 0) (adj : ∀ j, dist (u j) (u (j+1))=1)
    {A : Fin 5 → Set Space} (hind : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1)
    (x : Space) (U : FrameGroup) (cov : ∀ j ≤ 2*n+1, ∃ i, rotate U (u j) ∈ sectionClass (A i) x) :
    ∃ j : Fin (2*n+2), ∃ i ∈ s, rotate U (u j) ∈ sectionClass (A i) x := by
  let f (j : ℕ) := if hj : j < 2*n+1 then (cov j hj.le).choose else (cov 0 (by omega)).choose
  have mem (j) (hj : j ≤ 2*n+1) : rotate U (u j) ∈ sectionClass (A (f j)) x := by
    by_cases h : j < 2*n+1
    · simpa only [f,dite_eq_left h] using (cov j h.le).choose_spec
    · have eq : j = 2*n+1 := by omega
      subst j
      simpa [f,closed] using (cov 0 (by omega)).choose_spec
  have proper (j) (hj : j < 2*n+1) : f j ≠ f (j+1) := by
    intro eq
    apply hind (f j) _ (mem j hj.le) _ (eq ▸ mem (j+1) hj)
    rw [dist_add_left]
    exact (dist_rotate U _ _).trans (adj j)
  obtain ⟨j,hj,i⟩ := odd_forces_triple f (by simp [f]) proper s hs
  exact ⟨⟨j,by omega⟩,f j,i,mem j hj⟩

/-- On each unit sphere centered in the inner annulus, for almost every center,
some color of each prescribed triple has a uniform positive share of the area. -/
theorem shell_triple_mass {A : Fin 5 → Set Space} (hm : ∀ i, MeasurableSet (A i))
    (hind : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1) {ε a : ℝ} (hε : 0 < ε)
    (ha : 2*a < 1) (hwide : 2*a ≤ ε/4)
    (cover : ∀ᵐ z ∂volume, |‖z‖-1| < ε → ∃ i, z ∈ A i) :
    ∃ η > (0:ℝ), ∀ᵐ x ∂volume.restrict (annulus a), ∀ s : Finset (Fin 5), s.card = 3 →
      ∃ i ∈ s, η ≤ sphereAverage (A i) x := by
  obtain ⟨n,u,closed,adj,near⟩ := odd_walk_near_neighbor_circle (show 0 < ε/2 by linarith)
  let q := 2*n+2
  let B : Set FrameGroup := {W | ∀ j : Fin q, |dist northPole (rotate W (u j)) - 1| < ε/2}
  have bo : IsOpen B := by
    simp only [B,ofPred_forall]
    apply isOpen_iInter_of_finite
    intro j
    exact isOpen_lt ((continuous_const.dist (continuous_rotate.comp
      (continuous_id.prodMk continuous_const))).sub continuous_const).abs continuous_const
  have bid : (1:FrameGroup) ∈ B := fun j => near j
  have bpos : 0 < frameLaw.real B := ENNReal.toReal_pos (bo.measure_pos frameLaw ⟨1,bid⟩).ne'
    (measure_ne_top _ _)
  let η := frameLaw.real B / (3*(q:ℝ))
  have qpos : (0:ℝ)<q := by dsimp [q]; positivity
  have hη : 0 < η := div_pos bpos (by positivity)
  refine ⟨η,hη,?_⟩
  filter_upwards [ae_restrict_mem (μ := volume) (compact_annulus a).measurableSet,
    ae_restrict_of_ae (ae_sections hm cover)] with x hx hxcover
  intro s hs
  change |‖x‖-1| ≤ 2*a at hx
  have xp : 0 < ‖x‖ := by linarith [(abs_le.mp hx).1]
  let v : UnitSphere := ⟨‖x‖⁻¹ • (-x),mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr xp),norm_neg,inv_mul_cancel₀ xp.ne'])⟩
  have recover : ‖x‖ • (v:Space) = -x := by simp [v,smul_smul,xp.ne']
  have err : dist (-x) (v:Space) = |‖x‖-1| := by
    rw [dist_eq_norm,← recover,show ‖x‖ • (v:Space) - (v:Space) = (‖x‖-1) • (v:Space) by rw [sub_smul,one_smul]]
    rw [norm_smul,Real.norm_eq_abs,show ‖(v:Space)‖ = 1 by simp,mul_one]
  obtain ⟨V,hV⟩ := exists_rotate northPole v
  let U (W : FrameGroup) := V*W
  have law (j : Fin q) : MeasurePreserving (fun W => rotate (U W) (u j)) frameLaw surface :=
    (measurePreserving_orbit (u j)).comp (measurePreserving_mul_left frameLaw V)
  have shell_mem (W) (hw : W ∈ B) (j : Fin q) : |‖x + (rotate (U W) (u j):Space)‖-1| < ε := by
    let z := rotate (U W) (u j)
    have eq : ‖x+(z:Space)‖ = dist (-x) (z:Space) := by
      rw [dist_eq_norm,show -x - (z:Space) = -(x+(z:Space)) by abel,norm_neg]
    have baseline : dist v z = dist northPole (rotate W (u j)) := by
      change dist v (rotate (V*W) _) = _
      rw [← hV,rotate_mul,dist_rotate]
    have H := abs_dist_sub_le (-x) (v:Space) (z:Space)
    rw [err] at H
    have H' := H.trans hx
    change |dist (-x) (z:Space) - dist v z| ≤ 2*a at H'
    rw [baseline] at H'
    change |‖x+(z:Space)‖-1| < ε
    rw [eq]
    exact abs_lt.mpr ⟨by linarith [(abs_le.mp H').1,(abs_lt.mp (hw j)).1],
      by linarith [(abs_le.mp H').2,(abs_lt.mp (hw j)).2]⟩
  let E (j : Fin q) (i : Fin 5) := (fun W => rotate (U W) (u j)) ⁻¹' sectionClass (A i) x
  let D := ⋃ j, ⋃ i ∈ s, E j i
  have sub : B ≤ᵐ[frameLaw] D := by
    have good (j : Fin q) := (law j).quasiMeasurePreserving.ae hxcover
    filter_upwards [eventually_all.mpr good] with W hW hw
    obtain ⟨j,i,hi,hit⟩ := rotated_walk_hits hs u closed adj hind x (U W) (fun j hj =>
      let jj : Fin q := ⟨j,by dsimp [q]; omega⟩
      hW jj (shell_mem W hw jj))
    exact mem_iUnion.mpr ⟨j,mem_iUnion₂.mpr ⟨i,hi,hit⟩⟩
  have meas (j i) : frameLaw.real (E j i) = sphereAverage (A i) x := by
    rw [measureReal_def,(law j).measure_preimage (measurableSet_sectionClass (hm i) x).nullMeasurableSet]
    rfl
  have sum : frameLaw.real B ≤ q * ∑ i ∈ s, sphereAverage (A i) x := calc
    _ ≤ frameLaw.real D := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)
    _ ≤ ∑ j : Fin q, frameLaw.real (⋃ i ∈ s, E j i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ j : Fin q, ∑ i ∈ s, frameLaw.real (E j i) := Finset.sum_le_sum fun j _ =>
      measureReal_biUnion_finset_le s (E j)
    _ = _ := by simp [meas,nsmul_eq_mul]
  by_contra! h
  have small := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega : 0<s.card)) h
  simp only [Finset.sum_const,hs,nsmul_eq_mul,Nat.cast_ofNat] at small
  have H := (mul_lt_mul_of_pos_left small qpos)
  have eq : (q:ℝ)*(3*η)=frameLaw.real B := by dsimp [η]; field_simp [qpos.ne']
  linarith

end
end Lemmata.ThreeSpaceColorBounds.Shell
