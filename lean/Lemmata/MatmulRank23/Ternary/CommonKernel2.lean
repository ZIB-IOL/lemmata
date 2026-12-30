module

public import Lemmata.MatmulRank23.Ternary.CommonKernel1

/-!
# The common kernel case (2 of 2)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Family K} {P Q : Lines K} {p q r : V K}
    {s t u : Set I} {i j : I}
variable {a b c : I → M F₃} {P Q : Lines F₃} {X Y Z : M F₃} {S T : Family F₃}
variable {D E G H v w : Set I} {x y z p q r : V F₃} {L R : Lines F₃} {k l : I}

open Hyper High FiveOuter

variable {Z₀ : M F₃} {d e f g : Set I} {A B C : M F₃} {W : Family F₃}

namespace AtGroup

variable (h : AtGroup a b c Z₀ i P s u T g)
include h

section

open Ax

theorem visible_le : (readWidth a h.charts g) + (finrank F₃ ((Ax.quad a c P T s).map (Ax.form a P))) ≤ (readWidth a (byCols P) g) := by
  obtain ⟨_,_,_,_,hp⟩ := h.pack
  let U := ((h.charts ⊔ omitOn a (byCols P) g : Family F₃)).comap (byCols P).subtype
  have he : ((Ax.quad a c P T s).map (Ax.form a P)) ≤ U.dualAnnihilator := by
    intro ρ hρ
    refine (Submodule.mem_dualAnnihilator _).mpr fun X hx => ?_
    change X.val ∈ ((h.charts ⊔ omitOn a (byCols P) g : Family F₃)) at hx
    obtain ⟨A,hA,B,hB,hX⟩ := mem_sup.mp hx
    have hh := hp.quad_le hρ
    rw [show X = (⟨A,h.charts_le hA⟩ : byCols P) + ⟨B,hB.1⟩ from Subtype.ext hX.symm,map_add,
      (Submodule.mem_dualAnnihilator _).mp hh _ (show (⟨A,h.charts_le hA⟩ : byCols P) ∈
        h.charts.comap (byCols P).subtype from hA),h.quad_omit hρ _ hB,zero_add]
  have hu := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have hv : finrank F₃ U = finrank F₃ ((h.charts ⊔ omitOn a (byCols P) g : Family F₃)) := by
    rw [← dim_inj _ (byCols P).subtype (byCols P).subtype_injective]
    unfold U
    rw [map_comap_eq,range_subtype,inf_eq_right.mpr (sup_le h.charts_le inf_le_left)]
  have hs : h.charts ⊓ (omitOn a (byCols P) g) = (omitOn a h.charts g) := by
    unfold omitOn
    rw [← inf_assoc,inf_eq_left.mpr h.charts_le]
  have hh := finrank_sup_add_finrank_inf_eq h.charts (omitOn a (byCols P) g)
  rw [hs] at hh
  have := finrank_mono he
  rw [hv,h.six] at hu
  have hh₁ := read_sum a (byCols P) g
  rw [h.six] at hh₁
  have hh₂ := read_sum a h.charts g
  unfold omitOn at *
  omega

end

variable {ν : (Ax.parameters a c P T s)}

theorem visible_off (hl : (readWidth a h.charts g) = 0) (ν : (Ax.parameters a c P T s)) : Disjoint g (Function.support ν.val) := by
  obtain ⟨_,_,_,_,_,Z,hz,hh⟩ := h.covered
  have he : h.charts ≤ perp (hull a g) := by
    have hu := read_sum a h.charts g
    rw [hl,zero_add] at hu
    exact (eq_of_le_of_finrank_le inf_le_left hu.ge).ge.trans inf_le_right
  refine Set.disjoint_left.mpr fun j hj ht => ?_
  have hw := (h.chart_seen hz ν).ge ⟨ht,hh hj⟩
  exact hw (mem_perp_hull.mp (he (h.chart_le hz ⟨ν,rfl⟩)) j hj)

theorem visible_small (hl : (readWidth a h.charts g) ≤ 1) : ∃ ν : (Ax.parameters a c P T s), ν ≠ 0 ∧ Disjoint g (Function.support ν.val) := by
  obtain ⟨_,_,_,_,_,Z,hz,hh⟩ := h.covered
  let f := (words a g).comp (h.chart Z)
  have he : f.range ≤ h.charts.map (words a g) := by
    rw [LinearMap.range_comp]
    exact map_mono (h.chart_le hz)
  have ht := f.finrank_range_add_finrank_ker
  rw [h.two_j] at ht
  have hu := (finrank_mono he).trans hl
  obtain ⟨ν,hν,hn⟩ := nonzero_of_dim (A := f.ker) (by omega)
  refine ⟨ν,hn,Set.disjoint_left.mpr fun j hj hu => ?_⟩
  have hw := (h.chart_seen hz ν).ge ⟨hu,hh hj⟩
  exact hw (congrFun (LinearMap.mem_ker.mp hν) ⟨j,hj⟩)

end AtGroup

namespace AxPack

variable (h : AxPack a b c Z₀ i P s u T d e f g)
include h

theorem visible : 1 ≤ (readWidth a h.charts g) := by
  by_contra! hh
  exact AxDark.impossible ⟨h,h.last.visible_off (by omega)⟩

theorem nonzero_read : 1 + (finrank F₃ ((Ax.quad a c P T s).map (Ax.form a P))) ≤ (readWidth a (byCols P) g) :=
  (Nat.add_le_add_right h.visible _).trans h.last.visible_le

theorem singular_hit (hs : (finrank F₃ (Ax.dep b c ⊤ T s)) ≤ 7) (hw : 3 ≤ (readWidth a (byCols P) g)) {ν : (Ax.parameters a c P T s)}
    (hn : ν ≠ 0) (hd : Disjoint g (Function.support ν.val)) {F : (((Ax.parameters a c P T s) →ₗ[F₃] V F₃))} (hf : F ∈ (h.coefficients)) (he : F ν = 0) :
    F = 0 := by
  by_contra ht
  obtain ⟨G,hg,hh⟩ := h.coeff_live hn
  obtain ⟨ha,hk⟩ := h.singular_basis hf ht he hg hh
  refine h.roll.roll.roll.eigen_group hs (show AxEigen a b c Z₀ i P s u T ν (F₃ ∙ G ν) from
    ⟨h.toAtAxis,hn,finrank_span_singleton hh,(span_singleton_le_iff_mem _ _).mpr (h.coeff_in hg ν),?_⟩)
    hw hd
  intro H hH
  obtain ⟨r,t,rfl⟩ := ha.expand hk hf hg hH
  rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,he,smul_zero,zero_add]
  exact mem_span_singleton.mpr ⟨_,rfl⟩

end AxPack

namespace AtAxis

variable (h : AtAxis a b c Z₀ i P s u T)
include h

open Ax

theorem core_dim : (finrank F₃ (normal (rightDirs h.charts))) ≤ 1 := by
  obtain ⟨_,_,_,_,hp⟩ := h.pack
  have hh := finrank_mono (show h.charts ≤ byRows (rightDirs h.charts) from right_min.mp le_rfl)
  rw [hp.independent,rows_dim] at hh
  have := normal_dim (rightDirs h.charts)
  omega

theorem core_le (hz : Z ∈ T) : (normal (rightDirs h.charts)) ≤ ((Ax.col (h.chart Z)).ker) := by
  apply Ax.col_kill
  rw [normal_normal]
  exact (h.chart_le hz).trans (right_min.mp le_rfl)

theorem core_mem (hp : ∀ Z ∈ T, (Ax.col (h.chart Z)) p = 0) : p ∈ (normal (rightDirs h.charts)) := by
  have he : h.charts ≤ byRows (normal (F₃ ∙ p)) := by
    refine iSup_le fun Z => ?_
    rintro _ ⟨ν,rfl⟩
    exact rows_of_kill (DFunLike.congr_fun (hp Z.val Z.property) ν)
  exact normal_mem.mpr fun q hq => by
    rw [dotProduct_comm]
    exact normal_mem.mp (right_min.mpr he hq) _ (mem_span_singleton_self _)

theorem core_pair (hz : Z ∈ T) (hy : Y ∈ T) (ha : Apart F₃ Z Y) :
    ((Ax.col (h.chart Z)).ker) ⊓ ((Ax.col (h.chart Y)).ker) = (normal (rightDirs h.charts)) := by
  refine le_antisymm ?_ (le_inf (h.core_le hz) (h.core_le hy))
  intro p hp
  refine h.core_mem fun X hx => ?_
  obtain ⟨r,t,he⟩ := h.col_span hz hy ha hx p
  rw [he,LinearMap.mem_ker.mp hp.1,LinearMap.mem_ker.mp hp.2,smul_zero,smul_zero,zero_add]

end AtAxis

namespace AtGroup

variable (h : AtGroup a b c Z₀ i P s u T g)
include h

open Ax

variable {ν : (Ax.parameters a c P T s)}

theorem visible_zero (hd : Disjoint g (Function.support ν.val)) (hz : Z ∈ T) (hp : p ∈ (leftDirs (perp (hull b (u \ g))))) :
    (Ax.col (h.chart Z)) p ν = 0 := by
  have he : (leftDirs (perp (hull b (u \ g)))) ≤ (h.chart Z ν).mulVecLin.ker := by
    refine left_min.mpr fun B hB => ?_
    have ht : (h.chart Z ν) * B = 0 := by
      apply h.formula.product_disjoint (Set.Subset.refl _)
      intro j hj hj'
      exact Set.disjoint_left.mp hd (h.on_group hB
        ⟨h.outer.le (seen_active a (h.chart_read hz ν).1 hj'),hj⟩) ((h.chart_seen hz ν).le hj').1
    apply cPart_le.mp
    rintro _ ⟨q,rfl⟩
    rw [LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,ht,zero_mulVec]
  exact he hp

theorem scalar_core (hr : (finrank F₃ h.coefficients) ≤ 1) (hg : (readWidth a h.charts g) ≤ 1) : (leftDirs (perp (hull b (u \ g)))) ≤ (normal (rightDirs h.charts)) := by
  obtain ⟨ν,hν,hv⟩ := h.visible_small hg
  intro p hp
  refine h.core_mem fun Z hz => ?_
  by_contra hn
  have hh : Z ≠ 0 := by
    intro ht
    apply hn
    rw [ht,map_zero]
    apply LinearMap.ext
    intro μ;rw [Ax.col_apply,LinearMap.zero_apply,zero_mulVec];rfl
  have hu := h.chart_one hz hh ((finrank_mono (h.col_le hz)).trans hr)
    (show (Ax.col (h.chart Z)) p ∈ ((Ax.col (h.chart Z)).range) from ⟨_,rfl⟩) hn
  exact hν (hu ((h.visible_zero hv hz hp).trans (map_zero _).symm))

end AtGroup

namespace AxPack

variable (h : AxPack a b c Z₀ i P s u T d e f g)
include h

open Ax

theorem small_core (hs : (finrank F₃ (Ax.dep b c ⊤ T s)) ≤ 7) (hw : 3 ≤ (readWidth a (byCols P) g)) (hg : (readWidth a h.charts g) ≤ 1) : (leftDirs (perp (hull b (u \ g)))) ≤ (normal (rightDirs h.charts)) := by
  obtain ⟨ν,hν,hv⟩ := h.last.visible_small hg
  intro p hp
  refine h.core_mem fun Z hz => ?_
  exact h.singular_hit hs hw hν hv (h.col_le hz (show (Ax.col (h.chart Z)) p ∈ ((Ax.col (h.chart Z)).range) from ⟨_,rfl⟩))
    (h.last.visible_zero hv hz hp)

theorem one_core (hd : (leftDirs (perp (hull b (u \ d)))) ≤ (normal (rightDirs h.charts))) (he : (leftDirs (perp (hull b (u \ e)))) ≤ (normal (rightDirs h.charts))) (hk : 1 ≤ (finrank F₃ (perp (hull b (u \ d))))) (hl : 1 ≤ (finrank F₃ (perp (hull b (u \ e))))) : False := by
  obtain ⟨B,hB,hb⟩ := h.first.pick_short hk ((finrank_mono hd).trans h.core_dim)
  obtain ⟨C,hC,hc⟩ := h.second.pick_short hl ((finrank_mono he).trans h.core_dim)
  apply h.short_cols hb hc (h.cross_apart hB hC hb.ne hc.ne)
  have he₁ : cPart B = (normal (rightDirs h.charts)) := eq_of_le_of_finrank_le
    ((cPart_le.mpr ((left_min.mp le_rfl) hB)).trans hd) (h.core_dim.trans hb.left.ge)
  have he₂ : cPart C = (normal (rightDirs h.charts)) := eq_of_le_of_finrank_le
    ((cPart_le.mpr ((left_min.mp le_rfl) hC)).trans he) (h.core_dim.trans hc.left.ge)
  exact he₁.trans he₂.symm

end AxPack

namespace AtGroup

variable (h : AtGroup a b c Z₀ i P s u T g)
include h

theorem six_dim (hm : g.ncard = 6) : (finrank F₃ (perp (hull b (u \ g)))) = 2 ∧ (finrank F₃ (leftDirs (perp (hull b (u \ g))))) = 2 := by
  have := h.cut_dim (Set.Subset.refl _)
  have := h.order_four
  have := h.col_count
  have := h.left_upper
  omega

theorem six_cols (hm : g.ncard = 6) (hz : Z ∈ T) (hz' : Z ≠ 0)
    (hg : g = u \ seen (maskList c s) Z) :
    (leftDirs (perp (hull b (u \ g)))) = ((Ax.col (h.chart Z)).ker) := by
  refine eq_of_le_of_finrank_le (h.col_zero hz hg) ?_
  have h₀ : 1 ≤ (finrank F₃ (Ax.col (h.chart Z)).range) := by
    obtain ⟨F,hF,hf⟩ := h.chart_no_zero hz hz'
    exact (finrank_span_singleton (K := F₃) hf).ge.trans
      (finrank_mono ((span_singleton_le_iff_mem _ _).mpr hF))
  have ht := (Ax.col (h.chart Z)).finrank_range_add_finrank_ker
  rw [show finrank F₃ (V F₃) = 3 by unfold V;rw [finrank_pi];decide] at ht
  rw [(h.six_dim hm).2]
  exact Nat.le_of_add_le_add_left ((Nat.add_le_add_right h₀ _).trans ht.le : 1 + finrank F₃ (Ax.col (h.chart Z)).ker ≤ 1 + 2)

theorem six_core (hm : g.ncard = 6) : (normal (rightDirs h.charts)) ≤ (leftDirs (perp (hull b (u \ g)))) := by
  obtain ⟨Z,hz,hz',hg⟩ := h.word
  exact (h.core_le hz).trans (h.six_cols hm hz hz' hg).ge

end AtGroup

namespace AxPack

variable (h : AxPack a b c Z₀ i P s u T d e f g)
include h

theorem core_forces (hd : d.ncard = 6) (he : (leftDirs (perp (hull b (u \ e)))) ≤ (normal (rightDirs h.charts))) (hk : 1 ≤ (finrank F₃ (perp (hull b (u \ e)))))
    (hB : B ∈ perp (hull b (u \ d))) (hC : C ∈ perp (hull b (u \ d)))
    (hb : B.rank = 1) (hc : C.rank = 1) (ha : Apart F₃ B C) :
    (sᶜ ∩ seen b B).ncard = 2 ∧ (sᶜ ∩ seen b C).ncard = 2 := by
  obtain ⟨A,hA,h₁⟩ := h.second.pick_short hk ((finrank_mono he).trans h.core_dim)
  have ht := h.first.triple_pair hB hC hb hc ha h₁
    (h.cross_apart hB hA (h.first.dyad_short hB hb).ne h₁.ne)
    (h.cross_apart hC hA (h.first.dyad_short hC hc).ne h₁.ne)
    (h.first.six_dim hd).2 ((left_min.mp le_rfl) hB) ((left_min.mp le_rfl) hC)
    ((left_min.mp (he.trans (h.first.six_core hd))) hA)
  exact ⟨ht.1,ht.2.1⟩

theorem no_core_two (hd : d.ncard = 6) (he : e.ncard = 6) (hf : (leftDirs (perp (hull b (u \ f)))) ≤ (normal (rightDirs h.charts))) (hk : 1 ≤ (finrank F₃ (perp (hull b (u \ f))))) :
    False := by
  obtain ⟨B,hB,C,hC,hb,hc,ha⟩ := h.first.split_six hd
  obtain ⟨A,hA,X,hX,hu,hv,ht⟩ := h.second.split_six he
  obtain ⟨hb',hc'⟩ := h.switch.core_forces hd hf hk hB hC hb hc ha
  obtain ⟨hu',hv'⟩ := h.roll.core_forces he hf hk hA hX hu hv ht
  have B' := h.first.dyad_short hB hb
  have C' := h.first.dyad_short hC hc
  have A' := h.second.dyad_short hA hu
  have X' := h.second.dyad_short hX hv
  exact h.no_four_pairs B' C' A' X' ha (h.cross_apart hB hA B'.ne A'.ne)
    (h.cross_apart hC hA C'.ne A'.ne) (h.cross_apart hB hX B'.ne X'.ne)
    (h.cross_apart hC hX C'.ne X'.ne) ht hb' hc' hu' hv'

theorem sort_three (m : Set I → ℕ) (hm : m e ≤ m d) (hn : m f ≤ m d) (ho : m g ≤ m d) :
    ∃ e f g, AxPack a b c Z₀ i P s u T d e f g ∧ m g ≤ m f ∧ m f ≤ m e ∧
      m e ≤ m d := by
  rcases le_total (m e) (m f) with he|he
  · rcases le_total (m f) (m g) with hf|hf
    · exact ⟨_,_,_,h.flip.switch.flip,he,hf,by assumption⟩
    rcases le_total (m e) (m g) with hh|hh
    · exact ⟨_,_,_,h.switch.flip,hh,hf,by assumption⟩
    exact ⟨_,_,_,h.switch,hh,he,by assumption⟩
  rcases le_total (m e) (m g) with hf|hf
  · exact ⟨_,_,_,h.flip.switch,he,hf,by assumption⟩
  rcases le_total (m f) (m g) with hh|hh
  · exact ⟨_,_,_,h.flip,hh,hf,by assumption⟩
  exact ⟨_,_,_,h,hh,he,by assumption⟩

end AxPack

namespace AtAxis

variable (h : AtAxis a b c Z₀ i P s u T)
include h

theorem sorted (m : Set I → ℕ) :
    ∃ d e f g, AxPack a b c Z₀ i P s u T d e f g ∧ m g ≤ m f ∧ m f ≤ m e ∧ m e ≤ m d := by
  obtain ⟨d,e,f,g,hp⟩ := h.pack
  by_cases hd : m e ≤ m d ∧ m f ≤ m d ∧ m g ≤ m d
  · exact ⟨d,hp.sort_three m hd.1 hd.2.1 hd.2.2⟩
  by_cases he : m f ≤ m e ∧ m g ≤ m e ∧ m d ≤ m e
  · exact ⟨e,hp.roll.sort_three m he.1 he.2.1 he.2.2⟩
  by_cases hf : m g ≤ m f ∧ m d ≤ m f ∧ m e ≤ m f
  · exact ⟨f,hp.roll.roll.sort_three m hf.1 hf.2.1 hf.2.2⟩
  exact ⟨g,hp.roll.roll.roll.sort_three m (by omega) (by omega) (by omega)⟩

end AtAxis

namespace AxPack

variable (h : AxPack a b c Z₀ i P s u T d e f g)
include h

theorem numbers : g.ncard ≤ 6 ∧ (readWidth a (byCols P) g) + (finrank F₃ (perp (hull b (u \ g)))) = g.ncard ∧ 1 + (finrank F₃ ((Ax.quad a c P T s).map (Ax.form a P))) ≤ (readWidth a (byCols P) g) ∧
    (finrank F₃ (perp (hull b (u \ g)))) ≤ 2 ∧ (2 ≤ (finrank F₃ (perp (hull b (u \ g)))) → g.ncard = 6) ∧ (g.ncard = 6 → (finrank F₃ (perp (hull b (u \ g)))) = 2) :=
  ⟨h.last.size_cap,h.last.cut_dim (Set.Subset.refl _),h.nonzero_read,
    h.last.col_count.trans h.last.left_upper,
    fun hk => (h.last.cut_two (Set.Subset.refl _) hk).1,
    fun hm => (h.last.six_dim hm).1⟩

theorem scalar_outer (hr : (finrank F₃ h.coefficients) ≤ 1) (hd : d.ncard = 6) (he : e.ncard = 6)
    (hg : 1 ≤ (finrank F₃ (perp (hull b (u \ g))))) : 2 + (finrank F₃ ((Ax.quad a c P T s).map (Ax.form a P))) ≤ (readWidth a (byCols P) g) := by
  by_contra! hh
  have := h.last.visible_le
  exact h.flip.no_core_two hd he (h.last.scalar_core hr (by omega)) hg

theorem scalar_dim (hr : (finrank F₃ h.coefficients) ≤ 1) :
    7 ≤ (finrank F₃ ((Ax.quad a c P T s).map (Ax.form a P))) + (finrank F₃ (perp (hull b (u \ d)))) + (finrank F₃ (perp (hull b (u \ e)))) + (finrank F₃ (perp (hull b (u \ f)))) + (finrank F₃ (perp (hull b (u \ g)))) := by
  have := h.extra_dim
  by_contra! hh
  have := (h.has_eigen (by omega)).1
  omega

theorem scalar_absurd (hr : (finrank F₃ h.coefficients) ≤ 1) (hg : g.ncard ≤ f.ncard) (hf : f.ncard ≤ e.ncard)
    (he : e.ncard ≤ d.ncard) : False := by
  have ht := h.total
  have hs := h.scalar_dim hr
  have hv := h.quad_bound
  have hd := h.roll.numbers
  have he' := h.roll.roll.numbers
  have hf' := h.flip.numbers
  have hg' := h.numbers
  by_cases hn : e.ncard = 6
  · have hm : d.ncard = 6 := by omega
    have := h.scalar_outer hr hm hn
    have := h.flip.scalar_outer hr hm hn
    omega
  have := h.last.visible_le
  have := h.third.visible_le
  exact h.roll.roll.one_core (h.third.scalar_core hr (by omega))
    (h.last.scalar_core hr (by omega)) (by omega) (by omega)

end AxPack

namespace AtAxis

variable (h : AtAxis a b c Z₀ i P s u T)
include h

theorem two_coeff : (finrank F₃ h.coefficients) = 2 := by
  by_contra hn
  obtain ⟨d,e,f,g,hp,hg,hf,he⟩ := h.sorted Set.ncard
  have := h.coefficient_bound
  exact hp.scalar_absurd (by omega) hg hf he

def physical (g : Set I) : Prop :=
  ∀ ⦃Z⦄, Z ∈ T → Z ≠ 0 → g = ((u \ seen (maskList c s) Z)) → (finrank F₃ (Ax.col (h.chart Z)).range) ≤ 1

theorem coeff_size (hz : Z ∈ T) (hz' : Z ≠ 0) : 1 ≤ (finrank F₃ (Ax.col (h.chart Z)).range) ∧ (finrank F₃ (Ax.col (h.chart Z)).range) ≤ 2 := by
  obtain ⟨F,hF,hf⟩ := h.chart_no_zero hz hz'
  refine ⟨?_,(finrank_mono (h.col_le hz)).trans h.two_coeff.le⟩
  have hh := finrank_mono ((span_singleton_le_iff_mem _ _).mpr hF)
  rw [finrank_span_singleton hf] at hh
  exact hh

theorem plane_core (hh : 1 ≤ (finrank F₃ (normal (rightDirs h.charts)))) (hz : Z ∈ T) (he : 2 ≤ (finrank F₃ (Ax.col (h.chart Z)).range)) : ((Ax.col (h.chart Z)).ker) = (normal (rightDirs h.charts)) := by
  have ht := (Ax.col (h.chart Z)).finrank_range_add_finrank_ker
  rw [dimV] at ht
  exact (eq_of_le_of_finrank_le (h.core_le hz) (by omega)).symm

end AtAxis

namespace AtGroup

variable (h : AtGroup a b c Z₀ i P s u T g)
include h

theorem phys_six (hm : g.ncard = 6) : (h.physical g) :=
  fun _ hz _ hg => h.chart_six hm hz hg

theorem not_phys (hg : ¬ (h.physical g)) : (finrank F₃ (leftDirs (perp (hull b (u \ g))))) ≤ 1 ∧ (1 ≤ (finrank F₃ (normal (rightDirs h.charts))) → (leftDirs (perp (hull b (u \ g)))) ≤ (normal (rightDirs h.charts))) := by
  unfold AtAxis.physical at hg
  push Not at hg
  obtain ⟨Z,hz,hz',hg,he⟩ := hg
  have hh := h.col_zero hz hg
  refine ⟨(finrank_mono hh).trans ?_,fun hn => hh.trans (h.plane_core hn hz he).le⟩
  have ht := (Ax.col (h.chart Z)).finrank_range_add_finrank_ker
  rw [dimV] at ht
  change finrank F₃ (Ax.col (h.chart Z)).ker ≤ 1
  omega

end AtGroup

namespace AxPack

variable (h : AxPack a b c Z₀ i P s u T d e f g)
include h

theorem groups_apart (hz : Z ≠ 0) (hd : d = ((u \ seen (maskList c s) Z))) (he : e = (u \ seen (maskList c s) Y)) : Apart F₃ Z Y := by
  refine ⟨hz,fun ht => ?_⟩
  have := h.roll.numbers
  obtain ⟨l,hl⟩ := Set.nonempty_of_ncard_ne_zero (show d.ncard ≠ 0 by omega)
  have hw := hd.le hl
  exact Set.disjoint_left.mp h.part.st hl (he.ge ⟨hw.1,fun hy => hw.2
    ((active_line _ _).le (seen_active _ ht hy))⟩)

theorem phys_pair (hd : (h.physical d)) (he : (h.physical e)) : (leftDirs (perp (hull b (u \ f)))) ≤ (normal (rightDirs h.charts)) := by
  obtain ⟨Z,hz,hn,hm⟩ := h.first.word
  obtain ⟨Y,hy,hu,hv⟩ := h.second.word
  have ha := h.groups_apart hn hm hv
  have h₀ : ((Ax.col (h.chart Z)).range) ⊓ ((Ax.col (h.chart Y)).range) = ⊥ := by
    refine Submodule.finrank_eq_zero.mp ?_
    have ht := finrank_sup_add_finrank_inf_eq ((Ax.col (h.chart Z)).range) ((Ax.col (h.chart Y)).range)
    rw [h.coeff_eq hz hy ha,h.two_coeff] at ht
    have := hd hz hn hm
    have := he hy hu hv
    omega
  rw [← h.core_pair hz hy ha]
  intro p hp
  constructor
  · have hh : (Ax.col (h.chart Z)) p ∈ ((Ax.col (h.chart Z)).range) ⊓ ((Ax.col (h.chart Y)).range) :=
      ⟨⟨p,rfl⟩,h.third.cross_range hy hv hz h.part.tv.symm hp⟩
    rwa [h₀,mem_bot] at hh
  have hh : (Ax.col (h.chart Y)) p ∈ ((Ax.col (h.chart Z)).range) ⊓ ((Ax.col (h.chart Y)).range) :=
    ⟨h.third.cross_range hz hm hy h.part.sv.symm hp,⟨p,rfl⟩⟩
  rwa [h₀,mem_bot] at hh

theorem two_left_core (hd : (h.physical d)) (he : (h.physical e)) (hk : 1 ≤ (finrank F₃ (perp (hull b (u \ f))))) (hl : 1 ≤ (finrank F₃ (perp (hull b (u \ g))))) :
    False := h.roll.roll.one_core (h.phys_pair hd he) (h.flip.phys_pair hd he) hk hl

theorem two_core_cases (hr : 1 ≤ (finrank F₃ (normal (rightDirs h.charts)))) (hf : 1 ≤ (finrank F₃ (perp (hull b (u \ f))))) (hg : 1 ≤ (finrank F₃ (perp (hull b (u \ g))))) (hd : (h.physical d))
    (he : 1 ≤ (finrank F₃ (perp (hull b (u \ e))))) : False := by
  by_cases ht : (h.physical e)
  · exact h.roll.roll.one_core (h.phys_pair hd ht) (h.flip.phys_pair hd ht) hf hg
  have hh := (h.second.not_phys ht).2 hr
  by_cases hu : (h.physical f)
  · exact h.switch.two_left_core hd hu he hg
  exact h.roll.one_core hh ((h.third.not_phys hu).2 hr) he hf

theorem phys_null (hk : 1 ≤ (finrank F₃ (perp (hull b (u \ d))))) (he : 1 ≤ (finrank F₃ (perp (hull b (u \ e))))) (hf : 1 ≤ (finrank F₃ (perp (hull b (u \ f))))) (hg : 1 ≤ (finrank F₃ (perp (hull b (u \ g))))) : (finrank F₃ (normal (rightDirs h.charts))) = 0 := by
  by_contra hn
  have hr : 1 ≤ (finrank F₃ (normal (rightDirs h.charts))) := by omega
  by_cases hd : (h.physical d)
  · exact h.two_core_cases hr hf hg hd he
  by_cases ht : h.physical e
  · exact h.swap.two_core_cases hr hf hg ht hk
  exact h.one_core ((h.first.not_phys hd).2 hr) ((h.second.not_phys ht).2 hr) hk he

theorem four_gaps (ht : (finrank F₃ (perp (hull b (u \ d))) + finrank F₃ (perp (hull b (u \ e))) + finrank F₃ (perp (hull b (u \ f))) + finrank F₃ (perp (hull b (u \ g)))) ≤ 4) :
    (finrank F₃ (Ax.dep b c ⊤ T s)) = 7 ∧ (finrank F₃ ((Ax.quad a c P T s).map (Ax.form a P))) = 2 ∧ 3 ≤ (readWidth a (byCols P) g) ∧ ((readWidth a (byCols P) g) ≤ 3 → (leftDirs (perp (hull b (u \ g)))) ≤ (normal (rightDirs h.charts))) := by
  have := h.extra_seven
  have := h.extra_dim
  have := h.quad_bound
  have := h.nonzero_read
  have := h.last.visible_le
  exact ⟨by omega,by omega,by omega,fun _ => h.small_core (by omega) (by omega) (by omega)⟩

theorem six_exists (hd : e.ncard ≤ d.ncard) (he : f.ncard ≤ e.ncard)
    (hf : g.ncard ≤ f.ncard) : d.ncard = 6 := by
  by_contra hn
  have := h.roll.numbers
  have := h.roll.roll.numbers
  have := h.flip.numbers
  have := h.numbers
  have := h.local_four
  have := h.total
  have hc := (h.four_gaps (by omega)).2.2.2 (by omega)
  have hz := h.phys_null (by omega) (by omega) (by omega) (by omega)
  have hstop := (h.last.col_count.trans (finrank_mono hc)).trans hz.le
  omega

theorem two_six_max (hd : d.ncard = 6) (he : e.ncard = 6) : (finrank F₃ (perp (hull b (u \ f)))) = 0 := by
  by_contra hn
  exact h.no_core_two hd he (h.phys_pair (h.first.phys_six hd) (h.second.phys_six he))
    (by omega)

theorem five_locals (hd : d.ncard = 6) (ht : 5 ≤ (finrank F₃ (perp (hull b (u \ d))) + finrank F₃ (perp (hull b (u \ e))) + finrank F₃ (perp (hull b (u \ f))) + finrank F₃ (perp (hull b (u \ g))))) :
    (finrank F₃ (perp (hull b (u \ e)))) = 1 ∧ (finrank F₃ (perp (hull b (u \ f)))) = 1 ∧ (finrank F₃ (perp (hull b (u \ g)))) = 1 := by
  have he : e.ncard ≠ 6 := by
    intro he
    have := h.two_six_max hd he
    have := h.flip.two_six_max hd he
    have := h.roll.numbers;have := h.roll.roll.numbers;omega
  have hf : f.ncard ≠ 6 := by
    intro hf
    have := h.switch.two_six_max hd hf
    have := h.switch.flip.two_six_max hd hf
    have := h.roll.numbers;have := h.flip.numbers;omega
  have hg : g.ncard ≠ 6 := by
    intro hg
    have := h.flip.switch.two_six_max hd hg
    have := h.flip.switch.flip.two_six_max hd hg
    have := h.roll.numbers;have := h.numbers;omega
  have := h.roll.numbers
  have := h.roll.roll.numbers
  have := h.flip.numbers
  have := h.numbers
  omega

end AxPack

structure Ax.SiteRow (b : I → M F₃) (s u g : Set I) (B : M F₃) : Prop
    extends Ax.Short b s B where
  loc : B ∈ (perp (hull b (u \ g)))

structure AxQuint (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (d e f g : Set I) : Prop
    extends AxPack a b c Z₀ i P s u T d e f g where
  big : d.ncard = 6
  small_e : (finrank F₃ (perp (hull b (u \ e)))) = 1
  small_f : (finrank F₃ (perp (hull b (u \ f)))) = 1
  small_g : (finrank F₃ (perp (hull b (u \ g)))) = 1

namespace AxQuint

section

variable (h : (AxQuint a b c Z₀ i P s u T d e f g))
include h

theorem flipQ : AxQuint a b c Z₀ i P s u T d e g f :=
  ⟨h.flip,h.big,h.small_e,h.small_g,h.small_f⟩

theorem switchQ : AxQuint a b c Z₀ i P s u T d f e g :=
  ⟨h.switch,h.big,h.small_f,h.small_e,h.small_g⟩

theorem other_plane : (finrank F₃ (leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) ⊔ leftDirs (perp (hull b (u \ g))) : Lines F₃)) = 2 := by
  have ht := h.coeff_bound
  have hu := h.others_lower
  rw [h.two_coeff,(h.first.six_dim h.big).2] at ht
  rw [h.small_e,h.small_f,h.small_g] at hu
  omega

theorem choose_g : ∃ B, (Ax.SiteRow b s u g B) := by
  have hh : ¬ (h.physical g) := fun hm =>
    h.flip.switch.two_left_core (h.first.phys_six h.big) hm h.small_e.ge h.small_f.ge
  obtain ⟨B,hB,hb⟩ := h.last.pick_short h.small_g.ge (h.last.not_phys hh).1
  exact ⟨B,hb,hB⟩

end

variable (h : AxQuint a b c Z₀ i P s u T d e f g)
include h

theorem others_apart (hA : (Ax.SiteRow b s u e A)) (hX : (Ax.SiteRow b s u f X)) : Apart F₃ A X :=
  h.roll.cross_apart hA.loc hX.loc hA.ne hX.ne

theorem first_apart (hB : (Ax.SiteRow b s u d B)) (hA : (Ax.SiteRow b s u e A)) : Apart F₃ B A :=
  h.cross_apart hB.loc hA.loc hB.ne hA.ne

omit [Fintype I] h in
theorem e_in (hA : (Ax.SiteRow b s u e A)) : A ∈ byCols ((leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) ⊔ leftDirs (perp (hull b (u \ g))) : Lines F₃)) :=
  (left_min.mp (le_sup_left.trans le_sup_left)) hA.loc

omit [Fintype I] h in
theorem f_in (hX : (Ax.SiteRow b s u f X)) : X ∈ byCols ((leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) ⊔ leftDirs (perp (hull b (u \ g))) : Lines F₃)) :=
  (left_min.mp (le_sup_right.trans le_sup_left)) hX.loc

omit [Fintype I] h in
theorem g_in (hY : (Ax.SiteRow b s u g Y)) : Y ∈ byCols ((leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) ⊔ leftDirs (perp (hull b (u \ g))) : Lines F₃)) :=
  (left_min.mp le_sup_right) hY.loc

theorem three_cost (hA : (Ax.SiteRow b s u e A)) (hX : (Ax.SiteRow b s u f X)) (hY : (Ax.SiteRow b s u g Y)) :
    (sᶜ ∩ seen b A).ncard + (sᶜ ∩ seen b X).ncard + (sᶜ ∩ seen b Y).ncard = 4 := by
  have ha := h.others_apart hA hX
  have hb := h.flipQ.others_apart hA hY
  have hc := h.switchQ.flipQ.others_apart hX hY
  have hh := h.three_hits hA.toShort hX.toShort hY.toShort ha hb hc h.other_plane
    (e_in hA) (f_in hX) (g_in hY)
  rcases hh with hh|hh
  · obtain ⟨B,hB,hb',hs⟩ := h.first.first_pair h.big
    have hu : (Ax.SiteRow b s u d B) := ⟨h.first.dyad_short hB hb', hB⟩
    have := hA.miss
    have := hX.miss
    have := hY.miss
    exact False.elim (h.no_four_pairs hu.toShort hA.toShort hX.toShort hY.toShort
      (h.first_apart hu hA) (h.switchQ.first_apart hu hX) ha
      (h.flipQ.switchQ.first_apart hu hY) hb hc hs (by omega) (by omega) (by omega))
  exact hh.2

theorem hit_union (hA : (Ax.SiteRow b s u e A)) (hX : (Ax.SiteRow b s u f X)) (hY : (Ax.SiteRow b s u g Y)) (ha : (sᶜ ∩ seen b A).ncard = 2) :
    (sᶜ ∩ seen b X) ∪ (sᶜ ∩ seen b Y) = (sᶜ ∩ seen b A) ∧ (sᶜ ∩ seen b X).ncard = 1 ∧ (sᶜ ∩ seen b Y).ncard = 1 := by
  have hh := h.three_cost hA hX hY
  have := hX.hit
  have := hY.hit
  have hs : (sᶜ ∩ seen b A) ⊆ (sᶜ ∩ seen b X) ∪ (sᶜ ∩ seen b Y) := h.through_plane hX.toShort hY.toShort
    (h.switchQ.flipQ.others_apart hX hY) h.other_plane (f_in hX) (g_in hY) (e_in hA)
  have := Set.ncard_union_le (sᶜ ∩ seen b X) (sᶜ ∩ seen b Y)
  exact ⟨(Set.eq_of_subset_of_ncard_le hs (by omega)).symm,by omega,by omega⟩

omit h [Fintype I] in
theorem hit_single {m n o : Set I} (hm : m.ncard = 1) (hn : n.ncard = 1)
    (ho : o.ncard = 1) (hmn : m ≠ n) (hmo : m ≠ o) : Disjoint m (n ∪ o) := by
  obtain ⟨r,rfl⟩ := Set.ncard_eq_one.mp hm
  obtain ⟨t,rfl⟩ := Set.ncard_eq_one.mp hn
  obtain ⟨z,rfl⟩ := Set.ncard_eq_one.mp ho
  simp_all

theorem first_three (hA : (Ax.SiteRow b s u e A)) (hX : (Ax.SiteRow b s u f X)) (hY : (Ax.SiteRow b s u g Y)) (ha : (sᶜ ∩ seen b A).ncard = 2)
    (hB : (Ax.SiteRow b s u d B)) (hC : (Ax.SiteRow b s u d C)) (hbc : Apart F₃ B C) : (s ∩ seen b B).ncard = 3 := by
  rcases h.first.site_size hB.loc hB.rank with hb|hb
  · exact hb.1
  obtain ⟨he,hx,hy⟩ := h.hit_union hA hX hY ha
  have hd := hit_single hb.2 hx hy
    (h.distinct_hits hB.toShort hX.toShort (h.switchQ.first_apart hB hX))
    (h.distinct_hits hB.toShort hY.toShort (h.flipQ.switchQ.first_apart hB hY))
  rw [he] at hd
  have hs := (h.first.split_hits hB.loc hC.loc hB.rank hC.rank hbc).1
  have hu : (sᶜ ∩ seen b A) ⊆ (sᶜ ∩ seen b C) := by
    intro j hj
    exact (hs.ge hj.1).resolve_left (Set.disjoint_right.mp hd hj)
  have := hC.miss
  exact False.elim (h.distinct_hits hA.toShort hC.toShort
    (h.first_apart hC hA).symm (Set.eq_of_subset_of_ncard_le hu (by omega)))

theorem first_off (hA : (Ax.SiteRow b s u e A)) (hX : (Ax.SiteRow b s u f X)) (hY : (Ax.SiteRow b s u g Y)) (hB : (Ax.SiteRow b s u d B)) :
    ¬ cPart B ≤ ((leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) ⊔ leftDirs (perp (hull b (u \ g))) : Lines F₃)) := by
  intro ht
  exact h.four_hits hB.toShort hA.toShort hX.toShort hY.toShort
    (h.first_apart hB hA) (h.switchQ.first_apart hB hX) (h.others_apart hA hX)
    (h.flipQ.switchQ.first_apart hB hY) (h.flipQ.others_apart hA hY)
    (h.switchQ.flipQ.others_apart hX hY) h.other_plane
    (cPart_le.mp ht) (e_in hA) (f_in hX) (g_in hY)

end AxQuint

structure AxTrio (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (d e f g : Set I) (B C A X Y : M F₃) : Prop
    extends (AxQuint a b c Z₀ i P s u T d e f g) where
  rowB : (Ax.SiteRow b s u d B)
  rowC : (Ax.SiteRow b s u d C)
  rowA : (Ax.SiteRow b s u e A)
  rowX : (Ax.SiteRow b s u f X)
  rowY : (Ax.SiteRow b s u g Y)
  bc : Apart F₃ B C
  tB : (s ∩ seen b B).ncard = 3
  tC : (s ∩ seen b C).ncard = 3
  tA : (s ∩ seen b A).ncard = 3

namespace AxQuint

variable (h : (AxQuint a b c Z₀ i P s u T d e f g))
include h

theorem trio (hA : (Ax.SiteRow b s u e A)) (hX : (Ax.SiteRow b s u f X)) (hY : (Ax.SiteRow b s u g Y)) (ha : (sᶜ ∩ seen b A).ncard = 2) :
    ∃ B C, (AxTrio a b c Z₀ i P s u T d e f g B C A X Y) := by
  obtain ⟨B,hB,C,hC,hb,hc,ha'⟩ := h.first.split_six h.big
  have hb' : (Ax.SiteRow b s u d B) := ⟨h.first.dyad_short hB hb,hB⟩
  have hc' : (Ax.SiteRow b s u d C) := ⟨h.first.dyad_short hC hc,hC⟩
  have := h.second.site_size hA.loc hA.rank
  exact ⟨B,C,h,hb',hc',hA,hX,hY,ha',h.first_three hA hX hY ha hb' hc' ha',
    h.first_three hA hX hY ha hc' hb' ha'.symm,by omega⟩

theorem choose_trio : ∃ e f g B C A X Y, (AxTrio a b c Z₀ i P s u T d e f g B C A X Y) := by
  obtain ⟨A,hA⟩ := h.switchQ.flipQ.choose_g
  obtain ⟨X,hX⟩ := h.flipQ.choose_g
  obtain ⟨Y,hY⟩ := h.choose_g
  have := h.three_cost hA hX hY
  have := hA.miss
  have := hX.miss
  have := hY.miss
  by_cases ha : (sᶜ ∩ seen b A).ncard = 2
  · obtain ⟨B,C,ht⟩ := h.trio hA hX hY ha
    exact ⟨_,_,_,_,_,_,_,_,ht⟩
  by_cases hx : (sᶜ ∩ seen b X).ncard = 2
  · obtain ⟨B,C,ht⟩ := h.switchQ.trio hX hA hY hx
    exact ⟨_,_,_,_,_,_,_,_,ht⟩
  obtain ⟨B,C,ht⟩ := h.flipQ.switchQ.trio hY hA hX (by omega)
  exact ⟨_,_,_,_,_,_,_,_,ht⟩

end AxQuint

namespace AtGroup

variable (h : AtGroup a b c Z₀ i P s u T g)
include h

variable {U : M F₃} {α β γ : F₃}

theorem slope (hz : Z ∈ T) (hu : U ∈ T) (ht : g ⊆ seen c Z) :
    ∃ α : F₃, (∀ j ∈ g, trace (c j * U) = α * trace (c j * Z)) := by
  by_cases hs : g.Nonempty
  case neg => exact ⟨0,fun j hj => (hs ⟨j,hj⟩).elim⟩
  obtain ⟨W,hw,hn,_,hg,_⟩ := h.covered
  have ha : Apart F₃ W Z := by
    refine ⟨hn,fun hh => ?_⟩
    obtain ⟨j,hj⟩ := hs
    exact hg hj ((active_line _ _).le (seen_active _ hh (ht hj)))
  obtain ⟨t,α,rfl⟩ := ha.expand h.two hw hz hu
  refine ⟨α,fun j hj => ?_⟩
  rw [Matrix.mul_add,mul_smul_comm,mul_smul_comm,trace_add,trace_smul,trace_smul,
    show trace (c j * W) = 0 from not_not.mp (hg hj),smul_zero,zero_add,smul_eq_mul]

theorem slope_on (hz : Z ∈ T) (hu : U ∈ T) (hh : (∀ j ∈ g, trace (c j * U) = α * trace (c j * Z)))
    (hp : p ∈ (leftDirs (perp (hull b (u \ g))))) : (Ax.col (h.chart U)) p = α • (Ax.col (h.chart Z)) p := by
  apply LinearMap.ext
  intro ν
  have he : (h.chart U ν - α • h.chart Z ν) ∈ omitOn a (byCols P) g := by
    refine ⟨sub_mem (h.chart_read hu ν).1 (smul_mem _ _ (h.chart_read hz ν).1),mem_perp_hull.mpr ?_⟩
    intro j hj
    rw [Matrix.mul_sub,mul_smul_comm,trace_sub,trace_smul,(h.chart_read hu ν).2,(h.chart_read hz ν).2,
      hh j hj,smul_eq_mul,mul_assoc,sub_self]
  have hw : (leftDirs (perp (hull b (u \ g)))) ≤ (h.chart U ν - α • h.chart Z ν).mulVecLin.ker := by
    apply left_min.mpr
    intro B hB
    apply cPart_le.mp
    rintro _ ⟨q,rfl⟩
    have h₀ : (h.chart U ν - α • h.chart Z ν) * B = 0 := by
      apply h.formula.product_disjoint (Set.Subset.refl _)
      intro j hj hj'
      exact hj' (mem_perp_hull.mp he.2 _ (h.on_group hB
        ⟨h.outer.le (seen_active a he.1 hj'),hj⟩))
    rw [LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,h₀,zero_mulVec]
  have hh' := LinearMap.mem_ker.mp (hw hp)
  rw [mulVecLin_apply,sub_mulVec,smul_mulVec] at hh'
  exact sub_eq_zero.mp hh'

end AtGroup

namespace AxTrio

open Ax

variable (h : (AxTrio a b c Z₀ i P s u T d e f g B C A X Y))
include h

theorem first_plane : cPart B ⊔ cPart C = (leftDirs (perp (hull b (u \ d)))) := by
  refine eq_of_le_of_finrank_le
    (sup_le (cPart_le.mpr ((left_min.mp le_rfl) h.rowB.loc))
      (cPart_le.mpr ((left_min.mp le_rfl) h.rowC.loc))) ?_
  have hh := h.short_cols h.rowB.toShort h.rowC.toShort h.bc
  rw [(h.first.six_dim h.big).2]
  have hu : cPart B < cPart B ⊔ cPart C := by
    refine lt_of_le_of_ne le_sup_left (fun he => hh ?_)
    exact (eq_of_le_of_finrank_le (sup_eq_left.mp he.symm)
      (h.rowB.left.le.trans h.rowC.left.ge)).symm
  have := Submodule.finrank_lt_finrank_of_lt hu
  rw [h.rowB.left] at this
  exact this

theorem finite_plane : cPart X ⊔ cPart Y = ((leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) ⊔ leftDirs (perp (hull b (u \ g))) : Lines F₃)) := by
  refine eq_of_le_of_finrank_le
    (sup_le (cPart_le.mpr (AxQuint.f_in h.rowX)) (cPart_le.mpr (AxQuint.g_in h.rowY))) ?_
  have hh := h.short_cols h.rowX.toShort h.rowY.toShort (h.switchQ.flipQ.others_apart h.rowX h.rowY)
  rw [h.other_plane]
  have hu : cPart X < cPart X ⊔ cPart Y := by
    refine lt_of_le_of_ne le_sup_left (fun he => hh ?_)
    exact (eq_of_le_of_finrank_le (sup_eq_left.mp he.symm)
      (h.rowX.left.le.trans h.rowY.left.ge)).symm
  have := Submodule.finrank_lt_finrank_of_lt hu
  rw [h.rowX.left] at this
  exact this

theorem third_off : ¬ cPart A ≤ (leftDirs (perp (hull b (u \ d)))) := by
  intro hn
  have he := h.phys_null (by rw [(h.first.six_dim h.big).1];decide) h.small_e.ge h.small_f.ge h.small_g.ge
  obtain ⟨Z,hz,hz',hd⟩ := h.first.word
  obtain ⟨U,hu,_,he'⟩ := h.second.word
  have ht := le_inf (hn.trans (h.first.col_zero hz hd))
    ((cPart_le.mpr ((left_min.mp le_rfl) h.rowA.loc)).trans (h.second.col_zero hu he'))
  rw [h.core_pair hz hu (h.groups_apart hz' hd he')] at ht
  have hh := finrank_mono ht
  rw [h.rowA.left,he] at hh
  omega

omit h [Fintype I] in
theorem off_line {L R : Lines F₃} (hl : finrank F₃ L = 1) (hr : ¬ L ≤ R) (hx : x ∈ L) (hx' : x ≠ 0) : x ∉ R := by
  intro hh
  have he := eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr hx)
    (hl.le.trans (finrank_span_singleton hx').ge)
  exact hr (he.ge.trans ((span_singleton_le_iff_mem _ _).mpr hh))

omit h [Fintype I] in
theorem off_other (hb : (Ax.Short b s B)) (hc : (Ax.Short b s C)) (hn : cPart B ≠ cPart C) (hx : x ∈ cPart B)
    (hx' : x ≠ 0) : x ∉ cPart C :=
  off_line hb.left (fun h => hn (eq_of_le_of_finrank_le h (hc.left.le.trans hb.left.ge))) hx hx'

theorem finite_sum : ∃ x ∈ cPart A, ∃ y ∈ cPart X, ∃ z ∈ cPart Y,
    x ≠ 0 ∧ y ≠ 0 ∧ x + y + z = 0 := by
  obtain ⟨x,hx,hn⟩ := nonzero_of_dim (A := cPart A) h.rowA.left.ge
  have hh : -x ∈ cPart X ⊔ cPart Y :=
    h.finite_plane.ge (neg_mem (cPart_le.mpr (AxQuint.e_in h.rowA) hx))
  obtain ⟨y,hy,z,hz,he⟩ := mem_sup.mp hh
  refine ⟨x,hx,y,hy,z,hz,hn,?_,by rw [add_assoc,he,add_neg_cancel]⟩
  · intro hu
    rw [hu,zero_add] at he
    exact off_other h.rowA.toShort h.rowY.toShort (h.short_cols h.rowA.toShort h.rowY.toShort
      (h.flipQ.others_apart h.rowA h.rowY)) hx hn (by rw [he] at hz;simpa using hz)

variable {U : M F₃} {β γ : F₃}

theorem finite_line (hz : Z ∈ T) (hz' : Z ≠ 0) (hd : d = ((u \ seen (maskList c s) Z)))
    (hu : U ∈ T) (he : e = (u \ seen (maskList c s) U)) (hf : (∀ j ∈ f, trace (c j * U) = β * trace (c j * Z))) (hg : (∀ j ∈ g, trace (c j * U) = γ * trace (c j * Z)))
    (hx : x ∈ cPart A) (hy : y ∈ cPart X) (hw : z ∈ cPart Y)
    (hs : x + y + z = 0) :
    β • y + γ • z ∈ (leftDirs (perp (hull b (u \ d)))) ⊓ ((leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) ⊔ leftDirs (perp (hull b (u \ g))) : Lines F₃)) := by
  have hh := congrArg (Ax.col (h.chart U)) hs
  have hx' := LinearMap.mem_ker.mp (h.second.col_zero hu he
    (cPart_le.mpr ((left_min.mp le_rfl) h.rowA.loc) hx))
  rw [map_add,map_add,map_zero,hx',zero_add,h.third.slope_on hz hu hf
    (cPart_le.mpr ((left_min.mp le_rfl) h.rowX.loc) hy),
    h.last.slope_on hz hu hg (cPart_le.mpr ((left_min.mp le_rfl) h.rowY.loc) hw)] at hh
  refine ⟨?_,add_mem (smul_mem _ _ (cPart_le.mpr (AxQuint.f_in h.rowX) hy))
    (smul_mem _ _ (cPart_le.mpr (AxQuint.g_in h.rowY) hw))⟩
  rw [h.first.six_cols h.big hz hz' hd]
  apply LinearMap.mem_ker.mpr
  rw [map_add,map_smul,map_smul]
  exact hh

theorem finite_nonzero (he : e = (u \ seen (maskList c s) U)) (hf : (∀ j ∈ f, trace (c j * U) = β * trace (c j * Z))) (hy : y ∈ cPart X) (hw : z ∈ cPart Y)
    (hn : y ≠ 0) : β • y + γ • z ≠ 0 := by
  intro hh
  have hb : β ≠ 0 := by
    have := h.flip.numbers
    obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero (show f.ncard ≠ 0 by omega)
    have h₀ : trace (c j * U) ≠ 0 := (h.roll.swap.seen_rest he).1 hj
    exact fun ht => h₀ (by rw [hf j hj,ht,zero_mul])
  exact off_other h.rowX.toShort h.rowY.toShort (h.short_cols h.rowX.toShort h.rowY.toShort
    (h.switchQ.flipQ.others_apart h.rowX h.rowY)) (smul_mem _ β hy)
    (smul_ne_zero hb hn) (by rw [eq_neg_of_add_eq_zero_left hh];exact neg_mem (smul_mem _ _ hw))

theorem finite_split (hr : r ∈ (leftDirs (perp (hull b (u \ d)))) ⊓ ((leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) ⊔ leftDirs (perp (hull b (u \ g))) : Lines F₃))) (hn : r ≠ 0) :
    ∃ p ∈ cPart B, ∃ q ∈ cPart C, p ≠ 0 ∧ q ≠ 0 ∧ p + q + r = 0 := by
  obtain ⟨p,hp,q,hq,hs⟩ := mem_sup.mp (h.first_plane.ge (neg_mem hr.1))
  refine ⟨p,hp,q,hq,?_,?_,by rw [hs,neg_add_cancel]⟩
  · intro hm
    rw [hm,zero_add] at hs
    exact off_line h.rowC.left (h.first_off h.rowA h.rowX h.rowY h.rowC)
      hq (by rw [hs];exact neg_ne_zero.mpr hn) (by rw [hs];exact neg_mem hr.2)
  intro hm
  rw [hm,add_zero] at hs
  exact off_line h.rowB.left (h.first_off h.rowA h.rowX h.rowY h.rowB)
    hp (by rw [hs];exact neg_ne_zero.mpr hn) (by rw [hs];exact neg_mem hr.2)

theorem weights (hz : Z ∈ T) (hz' : Z ≠ 0) (hd : d = ((u \ seen (maskList c s) Z)))
    (hu : U ∈ T) (he : e = (u \ seen (maskList c s) U)) (hf : (∀ j ∈ f, trace (c j * U) = β * trace (c j * Z))) (hg : (∀ j ∈ g, trace (c j * U) = γ * trace (c j * Z))) :
    ∃ p ∈ cPart B, ∃ q ∈ cPart C, ∃ x ∈ cPart A, ∃ y ∈ cPart X, ∃ z ∈ cPart Y,
      p ≠ 0 ∧ q ≠ 0 ∧ x ≠ 0 ∧ x+y+z=0 ∧ p+q+(β • y + γ • z)=0 := by
  obtain ⟨x,hx,y,hy,z,hw,h₁,h₂,hs⟩ := h.finite_sum
  obtain ⟨p,hp,q,hq,h₄,h₅,ht⟩ := h.finite_split
    (h.finite_line hz hz' hd hu he hf hg hx hy hw hs)
    (h.finite_nonzero he hf hy hw h₂)
  exact ⟨p,hp,q,hq,x,hx,y,hy,z,hw,h₄,h₅,h₁,hs,ht⟩

end AxTrio

namespace Ax

variable {v w : I → F₃}

def Fiber (a c : I → M F₃) (P : Lines F₃) (t : Set I) (Z : M F₃) (p r : V F₃)
    (v : I → F₃) : Prop := Function.support v ⊆ t ∧
  ∀ X ∈ byCols P, trace (response a c X v * Z) = r ⬝ᵥ (X *ᵥ p)

def Looks (a : I → M F₃) (S : Family F₃) (t : Set I) (p : V F₃) : Prop :=
  ∀ X ∈ omitOn a S t, X *ᵥ p = 0

theorem fiber_make (ht : t ⊆ seen c Z) (hl : (Ax.Looks a (byCols P) t p)) (r : V F₃) : ∃ v, (Ax.Fiber a c P t Z p r v) := by
  let ρ : Dual F₃ (byCols P) := {
    toFun := fun X => r ⬝ᵥ (X.val *ᵥ p)
    map_add' := fun X Y => by simp [add_mulVec,dotProduct_add]
    map_smul' := fun t X => by simp [smul_mulVec,dotProduct_smul] }
  have hh : ∀ X : byCols P, X.val ∈ (omitOn a (byCols P) t) → ρ X = 0 := by
    intro X hx
    change r ⬝ᵥ (X.val *ᵥ p) = 0
    rw [hl _ hx,dotProduct_zero]
  obtain ⟨v,hv,he⟩ := form_lift hh
  refine ⟨readout c Z * v,fun j hj => hv (fun he => hj (by rw [Pi.mul_apply,he,mul_zero])),?_⟩
  intro X hx
  have hw := DFunLike.congr_fun he (⟨X,hx⟩ : byCols P)
  rw [form_apply] at hw
  change trace ((∑ j, (trace (a j * X) * (readout c Z * v) j) • c j) * Z) = _
  rw [Matrix.sum_mul,trace_sum]
  refine Eq.trans (sum_congr rfl fun j _ => ?_) hw
  rw [smul_mul_assoc,trace_smul,smul_eq_mul,Pi.mul_apply]
  change trace (a j * X) * (trace (c j * Z) * v j) * _ = v j * trace (a j * X)
  by_cases hn : v j = 0
  · simp [hn]
  have := Scalar.square (ht (hv hn))
  linear_combination trace (a j * X) * v j * this

end Ax

namespace AtGroup

variable (h : AtGroup a b c Z₀ i P s u T g)
include h

open Ax

section

variable {v : I → F₃}

theorem site_looks (hp : p ∈ cPart B) : Ax.Looks a (byCols P) (s ∩ seen b B) p := by
  intro X hx
  obtain ⟨q,rfl⟩ := hp
  have he : X * B = 0 := by
    apply h.formula.product_disjoint (Set.Subset.refl _)
    intro j hj hj'
    exact hj' (mem_perp_hull.mp hx.2 _ ⟨h.outer.le (seen_active a hx.1 hj'),hj⟩)
  rw [mulVecLin_apply,mulVec_mulVec,he,zero_mulVec]

theorem fiber_dir (hb : (Ax.SiteRow b s u g B)) (hz : Z ∈ T) (hg : g ⊆ seen c Z)
    (hv : (Ax.Fiber a c P (s ∩ seen b B) Z p r v)) (hx : X ∈ byCols P) (ho : r ⬝ᵥ (X *ᵥ p) = 0) : (Ax.response a c X v) ∈ byRows (rPart B) := by
  have ht := h.site_size hb.loc hb.rank
  obtain ⟨k,hk⟩ := Set.nonempty_of_ncard_ne_zero (show (s ∩ seen b B).ncard ≠ 0 by omega)
  refine h.short_difference hb.toShort (h.pencil hz) hk (hg (h.on_group hb.loc hk))
    (response_mem (hv.1.trans Set.inter_subset_right) _ _ _) ?_ ((hv.2 X hx).trans ho)
  have he : Z₀ ∈ perp (hull c s) := mem_perp_hull.mpr
    (fun j hj => not_not.mp fun ht => h.seen_eq.le ht hj)
  exact mem_perp'.mp he _ (response_mem (hv.1.trans Set.inter_subset_left) a c X)

end

theorem triple_omit (hb : (Ax.SiteRow b s u g B)) (ht : (s ∩ seen b B).ncard = 3) (hp : p ∈ cPart B) (hn : p ≠ 0) :
    (omitOn a (byCols P) (s ∩ seen b B)) = rectangle P (normal (F₃ ∙ p)) := by
  refine eq_of_le_of_finrank_le (fun X hx => ⟨hx.1,rows_of_kill (h.site_looks hp X hx)⟩) ?_
  have hB : B ∈ perp (hull b (u \ (s ∩ seen b B))) := by
    refine mem_perp_hull.mpr fun j hj => not_not.mp fun hm => hj.2 ⟨h.sub hj.1,hm⟩
  have hh := finrank_mono ((span_singleton_le_iff_mem _ _).mpr hB)
  rw [finrank_span_singleton hb.ne] at hh
  have he := h.cut_dim (h.on_group hb.loc)
  have hc := read_sum a (byCols P) (s ∩ seen b B)
  rw [rect_dim h.plane,plane_normal (finrank_span_singleton hn)]
  rw [h.six] at hc
  unfold omitOn
  omega

theorem triple_zero (hb : (Ax.SiteRow b s u g B)) (ht : (s ∩ seen b B).ncard = 3) (hp : p ∈ cPart B) (hn : p ≠ 0)
    (hx : X ∈ byCols P) (ho : X *ᵥ p = 0) : Disjoint (s ∩ seen b B) (seen a X) := by
  have hh : X ∈ (omitOn a (byCols P) (s ∩ seen b B)) := (h.triple_omit hb ht hp hn).ge ⟨hx,rows_of_kill ho⟩
  exact Set.disjoint_left.mpr fun _ hj hh' => hh' (mem_perp_hull.mp hh.2 _ hj)

end AtGroup

namespace Ax

variable {v w : I → F₃}

omit [Fintype I] in
theorem see_pair (hj : j ∈ active a S) (hk : k ∈ active a S) :
    ∃ X ∈ S, j ∈ seen a X ∧ k ∈ seen a X := by
  obtain ⟨X,hx,h₁⟩ := hj
  obtain ⟨Y,hy,h₂⟩ := hk
  by_cases hh : k ∈ seen a X
  · exact ⟨_,hx,h₁,hh⟩
  by_cases ht : j ∈ seen a Y
  · exact ⟨_,hy,ht,h₂⟩
  refine ⟨_,add_mem hx hy,?_,?_⟩
  · change trace (a j * (X + Y)) ≠ 0
    rw [Matrix.mul_add,trace_add,show trace (a j * Y) = 0 from not_not.mp ht,add_zero]
    exact h₁
  change trace (a k * (X + Y)) ≠ 0
  rw [Matrix.mul_add,trace_add,show trace (a k * X) = 0 from not_not.mp hh,zero_add]
  exact h₂

omit [Fintype I] in
theorem see_three (ht : t.ncard = 3) (ha : t ⊆ active a S) :
    ∃ X ∈ S, t ⊆ seen a X := by
  obtain ⟨j,k,l,_,_,_,rfl⟩ := Set.ncard_eq_three.mp ht
  obtain ⟨X,hx,h₁,h₂⟩ := see_pair (ha (show j ∈ _ by simp)) (ha (show k ∈ _ by simp))
  by_cases hl : l ∈ seen a X
  · exact ⟨X,hx,by simp only [Set.insert_subset_iff,Set.singleton_subset_iff]; exact ⟨h₁,h₂,hl⟩⟩
  obtain ⟨Y,hy,h₃⟩ := ha (show l ∈ _ by simp)
  have he : ∀ a b c d : F₃, b ≠ 0 → d ≠ 0 → ∃ r : F₃, a + r*b ≠ 0 ∧ c + r*d ≠ 0 := by decide
  obtain ⟨r,hj,hk⟩ := he (trace (a j * Y)) _ (trace (a k * Y)) _ h₁ h₂
  refine ⟨Y+r • X,add_mem hy (smul_mem _ _ hx),?_⟩
  simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
  change trace (a j * (Y+r • X)) ≠ 0 ∧ trace (a k * (Y+r • X)) ≠ 0 ∧ trace (a l * (Y+r • X)) ≠ 0
  simp only [Matrix.mul_add,mul_smul_comm,trace_add,trace_smul,smul_eq_mul,
    show trace (a l * X) = 0 from not_not.mp hl,mul_zero,add_zero]
  exact ⟨hj,hk,h₃⟩

end Ax

namespace AtGroup

variable (h : AtGroup a b c Z₀ i P s u T g)
include h

open Ax

theorem looks_pair (hb : (Ax.SiteRow b s u g B)) (hp : p ∈ cPart B) (ht : (s ∩ seen b B).ncard = 3)
    (ht' : t.ncard = 2) (hs : t ⊆ (s ∩ seen b B)) : (Ax.Looks a (byCols P) t p) := by
  obtain ⟨_,_,_,_,_,Z,hz,hu⟩ := h.covered
  obtain ⟨j,hj⟩ := Set.ncard_eq_one.mp (show ((s ∩ seen b B) \ t).ncard = 1 by
    have := Set.ncard_sdiff_add_ncard_of_subset hs;omega)
  intro X hx
  have he := scalar_sum (actual_local h.toAtAxis hb.loc) hz hx.1
  have hf : ∀ k ∈ (s ∩ seen b B), k ≠ j → trace (a k * X) = 0 := by
    intro k hk hk'
    exact mem_perp_hull.mp hx.2 _ (by_contra fun hh => hk' (hj.le ⟨hk,hh⟩))
  rw [sum_eq_single j] at he
  · have hm := (hj.ge (Set.mem_singleton j)).1
    have hh := h.on_group hb.loc hm
    have hn : input b s B j ≠ 0 := (input_scope b s B).ge hm
    have hw := (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (hu hh))).resolve_right hn
    refine h.site_looks hp X ⟨hx.1,mem_perp_hull.mpr ?_⟩
    intro k hk
    by_cases hkj : k = j
    · rwa [hkj]
    exact hf _ hk hkj
  · intro k _ hkj
    by_cases hk : input b s B k = 0
    · rw [hk,mul_zero,zero_mul]
    rw [hf k ((input_scope b s B).le hk) hkj,zero_mul,zero_mul]
  simp

end AtGroup

namespace Ax

variable {v w : I → F₃}

theorem eval_spans (hp : p ≠ 0) : (byCols P).map (evalColumn p) = P := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨X,hx,rfl⟩
    exact column_value hx p
  intro q hq
  obtain ⟨x,hx⟩ := not_forall.mp (mt zero_of_dot hp)
  refine ⟨dy ((p ⬝ᵥ x)⁻¹ • q) x,dy_cols (smul_mem _ _ hq) _,?_⟩
  change dy _ _ *ᵥ p = _
  rw [dy,vecMulVec_mulVec,dotProduct_comm x]
  simp [smul_smul,hx]

theorem test_exists (hp : p ≠ 0) (hr : r ∉ normal P) :
    ∃ X ∈ byCols P, r ⬝ᵥ (X *ᵥ p) ≠ 0 := by
  rw [normal_mem] at hr;push Not at hr
  obtain ⟨x,hx,hx'⟩ := hr
  obtain ⟨X,hX,rfl⟩ := (eval_spans hp).ge hx
  exact ⟨_,hX,hx'⟩

theorem test_nonzero (hv : (Ax.Fiber a c P t Z p r v)) (hp : p ≠ 0) (hr : r ∉ normal P) : v ≠ 0 := by
  obtain ⟨X,hX,hx⟩ := test_exists hp hr
  intro he
  apply hx
  rw [← hv.2 X hX,he,map_zero,zero_mul,trace_zero]

theorem test_pair (hv : Function.support v ⊆ {j,k}) (hn : j ≠ k) (X Z : M F₃) :
    trace ((Ax.response a c X v) * Z) =
      trace (a j * X) * v j * trace (c j * Z) + trace (a k * X) * v k * trace (c k * Z) := by
  change trace ((∑ l, (trace (a l * X) * v l) • c l) * Z) = _
  rw [Matrix.sum_mul,trace_sum,← sum_subset (subset_univ ({j,k} : Finset I)) (by
    intro l _ hl
    have hh : v l = 0 := not_not.mp fun ht => hl (by simpa using hv ht)
    rw [hh,mul_zero,zero_smul,zero_mul,trace_zero]),sum_pair hn,
    smul_mul_assoc,trace_smul,smul_eq_mul,smul_mul_assoc,trace_smul,smul_eq_mul]

omit [Fintype I] in
theorem test_ratio {A B Z W R S : F₃} (hn : A ≠ 0 ∨ B ≠ 0) (hz : Z ≠ 0)
    (hw : W ≠ 0) (ha : A*Z + B*W = 0) (hb : A*R + B*S = 0) : R / Z = S / W := by
  apply (div_eq_div_iff hz hw).mpr
  rcases hn with hh|hh
  · apply mul_left_cancel₀ hh
    linear_combination W * hb - S * ha
  apply mul_left_cancel₀ hh
  linear_combination R * ha - Z * hb

theorem ratio_equal {U : M F₃} (hv : Function.support v ⊆ {j,k}) (hn : v ≠ 0)
    (hne : j ≠ k) (hj : j ∈ seen a X) (hk : k ∈ seen a X)
    (hj' : j ∈ seen c Z) (hk' : k ∈ seen c Z)
    (ha : trace ((Ax.response a c X v) * Z) = 0) (hb : trace ((Ax.response a c X v) * U) = 0) :
    trace (c j * U) / trace (c j * Z) = trace (c k * U) / trace (c k * Z) := by
  rw [test_pair hv hne] at ha hb
  refine test_ratio ?_ hj' hk' ha hb
  obtain ⟨l,hl⟩ := Set.nonempty_iff_ne_empty.mpr (mt Function.support_eq_empty_iff.mp hn)
  rcases Set.mem_insert_iff.mp (hv hl) with rfl|hh
  · exact Or.inl (mul_ne_zero hj hl)
  obtain rfl := Set.mem_singleton_iff.mp hh
  exact Or.inr (mul_ne_zero hk hl)

end Ax

namespace AtGroup

variable (h : AtGroup a b c Z₀ i P s u T g)
include h

open Ax

section

variable {U : M F₃}

theorem triple_const (hb : (Ax.SiteRow b s u g B)) (ht : (s ∩ seen b B).ncard = 3) (hp : p ∈ cPart B) (hn : p ≠ 0)
    (hg : g ⊆ seen c Z) (hx : X ∈ byCols P) (ha : (s ∩ seen b B) ⊆ seen a X)
    (hr : r ∉ normal P) (ho : r ⬝ᵥ (X *ᵥ p) = 0)
    (hm : ∀ v, (Ax.Fiber a c P (s ∩ seen b B) Z p r v) → trace ((Ax.response a c X v) * U) = 0) :
    ∃ α : F₃, ∀ j ∈ (s ∩ seen b B), trace (c j * U) = α * trace (c j * Z) := by
  obtain ⟨k,hk⟩ := Set.nonempty_of_ncard_ne_zero (show (s ∩ seen b B).ncard ≠ 0 by omega)
  have he := (h.on_group hb.loc).trans hg
  refine ⟨trace (c k * U) / trace (c k * Z),fun j hj => (div_eq_iff (he hj)).mp ?_⟩
  by_cases hh : j = k
  · rw [hh]
  have hs : ({j,k} : Set I) ⊆ (s ∩ seen b B) := by
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
    exact ⟨hj,hk⟩
  obtain ⟨v,hv⟩ := fiber_make (hs.trans he) (h.looks_pair hb hp ht (Set.ncard_pair hh) hs) r
  exact ratio_equal hv.1 (test_nonzero hv hn hr) hh (ha hj) (ha hk) (he hj) (he hk)
    ((hv.2 X hx).trans ho) (hm v ⟨hv.1.trans hs,hv.2⟩)

theorem proportional (hb : (Ax.SiteRow b s u g B)) (hz : Z ∈ T) {α : F₃}
    (hu : ∀ j ∈ (s ∩ seen b B), trace (c j * U) = α * trace (c j * Z)) (hx : X ∈ byCols P) :
    trace (X * B * U) = 0 := by
  have he := scalar_sum (actual_local h.toAtAxis hb.loc) hz hx
  have hh := congrArg (α * ·) he
  rw [Finset.mul_sum,mul_zero] at hh
  rw [actual h.toAtFrame B X hx,Matrix.sum_mul,trace_sum]
  refine Eq.trans (sum_congr rfl fun j _ => ?_) hh
  rw [smul_mul_assoc,trace_smul,smul_eq_mul]
  by_cases hn : input b s B j = 0
  · simp [hn]
  rw [hu j ((input_scope b s B).le hn)]
  ring

end

theorem triple_force (hb : (Ax.SiteRow b s u g B)) (ht : (s ∩ seen b B).ncard = 3) (hp : p ∈ cPart B) (hn : p ≠ 0)
    (hz : Z ∈ T) (hg : g ⊆ seen c Z) (hx : X ∈ byCols P) (ha : (s ∩ seen b B) ⊆ seen a X)
    (hr : r ∉ normal P) (ho : r ⬝ᵥ (X *ᵥ p) = 0)
    (hm : ∀ v, (Ax.Fiber a c P (s ∩ seen b B) Z p r v) → ∀ w ∈ normal L, trace ((Ax.response a c X v) * dy w r) = 0) :
    rPart B ≤ L := by
  apply rPart_le.mpr
  rw [← normal_normal L]
  apply mem_rows.mpr
  intro l
  refine normal_mem.mpr fun w hw => ?_
  have hi : B *ᵥ w = 0 := by
    by_contra hn'
    obtain ⟨U,hU,hU'⟩ := test_exists hn' hr
    obtain ⟨α,hα⟩ := h.triple_const hb ht hp hn hg hx ha hr ho (fun v hv => hm v hv w hw)
    have hh := h.proportional hb hz hα hU
    rw [dy,mul_vecMulVec,trace_vecMulVec,← mulVec_mulVec,dotProduct_comm] at hh
    exact hU' hh
  exact congrFun hi l

omit h [Fintype I] in
theorem kill_rows (hm : X ∈ byRows L) (hw : x ∈ normal L) (r : V F₃) :
    trace (X * dy x r) = 0 := by
  have he : X *ᵥ x = 0 := funext fun l =>
    (dotProduct_comm _ _).trans (normal_mem.mp hw _ (mem_rows.mp hm l))
  rw [dy,mul_vecMulVec,he,zero_vecMulVec,trace_zero]

omit h [Fintype I] in
theorem separate (hp : p ∉ L) : ∃ q ∈ normal L, q ⬝ᵥ p = 1 := by
  have hh : p ∉ normal (normal L) := by rwa [normal_normal]
  rw [normal_mem] at hh
  push Not at hh
  obtain ⟨q,hq,hn⟩ := hh
  refine ⟨(p ⬝ᵥ q)⁻¹ • q,smul_mem _ _ hq,?_⟩
  rw [smul_dotProduct,dotProduct_comm q,smul_eq_mul,inv_mul_cancel₀ hn]

theorem triple_choose (hb : (Ax.SiteRow b s u g B)) (ht : (s ∩ seen b B).ncard = 3) (hp : p ∈ cPart B) (hn : p ∉ L) :
    ∃ X ∈ byCols P, ∃ r ∉ normal P, (s ∩ seen b B) ⊆ seen a X ∧
      (∀ y ∈ L, X *ᵥ y = 0) ∧ (∀ y, r ⬝ᵥ (X *ᵥ y) = 0) := by
  obtain ⟨X,hx,he⟩ := see_three ht (Set.inter_subset_left.trans h.outer.ge)
  have hy := column_value hx p
  obtain ⟨q,hq,hh⟩ := separate hn
  have hn' : p ≠ 0 := fun h₀ => hn (h₀ ▸ L.zero_mem)
  have hm : ¬ P ≤ F₃ ∙ X *ᵥ p := by
    intro ht'
    have h₀ := finrank_mono ht'
    rw [h.plane] at h₀
    have hw : X *ᵥ p ≠ 0 := by
      intro hu
      have hq := h.triple_zero hb ht hp hn' hx hu
      obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero (show (s ∩ seen b B).ncard ≠ 0 by omega)
      exact Set.disjoint_left.mp hq hj (he hj)
    rw [finrank_span_singleton hw] at h₀
    omega
  obtain ⟨y,hyp,hy'⟩ := Set.not_subset.mp (show ¬ (P : Set (V F₃)) ⊆ ↑(F₃ ∙ X *ᵥ p) from hm)
  obtain ⟨r,hr,hr'⟩ := separate hy'
  refine ⟨_,dy_cols hy q,r,fun ht' => one_ne_zero (hr'.symm.trans (normal_mem.mp ht' y hyp)),?_,?_,?_⟩
  · have hs : (X - dy (X *ᵥ p) q) *ᵥ p = 0 := by
      simp [dy,sub_mulVec,vecMulVec_mulVec,hh]
    have hv := h.triple_zero hb ht hp hn' (sub_mem hx (dy_cols hy q)) hs
    intro j hj
    have hz : trace (a j * (X - dy (X *ᵥ p) q)) = 0 :=
      not_not.mp (Set.disjoint_left.mp hv hj)
    rw [Matrix.mul_sub,trace_sub,sub_eq_zero] at hz
    exact fun h₀ => he hj (hz.trans h₀)
  · intro z hz
    simp [dy,vecMulVec_mulVec,normal_mem.mp hq z hz]
  intro z
  have := normal_mem.mp hr _ (mem_span_singleton_self _)
  simp [dy,vecMulVec_mulVec,dotProduct_smul,this]

theorem triple_make (hb : (Ax.SiteRow b s u g B)) (hp : p ∈ cPart B) (hg : g ⊆ seen c Z)
    (r : V F₃) : ∃ v, (Ax.Fiber a c P (s ∩ seen b B) Z p r v) := fiber_make ((h.on_group hb.loc).trans hg) (h.site_looks hp) r

theorem triple_attack (hb : (Ax.SiteRow b s u g B)) (ht : (s ∩ seen b B).ncard = 3) (hp : p ∈ cPart B) (hn : p ∉ L)
    (hz : Z ∈ T) (hg : g ⊆ seen c Z) (hl : ¬ rPart B ≤ R) :
    ∃ X ∈ byCols P, ∃ r v, (Ax.Fiber a c P (s ∩ seen b B) Z p r v) ∧ (∀ y ∈ L, X *ᵥ y = 0) ∧ (∀ y, r ⬝ᵥ (X *ᵥ y) = 0) ∧
      ∃ w ∈ normal R, trace ((Ax.response a c X v) * dy w r) ≠ 0 := by
  obtain ⟨X,hx,r,hr,ha,hh,ho⟩ := h.triple_choose hb ht hp hn
  have hw : ¬ ∀ v, (Ax.Fiber a c P (s ∩ seen b B) Z p r v) → ∀ w ∈ normal R, trace ((Ax.response a c X v) * dy w r) = 0 :=
    fun hu => hl (h.triple_force hb ht hp (fun h₀ => hn (h₀ ▸ L.zero_mem)) hz hg hx ha hr (ho p) hu)
  push Not at hw
  obtain ⟨v,hv,w,hw,hv'⟩ := hw
  exact ⟨_,hx,_,_,hv,hh,ho,_,hw,hv'⟩

theorem triple_inactive {v : I → F₃} (hb : (Ax.SiteRow b s u g B)) (ht : (s ∩ seen b B).ncard = 3)
    (hp : p ∈ cPart B) (hn : p ≠ 0) (hv : (Ax.Fiber a c P (s ∩ seen b B) Z p r v))
    (hx : X ∈ byCols P) (ho : X *ᵥ p = 0) : (Ax.response a c X v) = 0 := by
  change (∑ j, (trace (a j * X) * v j) • c j) = 0
  refine sum_eq_zero fun j _ => ?_
  by_cases hj : v j = 0
  · rw [hj,mul_zero,zero_smul]
  have hw : trace (a j * X) = 0 := not_not.mp
    (Set.disjoint_left.mp (h.triple_zero hb ht hp hn hx ho) (hv.1 hj))
  rw [hw,zero_mul,zero_smul]

end AtGroup

namespace Ax

variable {v w : I → F₃}

theorem response_ratio {U : M F₃} {α : F₃}
    (hs : Function.support v ⊆ g) (ht : (∀ j ∈ g, trace (c j * U) = α * trace (c j * Z))) (X : M F₃) :
    trace ((Ax.response a c X v) * U) = α * trace ((Ax.response a c X v) * Z) := by
  let R := fun j => (trace (a j * X) * v j) • c j
  change trace ((∑ j, R j) * U) = α * trace ((∑ j, R j) * Z)
  rw [Matrix.sum_mul,trace_sum,Matrix.sum_mul,trace_sum,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold R
  rw [smul_mul_assoc,trace_smul,smul_eq_mul,smul_mul_assoc,trace_smul,smul_eq_mul]
  by_cases hn : v j = 0
  · simp [hn]
  rw [ht j (hs hn)]
  ring

theorem response_zero {U : M F₃} (hs : Function.support v ⊆ g) (ht : g ⊆ (seen c U)ᶜ)
    (X : M F₃) : trace ((Ax.response a c X v) * U) = 0 := by
  have he : U ∈ perp (hull c g) :=
    mem_perp_hull.mpr fun _ hj => not_not.mp (ht hj)
  exact mem_perp'.mp he _ (response_mem hs a c X)

end Ax

structure AxRig (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (d e f g : Set I) (B C A X Y Z U : M F₃)
    (β γ : F₃) (p q x y z : V F₃) : Prop extends (AxTrio a b c Z₀ i P s u T d e f g B C A X Y) where
  memZ : Z ∈ T
  memU : U ∈ T
  zu : Apart F₃ Z U
  dZ : d = ((u \ seen (maskList c s) Z))
  eU : e = (u \ seen (maskList c s) U)
  beta : (∀ j ∈ f, trace (c j * U) = β * trace (c j * Z))
  gamma : (∀ j ∈ g, trace (c j * U) = γ * trace (c j * Z))
  mp : p ∈ cPart B
  mq : q ∈ cPart C
  mx : x ∈ cPart A
  my : y ∈ cPart X
  mz : z ∈ cPart Y
  np : p ≠ 0
  nq : q ≠ 0
  nx : x ≠ 0
  sumZ : x + y + z = 0
  sumU : p + q + (β • y + γ • z) = 0

theorem AxTrio.rig (h : (AxTrio a b c Z₀ i P s u T d e f g B C A X Y)) : ∃ Z U β γ p q x y z, (AxRig a b c Z₀ i P s u T d e f g B C A X Y Z U β γ p q x y z) := by
  obtain ⟨Z,hz,hn,hd⟩ := h.first.word
  obtain ⟨U,hu,_,he⟩ := h.second.word
  obtain ⟨β,hf⟩ := h.third.slope hz hu (h.switch.swap.seen_rest hd).1
  obtain ⟨γ,hg⟩ := h.last.slope hz hu (h.flip.switch.swap.seen_rest hd).1
  obtain ⟨p,hp,q,hq,x,hx,y,hy,z,hw,h₁,h₂,h₃,h₆,h₇⟩ := h.weights hz hn hd hu he hf hg
  exact ⟨_,_,_,_,_,_,_,_,_,h,hz,hu,h.groups_apart hn hd he,hd,he,hf,hg,hp,hq,hx,hy,hw,
    h₁,h₂,h₃,h₆,h₇⟩

namespace AxRig

open Ax

variable {U J : M F₃} {β γ : F₃} {v w l m n : I → F₃} (h : (AxRig a b c Z₀ i P s u T d e f g B C A X Y Z U β γ p q x y z))
include h

theorem du : d ⊆ seen c U := (h.seen_rest h.eU).1
theorem ez : e ⊆ seen c Z := (h.swap.seen_rest h.dZ).1
theorem fz : f ⊆ seen c Z := (h.switch.swap.seen_rest h.dZ).1
theorem gz : g ⊆ seen c Z := (h.flip.switch.swap.seen_rest h.dZ).1

theorem joinZ (hb : (Ax.Fiber a c P (s ∩ seen b B) U p r v)) (hc : (Ax.Fiber a c P (s ∩ seen b C) U q r w)) (ha : (Ax.Fiber a c P (s ∩ seen b A) Z x r l)) (hx : (Ax.Fiber a c P (s ∩ seen b X) Z y r m)) (hy : (Ax.Fiber a c P (s ∩ seen b Y) Z z r n)) (hj : J ∈ byCols P) :
    trace ((Ax.response a c J (v + w + l + m + n)) * Z) = 0 := by
  have hh := (h.swap.seen_rest h.dZ).2
  rw [map_add,map_add,map_add,map_add,Matrix.add_mul,Matrix.add_mul,Matrix.add_mul,Matrix.add_mul,
    trace_add,trace_add,trace_add,trace_add,
    response_zero (hb.1.trans (h.first.on_group h.rowB.loc)) hh,
    response_zero (hc.1.trans (h.first.on_group h.rowC.loc)) hh,zero_add,zero_add,
    ha.2 J hj,hx.2 J hj,hy.2 J hj,← dotProduct_add,← dotProduct_add,← mulVec_add,
    ← mulVec_add,h.sumZ,mulVec_zero,dotProduct_zero]

theorem joinU (hb : (Ax.Fiber a c P (s ∩ seen b B) U p r v)) (hc : (Ax.Fiber a c P (s ∩ seen b C) U q r w)) (ha : (Ax.Fiber a c P (s ∩ seen b A) Z x r l)) (hx : (Ax.Fiber a c P (s ∩ seen b X) Z y r m)) (hy : (Ax.Fiber a c P (s ∩ seen b Y) Z z r n)) (hj : J ∈ byCols P) :
    trace ((Ax.response a c J (v + w + l + m + n)) * U) = 0 := by
  have hh := (h.seen_rest h.eU).2
  rw [map_add,map_add,map_add,map_add,Matrix.add_mul,Matrix.add_mul,Matrix.add_mul,Matrix.add_mul,
    trace_add,trace_add,trace_add,trace_add,
    response_zero (ha.1.trans (h.second.on_group h.rowA.loc)) hh,add_zero,
    response_ratio (hx.1.trans (h.third.on_group h.rowX.loc)) h.beta,
    response_ratio (hy.1.trans (h.last.on_group h.rowY.loc)) h.gamma,
    hb.2 J hj,hc.2 J hj,hx.2 J hj,hy.2 J hj]
  have hh' := congrArg (fun t => r ⬝ᵥ (J *ᵥ t)) h.sumU
  simp only [mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul,
    smul_eq_mul,mulVec_zero,dotProduct_zero,← add_assoc] at hh'
  exact hh'

theorem join (hb : (Ax.Fiber a c P (s ∩ seen b B) U p r v)) (hc : (Ax.Fiber a c P (s ∩ seen b C) U q r w)) (ha : (Ax.Fiber a c P (s ∩ seen b A) Z x r l)) (hx : (Ax.Fiber a c P (s ∩ seen b X) Z y r m)) (hy : (Ax.Fiber a c P (s ∩ seen b Y) Z z r n)) :
    ∃ D, (v + w + l + m + n) = input b s D := by
  suffices hh : (v + w + l + m + n) ∈ (input b s).range by
    obtain ⟨D,hD⟩ := hh
    exact ⟨D,hD.symm⟩
  rw [h.input_all]
  refine mem_dep.mpr ⟨?_,?_⟩
  · intro j hj
    by_contra ht
    have hh {V : M F₃} {t : I → F₃} (hs : Function.support t ⊆ s ∩ seen b V) :
        t j = 0 := not_not.mp fun hm => ht (hs hm).1
    exact hj (by simp only [Pi.add_apply,hh hb.1,hh hc.1,hh ha.1,hh hx.1,hh hy.1,zero_add])
  intro J hj D hD
  obtain ⟨r',t',rfl⟩ := h.zu.expand h.two h.memZ h.memU hD
  change trace ((Ax.response a c J (v + w + l + m + n)) * _) = 0
  rw [Matrix.mul_add,mul_smul_comm,mul_smul_comm,trace_add,trace_smul,trace_smul,
    h.joinZ hb hc ha hx hy hj,h.joinU hb hc ha hx hy hj,smul_zero,smul_zero,zero_add]

theorem test (hb : (Ax.Fiber a c P (s ∩ seen b B) U p r v)) (hc : (Ax.Fiber a c P (s ∩ seen b C) U q r w)) (ha : (Ax.Fiber a c P (s ∩ seen b A) Z x r l)) (hx : (Ax.Fiber a c P (s ∩ seen b X) Z y r m)) (hy : (Ax.Fiber a c P (s ∩ seen b Y) Z z r n))
    (hj : J ∈ byCols P) (ho : ∀ t, r ⬝ᵥ (J *ᵥ t) = 0)
    {t : V F₃} (ht : t ∈ normal (rPart X ⊔ rPart Y)) :
    trace (response a c J v * dy t r) + trace (response a c J w * dy t r) +
      trace (response a c J l * dy t r) = 0 := by
  obtain ⟨D,hd⟩ := h.join hb hc ha hx hy
  have he : trace ((Ax.response a c J (v + w + l + m + n)) * dy t r) = 0 := by
    rw [hd,show response a c J (input b s D) = J * D from (actual h.toAtFrame D J hj).symm,
      dy,mul_vecMulVec,trace_vecMulVec,← mulVec_mulVec,dotProduct_comm,ho]
  have hx' : response a c J m ∈ byRows (rPart X ⊔ rPart Y) :=
    rPart_le.mp ((rPart_le.mpr (h.third.fiber_dir h.rowX h.memZ h.fz hx hj (ho y))).trans le_sup_left)
  have hy' : response a c J n ∈ byRows (rPart X ⊔ rPart Y) :=
    rPart_le.mp ((rPart_le.mpr (h.last.fiber_dir h.rowY h.memZ h.gz hy hj (ho z))).trans le_sup_right)
  rwa [map_add,map_add,map_add,map_add,Matrix.add_mul,Matrix.add_mul,Matrix.add_mul,Matrix.add_mul,
    trace_add,trace_add,trace_add,trace_add,AtGroup.kill_rows hx' ht,AtGroup.kill_rows hy' ht,
    add_zero,add_zero] at he

theorem separate_x : x ∉ (cPart B ⊔ cPart C) := by
  rw [h.first_plane]
  exact AxTrio.off_line h.rowA.left h.third_off h.mx h.nx

theorem separate_p : p ∉ (cPart C ⊔ cPart A) := by
  intro hh
  obtain ⟨y,hy,z,hz,he⟩ := mem_sup.mp hh
  have hn : z ≠ 0 := by
    intro ht
    rw [ht,add_zero] at he
    exact AxTrio.off_other h.rowB.toShort h.rowC.toShort
      (h.short_cols h.rowB.toShort h.rowC.toShort h.bc) h.mp h.np (he ▸ hy)
  apply AxTrio.off_line h.rowA.left h.third_off hz hn
  rw [← h.first_plane,show z = p - y by rw [← he,add_sub_cancel_left]]
  exact sub_mem (mem_sup_left h.mp) (mem_sup_right hy)

theorem separate_q : q ∉ (cPart B ⊔ cPart A) := by
  intro hh
  obtain ⟨y,hy,z,hz,he⟩ := mem_sup.mp hh
  have hn : z ≠ 0 := by
    intro ht
    rw [ht,add_zero] at he
    exact AxTrio.off_other h.rowC.toShort h.rowB.toShort
      (h.short_cols h.rowC.toShort h.rowB.toShort h.bc.symm) h.mq h.nq (he ▸ hy)
  apply AxTrio.off_line h.rowA.left h.third_off hz hn
  rw [← h.first_plane,show z = q - y by rw [← he,add_sub_cancel_left]]
  exact sub_mem (mem_sup_right h.mq) (mem_sup_left hy)

theorem force_B : rPart B ≤ (rPart X ⊔ rPart Y) := by
  by_contra hn
  obtain ⟨J,hj,r,_,hB',hk,ho,t,ht,he⟩ :=
    h.first.triple_attack h.rowB h.tB h.mp h.separate_p h.memU h.du hn
  obtain ⟨_,hC'⟩ := h.first.triple_make h.rowC h.mq h.du r
  obtain ⟨_,hA'⟩ := h.second.triple_make h.rowA h.mx h.ez r
  obtain ⟨_,hX'⟩ := h.third.triple_make h.rowX h.my h.fz r
  obtain ⟨_,hY'⟩ := h.last.triple_make h.rowY h.mz h.gz r
  have hw := h.test hB' hC' hA' hX' hY' hj ho ht
  have hv0 := h.first.triple_inactive h.rowC h.tC h.mq h.nq hC' hj (hk _ (mem_sup_left h.mq))
  have hv1 := h.second.triple_inactive h.rowA h.tA h.mx h.nx hA' hj (hk _ (mem_sup_right h.mx))
  apply he
  simpa only [hv0,hv1,zero_mul,trace_zero,zero_add,add_zero] using hw

theorem force_C : rPart C ≤ (rPart X ⊔ rPart Y) := by
  by_contra hn
  obtain ⟨J,hj,r,_,hC',hk,ho,t,ht,he⟩ :=
    h.first.triple_attack h.rowC h.tC h.mq h.separate_q h.memU h.du hn
  obtain ⟨_,hB'⟩ := h.first.triple_make h.rowB h.mp h.du r
  obtain ⟨_,hA'⟩ := h.second.triple_make h.rowA h.mx h.ez r
  obtain ⟨_,hX'⟩ := h.third.triple_make h.rowX h.my h.fz r
  obtain ⟨_,hY'⟩ := h.last.triple_make h.rowY h.mz h.gz r
  have hw := h.test hB' hC' hA' hX' hY' hj ho ht
  have hv0 := h.first.triple_inactive h.rowB h.tB h.mp h.np hB' hj (hk _ (mem_sup_left h.mp))
  have hv1 := h.second.triple_inactive h.rowA h.tA h.mx h.nx hA' hj (hk _ (mem_sup_right h.mx))
  apply he
  simpa only [hv0,hv1,zero_mul,trace_zero,zero_add,add_zero] using hw

theorem force_A : rPart A ≤ (rPart X ⊔ rPart Y) := by
  by_contra hn
  obtain ⟨J,hj,r,_,hA',hk,ho,t,ht,he⟩ :=
    h.second.triple_attack h.rowA h.tA h.mx h.separate_x h.memZ h.ez hn
  obtain ⟨_,hB'⟩ := h.first.triple_make h.rowB h.mp h.du r
  obtain ⟨_,hC'⟩ := h.first.triple_make h.rowC h.mq h.du r
  obtain ⟨_,hX'⟩ := h.third.triple_make h.rowX h.my h.fz r
  obtain ⟨_,hY'⟩ := h.last.triple_make h.rowY h.mz h.gz r
  have hw := h.test hB' hC' hA' hX' hY' hj ho ht
  have hv0 := h.first.triple_inactive h.rowB h.tB h.mp h.np hB' hj (hk _ (mem_sup_left h.mp))
  have hv1 := h.first.triple_inactive h.rowC h.tC h.mq h.nq hC' hj (hk _ (mem_sup_right h.mq))
  apply he
  simpa only [hv0,hv1,zero_mul,trace_zero,zero_add,add_zero] using hw

end AxRig

namespace Ax

variable {v w : I → F₃}

omit [Fintype I] in
theorem two_left (hp : rPart X = F₃ ∙ p) (hq : rPart Y = F₃ ∙ q) (hb : (Ax.Short b s B))
    (hx : rPart B ≠ rPart X) (hy : rPart B ≠ rPart Y) (hh : rPart B ≤ (rPart X ⊔ rPart Y)) :
    rPart B = F₃ ∙ (p + q) ∨ rPart B = F₃ ∙ (p - q) := by
  obtain ⟨x,hx',hn⟩ := nonzero_of_dim (A := rPart B) hb.right.ge
  have he : rPart B = F₃ ∙ x := (eq_of_le_of_finrank_le
    ((span_singleton_le_iff_mem _ _).mpr hx') (hb.right.le.trans (finrank_span_singleton hn).ge)).symm
  rw [hp,hq] at hh
  rw [hp,he] at hx
  rw [hq,he] at hy
  rw [he]
  obtain ⟨y,hy',z,hz',hs⟩ := mem_sup.mp (hh hx')
  obtain ⟨u,rfl⟩ := mem_span_singleton.mp hy'
  obtain ⟨v,rfl⟩ := mem_span_singleton.mp hz'
  have hu : u ≠ 0 := by
    intro ht
    rw [ht,zero_smul,zero_add] at hs
    apply hy
    rw [← hs]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (show v ≠ 0 by rintro rfl;rw [zero_smul] at hs;exact hn hs.symm)) _
  have hv : v ≠ 0 := by
    intro ht
    rw [ht,zero_smul,add_zero] at hs
    apply hx
    rw [← hs]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hu) _
  rw [← hs]
  rcases (show ∀ u v : F₃, u ≠ 0 → v ≠ 0 → v = u ∨ v = -u by decide) u v hu hv with ht|ht
  · left;rw [ht,← smul_add,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hu)]
  right;rw [ht,neg_smul,← sub_eq_add_neg,← smul_sub,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hu)]

end Ax

namespace AxRig

open Ax

variable {U J : M F₃} {β γ : F₃} {v w l m n : I → F₃} (h : (AxRig a b c Z₀ i P s u T d e f g B C A X Y Z U β γ p q x y z))
include h

omit h [Fintype I] in
theorem line (hb : (Ax.Short b s B)) : ∃ v, rPart B = F₃ ∙ v := by
  obtain ⟨x,hx,hn⟩ := nonzero_of_dim (A := rPart B) hb.right.ge
  exact ⟨x,(eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr hx)
    (hb.right.le.trans (finrank_span_singleton hn).ge)).symm⟩

theorem impossible : False := by
  obtain ⟨t,ht⟩ := line h.rowX.toShort
  obtain ⟨u,hu⟩ := line h.rowY.toShort
  have hb := two_left ht hu h.rowB.toShort
    (h.short_rows h.rowB.toShort h.rowX.toShort (h.switchQ.first_apart h.rowB h.rowX))
    (h.short_rows h.rowB.toShort h.rowY.toShort (h.flipQ.switchQ.first_apart h.rowB h.rowY)) h.force_B
  have hc := two_left ht hu h.rowC.toShort
    (h.short_rows h.rowC.toShort h.rowX.toShort (h.switchQ.first_apart h.rowC h.rowX))
    (h.short_rows h.rowC.toShort h.rowY.toShort (h.flipQ.switchQ.first_apart h.rowC h.rowY)) h.force_C
  have ha := two_left ht hu h.rowA.toShort
    (h.short_rows h.rowA.toShort h.rowX.toShort (h.others_apart h.rowA h.rowX))
    (h.short_rows h.rowA.toShort h.rowY.toShort (h.flipQ.others_apart h.rowA h.rowY)) h.force_A
  have := h.short_rows h.rowB.toShort h.rowC.toShort h.bc
  have := h.short_rows h.rowB.toShort h.rowA.toShort (h.first_apart h.rowB h.rowA)
  have := h.short_rows h.rowC.toShort h.rowA.toShort (h.first_apart h.rowC h.rowA)
  grind

end AxRig

namespace AxPack

variable (h : AxPack a b c Z₀ i P s u T d e f g)
include h

theorem four_exact (hd : d.ncard = 6) : (finrank F₃ (perp (hull b (u \ d))) + finrank F₃ (perp (hull b (u \ e))) + finrank F₃ (perp (hull b (u \ f))) + finrank F₃ (perp (hull b (u \ g)))) = 4 := by
  refine le_antisymm ?_ h.local_four
  by_contra! hh
  obtain ⟨he,hf,hg⟩ := h.five_locals hd hh
  obtain ⟨_,_,_,_,_,_,_,_,ht⟩ := (show (AxQuint a b c Z₀ i P s u T d e f g) from ⟨h,hd,he,hf,hg⟩).choose_trio
  obtain ⟨_,_,_,_,_,_,_,_,_,hu⟩ := ht.rig
  exact hu.impossible

theorem four_read (hd : d.ncard = 6) :
    (readWidth a (byCols P) d) = 4 ∧ 3 ≤ (readWidth a (byCols P) e) ∧ 3 ≤ (readWidth a (byCols P) f) ∧ 3 ≤ (readWidth a (byCols P) g) ∧ (readWidth a (byCols P) e) + (readWidth a (byCols P) f) + (readWidth a (byCols P) g) = 11 := by
  have hh := h.four_exact hd
  have := h.total
  have hv := (h.four_gaps hh.le).2.1
  have := h.roll.numbers
  have := h.roll.roll.numbers
  have := h.flip.numbers
  have := h.numbers
  omega

end AxPack

structure AxGap (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (d e f g : Set I) (ν : (Ax.parameters a c P T s)) : Prop
    extends (AxPack a b c Z₀ i P s u T d e f g) where
  full_d : (readWidth a (byCols P) d) = 4
  full_e : (readWidth a (byCols P) e) = 4
  full_f : (readWidth a (byCols P) f) = 4
  low : (readWidth a (byCols P) g) = 3
  live : ν ≠ 0
  off_g : Disjoint g (Function.support ν.val)

namespace AxPack

variable (h : (AxPack a b c Z₀ i P s u T d e f g))
include h

theorem gap_at (hd : d.ncard = 6) (hg : (readWidth a (byCols P) g) = 3) : ∃ ν, (AxGap a b c Z₀ i P s u T d e f g ν) := by
  have hh := h.four_gaps (h.four_exact hd).le
  have he := h.four_read hd
  have := h.last.visible_le
  have := h.second.order_four
  have := h.third.order_four
  obtain ⟨ν,hν,hv⟩ := h.last.visible_small (by omega)
  exact ⟨ν,h,he.1,by omega,by omega,hg,hν,hv⟩

theorem gap (hd : d.ncard = 6) : ∃ e f g ν, (AxGap a b c Z₀ i P s u T d e f g ν) := by
  have hh := h.four_read hd
  by_cases hg : (readWidth a (byCols P) g) = 3
  · exact ⟨_,_,_,h.gap_at hd hg⟩
  by_cases hf : (readWidth a (byCols P) f) = 3
  · exact ⟨_,_,_,h.flip.gap_at hd hf⟩
  exact ⟨_,_,_,h.switch.flip.gap_at hd (by omega)⟩

end AxPack

namespace AxGap

open Ax

variable {ν μ : (Ax.parameters a c P T s)} (h : (AxGap a b c Z₀ i P s u T d e f g ν))
include h

theorem swapG : AxGap a b c Z₀ i P s u T e d f g ν :=
  ⟨h.swap,h.full_e,h.full_d,h.full_f,h.low,h.live,h.off_g⟩

theorem flipG : AxGap a b c Z₀ i P s u T d f e g ν :=
  ⟨h.switch,h.full_d,h.full_f,h.full_e,h.low,h.live,h.off_g⟩

theorem turnG : AxGap a b c Z₀ i P s u T e f d g ν := h.swapG.flipG

theorem total_four : (finrank F₃ (perp (hull b (u \ d))) + finrank F₃ (perp (hull b (u \ e))) + finrank F₃ (perp (hull b (u \ f))) + finrank F₃ (perp (hull b (u \ g)))) = 4 := by
  have hh := h.total
  have hd := h.first.cut_dim (Set.Subset.refl _)
  have he := h.second.cut_dim (Set.Subset.refl _)
  have hf := h.third.cut_dim (Set.Subset.refl _)
  have hg := h.last.cut_dim (Set.Subset.refl _)
  rw [h.full_d] at hd
  rw [h.full_e] at he
  rw [h.full_f] at hf
  rw [h.low] at hg
  omega

theorem seven : (finrank F₃ (Ax.dep b c ⊤ T s)) = 7 := (h.four_gaps h.total_four.le).1

theorem g_core : (leftDirs (perp (hull b (u \ g)))) ≤ (normal (rightDirs h.charts)) := (h.four_gaps h.total_four.le).2.2.2 h.low.le

theorem no_zero {F : (Ax.parameters a c P T s) →ₗ[F₃] V F₃} (hf : F ∈ h.coefficients) (ht : F ν = 0) : F = 0 :=
  h.singular_hit h.seven.le h.low.ge h.live h.off_g hf ht

theorem char_zero (hz : Z ∈ T) (hp : (h.chart Z ν) *ᵥ p = 0) : p ∈ ((Ax.col (h.chart Z)).ker) :=
  h.no_zero (h.col_le hz (show (Ax.col (h.chart Z)) p ∈ ((Ax.col (h.chart Z)).range) from ⟨_,rfl⟩)) hp

theorem char_rank (hz : Z ∈ T) : (h.chart Z ν).rank = (finrank F₃ (Ax.col (h.chart Z)).range) := by
  have he : (h.chart Z ν).mulVecLin.ker = ((Ax.col (h.chart Z)).ker) := by
    refine le_antisymm (fun p hp => h.char_zero hz hp) ?_
    intro p hp
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hp) ν
  have hh := (h.chart Z ν).mulVecLin.finrank_range_add_finrank_ker
  have hu := (Ax.col (h.chart Z)).finrank_range_add_finrank_ker
  rw [he] at hh
  exact Nat.add_right_cancel (hh.trans hu.symm)

theorem input_pair : d.ncard + e.ncard ≤ finrank F₃ (Ax.input b (d ∪ e)).range + 3 := by
  obtain ⟨X,hx,_,hx',hn,Y,hy,hy'⟩ := h.third.covered
  rw [mask_seen] at hx'
  have hu : g ⊆ seen c X := fun j hj =>
    (hx'.ge ⟨h.last.small hj,Set.disjoint_right.mp h.part.vw hj⟩).2
  have hh := rank_pair a c (byCols P) (Set.subset_union_left (t := g)) hy hy' hx
    Set.subset_union_right hu hn
  rw [h.full_f,h.low] at hh
  have hv := Ax.dep_dim a c P T (f ∪ g)
  rw [← h.input_dim (Set.union_subset h.third.out h.last.out),h.off_last,
    Set.ncard_union_eq h.part.vw] at hv
  have hk : (Ax.input b (d ∪ e)).ker ≤ perp (hull b (d ∪ e)) := by
    refine fun B hB => mem_perp_hull.mpr fun j hj => ?_
    rw [← input_on b B hj,LinearMap.mem_ker.mp hB];rfl
  have := finrank_mono hk
  have ht := (Ax.input b (d ∪ e)).finrank_range_add_finrank_ker
  rw [show finrank F₃ (M F₃) = 9 by unfold M;rw [finrank_matrix,finrank_self];decide] at ht
  have := h.total
  omega

theorem piece (B : M F₃) : (Ax.moment (Ax.parameters a c P T s)) ((Ax.input b d) B) = (Ax.moment (Ax.parameters a c P T s)) ((Ax.input b s) B) := by
  have hv := actual_dep h.toAtAxis (show (Ax.input b s) B ∈ (Ax.input b s).range from ⟨B,rfl⟩)
  have he : (Ax.input b d) B = d.indicator ((Ax.input b s) B) := by
    funext j
    by_cases hj : j ∈ d
    · rw [input_on b B hj,Set.indicator_of_mem hj,input_on b B (h.first.out hj)]
    rw [Set.indicator_of_notMem hj]
    exact not_not.mp fun ht => hj (((input_scope b d B).le ht).1)
  rw [he,h.first.piece_of_input hv]

theorem piece_null (B : M F₃) : (Ax.moment (Ax.parameters a c P T s)) ((Ax.input b s) B) ν = 0 := by
  have hv := actual_dep h.toAtAxis (show (Ax.input b s) B ∈ (Ax.input b s).range from ⟨B,rfl⟩)
  rw [← h.last.piece_of_input hv,moment_apply]
  refine sum_eq_zero fun j _ => ?_
  by_cases hj : j ∈ g
  · rw [show ν.val j = 0 from not_not.mp (Set.disjoint_left.mp h.off_g hj),mul_zero]
  rw [Set.indicator_of_notMem hj,zero_mul]

theorem full_omit (hz : Z ∈ T) (hn : Z ≠ 0) (hd : d = u \ seen (maskList c s) Z) :
    (h.chart Z).range = omitOn a (byCols P) d := by
  refine eq_of_le_of_finrank_le (h.first.chart_sub hz hd) ?_
  have ht := read_sum a (byCols P) d
  rw [h.full_d,h.six] at ht
  rw [h.chart_two hz hn]
  unfold omitOn
  omega

theorem moment_clear (hd : Disjoint (Function.support μ.val) d) : μ = 0 := by
  obtain ⟨Z,hz,hn,he⟩ := h.first.word
  obtain ⟨Y,hy,ha⟩ := pair_inside h.two.ge hz hn
  have hh : h.chart Y μ ∈ (h.chart Z).range := by
    rw [h.full_omit hz hn he]
    refine ⟨(h.chart_read hy μ).1,mem_perp_hull.mpr ?_⟩
    intro j hj
    rw [(h.chart_read hy μ).2,show μ.val j = 0 from not_not.mp
      (Set.disjoint_right.mp hd hj),mul_zero]
  have hw : (h.chart Z).range ⊓ (h.chart Y).range = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    have := finrank_sup_add_finrank_inf_eq (h.chart Z).range (h.chart Y).range
    rw [h.two_charts hz hy ha,h.independent,h.chart_two hz hn,h.chart_two hy ha.ne] at this
    omega
  have hu : h.chart Y μ ∈ (h.chart Z).range ⊓ (h.chart Y).range := ⟨hh,μ,rfl⟩
  rw [hw,mem_bot] at hu
  exact h.chart_inj hy ha.ne (hu.trans (map_zero _).symm)

end AxGap

namespace Ax

variable {v w : I → F₃}

def vanish (J : Space F₃ I) (ν : J) (d : Set I) :=
  ((Ax.pad d).range) ⊓ ((moment J).flip ν).ker

def aligned (J : Space F₃ I) (ν : J) (d e : Set I) : Submodule F₃ ((I → F₃) × (I → F₃)) :=
  (vanish J ν d).prod ((Ax.pad e).range) ⊓ ((moment J).comp (LinearMap.fst F₃ (I → F₃) (I → F₃)) - (moment J).comp (LinearMap.snd F₃ (I → F₃) (I → F₃))).ker

theorem aligned_iff {J : Space F₃ I} {ν : J} :
    (v,w) ∈ aligned J ν d e ↔ Function.support v ⊆ d ∧ Function.support w ⊆ e ∧
      moment J v ν = 0 ∧ moment J v = moment J w := by
  change ((v ∈ ((Ax.pad d).range) ∧ (moment J v ν = 0)) ∧ w ∈ ((Ax.pad e).range)) ∧ (moment J v - moment J w = 0) ↔ _
  rw [padded,padded,sub_eq_zero]
  tauto

theorem pad_count (t : Set I) : finrank F₃ ((Ax.pad t).range) = t.ncard := by
  rw [LinearMap.finrank_range_of_inj (pad_inj t),finrank_pi,Set.fintypeCard_eq_ncard]

end Ax

namespace AxGap

open Ax

variable {ν μ : (Ax.parameters a c P T s)} (h : (AxGap a b c Z₀ i P s u T d e f g ν))
include h

theorem moment_two : finrank F₃ (Ax.momentSpan (Ax.parameters a c P T s) d) = 2 := by
  have hh : (Ax.momentSpan (Ax.parameters a c P T s) d).dualCoannihilator = ⊥ :=
    eq_bot_iff.mpr fun _ hμ => h.moment_clear (missing hμ)
  have he := Subspace.finrank_add_finrank_dualCoannihilator_eq (Ax.momentSpan (Ax.parameters a c P T s) d)
  rwa [hh,finrank_bot,add_zero,h.two_j] at he

theorem vanish_bound : finrank F₃ (Ax.vanish (Ax.parameters a c P T s) ν d) + 1 ≤ d.ncard := by
  have he : (Ax.vanish (Ax.parameters a c P T s) ν d) < ((Ax.pad d).range) := by
    refine lt_of_le_of_ne inf_le_left fun hh => h.live (h.moment_clear (missing ?_))
    refine (Submodule.mem_dualCoannihilator ν).mpr ?_
    rintro _ ⟨v,hv,rfl⟩
    exact (show v ∈ (Ax.vanish (Ax.parameters a c P T s) ν d) from hh.ge hv).2
  have hh := Submodule.finrank_lt_finrank_of_lt he
  rw [pad_count] at hh
  exact hh

theorem aligned_bound : finrank F₃ (Ax.aligned (Ax.parameters a c P T s) ν d e) + 3 ≤ d.ncard + e.ncard := by
  have hh : (Ax.aligned (Ax.parameters a c P T s) ν d e).map (LinearMap.fst F₃ (I → F₃) (I → F₃)) ≤ (Ax.vanish (Ax.parameters a c P T s) ν d) := by
    rintro _ ⟨v,hv,rfl⟩
    exact hv.1.1
  have he : ((Ax.aligned (Ax.parameters a c P T s) ν d e) ⊓ (LinearMap.fst F₃ (I → F₃) (I → F₃)).ker : Submodule F₃ ((I → F₃) × (I → F₃))) ≤
      (⊥ : Space F₃ I).prod (((Ax.pad e).range ⊓ (Ax.moment (Ax.parameters a c P T s)).ker : Space F₃ I)) := by
    rintro ⟨v,w⟩ ⟨hv,hw⟩
    change v = 0 at hw
    obtain ⟨_,hs,_,h₁⟩ := aligned_iff.mp hv
    rw [hw,map_zero] at h₁
    exact ⟨hw,padded.mpr hs,h₁.symm⟩
  have hv := finrank_mono he
  rw [(Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod,finrank_bot,zero_add] at hv
  have hu := dim_map (LinearMap.fst F₃ (I → F₃) (I → F₃)) (Ax.aligned (Ax.parameters a c P T s) ν d e)
  have ht := dim_moment (Ax.parameters a c P T s) e
  rw [h.swapG.moment_two] at ht
  have := finrank_mono hh
  have := h.vanish_bound
  omega

theorem aligned_range : (((Ax.input b d).prod (Ax.input b e))).range = (Ax.aligned (Ax.parameters a c P T s) ν d e) := by
  apply eq_of_le_of_finrank_le
  · rintro _ ⟨B,rfl⟩
    refine aligned_iff.mpr ⟨?_,?_,?_,(h.piece B).trans (h.swapG.piece B).symm⟩
    · rw [input_scope]; exact Set.inter_subset_left
    · rw [input_scope]; exact Set.inter_subset_left
    rw [h.piece,h.piece_null]
  have hh : (((Ax.input b d).prod (Ax.input b e))).ker ≤ (Ax.input b (d ∪ e)).ker := by
    intro B hB
    change ((Ax.input b d) B,(Ax.input b e) B) = 0 at hB
    apply LinearMap.mem_ker.mpr
    funext j
    by_contra ht
    have hj := ((input_scope b (d ∪ e) B).le ht)
    rcases hj.1 with hh|hh
    · exact ((input_scope b d B).ge ⟨hh,hj.2⟩)
        (congrFun (congrArg Prod.fst hB) j)
    exact ((input_scope b e B).ge ⟨hh,hj.2⟩)
      (congrFun (congrArg Prod.snd hB) j)
  have := finrank_mono hh
  have := (((Ax.input b d).prod (Ax.input b e))).finrank_range_add_finrank_ker
  have := (Ax.input b (d ∪ e)).finrank_range_add_finrank_ker
  have := h.input_pair
  have := h.aligned_bound
  omega

theorem pair_lift {v w : I → F₃} (hv : Function.support v ⊆ d)
    (hw : Function.support w ⊆ e) (hν : (Ax.moment (Ax.parameters a c P T s)) v ν = 0)
    (hm : (Ax.moment (Ax.parameters a c P T s)) v = (Ax.moment (Ax.parameters a c P T s)) w) : ∃ B, (Ax.input b d) B = v ∧ (Ax.input b e) B = w := by
  obtain ⟨B,hB⟩ := h.aligned_range.ge (aligned_iff.mpr ⟨hv,hw,hν,hm⟩)
  exact ⟨B,congrArg Prod.fst hB,congrArg Prod.snd hB⟩

end AxGap

structure AxBand (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (d e f g : Set I) (ν : (Ax.parameters a c P T s)) (Z : M F₃) : Prop
    extends (AxGap a b c Z₀ i P s u T d e f g ν) where
  memZ : Z ∈ T
  nz : Z ≠ 0
  cut : f = ((u \ seen (maskList c s) Z))

namespace AxBand

open Ax

section

variable {ν : (Ax.parameters a c P T s)} (h : (AxBand a b c Z₀ i P s u T d e f g ν Z))
include h

theorem swapB : AxBand a b c Z₀ i P s u T e d f g ν Z := ⟨h.swapG,h.memZ,h.nz,h.cut⟩
theorem cover : d ⊆ seen c Z := (h.switch.seen_rest h.cut).1
theorem chart_mem : (h.chart Z ν) ∈ byCols P := (h.chart_read h.memZ ν).1
theorem chart_live : (h.chart Z ν) ≠ 0 :=
  fun he => h.live (h.chart_inj h.memZ h.nz (he.trans (map_zero _).symm))

theorem active_pair : seen a (h.chart Z ν) = ((d ∩ Function.support ν.val) ∪ (e ∩ Function.support ν.val)) := by
  rw [h.third.cut_seen h.memZ h.cut]
  have hs : (Function.support ν.val) ⊆ u := (show (Function.support ν.val) ⊆ s from ν.property.1).trans h.all.ge
  have := h.off_g
  have := h.part.sv
  have := h.part.tv
  have := h.part.cover
  grind

theorem weight_pair : wt a (h.chart Z ν) = ((d ∩ Function.support ν.val).ncard) + ((e ∩ Function.support ν.val).ncard) := by
  rw [wt,h.active_pair,Set.ncard_union_eq (h.part.st.mono Set.inter_subset_left Set.inter_subset_left)]

end

variable {ν μ : (Ax.parameters a c P T s)} (h : (AxBand a b c Z₀ i P s u T d e f g ν Z))
include h

variable {v w : I → F₃}

theorem combined (B : M F₃) :
    (h.chart Z ν) * B = (Ax.response a c (h.chart Z ν)) ((Ax.input b d) B) + (Ax.response a c (h.chart Z ν)) ((Ax.input b e) B) := by
  rw [← map_add,h.formula.output]
  refine sum_congr rfl fun j _ => ?_
  change (trace (a j * (h.chart Z ν)) * trace (b j * B)) • c j =
    (trace (a j * (h.chart Z ν)) * ((Ax.input b d) B + (Ax.input b e) B) j) • c j
  rw [Pi.add_apply]
  have off {t : Set I} (ht : j ∉ t) : input b t B j = 0 :=
    not_not.mp fun ht' => ht (((input_scope b t B).le ht').1)
  by_cases hj : j ∈ d
  · rw [input_on b B hj,off (Set.disjoint_left.mp h.part.st hj),add_zero]
  by_cases hk : j ∈ e
  · rw [input_on b B hk,off hj,zero_add]
  have hu : trace (a j * (h.chart Z ν)) = 0 := not_not.mp fun ht =>
    ((h.active_pair.le ht).elim (fun h => hj h.1) (fun h => hk h.1))
  rw [hu,zero_mul,zero_mul]

theorem pair_cols (hv : Function.support v ⊆ d)
    (hw : Function.support w ⊆ e) (hν : (Ax.moment (Ax.parameters a c P T s)) v ν = 0)
    (hm : (Ax.moment (Ax.parameters a c P T s)) v = (Ax.moment (Ax.parameters a c P T s)) w) : (Ax.response a c (h.chart Z ν) v) + (Ax.response a c (h.chart Z ν) w) ∈ byCols (cPart (h.chart Z ν)) := by
  obtain ⟨B,hB,hB'⟩ := h.pair_lift hv hw hν hm
  rw [← hB,← hB',← h.combined]
  exact cols_sends le_rfl (cPart_le.mp le_rfl) _

theorem null_cols (hv : Function.support v ⊆ d) (hm : (Ax.moment (Ax.parameters a c P T s)) v = 0) : (Ax.response a c (h.chart Z ν) v) ∈ byCols (cPart (h.chart Z ν)) := by
  have hh := h.pair_cols (w := 0) hv (by simp) (by rw [hm];rfl) (by rw [hm,map_zero])
  rwa [map_zero,add_zero] at hh

end AxBand

namespace AxGap

open Ax

variable {ν μ : (Ax.parameters a c P T s)} (h : (AxGap a b c Z₀ i P s u T d e f g ν))
include h

theorem moment_full (ρ : Dual F₃ (Ax.parameters a c P T s)) :
    ∃ v, Function.support v ⊆ d ∧ (Ax.moment (Ax.parameters a c P T s)) v = ρ := by
  have he : (Ax.momentSpan (Ax.parameters a c P T s) d) = ⊤ := by
    refine eq_of_le_of_finrank_le le_top ?_
    rw [h.moment_two,finrank_top,Subspace.dual_finrank_eq,h.two_j]
  exact mem_moment.mp (he.ge Submodule.mem_top)

theorem no_core_col (hd : d = ((u \ seen (maskList c s) Z))) (hz : Z ∈ T) (hz' : Z ≠ 0)
    (hp : p ∈ (leftDirs (perp (hull b (u \ e))))) (hn : p ∉ (normal (rightDirs h.charts))) : (Ax.col (h.chart Z)) p ≠ 0 := by
  obtain ⟨Y,hy,_,he⟩ := h.second.word
  intro hh
  apply hn
  rw [← h.core_pair hz hy (h.groups_apart hz' hd he)]
  exact ⟨hh,h.second.col_zero hy he hp⟩

end AxGap

namespace AxBand

open Ax

variable {ν μ : (Ax.parameters a c P T s)} (h : (AxBand a b c Z₀ i P s u T d e f g ν Z))
include h

variable {v : I → F₃}

theorem chart_response (hv : Function.support v ⊆ d) (μ : (Ax.parameters a c P T s)) :
    trace (response a c (h.chart Z μ) v * Z) = (Ax.moment (Ax.parameters a c P T s)) v μ := by
  change trace ((∑ j, (trace (a j * h.chart Z μ) * v j) • c j) * Z) = _
  rw [Matrix.sum_mul,trace_sum,moment_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc,trace_smul,(h.chart_read h.memZ μ).2,smul_eq_mul]
  by_cases hn : v j = 0
  · simp [hn]
  have := Scalar.square (h.cover (hv hn))
  linear_combination μ.val j * v j * this

theorem row_moment (hf : (h.physical f)) (hb : (Ax.SiteRow b s u d B)) (hn : ¬ cPart B ≤ (normal (rightDirs h.charts)))
    (ρ : Dual F₃ (Ax.parameters a c P T s)) (hr : ρ ν = 0) :
    ∃ v, Function.support v ⊆ d ∧ (Ax.moment (Ax.parameters a c P T s)) v = ρ ∧ (Ax.response a c (h.chart Z ν) v) ∈ byRows (rPart B) := by
  obtain ⟨p,hp,hp'⟩ := Set.not_subset.mp (show ¬ (cPart B : Set (V F₃)) ⊆ ↑(normal (rightDirs h.charts)) from hn)
  have he := h.turnG.turnG.no_core_col h.cut h.memZ h.nz
    (cPart_le.mpr ((left_min.mp le_rfl) hb.loc) hp) hp'
  have hu := h.chart_one h.memZ h.nz (hf h.memZ h.nz h.cut)
    (show (Ax.col (h.chart Z)) p ∈ ((Ax.col (h.chart Z)).range) from ⟨p,rfl⟩) he
  obtain ⟨φ,hφ⟩ := LinearMap.dualMap_surjective_of_injective hu ρ
  obtain ⟨r,rfl⟩ := dotDual.surjective φ
  obtain ⟨v,hv⟩ := h.first.triple_make hb hp h.cover r
  have hs := hv.1.trans (h.first.on_group hb.loc)
  have ho : r ⬝ᵥ ((h.chart Z ν) *ᵥ p) = 0 := (DFunLike.congr_fun hφ ν).trans hr
  refine ⟨v,hs,?_,h.first.fiber_dir hb h.memZ h.cover hv h.chart_mem ho⟩
  apply LinearMap.ext
  intro μ
  rw [← h.chart_response hs,hv.2 _ (h.chart_read h.memZ μ).1]
  exact DFunLike.congr_fun hφ μ

end AxBand

namespace Ax

variable {v w : I → F₃}

omit [Fintype I] in
theorem cols_from_pair (hp : finrank F₃ P = 1) (hq : finrank F₃ Q = 1)
    (hn : P ≠ Q) (hx : X ∈ byCols L ⊔ byRows P) (hy : X ∈ byCols L ⊔ byRows Q) :
    X ∈ byCols L := by
  have he {R : Lines F₃} (hr : X ∈ byCols L ⊔ byRows R) (y : V F₃) (hy : y ∈ normal L) :
      Xᵀ *ᵥ y ∈ R := by
    obtain ⟨A,hA,B,hB,he⟩ := mem_sup.mp hr
    have hh : Aᵀ *ᵥ y = 0 := funext fun l =>
      (dotProduct_comm _ _).trans (normal_mem.mp hy _ (mem_rows.mp (flip_rows.mpr hA) l))
    rw [← he,transpose_add,add_mulVec,hh,zero_add]
    exact column_value (flip_cols.mpr hB) _
  apply flip_rows.mp
  rw [← normal_normal L]
  apply mem_rows.mpr
  intro l
  refine normal_mem.mpr fun y hy => ?_
  have h₀ : Xᵀ *ᵥ y = 0 := by
    by_contra ht
    have hm := finrank_span_singleton (K := F₃) ht
    exact hn ((eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr (he hx y hy))
      (hp.le.trans hm.ge)).symm.trans
      (eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr (he (R := Q) ‹X ∈ byCols L ⊔ byRows Q› y hy))
        (hq.le.trans hm.ge)))
  exact congrFun h₀ l

end Ax

namespace AxBand

open Ax

variable {ν μ : (Ax.parameters a c P T s)} (h : (AxBand a b c Z₀ i P s u T d e f g ν Z))
include h

def slim : Prop :=
  ∀ ⦃v : I → F₃⦄, Function.support v ⊆ d → (Ax.moment (Ax.parameters a c P T s)) v ν = 0 → (Ax.response a c (h.chart Z ν) v) ∈ byCols (cPart (h.chart Z ν))

section

variable {v : I → F₃}

theorem slim_swap (hs : h.slim) : h.swapB.slim := by
  intro v hv hν
  obtain ⟨w,hw,he⟩ := h.moment_full ((Ax.moment (Ax.parameters a c P T s)) v)
  have hh := h.swapB.pair_cols hv hw hν he.symm
  have ht := hs hw (by rw [he];exact hν)
  have := sub_mem hh ht
  rwa [add_sub_cancel_right] at this

theorem row_left (hf : (h.physical f)) (hb : (Ax.SiteRow b s u d B)) (hn : ¬ cPart B ≤ (normal (rightDirs h.charts)))
    (hv : Function.support v ⊆ d) (hν : (Ax.moment (Ax.parameters a c P T s)) v ν = 0) : (Ax.response a c (h.chart Z ν) v) ∈ byCols (cPart (h.chart Z ν)) ⊔ byRows (rPart B) := by
  obtain ⟨w,hw,he,hr⟩ := h.row_moment hf hb hn _ hν
  have ht := h.null_cols (v := v-w)
    (fun j hj => by_contra fun hh => hj (by rw [Pi.sub_apply,
      show v j = 0 from not_not.mp fun ht => hh (hv ht),
      show w j = 0 from not_not.mp fun ht => hh (hw ht),sub_zero]))
    (by rw [map_sub,he,sub_self])
  rw [map_sub] at ht
  exact mem_sup.mpr ⟨_,ht,_,hr,sub_add_cancel _ _⟩

theorem row_right (hf : (h.physical f)) (hb : Ax.SiteRow b s u e B) (hn : ¬ cPart B ≤ (normal (rightDirs h.charts)))
    (hv : Function.support v ⊆ d) (hν : (Ax.moment (Ax.parameters a c P T s)) v ν = 0) : (Ax.response a c (h.chart Z ν) v) ∈ byCols (cPart (h.chart Z ν)) ⊔ byRows (rPart B) := by
  obtain ⟨w,hw,he,hr⟩ := h.swapB.row_moment hf hb hn _ hν
  exact mem_sup.mpr ⟨_,h.pair_cols hv hw hν he.symm,_,
    neg_mem hr,by rw [← sub_eq_add_neg,add_sub_cancel_right]⟩

end

theorem two_left (hf : (h.physical f)) (hb : (Ax.SiteRow b s u d B)) (hc : (Ax.SiteRow b s u d C)) (ha : Apart F₃ B C)
    (hn : ¬ cPart B ≤ (normal (rightDirs h.charts))) (hm : ¬ cPart C ≤ (normal (rightDirs h.charts))) : h.slim :=
  fun _ hv hν => cols_from_pair hb.right hc.right (h.short_rows hb.toShort hc.toShort ha)
    (h.row_left hf hb hn hv hν) (h.row_left hf hc hm hv hν)

theorem one_each (hf : (h.physical f)) (hb : (Ax.SiteRow b s u d B)) (hc : Ax.SiteRow b s u e C)
    (hn : ¬ cPart B ≤ (normal (rightDirs h.charts))) (hm : ¬ cPart C ≤ (normal (rightDirs h.charts))) : h.slim :=
  fun _ hv hν => cols_from_pair hb.right hc.right
    (h.short_rows hb.toShort hc.toShort (h.cross_apart hb.loc hc.loc hb.ne hc.ne))
    (h.row_left hf hb hn hv hν) (h.row_right hf hc hm hv hν)

theorem bad_six (hf : (h.physical f)) (hd : d.ncard = 6) (hs : ¬ h.slim) :
    ∃ B, (Ax.SiteRow b s u d B) ∧ cPart B ≤ (normal (rightDirs h.charts)) := by
  obtain ⟨B,hB,C,hC,hb,hc,ha⟩ := h.first.split_six hd
  have hb' : (Ax.SiteRow b s u d B) := ⟨h.first.dyad_short hB hb,hB⟩
  have hc' : (Ax.SiteRow b s u d C) := ⟨h.first.dyad_short hC hc,hC⟩
  by_cases hn : cPart B ≤ (normal (rightDirs h.charts))
  · exact ⟨B,hb',hn⟩
  exact ⟨C,hc',by_contra fun hm => hs (h.two_left hf hb' hc' ha hn hm)⟩

theorem one_rank (hf : (h.physical f)) : (h.chart Z ν).rank = 1 := by
  rw [h.char_rank h.memZ]
  exact le_antisymm (hf h.memZ h.nz h.cut) (h.coeff_size h.memZ h.nz).1

omit h in
theorem point (hj : j ∈ (d ∩ Function.support ν.val)) : Function.support (Pi.single j (ν.val j)) ⊆ d ∧ (Ax.moment (Ax.parameters a c P T s)) (Pi.single j (ν.val j)) ν = 1 := by
  refine ⟨?_,?_⟩
  · intro l hl
    by_cases hlj : l = j
    · exact hlj ▸ hj.1
    exact (hl (Pi.single_eq_of_ne hlj _)).elim
  rw [moment_apply,sum_eq_single j]
  · rw [Pi.single_eq_same,Scalar.square hj.2]
  · intro l _ hl;rw [Pi.single_eq_of_ne hl,zero_mul]
  simp

theorem slim_diff (hs : h.slim) (hj : j ∈ (d ∩ Function.support ν.val)) (hk : k ∈ (d ∩ Function.support ν.val)) :
    (trace (c j * Z) • c j) - (trace (c k * Z) • c k) ∈ (byCols (cPart (h.chart Z ν))) := by
  rw [← h.two_response (ν := ν) (μ := ν) h.memZ hj.2 hk.2 rfl rfl]
  apply hs
  · exact padded.mp (sub_mem (padded.mpr (point hj).1) (padded.mpr (point hk).1))
  rw [map_sub,LinearMap.sub_apply,(point hj).2,(point hk).2,sub_self]

theorem slim_width (hs : h.slim) (hk : k ∈ (d ∩ Function.support ν.val)) :
    hull c (d ∩ Function.support ν.val) ≤ (byCols (cPart (h.chart Z ν))) ⊔ F₃ ∙ c k := by
  apply hull_le.mpr
  intro j hj
  have he : (trace (c j * Z) • c j) ∈ (byCols (cPart (h.chart Z ν))) ⊔ F₃ ∙ c k :=
    mem_sup.mpr ⟨_,h.slim_diff hs hj hk,_,mem_span_singleton.mpr ⟨_,rfl⟩,sub_add_cancel _ _⟩
  have := smul_mem _ (trace (c j * Z)) he
  rwa [smul_smul,Scalar.square (h.cover hj.1),one_smul] at this

theorem first_on : (d ∩ Function.support ν.val).Nonempty := by
  by_contra ht
  exact h.live (h.moment_clear
    (Set.disjoint_left.mpr fun _ hj hk => ht ⟨_,hk,hj⟩))

theorem slim_bound (hf : (h.physical f)) (hs : h.slim) : width c (seen a (h.chart Z ν)) ≤ 5 := by
  obtain ⟨j,hj⟩ := h.first_on
  obtain ⟨k,hk⟩ := h.swapB.first_on
  have he : hull c (seen a (h.chart Z ν)) ≤ (byCols (cPart (h.chart Z ν))) ⊔ F₃ ∙ c j ⊔ F₃ ∙ c k := by
    rw [h.active_pair]
    apply hull_le.mpr
    rintro l (hl|hl)
    · exact mem_sup_left (h.slim_width hs hj (mem_hull c hl))
    exact (h.swapB.slim_width (h.slim_swap hs) hk).trans
      (sup_le (le_sup_left.trans le_sup_left) le_sup_right) (mem_hull c hl)
  have ht := (finrank_mono he).trans (dim_join _ _)
  have hu := dim_join (byCols (cPart (h.chart Z ν))) (F₃ ∙ c j)
  rw [finrank_span_singleton (h.formula.cycle.cycle.live22 h.length k)] at ht
  rw [finrank_span_singleton (h.formula.cycle.cycle.live22 h.length j),cols_dim,cPart_dim,
    h.one_rank hf] at hu
  unfold width
  omega

theorem slim_seven (hf : (h.physical f)) (hs : h.slim) : wt a (h.chart Z ν) = 7 := by
  have hw := h.caps.dyad_width h.formula h.length (h.one_rank hf)
  dsimp only at hw
  have ht := h.weights h.chart_mem h.chart_live
  have := h.slim_bound hf hs
  unfold wt at *
  omega

theorem hit_three (ht : wt a (h.chart Z ν) ≤ 8) : 3 ≤ ((d ∩ Function.support ν.val).ncard) := by
  obtain ⟨Y,hy,hn,he⟩ := h.second.word
  refine (h.short_hit h.chart_mem h.chart_live ht hy hn).trans (Set.ncard_mono ?_)
  rw [h.active_pair]
  intro j hj
  exact hj.1.resolve_right (fun hk => (h.seen_rest he).2 hk.1 hj.2)

theorem dense : T ⊓ perp (hull c (seen a (h.chart Z ν))) = ⊥ := by
  apply eq_bot_iff.mpr
  intro Y hy
  by_contra ht
  have hn : Y ≠ 0 := fun hh => ht hh
  obtain ⟨j,hj⟩ := h.first_on
  obtain ⟨k,hk⟩ := h.swapB.first_on
  have hm : j ∈ u \ seen (maskList c s) Y :=
    ⟨h.first.small hj.1,fun hs => ((mask_seen c s Y).le hs).2
      (mem_perp_hull.mp hy.2 _ (h.active_pair.ge (.inl hj)))⟩
  have hl : k ∈ u \ seen (maskList c s) Y :=
    ⟨h.second.small hk.1,fun hs => ((mask_seen c s Y).le hs).2
      (mem_perp_hull.mp hy.2 _ (h.active_pair.ge (.inr hk)))⟩
  have hg : AtGroup a b c Z₀ i P s u T (u \ seen (maskList c s) Y) := ⟨h.toAtAxis,Y,hy.1,hn,rfl⟩
  exact Set.disjoint_left.mp h.part.st hj.1
    ((h.second.same_group hg hk.1 hl).ge hm)

theorem inside (hw : wt a (h.chart Z ν) = 7) : ((hull c (seen a (h.chart Z ν)) ⊓ perp T : Family F₃)) ≤ (byCols (cPart (h.chart Z ν))) := by
  obtain ⟨_,hr⟩ := (h.weights h.chart_mem h.chart_live).resolve_right (by omega)
  have he := h.caps.dyad_width h.formula h.length hr
  dsimp only at he
  unfold wt at hw
  have h₅ : finrank F₃ (hull c (seen a (h.chart Z ν))) = 5 := by unfold width at he;omega
  have hu : (byCols (cPart (h.chart Z ν))) ≤ ((hull c (seen a (h.chart Z ν)) ⊓ perp T : Family F₃)) := by
    refine le_inf (h.formula.gives (Set.Subset.refl _)).left_space ?_
    intro Y hy
    exact mem_perp.mpr fun U hU => mem_perp'.mp (h.annihilator hU) _
      (cPart_le.mp ((cPart_le.mpr hy).trans (cPart_le.mpr h.chart_mem)))
  apply (eq_of_le_of_finrank_le hu ?_).ge
  rw [cols_dim,cPart_dim,hr]
  have hl : T ⊔ perp (hull c (seen a (h.chart Z ν))) ≤ perp ((hull c (seen a (h.chart Z ν)) ⊓ perp T : Family F₃)) := by
    refine sup_le ?_ ?_
    · exact fun Y hy => mem_perp.mpr fun _ hy' => mem_perp'.mp hy'.2 _ hy
    exact fun Y hy => mem_perp.mpr fun _ hy' => mem_perp.mp hy _ hy'.1
  have := finrank_mono hl
  have ht := finrank_sup_add_finrank_inf_eq T (perp (hull c (seen a (h.chart Z ν))))
  rw [h.dense,finrank_bot,h.two] at ht
  have := perp_dim (hull c (seen a (h.chart Z ν)))
  have := perp_dim ((hull c (seen a (h.chart Z ν)) ⊓ perp T : Family F₃))
  omega

section

variable {v : I → F₃}

theorem in_hull (v : I → F₃) : (Ax.response a c (h.chart Z ν) v) ∈ (hull c (seen a (h.chart Z ν))) := by
  change (∑ j, (trace (a j * (h.chart Z ν)) * v j) • c j) ∈ _
  refine Submodule.sum_mem _ (fun j _ => ?_)
  by_cases hj : j ∈ (seen a (h.chart Z ν))
  · exact smul_mem _ _ (mem_hull c hj)
  rw [show trace (a j * (h.chart Z ν)) = 0 from not_not.mp hj,zero_mul,zero_smul]
  exact zero_mem _

theorem in_p (hv : Function.support v ⊆ d) (hν : (Ax.moment (Ax.parameters a c P T s)) v ν = 0) : (Ax.response a c (h.chart Z ν) v) ∈ perp T := by
  apply mem_perp.mpr
  intro Y hy
  obtain ⟨α,hα⟩ := h.first.slope h.memZ hy h.cover
  rw [response_ratio hv hα,h.chart_response hv,hν,mul_zero]

theorem seven_slim (hw : wt a (h.chart Z ν) = 7) : h.slim :=
  fun _ hv hν => h.inside hw ⟨h.in_hull _,h.in_p hv hν⟩

theorem nine_pair (hs : ¬ h.slim) : 9 ≤ ((d ∩ Function.support ν.val).ncard) + ((e ∩ Function.support ν.val).ncard) := by
  rw [← h.weight_pair]
  exact (h.weights h.chart_mem h.chart_live).resolve_left (fun hh => hs (h.seven_slim hh.1))

end

theorem c_distinct (hw : wt a (h.chart Z ν) = 7)
    (hj : j ∈ (d ∩ Function.support ν.val)) (hk : k ∈ (d ∩ Function.support ν.val)) (hn : j ≠ k) : Apart F₃ (c k) (c j) := by
  obtain ⟨_,hr⟩ := (h.weights h.chart_mem h.chart_live).resolve_right (by omega)
  have he' : trace (a k * (h.chart Z ν)) ≠ 0 := h.active_pair.ge (.inl hk)
  refine ⟨h.formula.cycle.cycle.live22 h.length k,?_⟩
  intro hh
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hh
  let v := trace (flipList a j * (h.chart Z ν)ᵀ) / trace (flipList a k * (h.chart Z ν)ᵀ)
  let a' := fun l => if l = j then flipList a j - v • flipList a k else flipList a l
  have ha : seen a' (h.chart Z ν)ᵀ = (seen a (h.chart Z ν)) \ {j} := by
    rw [← seen_transpose a (h.chart Z ν)]
    ext l
    by_cases hlj : l = j
    · simp [seen,a',v,hlj,Matrix.sub_mul,div_mul_cancel₀ _ he']
    simp [seen,a',hlj]
  have hc : flipList c j = d • flipList c k := by
    unfold flipList
    rw [← hd,transpose_smul]
  have hv := h.caps.dyad_width (h.formula.flip.pair_move hn hc v) h.length
    ((rank_transpose _).trans hr)
  dsimp only at hv
  have hw' : (seen a' (h.chart Z ν)ᵀ).ncard = 6 := by
    rw [ha,Set.ncard_sdiff_singleton_of_mem (h.active_pair.ge (.inl hj))]
    unfold wt at hw
    omega
  unfold a' at hw'
  omega

theorem line_separate (k : (AxBand a b c Z₀ i P s u T d f e g ν Y)) (hf : (h.physical f)) (he : (h.physical e)) :
    (cPart (h.chart Z ν)) ⊓ (cPart (h.chart Y ν)) = ⊥ := by
  have ha := h.turnG.turnG.flipG.groups_apart h.nz h.cut k.cut
  have hh : ((Ax.col (h.chart Z)).range) ⊓ ((Ax.col (h.chart Y)).range) = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    have hu := finrank_sup_add_finrank_inf_eq ((Ax.col (h.chart Z)).range) ((Ax.col (h.chart Y)).range)
    rw [h.coeff_eq h.memZ k.memZ ha,h.two_coeff] at hu
    have := hf h.memZ h.nz h.cut
    have := he k.memZ k.nz k.cut
    omega
  apply eq_bot_iff.mpr
  rintro _ ⟨⟨p,rfl⟩,⟨q,hq⟩⟩
  have hu : (Ax.col (h.chart Y)) q - (Ax.col (h.chart Z)) p = 0 :=
    h.no_zero (sub_mem (h.col_le k.memZ (show (Ax.col (h.chart Y)) q ∈ ((Ax.col (h.chart Y)).range) from ⟨q,rfl⟩))
      (h.col_le h.memZ (show (Ax.col (h.chart Z)) p ∈ ((Ax.col (h.chart Z)).range) from ⟨p,rfl⟩)))
      (by rw [LinearMap.sub_apply];exact sub_eq_zero.mpr hq)
  have ht : (Ax.col (h.chart Z)) p ∈ ((Ax.col (h.chart Z)).range) ⊓ ((Ax.col (h.chart Y)).range) := ⟨⟨p,rfl⟩,⟨q,sub_eq_zero.mp hu⟩⟩
  rw [hh,mem_bot] at ht
  exact DFunLike.congr_fun ht ν

theorem clear (k : (AxBand a b c Z₀ i P s u T d f e g ν Y)) (hf : (h.physical f)) (he : (h.physical e))
    (hx : X ∈ (byCols (cPart (h.chart Z ν)))) (hy : X ∈ (byCols (cPart (h.chart Y ν)))) : X = 0 := by
  have hh := le_inf (cPart_le.mpr hx) (cPart_le.mpr hy)
  rw [h.line_separate k hf he] at hh
  exact funext fun l => funext fun j => congrFun
    (show (fun i => X i j) = 0 from hh (show _ ∈ cPart X from
      ⟨Pi.single j 1,by simp; rfl⟩)) l

section

variable {v : I → F₃}

theorem chart_scale (hy : Y ∈ T) (hv : Function.support v ⊆ d)
    {α : F₃} (ht : ∀ j ∈ d, trace (c j * Y) = α * trace (c j * Z)) :
    (Ax.response a c (h.chart Y ν) v) = α • (Ax.response a c (h.chart Z ν) v) := by
  change (∑ j, (trace (a j * (h.chart Y ν)) * v j) • c j) = α • ∑ j, (trace (a j * (h.chart Z ν)) * v j) • c j
  rw [Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hn : v j = 0
  · simp [hn]
  rw [(h.chart_read hy ν).2,(h.chart_read h.memZ ν).2,ht _ (hv hn),smul_smul]
  simp only [mul_assoc]

theorem clear_word (k : (AxBand a b c Z₀ i P s u T d f e g ν Y)) (hf : (h.physical f)) (he : (h.physical e)) (hv : Function.support v ⊆ d)
    (hx : (Ax.response a c (h.chart Z ν) v) ∈ (byCols (cPart (h.chart Z ν)))) (hy : (Ax.response a c (h.chart Y ν) v) ∈ (byCols (cPart (h.chart Y ν)))) : (Ax.response a c (h.chart Z ν) v) = 0 := by
  obtain ⟨α,hα⟩ := k.first.slope k.memZ h.memZ k.cover
  rw [k.chart_scale h.memZ hv hα] at hx ⊢
  exact h.clear k hf he hx (smul_mem _ _ hy)

theorem difference_ne (hw : wt a (h.chart Z ν) = 7) (hj : j ∈ (d ∩ Function.support ν.val)) (hk : k ∈ (d ∩ Function.support ν.val)) (hn : j ≠ k) :
    (Ax.response a c (h.chart Z ν)) ((Pi.single j (ν.val j)) - (Pi.single k (ν.val k))) ≠ 0 := by
  rw [h.two_response h.memZ hj.2 hk.2 rfl rfl]
  intro hh
  exact (h.c_distinct hw hj hk hn).2 (mem_span_singleton.mpr
    ⟨_,by rw [mul_smul,← sub_eq_zero.mp hh,smul_smul,Scalar.square (h.cover hj.1),one_smul]⟩)

end

theorem other_nine (H : (AxBand a b c Z₀ i P s u T d f e g ν Y)) (hf : (h.physical f)) (he : (h.physical e)) (hs : h.slim) :
    9 ≤ ((d ∩ Function.support ν.val).ncard) + ((f ∩ Function.support ν.val).ncard) := by
  apply H.nine_pair
  intro ht
  have hw := h.slim_seven hf hs
  have hh := h.hit_three (by omega)
  obtain ⟨t,hu,ht'⟩ := Set.exists_subset_card_eq (show 2 ≤ ((d ∩ Function.support ν.val).ncard) by omega)
  obtain ⟨j,k,hn,rfl⟩ := Set.ncard_eq_two.mp ht'
  have hj := hu (show j ∈ ({j,k} : Set I) by simp)
  have hk := hu (show k ∈ ({j,k} : Set I) by simp)
  have h₁ : Function.support ((Pi.single j (ν.val j)) - (Pi.single k (ν.val k))) ⊆ d :=
    padded.mp (sub_mem (padded.mpr (point hj).1) (padded.mpr (point hk).1))
  have h₂ : (Ax.moment (Ax.parameters a c P T s)) ((Pi.single j (ν.val j)) - (Pi.single k (ν.val k))) ν = 0 := by
    rw [map_sub,LinearMap.sub_apply,(point hj).2,(point hk).2,sub_self]
  exact h.difference_ne hw hj hk hn (h.clear_word H hf he h₁ (hs h₁ h₂) (ht h₁ h₂))

theorem cross_three (H : (AxBand a b c Z₀ i P s u T d f e g ν Y)) (hf : (h.physical f)) (he : (h.physical e)) (hs : h.slim) :
    ((d ∩ Function.support ν.val).ncard) ≤ 3 := by
  by_contra! hh
  obtain ⟨t,hu,ht⟩ := Set.exists_subset_card_eq (show 4 ≤ ((d ∩ Function.support ν.val).ncard) by omega)
  obtain ⟨j,k,μ,hj,hk,hn,ha,h₁,h₂⟩ := h.pair_ratio h.live ht (hu.trans Set.inter_subset_right)
  have h₃ : Function.support ((Pi.single j (ν.val j)) - (Pi.single k (ν.val k))) ⊆ d :=
    padded.mp (sub_mem (padded.mpr (point (hu hj)).1) (padded.mpr (point (hu hk)).1))
  have h₄ : (Ax.moment (Ax.parameters a c P T s)) ((Pi.single j (ν.val j)) - (Pi.single k (ν.val k))) = 0 := by
    have hν : (Ax.moment (Ax.parameters a c P T s)) ((Pi.single j (ν.val j)) - (Pi.single k (ν.val k))) ν = 0 := by
      rw [map_sub,LinearMap.sub_apply,(point (hu hj)).2,(point (hu hk)).2,sub_self]
    have hμ : (Ax.moment (Ax.parameters a c P T s)) ((Pi.single j (ν.val j)) - (Pi.single k (ν.val k))) μ = 0 := by
      rw [map_sub,LinearMap.sub_apply,moment_apply,moment_apply]
      simp [Pi.single_apply,ite_mul,h₁,h₂,Scalar.square (hu hj).2,Scalar.square (hu hk).2]
    apply LinearMap.ext
    intro η
    obtain ⟨r,t,rfl⟩ := ha.expand (A := ⊤) (by rw [finrank_top,h.two_j])
      Submodule.mem_top Submodule.mem_top (show η ∈ _ from Submodule.mem_top)
    rw [map_add,map_smul,map_smul,hν,hμ,smul_zero,smul_zero,add_zero];rfl
  exact h.difference_ne (h.slim_seven hf hs) (hu hj) (hu hk) hn
    (h.clear_word H hf he h₃ (h.null_cols h₃ h₄) (H.null_cols h₃ h₄))

theorem core_cover (hp : p ∈ (normal (rightDirs h.charts))) (hn : p ≠ 0) :
    h.charts = rectangle P (normal (F₃ ∙ p)) := by
  refine eq_of_le_of_finrank_le (le_inf h.charts_le ?_) ?_
  · apply right_min.mp
    intro q hq
    refine normal_mem.mpr fun x hx => ?_
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp hx
    rw [dotProduct_smul,dotProduct_comm,normal_mem.mp hp _ hq,smul_zero]
  rw [rect_dim h.plane,plane_normal (finrank_span_singleton hn),h.independent]

theorem core_site (hb : (Ax.SiteRow b s u d B)) (hc : cPart B ≤ (normal (rightDirs h.charts))) : readWidth a h.charts (s ∩ seen b B) ≤ 1 := by
  obtain ⟨p,hp,hn⟩ := nonzero_of_dim (A := cPart B) hb.left.ge
  have ht : (omitOn a (byCols P) (s ∩ seen b B)) ≤ omitOn a h.charts (s ∩ seen b B) := by
    refine le_inf ?_ inf_le_right
    rw [h.core_cover (hc hp) hn]
    exact fun X hx => ⟨hx.1,rows_of_kill (h.first.site_looks hp X hx)⟩
  have hB : B ∈ perp (hull b (u \ (s ∩ seen b B))) := by
    refine mem_perp_hull.mpr fun j hj => not_not.mp fun hm => hj.2 ⟨h.sub hj.1,hm⟩
  have hh := finrank_mono ((span_singleton_le_iff_mem _ _).mpr hB)
  rw [finrank_span_singleton hb.ne] at hh
  have he := h.first.cut_dim (h.first.on_group hb.loc)
  have hc := read_sum a (byCols P) (s ∩ seen b B)
  rw [h.six] at hc
  have hu := read_sum a h.charts (s ∩ seen b B)
  rw [h.independent] at hu
  have := finrank_mono ht
  have := h.first.site_size hb.loc hb.rank
  unfold omitOn at *
  omega

theorem core_miss (hb : (Ax.SiteRow b s u d B)) (hc : cPart B ≤ (normal (rightDirs h.charts))) (ht : d ⊆ (Function.support ν.val)) :
    ∃ μ : (Ax.parameters a c P T s), Apart F₃ ν μ ∧ Disjoint (s ∩ seen b B) (Function.support μ.val) := by
  let f := (words a (s ∩ seen b B)).comp (h.chart Z)
  have he : f.range ≤ h.charts.map (words a (s ∩ seen b B)) := by
    rw [LinearMap.range_comp]
    exact map_mono (h.chart_le h.memZ)
  have hu := f.finrank_range_add_finrank_ker
  rw [h.two_j] at hu
  have hh := (finrank_mono he).trans (h.core_site hb hc)
  obtain ⟨μ,hμ,hn⟩ := nonzero_of_dim (A := f.ker) (by omega)
  have hl : Disjoint (s ∩ seen b B) (Function.support μ.val) := by
    refine Set.disjoint_left.mpr fun j hj hj' => ?_
    have hw := (h.chart_seen h.memZ μ).ge ⟨hj',h.cover (h.first.on_group hb.loc hj)⟩
    exact hw (congrFun (LinearMap.mem_ker.mp hμ) ⟨j,hj⟩)
  refine ⟨μ,⟨h.live,?_⟩,hl⟩
  rintro hν
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hν
  have := h.first.site_size hb.loc hb.rank
  obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero (show (s ∩ seen b B).ncard ≠ 0 by omega)
  apply Set.disjoint_left.mp hl hj
  exact mul_ne_zero (show t ≠ 0 by rintro rfl;rw [zero_smul] at hn;contradiction)
    (ht (h.first.on_group hb.loc hj))

theorem active_lift (hb : (Ax.SiteRow b s u d B)) (ht : d ⊆ (Function.support ν.val)) (X : M F₃) (hx : X ∈ byCols P) :
    ∃ v, Function.support v ⊆ (s ∩ seen b B) ∧ (Ax.response a c (h.chart Z ν) v) = X * B := by
  let v : I → F₃ := fun j => trace (a j * (h.chart Z ν)) * (trace (a j * X) * (Ax.input b s) B j)
  refine ⟨v,fun j hj => (input_scope b s B).le (show (Ax.input b s) B j ≠ 0 from
    fun he => hj (by simp [v,he])),?_⟩
  rw [actual h.toAtFrame B X hx]
  change (∑ j, (trace (a j * (h.chart Z ν)) * v j) • c j) = _
  refine sum_congr rfl fun j _ => ?_
  unfold v
  by_cases hn : (Ax.input b s) B j = 0
  · simp [hn]
  have hj : j ∈ d := h.first.on_group hb.loc ((input_scope b s B).le hn)
  have he := h.active_pair.ge (show j ∈ ((d ∩ Function.support ν.val) ∪ (e ∩ Function.support ν.val)) from Or.inl ⟨hj,ht hj⟩)
  rw [← mul_assoc,Scalar.square he,one_mul]

theorem core_full (hb : (Ax.SiteRow b s u d B)) (hc : cPart B ≤ (normal (rightDirs h.charts)))
    (ht : d ⊆ (Function.support ν.val)) (hx : X ∈ byCols P) : X * B ∈ (byCols (cPart (h.chart Z ν))) := by
  obtain ⟨μ,ha,hd⟩ := h.core_miss hb hc ht
  obtain ⟨v,hv,he⟩ := h.active_lift hb ht X hx
  have hh := hv.trans (h.first.on_group hb.loc)
  have hν : (Ax.moment (Ax.parameters a c P T s)) v ν = 0 := by
    rw [← h.chart_response hh,he]
    exact mem_perp'.mp (h.annihilator h.memZ) _ (cols_sends le_rfl hx _)
  have hμ : (Ax.moment (Ax.parameters a c P T s)) v μ = 0 := by
    rw [moment_apply]
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : v j = 0
    · rw [hj,zero_mul]
    rw [show μ.val j = 0 from not_not.mp (Set.disjoint_left.mp hd (hv hj)),mul_zero]
  rw [← he]
  apply h.null_cols hh
  apply LinearMap.ext
  intro η
  obtain ⟨r,t,rfl⟩ := ha.expand (A := ⊤) (by rw [finrank_top,h.two_j])
    Submodule.mem_top Submodule.mem_top (show η ∈ _ from Submodule.mem_top)
  rw [map_add,map_smul,map_smul,hν,hμ,smul_zero,smul_zero,add_zero];rfl

theorem no_core_full (hf : (h.physical f)) (hb : (Ax.SiteRow b s u d B)) (hc : cPart B ≤ (normal (rightDirs h.charts)))
    (ht : d ⊆ (Function.support ν.val)) : False := by
  obtain ⟨p,hp,hn⟩ := nonzero_of_dim (A := cPart B) hb.left.ge
  have he : P ≤ (cPart (h.chart Z ν)) := by
    intro x hx
    obtain ⟨X,hX,rfl⟩ := (eval_spans hn).ge hx
    obtain ⟨q,rfl⟩ := hp
    show X *ᵥ (B *ᵥ q) ∈ _
    rw [mulVec_mulVec]
    exact column_value (h.core_full hb hc ht hX) _
  have := finrank_mono he
  rw [h.plane,cPart_dim,h.one_rank hf] at this
  omega

theorem limit_six (hf : (h.physical f)) (hs : ¬ h.slim) : ((d ∩ Function.support ν.val).ncard) ≤ 5 := by
  by_contra! ht
  have hh := Set.ncard_mono (Set.inter_subset_left (s := d) (t := (Function.support ν.val)))
  have := h.first.size_cap
  obtain ⟨B,hb,hc⟩ := h.bad_six hf (by omega) hs
  have he : (d ∩ Function.support ν.val) = d := Set.eq_of_subset_of_ncard_le Set.inter_subset_left (by omega)
  exact h.no_core_full hf hb hc (he.ge.trans Set.inter_subset_right)

theorem no_slim_cross (hf : (h.physical f)) (he : (h.physical e)) (hs : h.slim) : False := by
  obtain ⟨Y,hy,hn,hh⟩ := h.second.word
  have H : (AxBand a b c Z₀ i P s u T d f e g ν Y) := ⟨h.flipG,hy,hn,hh⟩
  have hu := h.cross_three H hf he hs
  have hv := h.other_nine H hf he hs
  have hw := H.swapB.limit_six he (fun ht =>
    (show ¬ H.slim from fun hh => by
      have := H.slim_seven he hh
      rw [H.weight_pair] at this
      omega) (H.swapB.slim_swap ht))
  omega

end AxBand

namespace AxGap

open Ax

variable {ν μ : (Ax.parameters a c P T s)} (h : (AxGap a b c Z₀ i P s u T d e f g ν))
include h

theorem bad_pair (hf : (h.physical f)) (he : (h.physical e)) (hd : e.ncard = 6) :
    ∃ B, Ax.SiteRow b s u e B ∧ cPart B ≤ (normal (rightDirs h.charts)) := by
  obtain ⟨Z,hz,hn,hc⟩ := h.third.word
  have H : (AxBand a b c Z₀ i P s u T d e f g ν Z) := ⟨h,hz,hn,hc⟩
  exact H.swapB.bad_six hf hd (fun ht => H.no_slim_cross hf he (H.swapB.slim_swap ht))

end AxGap

namespace AxPack

open Ax

variable (h : AxPack a b c Z₀ i P s u T d e f g)
include h

theorem clear_core (hb : (Ax.SiteRow b s u d B)) (hc : cPart B ≤ (normal (rightDirs h.charts))) (ht : (leftDirs (perp (hull b (u \ e)))) ≤ (normal (rightDirs h.charts))) : (finrank F₃ (perp (hull b (u \ e)))) = 0 := by
  by_contra hn
  obtain ⟨C,hC,hh⟩ := h.second.pick_short (by omega) ((finrank_mono ht).trans h.core_dim)
  apply h.short_cols hb.toShort hh (h.cross_apart hb.loc hC hb.ne hh.ne)
  have he₁ : cPart B = (normal (rightDirs h.charts)) := eq_of_le_of_finrank_le hc (h.core_dim.trans hb.left.ge)
  have he₂ : cPart C = (normal (rightDirs h.charts)) := eq_of_le_of_finrank_le
    ((cPart_le.mpr ((left_min.mp le_rfl) hC)).trans ht) (h.core_dim.trans hh.left.ge)
  exact he₁.trans he₂.symm

end AxPack

namespace AxGap

open Ax

variable {ν μ : (Ax.parameters a c P T s)} (h : (AxGap a b c Z₀ i P s u T d e f g ν))
include h

theorem no_two_phys (hf : (h.physical f)) (he : (h.physical e)) (hd : e.ncard = 6) : False := by
  obtain ⟨B,hb,hc⟩ := h.bad_pair hf he hd
  have hh := h.swap.clear_core hb hc (h.turnG.phys_pair he hf)
  have hk := h.roll.switch.clear_core hb hc h.g_core
  have ht := h.total_four
  have := (h.second.six_dim hd).1
  have hs := h.third.cut_dim (Set.Subset.refl _)
  rw [h.full_f] at hs
  obtain ⟨C,hC,hm⟩ := h.flipG.bad_pair he hf (by omega)
  apply h.short_cols hb.toShort hC.toShort (h.roll.cross_apart hb.loc hC.loc hb.ne hC.ne)
  exact (eq_of_le_of_finrank_le hc (h.core_dim.trans hb.left.ge)).trans
    (eq_of_le_of_finrank_le hm (h.core_dim.trans hC.left.ge)).symm

theorem no_phys (hf : f.ncard = 6) : ¬ (h.physical d) :=
  fun hd => h.turnG.no_two_phys hd (h.third.phys_six hf) hf

theorem common_zero (hf : f.ncard = 6) : (finrank F₃ (normal (rightDirs h.charts))) = 0 := by
  by_contra hn
  have hr : 1 ≤ (finrank F₃ (normal (rightDirs h.charts))) := by omega
  have hd := (h.first.not_phys (h.no_phys hf)).2 hr
  have he := (h.second.not_phys (h.swapG.no_phys hf)).2 hr
  have hd' := h.first.col_count.trans ((finrank_mono hd).trans h.core_dim)
  have he' := h.second.col_count.trans ((finrank_mono he).trans h.core_dim)
  have hg' := h.last.col_count.trans ((finrank_mono h.g_core).trans h.core_dim)
  have hh := h.total_four
  have := (h.third.six_dim hf).1
  by_cases hk : (finrank F₃ (perp (hull b (u \ d)))) = 0
  · exact h.roll.switch.one_core he h.g_core (by omega) (by omega)
  by_cases hl : (finrank F₃ (perp (hull b (u \ e)))) = 0
  · exact h.roll.roll.roll.one_core h.g_core hd (by omega) (by omega)
  exact h.one_core hd he (by omega) (by omega)

theorem final_sizes (hf : f.ncard = 6) :
    d.ncard = 5 ∧ e.ncard = 5 ∧ g.ncard = 3 ∧ (finrank F₃ (perp (hull b (u \ d)))) = 1 ∧ (finrank F₃ (perp (hull b (u \ e)))) = 1 ∧ (finrank F₃ (perp (hull b (u \ g)))) = 0 := by
  have hg := h.last.col_count.trans ((finrank_mono h.g_core).trans (h.common_zero hf).le)
  have hd := h.first.col_count.trans (h.first.not_phys (h.no_phys hf)).1
  have he := h.second.col_count.trans (h.second.not_phys (h.swapG.no_phys hf)).1
  have hh := h.total_four
  have := (h.third.six_dim hf).1
  have hd' := h.first.cut_dim (Set.Subset.refl _)
  have he' := h.second.cut_dim (Set.Subset.refl _)
  have hg' := h.last.cut_dim (Set.Subset.refl _)
  rw [h.full_d] at hd'
  rw [h.full_e] at he'
  rw [h.low] at hg'
  omega

end AxGap

end

end Lemmata.MatmulRank23.Ternary
