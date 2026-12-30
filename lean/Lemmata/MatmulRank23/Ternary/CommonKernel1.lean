module

public import Lemmata.MatmulRank23.Ternary.AtomPairs2

/-!
# The common kernel case (1 of 2)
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

namespace AtAxis

variable (h : AtAxis a b c Z₀ i P s u T)
include h

def coefficients : Submodule F₃ (((Ax.parameters a c P T s) →ₗ[F₃] V F₃)) := ⨆ X : T, (Ax.col (h.chart X.val)).range

theorem col_le (hz : Z ∈ T) : ((Ax.col (h.chart Z)).range) ≤ (h.coefficients) := le_iSup_of_le (⟨Z,hz⟩ : T) le_rfl

theorem col_span (hz : Z ∈ T) (hy : Y ∈ T) (ha : Apart F₃ Z Y)
    (hx : X ∈ T) (p : V F₃) :
    ∃ r t : F₃, (Ax.col (h.chart X)) p = r • (Ax.col (h.chart Z)) p + t • (Ax.col (h.chart Y)) p := by
  rw [← ha.basis h.two hz hy] at hx
  obtain ⟨_,hr,_,ht,rfl⟩ := mem_sup.mp hx
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hr
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp ht
  refine ⟨r,t,?_⟩
  apply LinearMap.ext
  intro ν
  simp only [Ax.col_apply,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    add_mulVec,smul_mulVec]

theorem coeff_eq (hz : Z ∈ T) (hy : Y ∈ T) (ha : Apart F₃ Z Y) :
    ((Ax.col (h.chart Z)).range) ⊔ ((Ax.col (h.chart Y)).range) = (h.coefficients) := by
  refine le_antisymm (sup_le (h.col_le hz) (h.col_le hy)) ?_
  apply iSup_le
  rintro X _ ⟨p,rfl⟩
  obtain ⟨r,t,hh⟩ := h.col_span hz hy ha X.property p
  rw [hh]
  exact mem_sup.mpr ⟨_,smul_mem _ _ ⟨_,rfl⟩,_,smul_mem _ _ ⟨_,rfl⟩,rfl⟩

theorem coeff_dim (hz : Z ∈ T) (hy : Y ∈ T) (ha : Apart F₃ Z Y) :
    finrank F₃ (h.coefficients) + finrank F₃ ((Ax.col (h.chart Z)).ker) + finrank F₃ (((Ax.col (h.chart Z)).range).comap (Ax.col (h.chart Y))) = 6 := by
  have hh := finrank_sup_add_finrank_inf_eq ((Ax.col (h.chart Z)).range) ((Ax.col (h.chart Y)).range)
  rw [h.coeff_eq hz hy ha] at hh
  have he := dim_map (Ax.col (h.chart Y)) (((Ax.col (h.chart Z)).range).comap (Ax.col (h.chart Y)))
  have hl : ((Ax.col (h.chart Y)).ker) ≤ ((Ax.col (h.chart Z)).range).comap (Ax.col (h.chart Y)) := fun p hp =>
    mem_comap.mpr ((LinearMap.mem_ker.mp hp).symm ▸ zero_mem _)
  rw [inf_eq_right.mpr hl,map_comap_eq,inf_comm] at he
  have ht := (Ax.col (h.chart Z)).finrank_range_add_finrank_ker
  have hu := (Ax.col (h.chart Y)).finrank_range_add_finrank_ker
  rw [dimV] at ht hu
  omega

end AtAxis

namespace AtGroup

variable (h : AtGroup a b c Z₀ i P s u T g)
include h

theorem col_zero (hz : Z ∈ T) (hg : g = ((u \ seen (maskList c s) Z))) : ((leftDirs (perp (hull b (u \ g))))) ≤ ((Ax.col (h.chart Z)).ker) := by
  refine Ax.col_kill _ ?_
  rintro X hX
  obtain ⟨hl,hr⟩ := h.chart_sub hz hg hX
  apply Near.rows_of_zero (S := (perp (hull b (u \ g))))
  intro B hB
  apply h.formula.product_disjoint (Set.Subset.refl _)
  intro j hj hj'
  exact hj' (mem_perp_hull.mp hr _ (h.on_group hB ⟨h.outer.le (seen_active a hl hj'),hj⟩))

theorem cross_range (hz : Z ∈ T) (hd : d = ((u \ seen (maskList c s) Z)))
    (hy : Y ∈ T) (hgd : Disjoint g d) : ((leftDirs (perp (hull b (u \ g))))) ≤ ((Ax.col (h.chart Z)).range).comap (Ax.col (h.chart Y)) := by
  by_cases hn : g.Nonempty
  · obtain ⟨X,hx,hx',hg⟩ := h.word
    have hzx : Apart F₃ X Z := by
      refine ⟨hx',fun ht => ?_⟩
      obtain ⟨l,hl⟩ := hn
      have hw := hg.le hl
      exact Set.disjoint_left.mp hgd hl (hd.ge ⟨hw.1,fun hy => hw.2
        ((active_line _ _).le (seen_active _ ht hy))⟩)
    intro p hp
    obtain ⟨r,t,he⟩ := h.col_span hx hz hzx hy p
    have ht := LinearMap.mem_ker.mp (h.col_zero hx hg hp)
    rw [ht,smul_zero,zero_add] at he
    exact mem_comap.mpr ⟨t • p,by rw [map_smul,he]⟩
  have he : (perp (hull b (u \ g))) = ⊥ := by
    refine Submodule.finrank_eq_zero.mp ?_
    have hh := h.cut_dim (Set.Subset.refl _)
    rw [show g.ncard = 0 by rw [Set.not_nonempty_iff_eq_empty.mp hn,Set.ncard_empty]] at hh
    omega
  rw [he]
  refine left_min.mpr ?_
  exact bot_le

theorem left_upper : (finrank F₃ (leftDirs (perp (hull b (u \ g))))) ≤ 2 := by
  have hh := Near.columns_bound (t := (u \ g)) h.formula h.plane h.outer.le
  change 2 * (finrank F₃ (leftDirs (perp (hull b (u \ g))))) ≤ _ at hh
  rw [h.zone_all] at hh
  have := h.order_four
  omega

theorem col_count : (finrank F₃ (perp (hull b (u \ g)))) ≤ (finrank F₃ (leftDirs (perp (hull b (u \ g))))) := by
  have hu := finrank_mono (show (perp (hull b (u \ g))) ≤ byCols ((leftDirs (perp (hull b (u \ g))))) from left_min.mp le_rfl)
  rw [cols_dim] at hu
  have := h.at_most_two
  by_contra! hbig
  by_cases hz : finrank F₃ (leftDirs (perp (hull b (u \ g)))) = 0
  · rw [hz] at hu;omega
  have hp : (finrank F₃ (leftDirs (perp (hull b (u \ g))))) = 1 := by omega
  have := (h.caps.pencil h.formula.cycle hp (left_min.mp le_rfl)
    (show 2 ≤ (finrank F₃ (perp (hull b (u \ g)))) by omega) rfl).1.trans (Set.ncard_mono (perp_scope b (u \ g)))
  have := h.with_atom;have := h.small_zone;omega

theorem pick_short (hk : 1 ≤ (finrank F₃ (perp (hull b (u \ g))))) (hl : (finrank F₃ (leftDirs (perp (hull b (u \ g))))) ≤ 1) : ∃ B ∈ (perp (hull b (u \ g))), (Ax.Short b s B) := by
  obtain ⟨B,hB,hb⟩ := nonzero_of_dim hk
  have ht := (cPart_dim B).ge.trans (finrank_mono
    (cPart_le.mpr (show B ∈ byCols ((leftDirs (perp (hull b (u \ g))))) from left_min.mp le_rfl hB)))
  exact ⟨B,hB,h.dyad_short hB (Nat.le_antisymm (ht.trans hl) (rank_nonzero hb))⟩

theorem k_low : g.ncard ≤ 4 + (finrank F₃ (perp (hull b (u \ g)))) := by
  have := h.cut_dim (Set.Subset.refl _);have := h.order_four;omega

end AtGroup

namespace AxPack

variable (h : AxPack a b c Z₀ i P s u T d e f g)
include h

theorem total_min : 3 ≤ (finrank F₃ (perp (hull b (u \ d)))) + (finrank F₃ (perp (hull b (u \ e)))) + (finrank F₃ (perp (hull b (u \ f)))) + (finrank F₃ (perp (hull b (u \ g)))) := by
  have := h.first.k_low;have := h.second.k_low
  have := h.third.k_low;have := h.last.k_low;have := h.total
  omega

theorem separate (hd : 1 ≤ (finrank F₃ (perp (hull b (u \ d))))) (he : 1 ≤ (finrank F₃ (perp (hull b (u \ e)))))
    (hu : ((leftDirs (perp (hull b (u \ d))))) ≤ L) (hv : ((leftDirs (perp (hull b (u \ e))))) ≤ L) : 2 ≤ finrank F₃ L := by
  by_contra! hsmall
  have hl : finrank F₃ L ≤ 1 := by omega
  obtain ⟨B,hB,hb⟩ := h.first.pick_short hd ((finrank_mono hu).trans hl)
  obtain ⟨C,hC,hc⟩ := h.second.pick_short he ((finrank_mono hv).trans hl)
  have he : cPart B = L := eq_of_le_of_finrank_le
    ((cPart_le.mpr ((left_min.mp le_rfl) hB)).trans hu) (by rw [hb.left];exact hl)
  have hf : cPart C = L := eq_of_le_of_finrank_le
    ((cPart_le.mpr ((left_min.mp le_rfl) hC)).trans hv) (by rw [hc.left];exact hl)
  exact h.short_cols hb hc (h.cross_apart hB hC hb.ne hc.ne) (he.trans hf.symm)

theorem others_lower : min 2 ((finrank F₃ (perp (hull b (u \ e)))) + (finrank F₃ (perp (hull b (u \ f)))) + (finrank F₃ (perp (hull b (u \ g))))) ≤ (finrank F₃ (leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) ⊔ leftDirs (perp (hull b (u \ g))) : Lines F₃)) := by
  have h₁ : ((leftDirs (perp (hull b (u \ e))))) ≤ ((leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) ⊔ leftDirs (perp (hull b (u \ g))) : Lines F₃)) := le_sup_left.trans le_sup_left
  have h₂ : (leftDirs (perp (hull b (u \ f)))) ≤ ((leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) ⊔ leftDirs (perp (hull b (u \ g))) : Lines F₃)) := le_sup_right.trans le_sup_left
  have h₃ : ((leftDirs (perp (hull b (u \ g))))) ≤ ((leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) ⊔ leftDirs (perp (hull b (u \ g))) : Lines F₃)) := le_sup_right
  have : finrank F₃ (perp (hull b (u \ e))) ≤ (finrank F₃ (leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) ⊔ leftDirs (perp (hull b (u \ g))) : Lines F₃)) := h.second.col_count.trans (finrank_mono h₁)
  have : finrank F₃ (perp (hull b (u \ f))) ≤ (finrank F₃ (leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) ⊔ leftDirs (perp (hull b (u \ g))) : Lines F₃)) := h.third.col_count.trans (finrank_mono h₂)
  have : finrank F₃ (perp (hull b (u \ g))) ≤ (finrank F₃ (leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) ⊔ leftDirs (perp (hull b (u \ g))) : Lines F₃)) := h.last.col_count.trans (finrank_mono h₃)
  by_cases hu : 1 ≤ (finrank F₃ (perp (hull b (u \ e))))
  · by_cases hv : 1 ≤ (finrank F₃ (perp (hull b (u \ f))))
    · exact (min_le_left _ _).trans (h.roll.separate hu hv h₁ h₂)
    by_cases hw : 1 ≤ (finrank F₃ (perp (hull b (u \ g))))
    · exact (min_le_left _ _).trans (h.roll.switch.separate hu hw h₁ h₃)
    omega
  by_cases hv : 1 ≤ (finrank F₃ (perp (hull b (u \ f))))
  · by_cases hw : 1 ≤ (finrank F₃ (perp (hull b (u \ g))))
    · exact (min_le_left _ _).trans (h.roll.roll.separate hv hw h₂ h₃)
    omega
  omega

theorem others_le (hz : Z ∈ T) (hd : d = ((u \ seen (maskList c s) Z))) (hy : Y ∈ T) :
    ((leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) ⊔ leftDirs (perp (hull b (u \ g))) : Lines F₃)) ≤ ((Ax.col (h.chart Z)).range).comap (Ax.col (h.chart Y)) :=
  sup_le (sup_le (h.second.cross_range hz hd hy h.part.st.symm)
    (h.third.cross_range hz hd hy h.part.sv.symm)) (h.last.cross_range hz hd hy h.part.sw.symm)

theorem coeff_bound : (finrank F₃ h.coefficients) + (finrank F₃ (leftDirs (perp (hull b (u \ d))))) + (finrank F₃ (leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) ⊔ leftDirs (perp (hull b (u \ g))) : Lines F₃)) ≤ 6 := by
  obtain ⟨Z,hz,hz',hd⟩ := h.first.word
  obtain ⟨Y,hy,ha⟩ := pair_inside h.two.ge hz hz'
  rw [← h.coeff_dim hz hy ha]
  exact Nat.add_le_add (Nat.add_le_add_left (finrank_mono (h.first.col_zero hz hd)) _)
    (finrank_mono (h.others_le hz hd hy))

theorem local_exact (hr : 3 ≤ (finrank F₃ h.coefficients)) (hk : 1 ≤ (finrank F₃ (perp (hull b (u \ d))))) :
    (finrank F₃ (leftDirs (perp (hull b (u \ d))))) = (finrank F₃ (perp (hull b (u \ d)))) ∧ (finrank F₃ (leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) ⊔ leftDirs (perp (hull b (u \ g))) : Lines F₃)) + (finrank F₃ (perp (hull b (u \ d)))) = 3 ∧ (finrank F₃ h.coefficients) = 3 := by
  have := h.first.col_count
  have := h.first.left_upper
  have := h.coeff_bound
  have := h.others_lower
  have := h.total_min
  omega

theorem two_only_three (hr : 3 ≤ (finrank F₃ h.coefficients)) (hk : 2 ≤ (finrank F₃ (perp (hull b (u \ d))))) :
    (finrank F₃ (perp (hull b (u \ d)))) + (finrank F₃ (perp (hull b (u \ e)))) + (finrank F₃ (perp (hull b (u \ f)))) + (finrank F₃ (perp (hull b (u \ g)))) = 3 := by
  have := h.local_exact hr (by omega)
  have := h.others_lower
  have := h.total_min
  omega

theorem substitute (hr : 3 ≤ (finrank F₃ h.coefficients)) (hk : 1 ≤ (finrank F₃ (perp (hull b (u \ d)))))
    (hz : Z ∈ T) (hd : d = ((u \ seen (maskList c s) Z))) (hy : Y ∈ T) (ha : Apart F₃ Z Y) :
    ((leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) ⊔ leftDirs (perp (hull b (u \ g))) : Lines F₃)) = ((Ax.col (h.chart Z)).range).comap (Ax.col (h.chart Y)) := by
  refine eq_of_le_of_finrank_le (h.others_le hz hd hy) ?_
  have := h.coeff_dim hz hy ha
  have he : (finrank F₃ (leftDirs (perp (hull b (u \ d))))) ≤ finrank F₃ ((Ax.col (h.chart Z)).ker) := finrank_mono (h.first.col_zero hz hd)
  have := h.local_exact hr hk
  omega

theorem no_four_local (hr : 3 ≤ (finrank F₃ h.coefficients)) (hd : (finrank F₃ (perp (hull b (u \ d)))) = 1) (he : (finrank F₃ (perp (hull b (u \ e)))) = 1)
    (hf : (finrank F₃ (perp (hull b (u \ f)))) = 1) (hg : (finrank F₃ (perp (hull b (u \ g)))) = 1) : False := by
  obtain ⟨B,hB,hb⟩ := h.first.pick_short hd.ge ((h.local_exact hr hd.ge).1.trans hd).le
  obtain ⟨C,hC,hc⟩ := h.second.pick_short he.ge ((h.roll.local_exact hr he.ge).1.trans he).le
  obtain ⟨A,hA,ha⟩ := h.third.pick_short hf.ge ((h.roll.roll.local_exact hr hf.ge).1.trans hf).le
  obtain ⟨X,hX,hx⟩ := h.last.pick_short hg.ge ((h.roll.roll.roll.local_exact hr hg.ge).1.trans hg).le
  have ht : (finrank F₃ (leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) ⊔ leftDirs (perp (hull b (u \ g))) : Lines F₃)) = 2 := by have := (h.local_exact hr hd.ge).2.1;omega
  have hu : finrank F₃ (((leftDirs (perp (hull b (u \ d))))) ⊔ ((leftDirs (perp (hull b (u \ e))))) ⊔ (leftDirs (perp (hull b (u \ f)))) : Lines F₃) = 2 := by
    have := (h.roll.roll.roll.local_exact hr hg.ge).2.1;omega
  have hm : 2 ≤ finrank F₃ (((leftDirs (perp (hull b (u \ e))))) ⊔ (leftDirs (perp (hull b (u \ f)))) : Lines F₃) :=
    h.roll.separate he.ge hf.ge le_sup_left le_sup_right
  have hh : ((leftDirs (perp (hull b (u \ e))))) ⊔ (leftDirs (perp (hull b (u \ f)))) = ((leftDirs (perp (hull b (u \ d))))) ⊔ ((leftDirs (perp (hull b (u \ e))))) ⊔ (leftDirs (perp (hull b (u \ f)))) :=
    eq_of_le_of_finrank_le (sup_le (le_sup_right.trans le_sup_left) le_sup_right)
      (hu.le.trans hm)
  have hl : ((leftDirs (perp (hull b (u \ d))))) ≤ ((leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) ⊔ leftDirs (perp (hull b (u \ g))) : Lines F₃)) :=
    (show ((leftDirs (perp (hull b (u \ d))))) ≤ ((leftDirs (perp (hull b (u \ e))))) ⊔ (leftDirs (perp (hull b (u \ f)))) by rw [hh];exact le_sup_left.trans le_sup_left).trans le_sup_left
  exact h.four_hits hb hc ha hx (h.cross_apart hB hC hb.ne hc.ne)
    (h.switch.cross_apart hB hA hb.ne ha.ne) (h.roll.cross_apart hC hA hc.ne ha.ne)
    (h.flip.switch.cross_apart hB hX hb.ne hx.ne) (h.roll.switch.cross_apart hC hX hc.ne hx.ne)
    (h.roll.roll.cross_apart hA hX ha.ne hx.ne) ht
    ((left_min.mp hl) hB) ((left_min.mp (le_sup_left.trans le_sup_left)) hC)
    ((left_min.mp (le_sup_right.trans le_sup_left)) hA) ((left_min.mp le_sup_right) hX)

theorem local_three (hr : 3 ≤ (finrank F₃ h.coefficients)) : (finrank F₃ (perp (hull b (u \ d)))) + (finrank F₃ (perp (hull b (u \ e)))) + (finrank F₃ (perp (hull b (u \ f)))) + (finrank F₃ (perp (hull b (u \ g)))) = 3 := by
  have := h.total_min
  by_cases hd : 2 ≤ (finrank F₃ (perp (hull b (u \ d))))
  · exact h.two_only_three hr hd
  by_cases he : 2 ≤ (finrank F₃ (perp (hull b (u \ e))))
  · have := h.roll.two_only_three hr he;omega
  by_cases hf : 2 ≤ (finrank F₃ (perp (hull b (u \ f))))
  · have := h.roll.roll.two_only_three hr hf;omega
  by_cases hg : 2 ≤ (finrank F₃ (perp (hull b (u \ g))))
  · have := h.roll.roll.roll.two_only_three hr hg;omega
  by_contra hn
  exact h.no_four_local hr (by omega) (by omega) (by omega) (by omega)

theorem first_four (hr : 3 ≤ (finrank F₃ h.coefficients)) :
    d.ncard = 4 + (finrank F₃ (perp (hull b (u \ d)))) ∧ readWidth a (byCols P) d = 4 := by
  have := h.local_three hr
  have := h.total
  have := h.first.k_low;have := h.second.k_low
  have := h.third.k_low;have := h.last.k_low
  have := h.first.cut_dim (Set.Subset.refl _)
  omega

theorem on_chart (hr : 3 ≤ (finrank F₃ h.coefficients)) (hz : Z ∈ T) (hz' : Z ≠ 0) (hd : d = ((u \ seen (maskList c s) Z))) :
    ((h.chart Z).range) = ((omitOn a (byCols P) d)) := by
  refine eq_of_le_of_finrank_le (h.first.chart_sub hz hd) ?_
  have hh := read_sum a (byCols P) d
  rw [h.six,(h.first_four hr).2] at hh
  rw [h.chart_two hz hz']
  unfold omitOn
  omega

theorem regroup (hr : 3 ≤ (finrank F₃ h.coefficients)) :
    ∃ d e f g, AxPack a b c Z₀ i P s u T d e f g ∧
      ((finrank F₃ (perp (hull b (u \ d)))) = 2 ∧ (finrank F₃ (perp (hull b (u \ e)))) = 1 ∧ (finrank F₃ (perp (hull b (u \ f)))) = 0 ∧ (finrank F₃ (perp (hull b (u \ g)))) = 0 ∨
       (finrank F₃ (perp (hull b (u \ d)))) = 1 ∧ (finrank F₃ (perp (hull b (u \ e)))) = 1 ∧ (finrank F₃ (perp (hull b (u \ f)))) = 1 ∧ (finrank F₃ (perp (hull b (u \ g)))) = 0) := by
  have := h.local_three hr
  have := h.first.at_most_two;have := h.second.at_most_two
  have := h.third.at_most_two;have := h.last.at_most_two
  by_cases hd : (finrank F₃ (perp (hull b (u \ d)))) = 2
  · by_cases he : (finrank F₃ (perp (hull b (u \ e)))) = 1
    · exact ⟨_,_,_,_,h,.inl (by omega)⟩
    by_cases hf : (finrank F₃ (perp (hull b (u \ f)))) = 1
    · exact ⟨_,_,_,_,h.switch,.inl (by omega)⟩
    exact ⟨_,_,_,_,h.flip.switch,.inl (by omega)⟩
  by_cases he : (finrank F₃ (perp (hull b (u \ e)))) = 2
  · by_cases hf : (finrank F₃ (perp (hull b (u \ f)))) = 1
    · exact ⟨_,_,_,_,h.roll,.inl (by omega)⟩
    by_cases hg : (finrank F₃ (perp (hull b (u \ g)))) = 1
    · exact ⟨_,_,_,_,h.roll.switch,.inl (by omega)⟩
    exact ⟨_,_,_,_,h.swap,.inl (by omega)⟩
  by_cases hf : (finrank F₃ (perp (hull b (u \ f)))) = 2
  · by_cases hg : (finrank F₃ (perp (hull b (u \ g)))) = 1
    · exact ⟨_,_,_,_,h.roll.roll,.inl (by omega)⟩
    by_cases hd' : (finrank F₃ (perp (hull b (u \ d)))) = 1
    · exact ⟨_,_,_,_,h.roll.roll.switch,.inl (by omega)⟩
    exact ⟨_,_,_,_,h.roll.swap,.inl (by omega)⟩
  by_cases hg : (finrank F₃ (perp (hull b (u \ g)))) = 2
  · by_cases hd' : (finrank F₃ (perp (hull b (u \ d)))) = 1
    · exact ⟨_,_,_,_,h.roll.roll.roll,.inl (by omega)⟩
    by_cases he' : (finrank F₃ (perp (hull b (u \ e)))) = 1
    · exact ⟨_,_,_,_,h.roll.roll.roll.switch,.inl (by omega)⟩
    exact ⟨_,_,_,_,h.roll.roll.swap,.inl (by omega)⟩
  by_cases hd' : (finrank F₃ (perp (hull b (u \ d)))) = 0
  · exact ⟨_,_,_,_,h.roll,.inr (by omega)⟩
  by_cases he' : (finrank F₃ (perp (hull b (u \ e)))) = 0
  · exact ⟨_,_,_,_,h.roll.roll,.inr (by omega)⟩
  by_cases hf' : (finrank F₃ (perp (hull b (u \ f)))) = 0
  · exact ⟨_,_,_,_,h.flip,.inr (by omega)⟩
  exact ⟨_,_,_,_,h,.inr (by omega)⟩

end AxPack

namespace Ax

variable {v w : I → F₃}

def form (a : I → M F₃) (P : Lines F₃) : (I → F₃) →ₗ[F₃] (Dual F₃ (byCols P)) :=
  ((readout a).comp (byCols P).subtype).dualMap.comp dotDual.toLinearMap

theorem form_apply (a : I → M F₃) (P : Lines F₃) (v : I → F₃) (X : byCols P) :
    (Ax.form a P) v X = ∑ j, v j * trace (a j * X.val) := rfl

theorem form_lift {ρ : (Dual F₃ (byCols P))} (hρ : ∀ X : byCols P, X.val ∈ ((omitOn a (byCols P) d)) → ρ X = 0) :
    ∃ v, (Function.support v) ⊆ d ∧ (Ax.form a P) v = ρ := by
  let f := (words a d).comp (byCols P).subtype
  have hh : ρ ∈ f.dualMap.range := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    refine (Submodule.mem_dualAnnihilator _).mpr fun X hx => hρ X ⟨X.property,?_⟩
    exact mem_perp_hull.mpr fun j hj => congrFun (LinearMap.mem_ker.mp hx) ⟨j,hj⟩
  obtain ⟨w,rfl⟩ := hh
  obtain ⟨v,rfl⟩ := dotDual.surjective w
  have ht : Function.support (pad d v) ⊆ d := padded.mp ⟨v,rfl⟩
  refine ⟨_,ht,?_⟩
  apply LinearMap.ext
  intro X
  rw [form_apply]
  change _ = ∑ j : d, v j * trace (a j * X.val)
  symm
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
  · intro j hj
    have hz : pad d v j = 0 := by_contra fun hn => hj ⟨⟨j,ht hn⟩,rfl⟩
    rw [hz,zero_mul]
  intro j
  rw [pad_on _ j.property]

end Ax

namespace AtGroup

variable (h : AtGroup a b c Z₀ i P s u T g)
include h

theorem one : 1 ≤ g.ncard := by
  obtain ⟨X,hx,hx',hg⟩ := h.word
  obtain ⟨Y,hy,ha⟩ := pair_inside h.two.ge hx hx'
  have hl {Z : M F₃} (hz : Z ∈ T) (hz' : Z ≠ 0) : ((u \ seen (maskList c s) Z)).ncard ≤ 6 :=
    AtGroup.size_cap ⟨h.toAtAxis,Z,hz,hz',rfl⟩
  have hh := (quad _ _ _ ((ha.seen_union h.two hx hy (maskList c s)).trans h.union)).total
  rw [← hg,show u.ncard = 19 by rw [h.all,h.outside]] at hh
  have := hl hy ha.ne
  have := hl (add_mem hx hy) ha.add_nonzero
  have := hl (sub_mem hx hy) ha.sub_nonzero
  omega

theorem word_apart (hgd : Disjoint g d) (hz : Z ≠ 0) (hg : g = ((u \ seen (maskList c s) Z)))
    (hd : d = u \ seen (maskList c s) Y) : Apart F₃ Z Y := by
  refine ⟨hz,fun ht => ?_⟩
  obtain ⟨l,hl⟩ := (Set.ncard_pos (Set.toFinite _)).mp h.one
  have hw := hg.le hl
  exact Set.disjoint_left.mp hgd hl (hd.ge ⟨hw.1,fun hy => hw.2
    ((active_line _ _).le (seen_active _ ht hy))⟩)

theorem same_group (h' : AtGroup a b c Z₀ i P s u T d) (hj : j ∈ g) (hj' : j ∈ d) : g = d := by
  obtain ⟨Z,hz,hz',hg⟩ := h.word
  obtain ⟨Y,hy,hy',hd⟩ := h'.word
  have ht : Y ∈ F₃ ∙ Z := by
    by_contra hn
    have ha : Apart F₃ Z Y := ⟨hz',hn⟩
    exact (hd.le hj').2 (((ha.seen_union h.two hz hy (maskList c s)).trans h.union).ge
      (h.small hj) |>.resolve_left (hg.le hj).2)
  have he := eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr ht)
    (by rw [finrank_span_singleton hz',finrank_span_singleton hy'])
  rw [hg,hd,← active_line,← active_line,he]

end AtGroup

namespace AxPack

variable (h : AxPack a b c Z₀ i P s u T d e f g)
include h

open Ax

variable {v : I → F₃} {ρ : (Dual F₃ (byCols P))}

theorem identify (hz : Z ∈ T) (hz' : Z ≠ 0) : ((u \ seen (maskList c s) Z)) = d ∨ ((u \ seen (maskList c s) Z)) = e ∨ ((u \ seen (maskList c s) Z)) = f ∨ ((u \ seen (maskList c s) Z)) = g := by
  have ht : AtGroup a b c Z₀ i P s u T ((u \ seen (maskList c s) Z)) := ⟨h.toAtAxis,_,hz,hz',rfl⟩
  obtain ⟨j,hj⟩ := (Set.ncard_pos (Set.toFinite _)).mp ht.one
  rcases h.part.cover.ge (ht.small hj) with ((h₀|h₀)|h₀)|h₀
  · exact .inl (ht.same_group h.first hj h₀)
  · exact .inr (.inl (ht.same_group h.second hj h₀))
  · exact .inr (.inr (.inl (ht.same_group h.third hj h₀)))
  exact .inr (.inr (.inr (ht.same_group h.last hj h₀)))

theorem common_dim : finrank F₃ ((h.charts.comap (byCols P).subtype).dualAnnihilator) = 2 := by
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq
    ((h.charts).comap (byCols P).subtype)
  rw [← dim_inj _ (byCols P).subtype (byCols P).subtype_injective,map_comap_eq,
    range_subtype,inf_eq_right.mpr h.charts_le,h.independent,h.six] at he
  omega

theorem form_one (hr : 3 ≤ (finrank F₃ h.coefficients)) (hρ : ρ ∈ ((h.charts.comap (byCols P).subtype).dualAnnihilator)) : ∃ v, (Function.support v) ⊆ d ∧ (Ax.form a P) v = ρ := by
  obtain ⟨Z,hz,hz',hd⟩ := h.first.word
  refine form_lift fun X hx => ?_
  rw [← h.on_chart hr hz hz' hd] at hx
  exact (Submodule.mem_dualAnnihilator _).mp hρ X (h.chart_le hz hx)

theorem form_total (hv : (Function.support v) ⊆ s)
    (hd : (Ax.form a P (d.indicator v)) = ρ) (he : (Ax.form a P (e.indicator v)) = ρ) (hf : (Ax.form a P (f.indicator v)) = ρ) (hg : (Ax.form a P (g.indicator v)) = ρ) :
    (Ax.form a P) v = ρ := by
  have h₁ := Set.disjoint_union_left.mpr ⟨h.part.sv,h.part.tv⟩
  have h₂ := Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨h.part.sw,h.part.tw⟩,h.part.vw⟩
  have hh : (d ∪ e ∪ f ∪ g).indicator v = v :=
    Set.indicator_eq_self.mpr (by rw [h.part.cover,h.all];exact hv)
  rw [Set.indicator_union_of_disjoint h₂,Set.indicator_union_of_disjoint h₁,
    Set.indicator_union_of_disjoint h.part.st] at hh
  change d.indicator v + e.indicator v + f.indicator v + g.indicator v = v at hh
  rw [← hh,map_add,map_add,map_add,hd,he,hf,hg]
  exact LinearMap.ext fun X => (show ∀ x : F₃, x+x+x+x=x by decide) _

end AxPack

namespace Ax

variable {v w : I → F₃}

omit [Fintype I] in
theorem indicator_off (hd : Disjoint d t) (ht : (Function.support v) ⊆ t) : ((d.indicator v)) = 0 := by
  rw [← Set.indicator_eq_self.mpr ht,Set.indicator_indicator,Set.disjoint_iff_inter_eq_empty.mp hd]
  exact Set.indicator_empty _

omit [Fintype I] in
theorem ind_sum (d : Set I) (v w : I → F₃) :
    d.indicator (v+w) = d.indicator v + d.indicator w := Set.indicator_add d v w

end Ax

namespace AxPack

section

open Ax

variable (h : AxPack a b c Z₀ i P s u T d e f g)
include h

variable {v : I → F₃} {ρ : (Dual F₃ (byCols P))}

theorem forms (hr : 3 ≤ (finrank F₃ h.coefficients)) (hρ : ρ ∈ ((h.charts.comap (byCols P).subtype).dualAnnihilator)) :
    ∃ v, (Function.support v) ⊆ s ∧ (Ax.form a P (d.indicator v)) = ρ ∧ (Ax.form a P (e.indicator v)) = ρ ∧ (Ax.form a P (f.indicator v)) = ρ ∧ (Ax.form a P (g.indicator v)) = ρ := by
  obtain ⟨v,hv,hd⟩ := h.form_one hr hρ
  obtain ⟨w,hw,he⟩ := h.roll.form_one hr hρ
  obtain ⟨m,hm,hf⟩ := h.roll.roll.form_one hr hρ
  obtain ⟨n,hn,hg⟩ := h.roll.roll.roll.form_one hr hρ
  have ht := (Function.support_add v w).trans (Set.union_subset
    (hv.trans h.first.out) (hw.trans h.second.out))
  have hu := (Function.support_add (v+w) m).trans (Set.union_subset ht (hm.trans h.third.out))
  refine ⟨v+w+m+n,(Function.support_add (v+w+m) n).trans
    (Set.union_subset hu (hn.trans h.last.out)),?_,?_,?_,?_⟩
  · rw [ind_sum,ind_sum,ind_sum,Set.indicator_eq_self.mpr hv,indicator_off h.part.st hw,
      indicator_off h.part.sv hm,indicator_off h.part.sw hn,add_zero,add_zero,add_zero,hd]
  · rw [ind_sum,ind_sum,ind_sum,Set.indicator_eq_self.mpr hw,indicator_off h.part.st.symm hv,
      indicator_off h.part.tv hm,indicator_off h.part.tw hn,zero_add,add_zero,add_zero,he]
  · rw [ind_sum,ind_sum,ind_sum,Set.indicator_eq_self.mpr hm,indicator_off h.part.sv.symm hv,
      indicator_off h.part.tv.symm hw,indicator_off h.part.vw hn,zero_add,zero_add,add_zero,hf]
  rw [ind_sum,ind_sum,ind_sum,Set.indicator_eq_self.mpr hn,indicator_off h.part.sw.symm hv,
    indicator_off h.part.tw.symm hw,indicator_off h.part.vw.symm hm,zero_add,zero_add,zero_add,hg]

end

variable (h : AxPack a b c Z₀ i P s u T d e f g)
include h

open Ax

variable {v : I → F₃} {ρ : (Dual F₃ (byCols P))}

theorem square_piece (hv : (Function.support v) ⊆ s) (Z : M F₃) :
    ((readout c Z * readout c Z * v)) + ((u \ seen (maskList c s) Z)).indicator v = v := by
  funext j
  rw [Pi.add_apply,Pi.mul_apply,Pi.mul_apply,h.all,mask_seen]
  change trace (c j * Z) * trace (c j * Z) * v j + _ = _
  by_cases hj : j ∈ s
  · by_cases ht : j ∈ seen c Z
    · rw [Scalar.square ht,Set.indicator_of_notMem (fun hh => hh.2 ⟨hj,ht⟩),one_mul,add_zero]
    rw [Set.indicator_of_mem (show j ∈ s \ (s ∩ seen c Z) from ⟨hj,fun hh => ht hh.2⟩),
      show trace (c j * Z) = 0 from not_not.mp ht,zero_mul,zero_mul,zero_add]
  rw [show v j = 0 from not_not.mp fun hn => hj (hv hn),mul_zero,
    Set.indicator_of_notMem (fun hh => hj hh.1),add_zero]

theorem annihilates (hv : (Function.support v) ⊆ s)
    (hd : (Ax.form a P (d.indicator v)) = ρ) (he : (Ax.form a P (e.indicator v)) = ρ) (hf : (Ax.form a P (f.indicator v)) = ρ) (hg : (Ax.form a P (g.indicator v)) = ρ)
    (hz : Z ∈ T) : (Ax.form a P) ((readout c Z * readout c Z * v)) = 0 := by
  by_cases hn : Z = 0
  · rw [hn,map_zero,zero_mul,zero_mul,map_zero]
  have hc := congrArg (Ax.form a P) (h.square_piece hv Z)
  rw [map_add,h.form_total hv hd he hf hg] at hc
  suffices hh : (Ax.form a P) (((u \ seen (maskList c s) Z)).indicator v) = ρ by
    exact add_right_cancel (hc.trans (by rw [hh,zero_add]))
  rcases h.identify hz hn with hh|hh|hh|hh
  · rwa [hh]
  · rwa [hh]
  · rwa [hh]
  rwa [hh]

theorem lifts (hv : (Function.support v) ⊆ s)
    (ha : ∀ Z ∈ T, (Ax.form a P) ((readout c Z * readout c Z * v)) = 0) (hz : Z ∈ T) : ((readout c Z * v)) ∈ (Ax.input b s).range := by
  rw [h.input_all]
  refine mem_dep.mpr ⟨fun _ hj => hv (fun he => hj (by rw [Pi.mul_apply,he,mul_zero])),?_⟩
  intro X hx Y hy
  have hm : (Ax.form a P) (readout c Z * readout c Y * v) = 0 := by
    have hu := ha _ (add_mem hz hy)
    rw [map_add,add_mul,mul_add,mul_add,mul_comm (readout c Y) (readout c Z),
      add_mul,add_mul,add_mul,map_add,map_add,map_add,ha Z hz,ha Y hy,zero_add,add_zero] at hu
    apply LinearMap.ext
    intro W
    exact (show ∀ x : F₃, x+x=0 → x=0 by decide) _ (DFunLike.congr_fun hu W)
  have he := DFunLike.congr_fun hm ⟨X,hx⟩
  rw [form_apply] at he
  rw [Matrix.sum_mul,trace_sum]
  refine Eq.trans (sum_congr rfl fun j _ => ?_) he
  rw [smul_mul_assoc,trace_smul,smul_eq_mul,Pi.mul_apply,Pi.mul_apply,Pi.mul_apply]
  change trace (a j * X) * (trace (c j * Z) * v j) * trace (c j * Y) =
    trace (c j * Z) * trace (c j * Y) * v j * trace (a j * X)
  ring

end AxPack

namespace Ax

variable {v w : I → F₃} {F G : ((M F₃ →ₗ[F₃] M F₃))}

def Link (b c : I → M F₃) (s : Set I) (T : Family F₃) (v : I → F₃) (F : ((M F₃ →ₗ[F₃] M F₃))) : Prop :=
  ∀ Z ∈ T, ((Ax.input b s (F Z))) = ((readout c Z * v))

omit [Fintype I] in
theorem Link.sub (hv : (Ax.Link b c s T v F)) (hw : (Ax.Link b c s T w G)) : Link b c s T (v-w) (F-G) := by
  intro Z hz
  rw [LinearMap.sub_apply,map_sub,hv Z hz,hw Z hz,mul_sub]

omit [Fintype I] in
theorem Link.read (hv : (Ax.Link b c s T v F)) (hz : Z ∈ T) (hj : j ∈ s) :
    trace (b j * F Z) = trace (c j * Z) * v j :=
  (input_on b (F Z) hj).symm.trans (congrFun (hv Z hz) j)

end Ax

namespace AxPack

open Ax

variable (h : AxPack a b c Z₀ i P s u T d e f g)
include h

variable {v : I → F₃} {F : ((M F₃ →ₗ[F₃] M F₃))} {ρ : (Dual F₃ (byCols P))}

theorem linked (hr : 3 ≤ (finrank F₃ h.coefficients)) (hρ : ρ ∈ ((h.charts.comap (byCols P).subtype).dualAnnihilator)) :
    ∃ (v : I → F₃) (F : ((M F₃ →ₗ[F₃] M F₃))), (Ax.Link b c s T v F) ∧ (Ax.form a P (d.indicator v)) = ρ ∧ (Ax.form a P (e.indicator v)) = ρ ∧ (Ax.form a P (f.indicator v)) = ρ ∧ (Ax.form a P (g.indicator v)) = ρ := by
  obtain ⟨v,hv,hd,he,hf,hg⟩ := h.forms hr hρ
  obtain ⟨U,hu⟩ := (Ax.input b s).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h.input_inj)
  refine ⟨v,U.comp ((scale v).comp (readout c)),?_,hd,he,hf,hg⟩
  intro Z hz
  change (Ax.input b s) (U (v * readout c Z)) = _
  rw [mul_comm]
  obtain ⟨B,hB⟩ := h.lifts hv (fun _ hz => h.annihilates hv hd he hf hg hz) hz
  rw [← hB,← LinearMap.comp_apply U,hu]
  rfl

theorem symmetric (hv : (Ax.Link b c s T v F)) (hz : Z ∈ T) (hy : Y ∈ T) (ν : (Ax.parameters a c P T s)) :
    (h.chart Z) ν * F Y = (h.chart Y) ν * F Z := by
  rw [actual h.toAtFrame (F Y) _ (h.chart_read hz ν).1,actual h.toAtFrame (F Z) _
    (h.chart_read hy ν).1,hv Y hy,hv Z hz]
  refine sum_congr rfl fun j _ => ?_
  rw [(h.chart_read hz ν).2,(h.chart_read hy ν).2,Pi.mul_apply,Pi.mul_apply]
  change (trace (c j * Z) * ν.val j * (trace (c j * Y) * v j)) • c j =
    (trace (c j * Y) * ν.val j * (trace (c j * Z) * v j)) • c j
  congr 1;ring

theorem first_others (hr : 3 ≤ (finrank F₃ h.coefficients)) (hk : 1 ≤ (finrank F₃ (perp (hull b (u \ d))))) (hv : (Ax.Link b c s T v F))
    (hz : Z ∈ T) (hd : d = ((u \ seen (maskList c s) Z))) : F Z ∈ byCols ((leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) ⊔ leftDirs (perp (hull b (u \ g))) : Lines F₃)) := by
  by_cases hn : Z = 0
  · rw [hn,map_zero];exact zero_mem _
  obtain ⟨Y,hy,ha⟩ := pair_inside h.two.ge hz hn
  rw [h.substitute hr hk hz hd hy ha]
  apply cPart_le.mp
  rintro _ ⟨p,rfl⟩
  refine ⟨F Y *ᵥ p,?_⟩
  apply LinearMap.ext
  intro ν
  rw [Ax.col_apply,Ax.col_apply,mulVecLin_apply,mulVec_mulVec,mulVec_mulVec,h.symmetric hv hz hy]

end AxPack

namespace Ax

variable {v w : I → F₃}
variable {F : ((M F₃ →ₗ[F₃] M F₃))}

def out (a b c : I → M F₃) (P : Lines F₃) (s d : Set I) (Y : M F₃) :
    M F₃ →ₗ[F₃] (Dual F₃ (byCols P)) where
  toFun B := (Ax.form a P) (readout c Y * d.indicator ((Ax.input b s) B))
  map_add' B C := by rw [map_add,ind_sum,mul_add,map_add]
  map_smul' t B := by rw [map_smul,show d.indicator (t • input b s B) = t • d.indicator (input b s B) by funext j;simp [Set.indicator],mul_smul_comm,map_smul];rfl

def total (a b c : I → M F₃) (P : Lines F₃) (s d e : Set I) (Z Y : M F₃) :=
  (Ax.out a b c P s d Y).prod (Ax.out a b c P s e Z)

theorem out_link (hv : (Ax.Link b c s T v F)) (hy : Y ∈ T) (hd : d ⊆ seen c Y) : (Ax.out a b c P s d Y) (F Y) = (Ax.form a P (d.indicator v)) := by
  refine congrArg (Ax.form a P) (show readout c Y * d.indicator ((Ax.input b s) (F Y)) = d.indicator v from ?_)
  rw [hv Y hy]
  funext j
  rw [Pi.mul_apply]
  by_cases hj : j ∈ d
  · rw [Set.indicator_of_mem hj,Set.indicator_of_mem hj,Pi.mul_apply,← mul_assoc,
      show readout c Y j * readout c Y j = 1 from Scalar.square (hd hj),one_mul]
  rw [Set.indicator_of_notMem hj,Set.indicator_of_notMem hj,mul_zero]

theorem out_off (hv : (Ax.Link b c s T v F)) (hz : Z ∈ T) (hd : d ⊆ (seen c Z)ᶜ) : (Ax.out a b c P s d Y) (F Z) = 0 := by
  have he : d.indicator ((Ax.input b s) (F Z)) = 0 := by
    funext j
    by_cases hj : j ∈ d
    · rw [Set.indicator_of_mem hj,hv _ hz,Pi.mul_apply,
        show readout c Z j = 0 from not_not.mp (hd hj),zero_mul];rfl
    exact Set.indicator_of_notMem hj _
  change (Ax.form a P) (readout c Y * _) = _
  rw [he,mul_zero,map_zero]

end Ax

namespace AtAxis

variable (h : AtAxis a b c Z₀ i P s u T)
include h

open Ax

theorem out_same (hy : Y ∈ T) (hB : B ∈ ((perp (hull b (u \ d))))) : (Ax.out a b c P s d Y) B = 0 := by
  have hh := actual_local h hB
  change (Ax.form a P) (readout c Y * d.indicator ((Ax.input b s) B)) = _
  rw [Set.indicator_eq_self.mpr (supported hh)]
  apply LinearMap.ext
  intro X
  rw [form_apply]
  refine Eq.trans (sum_congr rfl fun j _ => ?_) (scalar_sum hh hy X.property)
  rw [Pi.mul_apply]
  change trace (c j * Y) * (Ax.input b s) B j * _ = _
  ring

theorem out_other (ht : Disjoint d t) (hB : B ∈ ((perp (hull b (u \ t))))) : (Ax.out a b c P s d Y) B = 0 := by
  change (Ax.form a P) (readout c Y * d.indicator ((Ax.input b s) B)) = _
  rw [indicator_off ht (supported (actual_local h hB)),mul_zero,map_zero]

end AtAxis

namespace AxPack

section

open Ax

variable (h : AxPack a b c Z₀ i P s u T d e f g)
include h

theorem total_zero (hz : Z ∈ T) (hy : Y ∈ T) : ((perp (hull b (u \ d)) ⊔ perp (hull b (u \ e)) ⊔ perp (hull b (u \ f)) : Family F₃)) ≤ (Ax.total a b c P s d e Z Y).ker := by
  refine sup_le (sup_le ?_ ?_) ?_
  · intro B hB
    exact LinearMap.mem_ker.mpr (Prod.ext (h.out_same hy hB) (h.out_other h.part.st.symm hB))
  · intro B hB
    exact LinearMap.mem_ker.mpr (Prod.ext (h.out_other h.part.st hB) (h.out_same hz hB))
  intro B hB
  exact LinearMap.mem_ker.mpr (Prod.ext (h.out_other h.part.sv hB) (h.out_other h.part.tv hB))

theorem common_prod : finrank F₃ (( (h.charts.comap (byCols P).subtype).dualAnnihilator.prod (h.charts.comap (byCols P).subtype).dualAnnihilator )) = 4 := by
  let _ : Module.Free F₃ (h.charts.comap (byCols P).subtype).dualAnnihilator := Module.Free.of_divisionRing F₃ (h.charts.comap (byCols P).subtype).dualAnnihilator
  rw [(Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod,h.common_dim]

end

variable (h : AxPack a b c Z₀ i P s u T d e f g)
include h

open Ax

variable {v : I → F₃} {F : ((M F₃ →ₗ[F₃] M F₃))}

theorem seen_rest (he : e = u \ seen (maskList c s) Y) :
    d ⊆ seen c Y ∧ e ⊆ (seen c Y)ᶜ := by
  rw [mask_seen] at he
  refine ⟨?_,fun j hj hh => (he.le hj).2 ⟨h.second.out hj,hh⟩⟩
  exact fun j hj => by_contra fun hn =>
    Set.disjoint_left.mp h.part.st hj (he.ge ⟨h.first.small hj,fun hh => hn hh.2⟩)

theorem register (hv : (Ax.Link b c s T v F)) (hz : Z ∈ T) (hd : d = ((u \ seen (maskList c s) Z)))
    (hy : Y ∈ T) (he : e = u \ seen (maskList c s) Y) :
    (Ax.total a b c P s d e Z Y) (F Y) = ((Ax.form a P (d.indicator v)),0) ∧ (Ax.total a b c P s d e Z Y) (F Z) = (0,(Ax.form a P (e.indicator v))) :=
  ⟨Prod.ext (out_link hv hy (h.seen_rest he).1) (out_off hv hy (h.seen_rest he).2),
    Prod.ext (out_off hv hz (h.swap.seen_rest hd).2) (out_link hv hz (h.swap.seen_rest hd).1)⟩

theorem measure (hr : 3 ≤ (finrank F₃ h.coefficients)) (hz : Z ∈ T) (hd : d = ((u \ seen (maskList c s) Z)))
    (hy : Y ∈ T) (he : e = u \ seen (maskList c s) Y)
    (hs : ∀ (v : I → F₃) (F : ((M F₃ →ₗ[F₃] M F₃))), (Ax.Link b c s T v F) → F Z ∈ S ∧ F Y ∈ S) :
    (( (h.charts.comap (byCols P).subtype).dualAnnihilator.prod (h.charts.comap (byCols P).subtype).dualAnnihilator )) ≤ S.map (Ax.total a b c P s d e Z Y) := by
  rintro ⟨ρ,σ⟩ ⟨hρ,hσ⟩
  obtain ⟨v,F,hv,hv',_⟩ := h.linked hr hρ
  obtain ⟨w,G,hw,_,hw',_⟩ := h.linked hr hσ
  refine ⟨F Y + G Z,add_mem (hs _ _ hv).2 (hs _ _ hw).1,?_⟩
  rw [map_add,(h.register hv hz hd hy he).1,(h.register hw hz hd hy he).2,hv',hw']
  simp

end AxPack

namespace AtAxis

variable (h : AtAxis a b c Z₀ i P s u T)
include h

theorem separate_input (hd : Disjoint d e) : ((perp (hull b (u \ d)))) ⊓ (perp (hull b (u \ e))) = ⊥ := by
  refine eq_bot_iff.mpr fun B hB => ?_
  have hd' := Ax.supported (Ax.actual_local h hB.1)
  have he' := Ax.supported (Ax.actual_local h hB.2)
  exact h.input_inj ((show (Ax.input b s) B = 0 from funext fun _ =>
    not_not.mp fun hj => Set.disjoint_left.mp hd (hd' hj) (he' hj)).trans (map_zero _).symm)

end AtAxis

namespace AxPack

open Ax

variable (h : AxPack a b c Z₀ i P s u T d e f g)
include h

theorem three_dim : finrank F₃ ((perp (hull b (u \ d)) ⊔ perp (hull b (u \ e)) ⊔ perp (hull b (u \ f)) : Family F₃)) = (finrank F₃ (perp (hull b (u \ d)))) + (finrank F₃ (perp (hull b (u \ e)))) + (finrank F₃ (perp (hull b (u \ f)))) := by
  have he := finrank_sup_add_finrank_inf_eq ((perp (hull b (u \ d)))) (perp (hull b (u \ e)))
  rw [h.separate_input h.part.st,finrank_bot,add_zero] at he
  have ht := finrank_sup_add_finrank_inf_eq ((perp (hull b (u \ d)) ⊔ perp (hull b (u \ e)) : Family F₃)) (perp (hull b (u \ f)))
  have hl : ((perp (hull b (u \ d)) ⊔ perp (hull b (u \ e)) : Family F₃)) ≤ perp (hull b (u \ (d ∪ e))) :=
    sup_le (perp_anti (hull_mono b (by grind))) (perp_anti (hull_mono b (by grind)))
  have hb : ((perp (hull b (u \ d)) ⊔ perp (hull b (u \ e)) : Family F₃)) ⊓ (perp (hull b (u \ f))) = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_right _ hl).trans (h.separate_input
      (h.part.sv.union_left h.part.tv)).le)
  rw [hb,finrank_bot,add_zero,he] at ht
  exact ht

theorem seven_dim (hr : 3 ≤ (finrank F₃ h.coefficients)) (hg : (finrank F₃ (perp (hull b (u \ g)))) = 0) (hz : Z ∈ T) (hd : d = ((u \ seen (maskList c s) Z)))
    (hy : Y ∈ T) (he : e = u \ seen (maskList c s) Y)
    (hl : ((perp (hull b (u \ d)) ⊔ perp (hull b (u \ e)) ⊔ perp (hull b (u \ f)) : Family F₃)) ≤ S) (hs : ∀ (v : I → F₃) (F : ((M F₃ →ₗ[F₃] M F₃))), (Ax.Link b c s T v F) → F Z ∈ S ∧ F Y ∈ S) :
    7 ≤ finrank F₃ S := by
  have hh := finrank_mono (h.measure hr hz hd hy he hs)
  rw [h.common_prod] at hh
  have ht := finrank_mono (le_inf hl (h.total_zero hz hy))
  rw [h.three_dim] at ht
  have := h.local_three hr
  have := dim_map (Ax.total a b c P s d e Z Y) S
  omega

end AxPack

structure AxMany (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (d e f g : Set I) : Prop
    extends AxPack a b c Z₀ i P s u T d e f g where
  large : 3 ≤ finrank F₃ toAxPack.coefficients
  chosen : (finrank F₃ (perp (hull b (u \ d)))) = 2 ∧ (finrank F₃ (perp (hull b (u \ e)))) = 1 ∧ (finrank F₃ (perp (hull b (u \ f)))) = 0 ∧ (finrank F₃ (perp (hull b (u \ g)))) = 0 ∨
           (finrank F₃ (perp (hull b (u \ d)))) = 1 ∧ (finrank F₃ (perp (hull b (u \ e)))) = 1 ∧ (finrank F₃ (perp (hull b (u \ f)))) = 1 ∧ (finrank F₃ (perp (hull b (u \ g)))) = 0

namespace AxMany

variable (h : AxMany a b c Z₀ i P s u T d e f g)
include h

theorem d_pos : 1 ≤ (finrank F₃ (perp (hull b (u \ d)))) := by have := h.chosen;omega

theorem e_one : (finrank F₃ (perp (hull b (u \ e)))) = 1 := by have := h.chosen;omega

theorem g_zero : (finrank F₃ (perp (hull b (u \ g)))) = 0 := by have := h.chosen;omega

theorem g_left : ((leftDirs (perp (hull b (u \ g))))) = ⊥ := by
  refine eq_bot_iff.mpr (left_min.mpr ?_)
  rw [Submodule.finrank_eq_zero.mp h.g_zero]
  exact bot_le

omit h [Fintype I] in
theorem local_cols : ((perp (hull b (u \ d)) ⊔ perp (hull b (u \ e)) ⊔ perp (hull b (u \ f)) : Family F₃)) ≤ byCols ((leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) : Lines F₃)) := by
  rw [cols_sup,cols_sup]
  exact sup_le_sup (sup_le_sup (left_min.mp le_rfl) (left_min.mp le_rfl)) (left_min.mp le_rfl)

theorem all_cols : ((leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) : Lines F₃)) = ⊤ := by
  obtain ⟨Z,hz,_,hd⟩ := h.first.word
  obtain ⟨Y,hy,_,he⟩ := h.second.word
  have hh : 7 ≤ finrank F₃ (byCols ((leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) : Lines F₃))) := by
    refine h.seven_dim h.large h.g_zero hz hd hy he local_cols ?_
    intro v F hv
    have hu := h.first_others h.large h.d_pos hv hz hd
    have hl := h.swap.first_others h.large h.e_one.ge hv hy he
    rw [h.g_left,sup_bot_eq] at hu hl
    exact ⟨cols_sub (sup_le (le_sup_right.trans le_sup_left) le_sup_right) hu,
      cols_sub (sup_le (le_sup_left.trans le_sup_left) le_sup_right) hl⟩
  rw [cols_dim] at hh
  apply eq_top_of_finrank_eq
  have := finrank_le ((leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) : Lines F₃))
  rw [dimV] at this ⊢
  omega

theorem f_left : (finrank F₃ (leftDirs (perp (hull b (u \ f))))) = (finrank F₃ (perp (hull b (u \ f)))) := by
  by_cases hf : 1 ≤ (finrank F₃ (perp (hull b (u \ f))))
  · exact (h.roll.roll.local_exact h.large hf).1
  have he : (leftDirs (perp (hull b (u \ f)))) = ⊥ := by
    refine eq_bot_iff.mpr (left_min.mpr ?_)
    rw [Submodule.finrank_eq_zero.mp (show (finrank F₃ (perp (hull b (u \ f)))) = 0 by omega)]
    exact bot_le
  rw [he,finrank_bot]
  omega

theorem col_sum : (finrank F₃ (leftDirs (perp (hull b (u \ d))))) + (finrank F₃ (leftDirs (perp (hull b (u \ e))))) + (finrank F₃ (leftDirs (perp (hull b (u \ f))))) = 3 := by
  rw [(h.local_exact h.large h.d_pos).1,(h.roll.local_exact h.large h.e_one.ge).1,h.f_left]
  have := h.local_three h.large
  rw [h.g_zero,add_zero] at this
  exact this

theorem twins : finrank F₃ ((leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) : Lines F₃)) = (finrank F₃ (leftDirs (perp (hull b (u \ e))))) + (finrank F₃ (leftDirs (perp (hull b (u \ f))))) ∧ finrank F₃ ((leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ f))) : Lines F₃)) = (finrank F₃ (leftDirs (perp (hull b (u \ d))))) + (finrank F₃ (leftDirs (perp (hull b (u \ f))))) ∧
    finrank F₃ ((leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ e))) : Lines F₃)) = (finrank F₃ (leftDirs (perp (hull b (u \ d))))) + (finrank F₃ (leftDirs (perp (hull b (u \ e))))) := by
  have ht := h.all_cols
  have he := h.col_sum
  generalize leftDirs (perp (hull b (u \ d))) = U, leftDirs (perp (hull b (u \ e))) = V, leftDirs (perp (hull b (u \ f))) = W at ht he ⊢
  have hl := dim_join (U ⊔ V) W
  have hw := dim_join U (V ⊔ W)
  have hv := dim_join V (U ⊔ W)
  rw [ht,finrank_top,dimV] at hl
  rw [← sup_assoc,ht,finrank_top,dimV] at hw
  rw [← sup_assoc,sup_comm V U,ht,finrank_top,dimV] at hv
  refine ⟨le_antisymm (dim_join _ _) (Nat.le_of_add_le_add_left (a := finrank F₃ U) ?_),
    le_antisymm (dim_join _ _) (Nat.le_of_add_le_add_left (a := finrank F₃ V) ?_),
    le_antisymm (dim_join _ _) (Nat.le_of_add_le_add_right (b := finrank F₃ W) ?_)⟩
  · rw [← Nat.add_assoc,he];exact hw
  · rw [← Nat.add_assoc,Nat.add_comm (finrank F₃ V),he];exact hv
  · rw [he];exact hl

theorem meet_first : ((leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) : Lines F₃)) ⊓ ((leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ f))) : Lines F₃)) = (leftDirs (perp (hull b (u \ f)))) := by
  refine (eq_of_le_of_finrank_le (le_inf le_sup_right le_sup_right) ?_).symm
  have he : ((leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) : Lines F₃)) ⊔ ((leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ f))) : Lines F₃)) = ⊤ := by rw [← h.all_cols];grind
  have HH : finrank F₃ (((leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) : Lines F₃)) ⊔ ((leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ f))) : Lines F₃)) : Lines F₃) + finrank F₃ (((leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) : Lines F₃)) ⊓ ((leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ f))) : Lines F₃)) : Lines F₃) =
      finrank F₃ ((leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) : Lines F₃)) + finrank F₃ ((leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ f))) : Lines F₃)) := finrank_sup_add_finrank_inf_eq _ _
  rw [he,finrank_top,dimV,h.twins.1,h.twins.2.1] at HH
  refine Nat.le_of_add_le_add_left (HH.le.trans ?_)
  refine le_of_eq (Eq.trans ?_ (congrArg (· + _) h.col_sum));ac_rfl

theorem meet_last : ((leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ f))) : Lines F₃)) ⊓ ((leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ e))) : Lines F₃)) = ((leftDirs (perp (hull b (u \ d))))) := by
  refine (eq_of_le_of_finrank_le (le_inf le_sup_left le_sup_left) ?_).symm
  have he : ((leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ f))) : Lines F₃)) ⊔ ((leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ e))) : Lines F₃)) = ⊤ := by rw [← h.all_cols];grind
  have HH : finrank F₃ (((leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ f))) : Lines F₃)) ⊔ ((leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ e))) : Lines F₃)) : Lines F₃) + finrank F₃ (((leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ f))) : Lines F₃)) ⊓ ((leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ e))) : Lines F₃)) : Lines F₃) =
      finrank F₃ ((leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ f))) : Lines F₃)) + finrank F₃ ((leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ e))) : Lines F₃)) := finrank_sup_add_finrank_inf_eq _ _
  rw [he,finrank_top,dimV,h.twins.2.1,h.twins.2.2] at HH
  refine Nat.le_of_add_le_add_left (HH.le.trans ?_)
  refine le_of_eq (Eq.trans ?_ (congrArg (· + _) h.col_sum))
  rw [Nat.add_comm (_ + _) (_ + _), Nat.add_assoc (_ + _)]
  exact congrArg (_ + ·) (Nat.add_comm _ _)

theorem meet_bot : (leftDirs (perp (hull b (u \ f)))) ⊓ ((leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ e))) : Lines F₃)) = ⊥ := by
  apply Submodule.finrank_eq_zero.mp
  have HH : finrank F₃ ((leftDirs (perp (hull b (u \ f)))) ⊔ ((leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ e))) : Lines F₃)) : Lines F₃) + finrank F₃ ((leftDirs (perp (hull b (u \ f)))) ⊓ ((leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ e))) : Lines F₃)) : Lines F₃) =
      (finrank F₃ (leftDirs (perp (hull b (u \ f))))) + finrank F₃ ((leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ e))) : Lines F₃)) := finrank_sup_add_finrank_inf_eq _ _
  rw [sup_comm,h.all_cols,finrank_top,dimV,h.twins.2.2] at HH
  refine Nat.add_left_cancel (HH.trans ?_)
  rw [add_zero]
  refine Eq.trans ?_ h.col_sum
  ac_rfl

end AxMany

namespace Ax

variable {v w : I → F₃}

omit [Fintype I] in
theorem rect_union (L Q : Lines F₃) (hp : finrank F₃ P = 1) :
    rectangle (L ⊔ Q) P = rectangle L P ⊔ rectangle Q P := by
  apply le_antisymm
  · intro X hx
    obtain ⟨p,hp',he⟩ := line_shape hp
    have hu : Xᵀ ∈ turn (rectangle (L ⊔ Q) P) := by change Xᵀᵀ ∈ rectangle (L ⊔ Q) P;rwa [transpose_transpose]
    rw [turn_box,he,ray_rectangle _ hp',Submodule.map_sup] at hu
    obtain ⟨_,hY,_,hZ,hYZ⟩ := mem_sup.mp hu
    rw [← ray_rectangle _ hp',← he] at hY hZ
    refine mem_sup.mpr ⟨_,⟨flip_cols.mpr hY.2,flip_rows.mpr hY.1⟩,
      _,⟨flip_cols.mpr hZ.2,flip_rows.mpr hZ.1⟩,?_⟩
    simpa using congrArg Matrix.transpose hYZ
  exact sup_le (le_inf (inf_le_left.trans (cols_sub le_sup_left)) inf_le_right)
    (le_inf (inf_le_left.trans (cols_sub le_sup_right)) inf_le_right)

end Ax

namespace AtGroup

variable (h : AtGroup a b c Z₀ i P s u T g)
include h

open Ax

theorem reach_row (hl : (finrank F₃ (leftDirs (perp (hull b (u \ g))))) = (finrank F₃ (perp (hull b (u \ g))))) :
    (perp (hull b (u \ g))).map (LinearMap.mulRight F₃ Z₀) = rectangle ((leftDirs (perp (hull b (u \ g))))) (normal P) := by
  refine eq_of_le_of_finrank_le ?_ ?_
  · rintro _ ⟨B,hB,rfl⟩
    refine ⟨cols_sends le_rfl ((left_min.mp le_rfl) hB) Z₀,flip_cols.mp ?_⟩
    rw [LinearMap.mulRight_apply,transpose_mul,h.normal_eq]
    exact cols_sends le_rfl (flip_cols.mpr (row_space _)) _
  rw [rect_line _ h.line,hl]
  by_cases hm : 2 ≤ (finrank F₃ (perp (hull b (u \ g))))
  · obtain ⟨B,hB,C,hC,hb,hc,ha⟩ := h.split_six (h.cut_two (Set.Subset.refl _) hm).1
    have hu := h.hit_apart (h.dyad_short hB hb) (h.dyad_short hC hc) ha
    rw [le_antisymm h.at_most_two hm,← hu.dim]
    exact finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr ⟨B,hB,rfl⟩)
      ((span_singleton_le_iff_mem _ _).mpr ⟨C,hC,rfl⟩))
  by_cases hp : (finrank F₃ (perp (hull b (u \ g)))) = 0
  · rw [hp];exact Nat.zero_le _
  obtain ⟨B,hB,hb⟩ := h.pick_short (by omega) (by omega)
  exact (show (finrank F₃ (perp (hull b (u \ g)))) ≤ 1 by omega).trans
    ((finrank_span_singleton (h.hits_nonzero hb)).ge.trans
      (finrank_mono ((span_singleton_le_iff_mem _ _).mpr ⟨B,hB,rfl⟩)))

end AtGroup

namespace AxMany

variable (h : AxMany a b c Z₀ i P s u T d e f g)
include h

open Ax

theorem reach_all : ((perp (hull b (u \ d)) ⊔ perp (hull b (u \ e)) ⊔ perp (hull b (u \ f)) : Family F₃)).map (LinearMap.mulRight F₃ Z₀) = (byRows (normal P)) := by
  rw [Submodule.map_sup,Submodule.map_sup,h.first.reach_row (h.local_exact h.large h.d_pos).1,
    h.second.reach_row (h.roll.local_exact h.large h.e_one.ge).1,h.third.reach_row h.f_left,
    ← rect_union _ _ h.line,← rect_union _ _ h.line,h.all_cols]
  exact le_antisymm inf_le_right (fun _ hx => ⟨mem_cols.mpr (fun _ => mem_top),hx⟩)

theorem reduce (B : M F₃) : ∃ C ∈ ((perp (hull b (u \ d)) ⊔ perp (hull b (u \ e)) ⊔ perp (hull b (u \ f)) : Family F₃)), B * Z₀ = C * Z₀ := by
  have ht : B * Z₀ ∈ (byRows (normal P)) := by
    rw [← flip_cols,transpose_mul,h.normal_eq]
    exact cols_sends le_rfl (flip_cols.mpr (row_space _)) _
  obtain ⟨C,hC,hc⟩ := h.reach_all.ge ht
  exact ⟨C,hC,hc.symm⟩

end AxMany

namespace AtGroup

variable (h : AtGroup a b c Z₀ i P s u T g)
include h

open Ax

theorem single_link (hB : B ∈ (perp (hull b (u \ g)))) (hy : Y ∈ T) (hg : g ⊆ seen c Y) :
    ∃ (v : I → F₃) (F : ((M F₃ →ₗ[F₃] M F₃))), (Ax.Link b c s T v F) ∧ F Y = B ∧ ∀ Z ∈ T, F Z ∈ (perp (hull b (u \ g))) := by
  obtain ⟨j,hj⟩ := (Set.ncard_pos (Set.toFinite _)).mp h.one
  obtain ⟨X,hx,hx',ht⟩ := h.word
  have hh : g ⊆ (seen c X)ᶜ := fun k hk hu =>
    (ht.le hk).2 ((mask_seen c s X).ge ⟨h.out hk,hu⟩)
  have ha : Apart F₃ X Y := ⟨hx',fun hn => hh hj
    ((active_line _ _).le (seen_active c hn (hg hj)))⟩
  let F : ((M F₃ →ₗ[F₃] M F₃)) :=
    { toFun := fun Z => (trace (c j * Z) / trace (c j * Y)) • B
      map_add' := fun Z W => by rw [mul_add,trace_add,add_div,add_smul]
      map_smul' := fun r Z => by rw [mul_smul_comm,trace_smul,smul_eq_mul,mul_div_assoc,smul_smul];rfl }
  let v := readout c Y * (Ax.input b s) B
  have hf : F Y = B := by
    change (trace (c j * Y) / trace (c j * Y)) • B = _
    rw [div_self (hg hj),one_smul]
  have hf' : F X = 0 := by
    change (trace (c j * X) / trace (c j * Y)) • B = _
    rw [show trace (c j * X) = 0 from not_not.mp (hh hj),zero_div,zero_smul]
  have hm : readout c X * v = 0 := by
    funext k
    change trace (c k * X) * (trace (c k * Y) * (Ax.input b s) B k) = 0
    by_cases hk : (Ax.input b s) B k = 0
    · rw [hk,mul_zero,mul_zero]
    rw [show trace (c k * X) = 0 from not_not.mp (hh (supported (actual_local h.toAtAxis hB) hk)),zero_mul]
  have hn : readout c Y * v = (Ax.input b s) B := by
    funext k
    change trace (c k * Y) * (trace (c k * Y) * (Ax.input b s) B k) = _
    by_cases hk : (Ax.input b s) B k = 0
    · rw [hk,mul_zero,mul_zero]
    rw [← mul_assoc,Scalar.square (hg (supported (actual_local h.toAtAxis hB) hk)),one_mul]
  refine ⟨v,F,?_,hf,fun _ _ => smul_mem _ _ hB⟩
  intro Z hz
  obtain ⟨_,hr,_,ht,hz'⟩ := mem_sup.mp ((ha.basis h.two hx hy).ge hz)
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hr
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp ht
  rw [← hz',map_add,map_smul,map_smul,hf',hf,smul_zero,zero_add,map_smul,map_add,
    map_smul,map_smul,add_mul,smul_mul_assoc,smul_mul_assoc,hm,hn,smul_zero,zero_add]

end AtGroup

namespace AxMany

variable (h : AxMany a b c Z₀ i P s u T d e f g)
include h

open Ax

variable {v : I → F₃} {F : ((M F₃ →ₗ[F₃] M F₃))}

theorem correct_link (hB : B ∈ ((perp (hull b (u \ d)) ⊔ perp (hull b (u \ e)) ⊔ perp (hull b (u \ f)) : Family F₃))) (hy : Y ∈ T) (hg : g = u \ seen (maskList c s) Y) :
    ∃ (v : I → F₃) (F : ((M F₃ →ₗ[F₃] M F₃))), (Ax.Link b c s T v F) ∧ F Y = B ∧ ∀ Z ∈ T, F Z ∈ ((perp (hull b (u \ d)) ⊔ perp (hull b (u \ e)) ⊔ perp (hull b (u \ f)) : Family F₃)) := by
  obtain ⟨_,hu,C,hc,rfl⟩ := mem_sup.mp hB
  obtain ⟨A,ha,B,hb,rfl⟩ := mem_sup.mp hu
  obtain ⟨v,F,hv,hv',hv''⟩ := h.first.single_link ha hy (h.flip.switch.seen_rest hg).1
  obtain ⟨w,G,hw,hw',hw''⟩ := h.second.single_link hb hy (h.roll.switch.seen_rest hg).1
  obtain ⟨t,H,ht,ht',ht''⟩ := h.third.single_link hc hy (h.roll.roll.seen_rest hg).1
  refine ⟨v+w+t,F+G+H,?_,?_,?_⟩
  · intro Z hz
    rw [LinearMap.add_apply,LinearMap.add_apply,map_add,map_add,hv _ hz,hw _ hz,
      ht _ hz,mul_add,mul_add]
  · rw [LinearMap.add_apply,LinearMap.add_apply,hv',hw',ht']
  intro Z hz
  exact mem_sup.mpr ⟨_,mem_sup.mpr ⟨_,hv'' Z hz,_,hw'' Z hz,rfl⟩,_,ht'' Z hz,rfl⟩

theorem adjust (hv : (Ax.Link b c s T v F)) (hy : Y ∈ T) (hg : g = u \ seen (maskList c s) Y) :
    ∃ (w : I → F₃) (G : ((M F₃ →ₗ[F₃] M F₃))), (Ax.Link b c s T w G) ∧ G Y * Z₀ = 0 ∧ ∀ Z ∈ T, F Z - G Z ∈ ((perp (hull b (u \ d)) ⊔ perp (hull b (u \ e)) ⊔ perp (hull b (u \ f)) : Family F₃)) := by
  obtain ⟨B,hB,hb⟩ := h.reduce (F Y)
  obtain ⟨t,H,ht,ht',ht''⟩ := h.correct_link hB hy hg
  refine ⟨v-t,F-H,hv.sub ht,?_,?_⟩
  · rw [LinearMap.sub_apply,ht',Matrix.sub_mul,hb,sub_self]
  intro Z hz
  rw [LinearMap.sub_apply,sub_sub_cancel]
  exact ht'' _ hz

end AxMany

namespace AxPack

variable (h : AxPack a b c Z₀ i P s u T d e f g)
include h

open Ax

variable {v : I → F₃} {F : ((M F₃ →ₗ[F₃] M F₃))}

theorem product_others (hr : 3 ≤ (finrank F₃ h.coefficients)) (hk : 1 ≤ (finrank F₃ (perp (hull b (u \ d))))) (hv : (Ax.Link b c s T v F))
    (hy : Y ∈ T) (hg : g = u \ seen (maskList c s) Y)
    (ho : F Y * Z₀ = 0) (hx : X ∈ T) : F X * Z₀ ∈ byCols ((leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) ⊔ leftDirs (perp (hull b (u \ g))) : Lines F₃)) := by
  obtain ⟨Z,hz,hz',hd⟩ := h.first.word
  have ha := h.first.word_apart h.part.sw hz' hd hg
  obtain ⟨_,hr',_,ht,he⟩ := mem_sup.mp ((ha.basis h.two hz hy).ge hx)
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hr'
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp ht
  rw [← he,map_add,map_smul,map_smul,add_mul,smul_mul_assoc,smul_mul_assoc,ho,
    smul_zero,add_zero]
  exact smul_mem _ _ (cols_sends le_rfl (h.first_others hr hk hv hz hd) _)

end AxPack

namespace AxMany

open Ax

variable (h : AxMany a b c Z₀ i P s u T d e f g)
include h

variable {v : I → F₃} {F : ((M F₃ →ₗ[F₃] M F₃))}

theorem product_zero (hv : (Ax.Link b c s T v F)) (hy : Y ∈ T) (hg : g = u \ seen (maskList c s) Y)
    (ho : F Y * Z₀ = 0) (hx : X ∈ T) : F X * Z₀ = 0 := by
  have hd := h.product_others h.large h.d_pos hv hy hg ho hx
  have he := h.swap.product_others h.large h.e_one.ge hv hy hg ho hx
  rw [h.g_left,sup_bot_eq] at hd he
  have hh : cPart (F X * Z₀) ≤ (leftDirs (perp (hull b (u \ f)))) := h.meet_first.le.trans' (le_inf (cPart_le.mpr hd) (cPart_le.mpr he))
  have hl : (leftDirs (perp (hull b (u \ f)))) ⊓ ((leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ e))) : Lines F₃)) = ⊥ := h.meet_bot
  have ht : cPart (F X * Z₀) ≤ ⊥ := by
    by_cases hf : 1 ≤ (finrank F₃ (perp (hull b (u \ f))))
    · have hp := h.switch.swap.product_others h.large hf hv hy hg ho hx
      rw [h.g_left,sup_bot_eq] at hp
      exact (le_inf hh (cPart_le.mpr hp)).trans hl.le
    have hu := h.f_left
    exact hh.trans (Submodule.finrank_eq_zero.mp (show (finrank F₃ (leftDirs (perp (hull b (u \ f))))) = 0 by omega)).le
  by_contra hn
  have hm := finrank_mono ht
  rw [cPart_dim,finrank_bot] at hm
  exact (rank_nonzero hn).not_ge hm

end AxMany

namespace AtFrame

variable (h : AtFrame a b c Z₀ i P s u)
include h

open Ax

variable {v : I → F₃} {F : ((M F₃ →ₗ[F₃] M F₃))}

theorem sym_second (hv : (Ax.Link b c s T v F)) (ho : ∀ X ∈ T, F X * Z₀ = 0)
    (hy : Y ∈ T) (hz : Z ∈ T) : F Z * Y = F Y * Z := by
  rw [h.formula.cycle.output,h.formula.cycle.output]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ s
  · rw [hv.read hz hj,hv.read hy hj]
    congr 1;ring
  have hh {X : M F₃} (hx : X ∈ T) : trace (b j * F X) = 0 :=
    not_not.mp fun ht => h.product_hit (j := j) (B := F X) ⟨hj,ht⟩ (ho X hx)
  rw [hh hz,hh hy,zero_mul,zero_mul]

omit h [Fintype I] in
theorem prod_in (hy : Y ∈ (byRows (normal P))) (B : M F₃) : B * Y ∈ (byRows (normal P)) := by
  rw [← flip_cols,transpose_mul]
  exact cols_sends le_rfl (flip_cols.mpr hy) _

end AtFrame

def Ax.sides (b : I → M F₃) (u d e f : Set I) (Z₀ Z Y X : M F₃) := (((LinearMap.mulRight F₃ Z₀).ker ⊓ (byCols (leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))))).comap (LinearMap.mulRight F₃ Z) ⊓ (byCols (leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ f))))).comap (LinearMap.mulRight F₃ Y) ⊓ (byCols (leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ e))))).comap (LinearMap.mulRight F₃ X) : Family F₃))

namespace AxMany

variable (h : AxMany a b c Z₀ i P s u T d e f g)
include h

open Ax

section

variable {v : I → F₃} {F : ((M F₃ →ₗ[F₃] M F₃))}

theorem third_others (hv : (Ax.Link b c s T v F)) (hx : X ∈ T) (hf : f = u \ seen (maskList c s) X) :
    F X ∈ byCols ((leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ e))) : Lines F₃)) := by
  by_cases hn : 1 ≤ (finrank F₃ (perp (hull b (u \ f))))
  · have hh := h.switch.swap.first_others h.large hn hv hx hf
    rwa [h.g_left,sup_bot_eq] at hh
  have hh := h.all_cols
  have he := h.f_left
  rw [Submodule.finrank_eq_zero.mp (show (finrank F₃ (leftDirs (perp (hull b (u \ f))))) = 0 by omega),sup_bot_eq] at hh
  rw [hh]
  exact mem_cols.mpr (fun _ => mem_top)

theorem second_sides (hv : (Ax.Link b c s T v F)) (ho : ∀ X ∈ T, F X * Z₀ = 0)
    (hz : Z ∈ T) (hd : d = ((u \ seen (maskList c s) Z))) (hy : Y ∈ T) (he : e = u \ seen (maskList c s) Y)
    (hx : X ∈ T) (hf : f = u \ seen (maskList c s) X)
    {U : M F₃} (hu : U ∈ T) : F U ∈ (Ax.sides b u d e f Z₀ Z Y X) := by
  have h₁ := h.first_others h.large h.d_pos hv hz hd
  have h₂ := h.swap.first_others h.large h.e_one.ge hv hy he
  rw [h.g_left,sup_bot_eq] at h₁ h₂
  refine ⟨⟨⟨ho _ hu,(show F U * Z ∈ byCols ((leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) : Lines F₃)) from ?_)⟩,(show F U * Y ∈ byCols ((leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ f))) : Lines F₃)) from ?_)⟩,
    (show F U * X ∈ byCols ((leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ e))) : Lines F₃)) from ?_)⟩
  · rw [h.sym_second hv ho hz hu];exact cols_sends le_rfl h₁ _
  · rw [h.sym_second hv ho hy hu];exact cols_sends le_rfl h₂ _
  rw [h.sym_second hv ho hx hu];exact cols_sends le_rfl (h.third_others hv hx hf) _

end

theorem full_plane : T ⊔ F₃ ∙ Z₀ = (byRows (normal P)) := by
  refine eq_of_le_of_finrank_le (sup_le h.pencil
    ((span_singleton_le_iff_mem _ _).mpr (by rw [h.normal_eq];exact row_space _))) ?_
  rw [dim_extend h.away,h.two,rows_dim,h.line]

theorem detect (hz : Z ∈ T) (hz' : Z ≠ 0) (hd : d = ((u \ seen (maskList c s) Z)))
    (hy : Y ∈ T) (he : e = u \ seen (maskList c s) Y)
    (h₀ : B * Z₀ = 0) (h₁ : B * Z = 0) (h₂ : B * Y = 0) : B = 0 := by
  have ha := h.first.word_apart h.part.st hz' hd he
  have hl : (byRows (normal P)) ≤ (LinearMap.mulLeft F₃ B).ker := by
    rw [← h.full_plane,← ha.basis h.two hz hy]
    exact sup_le (sup_le ((span_singleton_le_iff_mem _ _).mpr h₁)
      ((span_singleton_le_iff_mem _ _).mpr h₂)) ((span_singleton_le_iff_mem _ _).mpr h₀)
  obtain ⟨q,hq,hq'⟩ := nonzero_of_dim h.line.ge
  ext j k
  have hh : B * dy (Pi.single k 1) q = 0 := hl (dy_rows hq _)
  rw [dy,mul_vecMulVec] at hh
  have ht : B *ᵥ Pi.single k 1 = 0 := by_contra fun hn => dy_ne hn hq' hh
  simpa using congrFun ht j

theorem last_limit (hz : Z ∈ T) (hz' : Z ≠ 0) (hd : d = ((u \ seen (maskList c s) Z)))
    (hy : Y ∈ T) (hx : X ∈ T) (hf : f = u \ seen (maskList c s) X) :
    (((Ax.sides b u d e f Z₀ Z Y X ⊓ (LinearMap.mulRight F₃ Z).ker) : Family F₃)).map ((LinearMap.mulRight F₃ Y)) ≤ rectangle ((leftDirs (perp (hull b (u \ d))))) (normal P) := by
  rintro _ ⟨B,hB,rfl⟩
  have ha := h.first.word_apart h.part.sv hz' hd hf
  have hh : T ≤ (byCols ((leftDirs (perp (hull b (u \ d))) ⊔ leftDirs (perp (hull b (u \ e))) : Lines F₃))).comap (LinearMap.mulLeft F₃ B) := by
    rw [← ha.basis h.two hz hx]
    refine sup_le ((span_singleton_le_iff_mem _ _).mpr ?_) ((span_singleton_le_iff_mem _ _).mpr hB.1.2)
    apply mem_comap.mpr
    change B * Z ∈ _
    rw [show B * Z = 0 from hB.2]
    exact zero_mem _
  refine ⟨cPart_le.mp ?_,AtFrame.prod_in (h.pencil hy) _⟩
  rw [← h.meet_last]
  exact le_inf (cPart_le.mpr hB.1.1.2) (cPart_le.mpr (hh hy))

theorem sides_limit (hz : Z ∈ T) (hz' : Z ≠ 0) (hd : d = ((u \ seen (maskList c s) Z)))
    (hy : Y ∈ T) (he : e = u \ seen (maskList c s) Y)
    (hx : X ∈ T) (hf : f = u \ seen (maskList c s) X) :
    finrank F₃ (Ax.sides b u d e f Z₀ Z Y X) ≤ 3 := by
  have hh : (((Ax.sides b u d e f Z₀ Z Y X ⊓ (LinearMap.mulRight F₃ Z).ker) : Family F₃)) ⊓ ((LinearMap.mulRight F₃ Y)).ker = ⊥ := eq_bot_iff.mpr fun _ hB =>
    h.detect hz hz' hd hy he hB.1.1.1.1.1 hB.1.2 hB.2
  have hu := dim_map ((LinearMap.mulRight F₃ Y)) (((Ax.sides b u d e f Z₀ Z Y X ⊓ (LinearMap.mulRight F₃ Z).ker) : Family F₃))
  rw [hh,finrank_bot,add_zero] at hu
  have h₁ := finrank_mono (h.last_limit hz hz' hd hy hx hf)
  rw [rect_line _ h.line,hu] at h₁
  have ht : (Ax.sides b u d e f Z₀ Z Y X).map ((LinearMap.mulRight F₃ Z)) ≤ rectangle ((leftDirs (perp (hull b (u \ e))) ⊔ leftDirs (perp (hull b (u \ f))) : Lines F₃)) (normal P) := by
    rintro _ ⟨B,hB,rfl⟩
    exact ⟨hB.1.1.2,AtFrame.prod_in (h.pencil hz) _⟩
  have h₂ := finrank_mono ht
  rw [rect_line _ h.line,h.twins.1] at h₂
  rw [← dim_map ((LinearMap.mulRight F₃ Z)) (Ax.sides b u d e f Z₀ Z Y X)]
  exact (Nat.add_le_add h₂ h₁).trans (by
    rw [Nat.add_comm,← Nat.add_assoc];exact h.col_sum.le)

theorem impossible : False := by
  obtain ⟨Z,hz,hz',hd⟩ := h.first.word
  obtain ⟨Y,hy,_,he⟩ := h.second.word
  obtain ⟨X,hx,_,hf⟩ := h.third.word
  obtain ⟨U,hu,_,hg⟩ := h.last.word
  have hh : 7 ≤ finrank F₃ (((perp (hull b (u \ d)) ⊔ perp (hull b (u \ e)) ⊔ perp (hull b (u \ f)) : Family F₃)) ⊔ (Ax.sides b u d e f Z₀ Z Y X) : Family F₃) := by
    refine h.seven_dim h.large h.g_zero hz hd hy he le_sup_left ?_
    intro v F hv
    obtain ⟨w,G,hw,ho,ht⟩ := h.adjust hv hu hg
    have hh (W : M F₃) (hW : W ∈ T) := h.product_zero hw hu hg ho hW
    exact ⟨mem_sup.mpr ⟨_,ht _ hz,_,h.second_sides hw hh hz hd hy he hx hf hz,sub_add_cancel _ _⟩,
      mem_sup.mpr ⟨_,ht _ hy,_,h.second_sides hw hh hz hd hy he hx hf hy,sub_add_cancel _ _⟩⟩
  have h₁ := hh.trans (dim_join ((perp (hull b (u \ d)) ⊔ perp (hull b (u \ e)) ⊔ perp (hull b (u \ f)) : Family F₃)) (Ax.sides b u d e f Z₀ Z Y X))
  rw [h.three_dim] at h₁
  have h₂ := h.sides_limit hz hz' hd hy he hx hf
  have := h.local_three h.large
  omega

end AxMany

namespace AtAxis

variable (h : AtAxis a b c Z₀ i P s u T)
include h

theorem coefficient_bound : (finrank F₃ h.coefficients) ≤ 2 := by
  by_contra! hr
  obtain ⟨_,_,_,_,hp⟩ := h.pack
  obtain ⟨_,_,_,_,ht,hk⟩ := hp.regroup hr
  exact AxMany.impossible ⟨ht,hr,hk⟩

end AtAxis

namespace Ax

variable {v w : I → F₃}

def quad (a c : I → M F₃) (P : Lines F₃) (T : Family F₃) (s : Set I) : Space F₃ I :=
  (pad s).range ⊓ ⨅ Z : T, ((form a P).comp (scale (readout c Z.val * readout c Z.val))).ker

def nullForm (a : I → M F₃) (P : Lines F₃) (d : Set I) : Space F₃ I :=
  (pad d).range ⊓ (form a P).ker

theorem mem_quad : v ∈ (Ax.quad a c P T s) ↔ (Function.support v) ⊆ s ∧ ∀ Z ∈ T, (Ax.form a P) ((readout c Z * readout c Z * v)) = 0 := by
  simp only [quad,Submodule.mem_inf,padded,mem_iInf,LinearMap.mem_ker,LinearMap.comp_apply,Subtype.forall]
  rfl

theorem width_form (a : I → M F₃) (P : Lines F₃) (d : Set I) :
    readWidth a (byCols P) d ≤ finrank F₃ (((pad d).range).map (Ax.form a P)) := by
  let f := (words a d).comp (byCols P).subtype
  have hh : f.dualMap.range ≤ ((pad d).range).map (Ax.form a P) := by
    rintro _ ⟨ρ,rfl⟩
    obtain ⟨v,hv,he⟩ := form_lift (a := a) (d := d) (ρ := f.dualMap ρ) (by
      intro X hx
      change ρ (f X) = _
      rw [show f X = 0 from funext fun j => mem_perp_hull.mp hx.2 _ j.property,map_zero])
    exact ⟨v,padded.mpr hv,he⟩
  have := finrank_mono hh
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range,show f.range = (byCols P).map (words a d)
    by rw [LinearMap.range_comp,range_subtype]] at this
  exact this

theorem null_dim (h : AtGroup a b c Z₀ i P s u T g) : finrank F₃ ((Ax.nullForm a P) g) ≤ (finrank F₃ (perp (hull b (u \ g)))) := by
  have hh := dim_map (Ax.form a P) (pad g).range
  rw [LinearMap.finrank_range_of_inj (pad_inj _),finrank_pi,Set.fintypeCard_eq_ncard] at hh
  have := width_form a P g
  have := h.cut_dim (Set.Subset.refl _)
  unfold nullForm
  omega

end Ax

namespace AtGroup

variable (h : AtGroup a b c Z₀ i P s u T g)
include h

open Ax

variable {v : I → F₃} {ρ : (Dual F₃ (byCols P))}

theorem quad_piece (hv : v ∈ (Ax.quad a c P T s)) : (Ax.form a P) (g.indicator v) = (Ax.form a P) v := by
  obtain ⟨Z,hz,_,hg⟩ := h.word
  have hh : ((readout c Z * readout c Z * v)) + g.indicator v = v := by
    rw [hg,h.all,mask_seen]
    funext j
    rw [Pi.add_apply,Pi.mul_apply,Pi.mul_apply]
    change trace (c j * Z) * trace (c j * Z) * v j + _ = _
    by_cases hj : j ∈ s
    · by_cases ht : j ∈ seen c Z
      · rw [Scalar.square ht,Set.indicator_of_notMem (fun hh => hh.2 ⟨hj,ht⟩),one_mul,add_zero]
      rw [Set.indicator_of_mem (show j ∈ s \ (s ∩ seen c Z) from ⟨hj,fun hh => ht hh.2⟩),
        show trace (c j * Z) = 0 from not_not.mp ht,zero_mul,zero_mul,zero_add]
    rw [show v j = 0 from not_not.mp fun hn => hj ((mem_quad.mp hv).1 hn),mul_zero,
      Set.indicator_of_notMem (fun hh => hj hh.1),add_zero]
  have := congrArg (Ax.form a P) hh
  rwa [map_add,(mem_quad.mp hv).2 _ hz,zero_add] at this

theorem quad_null (hv : v ∈ ((Ax.quad a c P T s ⊓ (Ax.form a P).ker : Space F₃ I))) : g.indicator v ∈ (Ax.nullForm a P) g :=
  ⟨padded.mpr Set.support_indicator_subset,(h.quad_piece hv.1).trans hv.2⟩

theorem quad_omit (hρ : ρ ∈ ((Ax.quad a c P T s).map (Ax.form a P))) (X : byCols P) (hx : X.val ∈ omitOn a (byCols P) g) : ρ X = 0 := by
  obtain ⟨v,hv,rfl⟩ := hρ
  rw [← h.quad_piece hv,form_apply]
  refine sum_eq_zero fun j _ => ?_
  by_cases hj : j ∈ g
  · rw [mem_perp_hull.mp hx.2 _ hj,mul_zero]
  rw [Set.indicator_of_notMem hj,zero_mul]

end AtGroup

namespace AxPack

variable (h : AxPack a b c Z₀ i P s u T d e f g)
include h

open Ax

variable {v : I → F₃} {ρ : (Dual F₃ (byCols P))}

theorem quad_le : ((Ax.quad a c P T s).map (Ax.form a P)) ≤ ((h.charts.comap (byCols P).subtype).dualAnnihilator) := by
  intro ρ hρ
  obtain ⟨Z,hz,hz',hd⟩ := h.first.word
  obtain ⟨Y,hy,_,he⟩ := h.second.word
  have ha := h.first.word_apart h.part.st hz' hd he
  refine (Submodule.mem_dualAnnihilator _).mpr fun X hx => ?_
  change X.val ∈ h.charts at hx
  rw [← h.two_charts hz hy ha] at hx
  obtain ⟨A,hA,B,hB,hX⟩ := mem_sup.mp hx
  have hd' := h.first.chart_sub hz hd hA
  have he' := h.second.chart_sub hy he hB
  rw [show X = (⟨A,hd'.1⟩ : byCols P) + ⟨B,he'.1⟩ from Subtype.ext hX.symm,map_add,
    h.first.quad_omit hρ _ hd',h.second.quad_omit hρ _ he',zero_add]

theorem quad_bound : (finrank F₃ ((Ax.quad a c P T s).map (Ax.form a P))) ≤ 2 := (finrank_mono h.quad_le).trans h.common_dim.le

theorem quad_dim : finrank F₃ (Ax.quad a c P T s) ≤ (finrank F₃ ((Ax.quad a c P T s).map (Ax.form a P))) + (finrank F₃ (perp (hull b (u \ d)))) + (finrank F₃ (perp (hull b (u \ e)))) + (finrank F₃ (perp (hull b (u \ f)))) + (finrank F₃ (perp (hull b (u \ g)))) := by
  have hh : ((Ax.quad a c P T s ⊓ (Ax.form a P).ker : Space F₃ I)) ≤ (Ax.nullForm a P) d ⊔ (Ax.nullForm a P) e ⊔ (Ax.nullForm a P) f ⊔ (Ax.nullForm a P) g := by
    intro v hv
    have h₁ := Set.disjoint_union_left.mpr ⟨h.part.sv,h.part.tv⟩
    have h₂ := Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨h.part.sw,h.part.tw⟩,h.part.vw⟩
    have hh : (d ∪ e ∪ f ∪ g).indicator v = v :=
      Set.indicator_eq_self.mpr (by rw [h.part.cover,h.all];exact (mem_quad.mp hv.1).1)
    rw [Set.indicator_union_of_disjoint h₂,Set.indicator_union_of_disjoint h₁,
      Set.indicator_union_of_disjoint h.part.st] at hh
    exact mem_sup.mpr ⟨_,mem_sup.mpr ⟨_,mem_sup.mpr ⟨_,h.first.quad_null hv,_,h.second.quad_null hv,rfl⟩,
      _,h.third.quad_null hv,rfl⟩,_,h.last.quad_null hv,hh⟩
  have he := (finrank_mono hh).trans (dim_join _ _)
  have := dim_join ((Ax.nullForm a P) d ⊔ (Ax.nullForm a P) e) ((Ax.nullForm a P) f)
  have := dim_join ((Ax.nullForm a P) d) ((Ax.nullForm a P) e)
  have := null_dim h.first;have := null_dim h.second;have := null_dim h.third;have := null_dim h.last
  have := dim_map (Ax.form a P) (Ax.quad a c P T s)
  omega

end AxPack

namespace AtAxis

variable (h : AtAxis a b c Z₀ i P s u T)
include h

open Ax

section

variable {v : I → F₃}

theorem quad_of_inputs (hv : (Function.support v) ⊆ s)
    (hu : ∀ Z ∈ T, ((readout c Z * v)) ∈ (input b s).range) : v ∈ (Ax.quad a c P T s) := by
  refine mem_quad.mpr ⟨hv,fun Z hz => ?_⟩
  apply LinearMap.ext
  intro X
  have hh := hu Z hz
  rw [h.input_all] at hh
  rw [form_apply]
  refine Eq.trans (sum_congr rfl fun j _ => ?_) (scalar_sum hh hz X.property)
  rw [Pi.mul_apply,Pi.mul_apply,Pi.mul_apply]
  change trace (c j * Z) * trace (c j * Z) * v j * _ =
    _ * (trace (c j * Z) * _) * _
  ring

theorem quad_pair (hz : Z ∈ T) (hy : Y ∈ T) (ha : Apart F₃ Z Y)
    (he : ∀ j ∈ s, trace (c j * Y) * trace (b j * A) = trace (c j * Z) * trace (b j * B)) :
    ∃ v ∈ (Ax.quad a c P T s), readout c Z * v = input b s A ∧ readout c Y * v = input b s B := by
  have hh := ha.seen_union h.two hz hy (maskList c s)
  rw [h.union,h.all,mask_seen,mask_seen] at hh
  have hs : ∀ j, ∃ t : F₃, (t ≠ 0 → j ∈ s) ∧ input b s A j = trace (c j * Z) * t ∧
      input b s B j = trace (c j * Y) * t := by
    intro j
    by_cases hj : j ∈ s
    · rw [input_on b A hj,input_on b B hj]
      have h₀ := he j hj
      rcases hh.ge hj with hj'|hj'
      · have hk : trace (c j * Z) ≠ 0 := hj'.2
        refine ⟨trace (b j * A) / trace (c j * Z),fun _ => hj,?_,?_⟩
        · rw [mul_div_cancel₀ _ hk]
        rw [← mul_div_assoc,eq_div_iff hk,mul_comm,h₀]
      have hk : trace (c j * Y) ≠ 0 := hj'.2
      refine ⟨trace (b j * B) / trace (c j * Y),fun _ => hj,?_,?_⟩
      · rw [← mul_div_assoc,eq_div_iff hk,mul_comm,h₀]
      rw [mul_div_cancel₀ _ hk]
    refine ⟨0,fun h => (h rfl).elim,?_,?_⟩
    · rw [mul_zero];exact not_not.mp fun hk => hj (((input_scope b s A).le hk).1)
    rw [mul_zero];exact not_not.mp fun hk => hj (((input_scope b s B).le hk).1)
  choose v hv using hs
  have hA : readout c Z * v = input b s A := funext fun j => (hv j).2.1.symm
  have hB : readout c Y * v = input b s B := funext fun j => (hv j).2.2.symm
  refine ⟨v,h.quad_of_inputs (fun j => (hv j).1) ?_,hA,hB⟩
  intro X hx
  rw [← ha.basis h.two hz hy] at hx
  obtain ⟨_,hr,_,ht,rfl⟩ := mem_sup.mp hx
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hr
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp ht
  rw [map_add,map_smul,map_smul,add_mul,smul_mul_assoc,smul_mul_assoc,hA,hB]
  exact ⟨r • A + t • B,by rw [map_add,map_smul,map_smul]⟩

end

theorem extra_le : (finrank F₃ (Ax.dep b c ⊤ T s)) ≤ 1 + finrank F₃ (Ax.quad a c P T s) := by
  obtain ⟨Z,hz,Y,hy,ha⟩ := some_pair h.two.ge
  let f (U : M F₃) := (scale (words c s U)).comp (words b s)
  let r := (f Y).coprod (-(f Z))
  have hr : r.range ≤ (relations b c (byCols ⊤) T s) := by
    rintro _ ⟨⟨A,B⟩,rfl⟩
    change f Y A + -f Z B ∈ _
    exact add_mem (raw_sub b c _ s hy ⟨_,⟨A,cPart_le.mp le_top,rfl⟩,rfl⟩)
      (neg_mem (raw_sub b c _ s hz ⟨_,⟨B,cPart_le.mp le_top,rfl⟩,rfl⟩))
  obtain ⟨U,hu⟩ := (input b s).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h.input_inj)
  let p := (U.comp (scale (readout c Z))).prod (U.comp (scale (readout c Y)))
  have he : r.ker ≤ (Ax.quad a c P T s).map p := by
    rintro ⟨A,B⟩ h₀
    have hh := sub_eq_zero.mp (show f Y A - f Z B = 0 by
      rw [sub_eq_add_neg];exact h₀)
    obtain ⟨v,hv,hv₁,hv₂⟩ := h.quad_pair hz hy ha (fun j hj => congrFun hh ⟨j,hj⟩)
    refine ⟨v,hv,?_⟩
    change (U (readout c Z * v),U (readout c Y * v)) = (A,B)
    rw [hv₁,hv₂,← LinearMap.comp_apply U,← LinearMap.comp_apply U,hu]
    rfl
  have hh := r.finrank_range_add_finrank_ker
  rw [Module.finrank_prod,show finrank F₃ (M F₃) = 9 by
    unfold M;rw [finrank_matrix,finrank_self];decide] at hh
  have := finrank_mono hr
  have := finrank_mono he
  have := dim_map p (Ax.quad a c P T s)
  have h₀ := dep_dim b c ⊤ T s
  rw [h.outside] at h₀
  omega

theorem extra_base : ((byCols P).map (readout a)) ≤ (Ax.dep b c ⊤ T s) := by
  rintro _ ⟨A,hA,rfl⟩
  refine mem_dep.mpr ⟨fun _ hj => h.outer.le (seen_active a hA hj),?_⟩
  intro X _ Z hz
  have hl := h.pencil
  rw [← perp_cols] at hl
  have he : (∑ j, (trace (b j * X) * readout a A j) • c j) = A * X := by
    rw [h.formula.output]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_comm];rfl
  rw [he]
  exact mem_perp'.mp (hl hz) _ (cols_sends le_rfl hA X)

theorem base_six : finrank F₃ ((byCols P).map (readout a)) = 6 := by rw [dim_inj _ _ h.formula.detect,h.six]

end AtAxis

namespace AxPack

variable (h : AxPack a b c Z₀ i P s u T d e f g)
include h

theorem extra_dim : (finrank F₃ (Ax.dep b c ⊤ T s)) ≤ 1 + (finrank F₃ ((Ax.quad a c P T s).map (Ax.form a P))) + (finrank F₃ (perp (hull b (u \ d)))) + (finrank F₃ (perp (hull b (u \ e)))) + (finrank F₃ (perp (hull b (u \ f)))) + (finrank F₃ (perp (hull b (u \ g)))) := by
  have := h.extra_le;have := h.quad_dim;omega

theorem extra_count : (finrank F₃ (Ax.dep b c ⊤ T s)) ≤ 3 + (finrank F₃ (perp (hull b (u \ d)))) + (finrank F₃ (perp (hull b (u \ e)))) + (finrank F₃ (perp (hull b (u \ f)))) + (finrank F₃ (perp (hull b (u \ g)))) := by
  have := h.extra_dim;have := h.quad_bound;omega

end AxPack

namespace Ax

section

variable {v w : I → F₃}
variable {ν μ : (Ax.parameters a c P T s)} {F G : (M F₃ × M F₃)}

def weave (c : I → M F₃) (v w : I → F₃) : ((M F₃ × M F₃)) →ₗ[F₃] (I → F₃) :=
  ((scale v).comp (readout c)).coprod ((scale w).comp (readout c))

omit [Fintype I] in
theorem weave_apply (c : I → M F₃) (v w : I → F₃) (F : (M F₃ × M F₃)) (j : I) :
    weave c v w F j = v j * trace (c j * F.1) + w j * trace (c j * F.2) := rfl

omit [Fintype I] in
theorem weave_supported (ν μ : (Ax.parameters a c P T s)) (F : (M F₃ × M F₃)) : Function.support ((Ax.weave c ν.val μ.val) F) ⊆ s := by
  intro j hj
  exact by_contra fun hn => hj (by
    rw [weave_apply,show ν.val j = 0 from not_not.mp fun ht => hn (ν.property.1 ht),
      show μ.val j = 0 from not_not.mp fun ht => hn (μ.property.1 ht),zero_mul,zero_mul,zero_add])

theorem weave_sum (h : AtAxis a b c Z₀ i P s u T) (ν μ : (Ax.parameters a c P T s)) (F : (M F₃ × M F₃))
    (hz : Z ∈ T) :
    F.1 * (h.chart Z ν) + F.2 * (h.chart Z μ) = ∑ j, ((Ax.weave c ν.val μ.val) F j * trace (c j * Z)) • b j := by
  rw [h.formula.cycle.cycle.output,h.formula.cycle.cycle.output,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← add_smul,weave_apply,(h.chart_read hz ν).2,(h.chart_read hz μ).2]
  congr 1;ring

theorem weave_mem (h : AtAxis a b c Z₀ i P s u T)
    (he : ∀ Z ∈ T, F.1 * (h.chart Z ν) + F.2 * (h.chart Z μ) = 0) : (Ax.weave c ν.val μ.val) F ∈ (Ax.dep b c ⊤ T s) := by
  refine mem_dep.mpr ⟨weave_supported ν μ F,?_⟩
  intro X _ Z hz
  have hh := he Z hz
  rw [weave_sum h _ _ _ hz] at hh
  have ht := congrArg (fun A => trace (A * X)) hh
  rw [Matrix.sum_mul,trace_sum,zero_mul,trace_zero] at ht
  rw [Matrix.sum_mul,trace_sum]
  refine Eq.trans (sum_congr rfl fun j _ => ?_) ht
  rw [smul_mul_assoc,trace_smul,smul_eq_mul,smul_mul_assoc,trace_smul,smul_eq_mul]
  ring

end

def strand (A : M F₃) (P : Lines F₃) : Submodule F₃ ((M F₃ × M F₃)) :=
  (byRows (normal P)).comap ((LinearMap.id : ((M F₃ →ₗ[F₃] M F₃))).coprod (LinearMap.mulRight F₃ A))

def pairSpace (a c : I → M F₃) (P : Lines F₃) (A : M F₃) (v w : I → F₃) :
    Submodule F₃ ((M F₃ × M F₃)) :=
  strand A P ⊓ ((byCols P).map (readout a)).comap (weave c v w) ⊓ ((byCols P).map (readout a)).comap (weave c w (-v))

omit [Fintype I] in
theorem strand_iff {F : (M F₃ × M F₃)} : F ∈ (Ax.strand A P) ↔ F.1 + F.2 * A ∈ (byRows (normal P)) := Iff.rfl

end Ax

structure AxSpin (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (A : M F₃) (ν μ : (Ax.parameters a c P T s)) : Prop
    extends AtAxis a b c Z₀ i P s u T where
  basis : Apart F₃ ν μ
  rot : ∀ Z ∈ T, A * toAtAxis.chart Z ν = toAtAxis.chart Z μ
  inside_a : ∀ p ∈ P, A *ᵥ p ∈ P
  sq : ∀ p ∈ P, A *ᵥ (A *ᵥ p) = -p
  small : (finrank F₃ (Ax.dep b c ⊤ T s)) ≤ 7

namespace Ax

variable {v w : I → F₃}
variable {F : (M F₃ × M F₃)}

theorem vanish_iff : X ∈ (byRows (normal P)) ↔ ∀ p ∈ P, X *ᵥ p = 0 := by
  constructor
  · intro hx p hp
    exact funext fun l => normal_mem.mp (mem_rows.mp hx l) _ hp
  intro hh
  exact mem_rows.mpr fun l => normal_mem.mpr fun p hp => congrFun (hh p hp) l

theorem strand_neg (hF : F ∈ (Ax.strand A P)) (hp : p ∈ P) : F.1 *ᵥ p = -(F.2 *ᵥ (A *ᵥ p)) := by
  have hh := vanish_iff.mp (strand_iff.mp hF) p hp
  rwa [add_mulVec,← mulVec_mulVec,add_eq_zero_iff_eq_neg] at hh

theorem strand_dim (A : M F₃) (hp : finrank F₃ (normal P) = 1) :
    12 ≤ finrank F₃ (Ax.strand A P) := by
  let f := (LinearMap.id : ((M F₃ →ₗ[F₃] M F₃))).coprod (LinearMap.mulRight F₃ A)
  have he : (byRows (normal P)) ≤ f.range := fun X _ => ⟨(X,0),by
    change X + 0 * A = X
    rw [zero_mul,add_zero]⟩
  have hk : f.ker ≤ (Ax.strand A P) := by
    intro F hF;change f F ∈ (byRows (normal P))
    rw [LinearMap.mem_ker.mp hF];exact zero_mem _
  have hx := dim_map f (Ax.strand A P)
  rw [inf_eq_right.mpr hk,show (Ax.strand A P).map f = (byRows (normal P)) from
    (map_comap_eq _ _).trans (inf_eq_right.mpr he),rows_dim,hp] at hx
  have hh := f.finrank_range_add_finrank_ker
  have hf := finrank_le (f.range)
  rw [Module.finrank_prod] at hh
  rw [show finrank F₃ (M F₃) = 9 by unfold M;rw [finrank_matrix,finrank_self];decide] at hh hf
  omega

end Ax

namespace AxSpin

open Ax

variable {ν μ : (Ax.parameters a c P T s)} {F G : (M F₃ × M F₃)}
variable (h : AxSpin a b c Z₀ i P s u T A ν μ)
include h

theorem turn_cols (hx : X ∈ byCols P) : A * X ∈ byCols P := by
  apply cPart_le.mp
  rintro _ ⟨p,rfl⟩
  rw [mulVecLin_apply,← mulVec_mulVec]
  exact h.inside_a _ (column_value hx _)

theorem turn_sq (hx : X ∈ byCols P) : A * (A * X) = -X := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec,← mulVec_mulVec,neg_mulVec,h.sq _ (column_value hx _)]

omit h [Fintype I] in
theorem pair_neg (hF : F ∈ (Ax.strand A P)) (hx : X ∈ byCols P) : F.1 * X = -(F.2 * (A * X)) := by
  have hh := normal_product hx (strand_iff.mp hF)
  rwa [add_mul,mul_assoc,add_eq_zero_iff_eq_neg] at hh

theorem words_left : (Ax.strand A P).map (Ax.weave c ν.val μ.val) ≤ (Ax.dep b c ⊤ T s) := by
  rintro _ ⟨F,hF,rfl⟩
  refine weave_mem h.toAtAxis ?_
  intro Z hz
  rw [pair_neg hF (h.chart_read hz ν).1,h.rot Z hz,neg_add_cancel]

theorem words_right : (Ax.strand A P).map (Ax.weave c μ.val (-ν.val)) ≤ (Ax.dep b c ⊤ T s) := by
  rintro _ ⟨F,hF,rfl⟩
  change weave c μ.val (-ν).val F ∈ _
  refine weave_mem h.toAtAxis ?_
  intro Z hz
  rw [map_neg,← h.rot Z hz,pair_neg hF (h.turn_cols (h.chart_read hz ν).1),
    h.turn_sq (h.chart_read hz ν).1,neg_add_cancel]

end AxSpin

namespace AtAxis

variable (h : AtAxis a b c Z₀ i P s u T)
include h

theorem word_kernel {E : Type} [AddCommGroup E] [Module F₃ E] [FiniteDimensional F₃ E]
    {W : Submodule F₃ E} {f : E →ₗ[F₃] (I → F₃)} (hf : W.map f ≤ (Ax.dep b c ⊤ T s)) :
    finrank F₃ W + 6 ≤ finrank F₃ (W ⊓ ((byCols P).map (readout a)).comap f : Submodule F₃ E) + (finrank F₃ (Ax.dep b c ⊤ T s)) := by
  have hh := dim_map ((byCols P).map (readout a)).mkQ (Ax.dep b c ⊤ T s)
  rw [ker_mkQ,inf_eq_right.mpr h.extra_base,h.base_six] at hh
  have he := dim_map (((byCols P).map (readout a)).mkQ.comp f) W
  rw [LinearMap.ker_comp,ker_mkQ,map_comp] at he
  have := finrank_mono (map_mono (f := ((byCols P).map (readout a)).mkQ) hf)
  omega

end AtAxis

namespace AxSpin

open Ax

variable {ν μ : (Ax.parameters a c P T s)} {F G : (M F₃ × M F₃)}
variable (h : AxSpin a b c Z₀ i P s u T A ν μ)
include h

theorem ten_maps : 10 ≤ finrank F₃ (Ax.pairSpace a c P A ν.val μ.val) := by
  have := h.word_kernel h.words_left
  have := h.word_kernel ((map_mono (p := (Ax.strand A P) ⊓ ((byCols P).map (readout a)).comap (Ax.weave c ν.val μ.val)) inf_le_left).trans h.words_right)
  have := strand_dim A h.line
  have := h.small
  unfold pairSpace
  omega

theorem read_left (hF : F ∈ (Ax.pairSpace a c P A ν.val μ.val)) : ((h.undo.comp (Ax.weave c ν.val μ.val))) F ∈ byCols P ∧ readout a (((h.undo.comp (Ax.weave c ν.val μ.val))) F) = (Ax.weave c ν.val μ.val) F := by
  obtain ⟨X,hx,he⟩ := (show (Ax.weave c ν.val μ.val) F ∈ ((byCols P).map (readout a)) from hF.1.2)
  rw [LinearMap.comp_apply,← he,h.undo_read]
  exact ⟨hx,rfl⟩

theorem read_right (hF : F ∈ (Ax.pairSpace a c P A ν.val μ.val)) : ((h.undo.comp (Ax.weave c μ.val (-ν.val)))) F ∈ byCols P ∧ readout a (((h.undo.comp (Ax.weave c μ.val (-ν.val)))) F) = (Ax.weave c μ.val (-ν.val)) F := by
  obtain ⟨X,hx,he⟩ := (show (Ax.weave c μ.val (-ν.val)) F ∈ ((byCols P).map (readout a)) from hF.2)
  rw [LinearMap.comp_apply,← he,h.undo_read]
  exact ⟨hx,rfl⟩

theorem left_sym (hF : F ∈ (Ax.pairSpace a c P A ν.val μ.val)) (hG : G ∈ (Ax.pairSpace a c P A ν.val μ.val)) :
    G.2 * (((h.undo.comp (Ax.weave c μ.val (-ν.val))) - (LinearMap.mulLeft F₃ A).comp (h.undo.comp (Ax.weave c ν.val μ.val)))) F = F.2 * (((h.undo.comp (Ax.weave c μ.val (-ν.val))) - (LinearMap.mulLeft F₃ A).comp (h.undo.comp (Ax.weave c ν.val μ.val)))) G := by
  have he {H J : (M F₃ × M F₃)} (hh : H ∈ (Ax.pairSpace a c P A ν.val μ.val)) (hj : J ∈ (Ax.pairSpace a c P A ν.val μ.val)) :
      J.2 * (((h.undo.comp (Ax.weave c μ.val (-ν.val))) - (LinearMap.mulLeft F₃ A).comp (h.undo.comp (Ax.weave c ν.val μ.val)))) H = ∑ j, (trace (c j * J.1) * (Ax.weave c ν.val μ.val) H j + trace (c j * J.2) * (Ax.weave c μ.val (-ν.val)) H j) • b j := by
    change J.2 * (((h.undo.comp (Ax.weave c μ.val (-ν.val)))) H - A * ((h.undo.comp (Ax.weave c ν.val μ.val))) H) = _
    rw [mul_sub,← neg_eq_iff_eq_neg.mpr (pair_neg hj.1.1 (h.read_left hh).1),
      sub_neg_eq_add,add_comm,h.formula.cycle.cycle.output,h.formula.cycle.cycle.output,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← add_smul,← (h.read_left hh).2,← (h.read_right hh).2];rfl
  rw [he hF hG,he hG hF]
  refine sum_congr rfl fun j _ => ?_
  simp only [weave_apply,Pi.neg_apply]
  congr 1;ring

theorem right_sym (hF : F ∈ (Ax.pairSpace a c P A ν.val μ.val)) (hG : G ∈ (Ax.pairSpace a c P A ν.val μ.val)) :
    G.1 * (((h.undo.comp (Ax.weave c μ.val (-ν.val))) - (LinearMap.mulLeft F₃ A).comp (h.undo.comp (Ax.weave c ν.val μ.val)))) F = F.1 * (((h.undo.comp (Ax.weave c μ.val (-ν.val))) - (LinearMap.mulLeft F₃ A).comp (h.undo.comp (Ax.weave c ν.val μ.val)))) G := by
  have he {H J : (M F₃ × M F₃)} (hh : H ∈ (Ax.pairSpace a c P A ν.val μ.val)) (hj : J ∈ (Ax.pairSpace a c P A ν.val μ.val)) :
      J.1 * (((h.undo.comp (Ax.weave c μ.val (-ν.val))) - (LinearMap.mulLeft F₃ A).comp (h.undo.comp (Ax.weave c ν.val μ.val)))) H = ∑ j, (trace (c j * J.1) * (Ax.weave c μ.val (-ν.val)) H j - trace (c j * J.2) * (Ax.weave c ν.val μ.val) H j) • b j := by
    change J.1 * (((h.undo.comp (Ax.weave c μ.val (-ν.val)))) H - A * ((h.undo.comp (Ax.weave c ν.val μ.val))) H) = _
    rw [mul_sub,pair_neg hj.1.1 (h.turn_cols (h.read_left hh).1),
      h.turn_sq (h.read_left hh).1,mul_neg,neg_neg,h.formula.cycle.cycle.output,
      h.formula.cycle.cycle.output,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sub_smul,← (h.read_left hh).2,← (h.read_right hh).2];rfl
  rw [he hF hG,he hG hF]
  refine sum_congr rfl fun j _ => ?_
  simp only [weave_apply,Pi.neg_apply]
  congr 1;ring

theorem apart (hp : p ∈ P) (h₀ : p ≠ 0) : Apart F₃ p (A *ᵥ p) := by
  refine ⟨h₀,?_⟩
  rintro hh
  obtain ⟨r,hr⟩ := mem_span_singleton.mp hh
  have he := h.sq p hp
  rw [← hr,mulVec_smul,← hr,smul_smul] at he
  have ht : (r*r+1) • p = 0 := by rw [add_smul,he,one_smul,neg_add_cancel]
  exact ((show ∀ x : F₃, x*x+1 ≠ 0 by decide) r) ((smul_eq_zero.mp ht).resolve_right h₀)

theorem vanish (hF : F ∈ (Ax.strand A P)) (hp : p ∈ P) (h₀ : p ≠ 0)
    (h₁ : F.1 *ᵥ p = 0) (h₂ : F.2 *ᵥ p = 0) : F ∈ ((byRows (normal P)).prod (byRows (normal P))) := by
  have ht : F.2 ∈ (byRows (normal P)) := by
    refine vanish_iff.mpr fun x hx => ?_
    have he := (strand_neg hF hp).symm.trans h₁
    rw [neg_eq_zero] at he
    rw [← (h.apart hp h₀).basis h.plane hp (h.inside_a p hp)] at hx
    obtain ⟨_,hr,_,ht,rfl⟩ := mem_sup.mp hx
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hr
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp ht
    rw [mulVec_add,mulVec_smul,mulVec_smul,h₂,he,smul_zero,smul_zero,zero_add]
  exact ⟨vanish_iff.mpr fun _ hx => (strand_neg hF hx).trans
    (by rw [vanish_iff.mp ht _ (h.inside_a _ hx),neg_zero]),ht⟩

theorem vanish_dim : finrank F₃ ((byRows (normal P)).prod (byRows (normal P))) = 6 := by
  rw [(Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod,rows_dim,h.line]

theorem difference (hF : F ∈ (Ax.pairSpace a c P A ν.val μ.val)) (x : V F₃) : (((h.undo.comp (Ax.weave c μ.val (-ν.val))) - (LinearMap.mulLeft F₃ A).comp (h.undo.comp (Ax.weave c ν.val μ.val)))) F *ᵥ x = 0 := by
  by_contra hn
  have hp : (((h.undo.comp (Ax.weave c μ.val (-ν.val))) - (LinearMap.mulLeft F₃ A).comp (h.undo.comp (Ax.weave c ν.val μ.val)))) F *ᵥ x ∈ P :=
    column_value (sub_mem (h.read_right hF).1 (h.turn_cols (h.read_left hF).1)) _
  let f := (evalColumn x).comp (((h.undo.comp (Ax.weave c μ.val (-ν.val))) - (LinearMap.mulLeft F₃ A).comp (h.undo.comp (Ax.weave c ν.val μ.val))))
  have he : (Ax.pairSpace a c P A ν.val μ.val) ⊓ f.ker ≤ ((byRows (normal P)).prod (byRows (normal P))) := by
    intro G hG
    have hh : (((h.undo.comp (Ax.weave c μ.val (-ν.val))) - (LinearMap.mulLeft F₃ A).comp (h.undo.comp (Ax.weave c ν.val μ.val)))) G *ᵥ x = 0 := hG.2
    refine h.vanish hG.1.1.1 hp hn ?_ ?_
    · rw [mulVec_mulVec,h.right_sym hF hG.1,← mulVec_mulVec,hh,mulVec_zero]
    rw [mulVec_mulVec,h.left_sym hF hG.1,← mulVec_mulVec,hh,mulVec_zero]
  have := finrank_mono he
  rw [h.vanish_dim] at this
  have hh := finrank_le ((Ax.pairSpace a c P A ν.val μ.val).map f)
  rw [show finrank F₃ (V F₃) = 3 by unfold V;rw [finrank_pi];decide] at hh
  have := dim_map f (Ax.pairSpace a c P A ν.val μ.val)
  have := h.ten_maps
  omega

theorem pair_relation (hF : F ∈ (Ax.pairSpace a c P A ν.val μ.val)) : ((h.undo.comp (Ax.weave c μ.val (-ν.val)))) F = A * ((h.undo.comp (Ax.weave c ν.val μ.val))) F := by
  apply sub_eq_zero.mp
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [zero_mulVec]
  exact h.difference hF _

end AxSpin

namespace AtAxis

variable (h : AtAxis a b c Z₀ i P s u T)
include h

open Ax

variable {ν : (Ax.parameters a c P T s)}

theorem atom_span : T ⊔ F₃ ∙ Z₀ = (byRows (normal P)) := by
  refine eq_of_le_of_finrank_le (sup_le h.pencil
    ((span_singleton_le_iff_mem _ _).mpr (by rw [h.normal_eq];exact row_space _))) ?_
  rw [dim_extend h.away,h.two,rows_dim,h.line]

theorem atom_only (hn : ν ≠ 0) (hx : X ∈ (byRows (normal P)))
    (he : ∀ j, ν.val j * trace (c j * X) = 0) : X ∈ F₃ ∙ Z₀ := by
  rw [← h.atom_span] at hx
  obtain ⟨Z,hz,_,hy,rfl⟩ := mem_sup.mp hx
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hy
  by_cases hh : Z = 0
  · rw [hh,zero_add];exact mem_span_singleton.mpr ⟨_,rfl⟩
  apply False.elim
  refine hn (h.chart_inj hz hh (h.formula.detect (funext fun j => ?_)))
  rw [map_zero,map_zero]
  change trace (a j * (h.chart Z ν)) = 0
  rw [(h.chart_read hz ν).2,mul_comm]
  by_cases hj : j ∈ s
  · have ht := he j
    rw [mul_add,mul_smul_comm,trace_add,trace_smul,
      show trace (c j * Z₀) = 0 from not_not.mp fun ht => (h.seen_eq.le ht) hj,smul_zero,add_zero] at ht
    exact ht
  rw [show ν.val j = 0 from not_not.mp fun ht => hj (ν.property.1 ht),zero_mul]

theorem no_action (ν : (Ax.parameters a c P T s)) (he : ∀ j, ν.val j * trace (c j * X) = 0)
    (hz : Z ∈ T) : X * (h.chart Z ν) = 0 := by
  rw [h.formula.cycle.cycle.output]
  refine sum_eq_zero fun j _ => ?_
  rw [(h.chart_read hz ν).2,mul_comm _ (ν.val j),← mul_assoc,mul_comm _ (ν.val j),he,zero_mul,zero_smul]

end AtAxis

namespace AxSpin

open Ax

variable {ν μ : (Ax.parameters a c P T s)} {F G : (M F₃ × M F₃)}
variable (h : AxSpin a b c Z₀ i P s u T A ν μ)
include h

theorem no_pair (hF : F ∈ (Ax.pairSpace a c P A ν.val μ.val)) (he : ((h.undo.comp (Ax.weave c ν.val μ.val))) F = 0) :
    F ∈ (F₃ ∙ Z₀).prod (F₃ ∙ Z₀) := by
  have hh : ∀ j, ν.val j * trace (c j * F.1) = 0 ∧ ν.val j * trace (c j * F.2) = 0 := by
    have hu := (h.read_left hF).2.symm
    rw [he,map_zero] at hu
    have hv := (h.read_right hF).2.symm
    rw [h.pair_relation hF,he,mul_zero,map_zero] at hv
    intro j
    have h₁ := congrFun hu j
    have h₂ := congrFun hv j
    rw [weave_apply,Pi.zero_apply] at h₁
    rw [weave_apply,Pi.neg_apply,Pi.zero_apply] at h₂
    exact (show ∀ x y v w : F₃, x*v+y*w=0 → y*v + -x*w=0 → x*v=0 ∧ x*w=0 by decide) _ _ _ _ h₁ h₂
  obtain ⟨Z,hz,hn⟩ := nonzero_of_dim (show 1 ≤ finrank F₃ T by rw [h.two];decide)
  obtain ⟨p,hp⟩ : ∃ p, (h.chart Z ν) *ᵥ p ≠ 0 := by
    by_contra! h₁
    exact h.basis.1 (h.chart_inj hz hn (by
      rw [map_zero];exact Matrix.ext_of_mulVec_single fun j => by rw [h₁,zero_mulVec]))
  have h₁ := h.vanish hF.1.1 (column_value (h.chart_read hz ν).1 p) hp
    (by rw [mulVec_mulVec,h.no_action ν (fun j => (hh j).1) hz,zero_mulVec])
    (by rw [mulVec_mulVec,h.no_action ν (fun j => (hh j).2) hz,zero_mulVec])
  exact ⟨h.atom_only h.basis.1 h₁.1 (fun j => (hh j).1),h.atom_only h.basis.1 h₁.2 (fun j => (hh j).2)⟩

theorem impossible : False := by
  have hw : (Ax.pairSpace a c P A ν.val μ.val) ⊓ ((h.undo.comp (Ax.weave c ν.val μ.val))).ker ≤ (F₃ ∙ Z₀).prod (F₃ ∙ Z₀) := fun _ hF => h.no_pair hF.1 hF.2
  have hf : (Ax.pairSpace a c P A ν.val μ.val).map ((h.undo.comp (Ax.weave c ν.val μ.val))) ≤ byCols P := by
    rintro _ ⟨_,hF,rfl⟩
    exact (h.read_left hF).1
  have := finrank_mono hf
  rw [h.six] at this
  have hh := finrank_mono hw
  rw [(Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod,
    finrank_span_singleton (show Z₀ ≠ 0 from fun he => h.away (he ▸ zero_mem _))] at hh
  have := h.ten_maps
  have := dim_map ((h.undo.comp (Ax.weave c ν.val μ.val))) (Ax.pairSpace a c P A ν.val μ.val)
  omega

end AxSpin

namespace Ax

variable {v w : I → F₃}

theorem turn_pair (ha : Apart F₃ p q) :
    ∃ A : M F₃, A *ᵥ p = q ∧ A *ᵥ q = -p := by
  obtain ⟨l,hl,hl'⟩ := Splice.extract ha
  obtain ⟨m,hm,hm'⟩ := Splice.extract ha.symm
  refine ⟨LinearMap.toMatrix' (l.smulRight q - m.smulRight p),?_ ,?_⟩ <;>
    rw [LinearMap.toMatrix'_mulVec] <;> simp [hl,hl',hm,hm']

theorem turn_good (ha : Apart F₃ p q) (hp : p ∈ P) (hq : q ∈ P) (hd : finrank F₃ P = 2)
    (hx : A *ᵥ p = q) (hy : A *ᵥ q = -p) (hr : r ∈ P) :
    A *ᵥ r ∈ P ∧ A *ᵥ (A *ᵥ r) = -r := by
  obtain ⟨s,t,rfl⟩ := ha.expand hd hp hq hr
  rw [mulVec_add,mulVec_smul,mulVec_smul,hx,hy]
  refine ⟨add_mem (smul_mem _ _ hq) (smul_mem _ _ (neg_mem hp)),?_⟩
  rw [mulVec_add,mulVec_smul,mulVec_smul,mulVec_neg,hx,hy,smul_neg,smul_neg,neg_add]

end Ax

namespace AtAxis

variable (h : AtAxis a b c Z₀ i P s u T)
include h

open Ax

variable {ν μ : (Ax.parameters a c P T s)} {F G : (((Ax.parameters a c P T s) →ₗ[F₃] V F₃))}

theorem coeff_in (hf : F ∈ (h.coefficients)) (ν : (Ax.parameters a c P T s)) : F ν ∈ P := by
  obtain ⟨Z,hz,Y,hy,ha⟩ := some_pair h.two.ge
  rw [← h.coeff_eq hz hy ha] at hf
  obtain ⟨_,⟨p,rfl⟩,_,⟨q,rfl⟩,rfl⟩ := mem_sup.mp hf
  rw [LinearMap.add_apply,Ax.col_apply,Ax.col_apply]
  exact add_mem (column_value (h.chart_read hz ν).1 p) (column_value (h.chart_read hy ν).1 q)

theorem coeff_nonzero : ∃ F ∈ (h.coefficients), F ≠ 0 := by
  obtain ⟨Z,hz,hz',_⟩ := h.best
  obtain ⟨ν,hν⟩ := nonzero_of_dim (A := (⊤ : Submodule F₃ (Ax.parameters a c P T s))) (by rw [finrank_top,h.two_j];decide)
  by_contra! hh
  have he : ν = 0 := by
    refine h.chart_inj hz hz' ?_
    rw [map_zero]
    apply Matrix.ext_of_mulVec_single
    intro l
    rw [zero_mulVec,← Ax.col_apply,hh _ (h.col_le hz ⟨_,rfl⟩)]
    rfl
  exact hν.2 he

theorem no_turn (hs : (finrank F₃ (Ax.dep b c ⊤ T s)) ≤ 7) (hν : Apart F₃ ν μ) (ha : Apart F₃ p q)
    (hp : p ∈ P) (hq : q ∈ P)
    (he : ∀ A : M F₃, A *ᵥ p = q → A *ᵥ q = -p → ∀ F ∈ (h.coefficients), A *ᵥ F ν = F μ) : False := by
  obtain ⟨A,hx,hy⟩ := turn_pair ha
  have hh := fun r hr => turn_good ha hp hq h.plane hx hy (r := r) hr
  refine AxSpin.impossible (show AxSpin a b c Z₀ i P s u T A ν μ from
    ⟨h,hν,?_,fun p hp => (hh p hp).1,fun p hp => (hh p hp).2,hs⟩)
  intro Z hz
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec]
  exact he A hx hy _ (h.col_le hz ⟨_,rfl⟩)

end AtAxis

structure AxRegular (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) : Prop
    extends AtAxis a b c Z₀ i P s u T where
  regular : ∀ F ∈ toAtAxis.coefficients, F ≠ 0 → Function.Injective F
  small : (finrank F₃ (Ax.dep b c ⊤ T s)) ≤ 7

namespace AxRegular

section

variable (h : AxRegular a b c Z₀ i P s u T) {ν μ : (Ax.parameters a c P T s)} {F G : (((Ax.parameters a c P T s) →ₗ[F₃] V F₃))}
include h

theorem onto (hf : F ∈ (h.coefficients)) (hn : F ≠ 0) : F.range = P := by
  refine eq_of_le_of_finrank_le ?_ ?_
  · rintro _ ⟨ν,rfl⟩;exact h.coeff_in hf ν
  rw [LinearMap.finrank_range_of_inj (h.regular _ hf hn),h.two_j,h.plane]

theorem separate (hf : F ∈ (h.coefficients)) (hn : F ≠ 0) (ha : Apart F₃ ν μ) :
    Apart F₃ (F ν) (F μ) := by
  have hh := h.regular _ hf hn
  refine ⟨fun he => ha.1 (hh (he.trans (map_zero F).symm)),fun he => ha.2 ?_⟩
  obtain ⟨t,ht⟩ := mem_span_singleton.mp he
  exact mem_span_singleton.mpr ⟨t,hh ((map_smul F t ν).trans ht)⟩

theorem separate_maps (hf : F ∈ (h.coefficients)) (hg : G ∈ (h.coefficients)) (ha : Apart F₃ F G) (hn : ν ≠ 0) :
    Apart F₃ (F ν) (G ν) := by
  refine ⟨fun he => hn (h.regular _ hf ha.1 (he.trans (map_zero F).symm)),?_⟩
  intro he
  obtain ⟨t,ht⟩ := mem_span_singleton.mp he
  have hh : G-t • F ≠ 0 := fun h₀ => ha.2 (mem_span_singleton.mpr ⟨_,(sub_eq_zero.mp h₀).symm⟩)
  apply hn
  apply h.regular _ (sub_mem hg (smul_mem _ t hf)) hh
  rw [LinearMap.sub_apply,LinearMap.smul_apply,ht,sub_self,map_zero]

end

open Ax

variable {ν μ : (Ax.parameters a c P T s)} {F G : (((Ax.parameters a c P T s) →ₗ[F₃] V F₃))}
variable (h : AxRegular a b c Z₀ i P s u T)
include h

theorem two_k : (finrank F₃ h.coefficients) = 2 := by
  refine Nat.le_antisymm h.coefficient_bound ?_
  by_contra! hh
  obtain ⟨F,hf,hn⟩ := h.coeff_nonzero
  have he : F₃ ∙ F = (h.coefficients) := by
    refine eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr hf) ?_
    rw [finrank_span_singleton hn];omega
  obtain ⟨ν,_,μ,_,ha⟩ := some_pair (A := (⊤ : Submodule F₃ (Ax.parameters a c P T s))) (by rw [finrank_top,h.two_j])
  refine h.no_turn h.small ha (h.separate hf hn ha) (h.coeff_in hf ν) (h.coeff_in hf μ) ?_
  intro A hp _ G hg
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp (he.ge hg)
  rw [LinearMap.smul_apply,LinearMap.smul_apply,mulVec_smul,hp]

theorem choose_pair (hf : F ∈ (h.coefficients)) (hg : G ∈ (h.coefficients)) (ha : Apart F₃ F G) :
    ∃ ν μ : (Ax.parameters a c P T s), Apart F₃ ν μ ∧ F μ = G ν := by
  obtain ⟨ν,_,hn⟩ := nonzero_of_dim (A := (⊤ : Submodule F₃ (Ax.parameters a c P T s)))
    (by rw [finrank_top,h.two_j];decide)
  obtain ⟨μ,he⟩ := (h.onto hf ha.1).ge (h.coeff_in hg ν)
  refine ⟨ν,μ,⟨hn,?_⟩,he⟩
  intro hh
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hh
  exact (h.separate_maps hf hg ha hn).2 (mem_span_singleton.mpr ⟨t,(map_smul _ _ _).symm.trans he⟩)

theorem no_complex (hf : F ∈ (h.coefficients)) (hg : G ∈ (h.coefficients)) (ha : Apart F₃ F G)
    (hb : Apart F₃ ν μ) (hc : F μ = G ν) (hd : G μ = - F ν) : False := by
  refine h.no_turn h.small hb (h.separate hf ha.1 hb) (h.coeff_in hf ν) (h.coeff_in hf μ) ?_
  intro A hp hq H hH
  obtain ⟨r,t,rfl⟩ := ha.expand h.two_k hf hg hH
  rw [LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,mulVec_add,mulVec_smul,mulVec_smul,hp,← hc,hq,hd]

theorem quadratic (hf : F ∈ (h.coefficients)) (hg : G ∈ (h.coefficients)) (ha : Apart F₃ F G)
    (hb : Apart F₃ ν μ) (hc : F μ = G ν) {r t : F₃}
    (hd : G μ = r • F ν + t • F μ) : r + t*t = -1 := by
  apply (show ∀ r t : F₃, (∀ l : F₃, r ≠ l * (l - t)) → r + t*t = -1 by decide)
  intro l hl
  have hh : G-l • F ≠ 0 := fun h₀ => ha.2 (mem_span_singleton.mpr ⟨_,(sub_eq_zero.mp h₀).symm⟩)
  have he : μ + (l-t) • ν = 0 := by
    apply h.regular _ (sub_mem hg (smul_mem _ l hf)) hh
    rw [map_zero,LinearMap.sub_apply,LinearMap.smul_apply,map_add,map_add,map_smul,map_smul,
      hd,← hc,hl,sub_eq_zero,smul_add,smul_smul,sub_smul]
    abel
  exact hb.2 (mem_span_singleton.mpr ⟨-(l-t),by rw [neg_smul,← add_eq_zero_iff_eq_neg.mp he]⟩)

omit h [Fintype I] in
theorem shift {E : Type} [AddCommGroup E] [Module F₃ E] {x y : E} (h : Apart F₃ x y) (t : F₃) :
    Apart F₃ x (y + t • x) :=
  ⟨h.1,fun hh => h.2 (by simpa using sub_mem hh (mem_span_singleton.mpr ⟨t,rfl⟩))⟩

theorem impossible : False := by
  obtain ⟨F,hf,G,hg,ha⟩ := some_pair h.two_k.ge
  obtain ⟨ν,μ,hb,hc⟩ := h.choose_pair hf hg ha
  obtain ⟨r,t,hd⟩ := (h.separate hf ha.1 hb).expand h.plane
    (h.coeff_in hf ν) (h.coeff_in hf μ) (h.coeff_in hg μ)
  have he := h.quadratic hf hg ha hb hc hd
  refine h.no_complex hf (add_mem hg (smul_mem _ t hf)) (shift ha t)
    (shift hb t) ?_ ?_
  · rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,hc]
  rw [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_add,map_smul,map_smul,hd,← hc]
  have h₀ : t+t+t = 0 := (show ∀ x : F₃, x+x+x=0 by decide) t
  rw [smul_add,smul_smul]
  calc
    _ = (r + t*t) • F ν + (t+t+t) • F μ := by simp only [add_smul];abel
    _ = _ := by rw [he,h₀,zero_smul,add_zero,neg_one_smul]

end AxRegular

namespace AtAxis

variable (h : AtAxis a b c Z₀ i P s u T)
include h

open Ax

variable {ν μ : (Ax.parameters a c P T s)} {F G : (((Ax.parameters a c P T s) →ₗ[F₃] V F₃))}

theorem singular (hs : (finrank F₃ (Ax.dep b c ⊤ T s)) ≤ 7) :
    ∃ F ∈ (h.coefficients), F ≠ 0 ∧ ∃ ν : (Ax.parameters a c P T s), ν ≠ 0 ∧ F ν = 0 := by
  by_contra! hh
  refine AxRegular.impossible (show AxRegular a b c Z₀ i P s u T from ⟨h,?_,hs⟩)
  intro F hf hn
  apply LinearMap.ker_eq_bot.mp
  exact eq_bot_iff.mpr fun ν hν => not_not.mp fun ht => hh F hf hn ν ht hν

theorem coeff_live (hn : ν ≠ 0) : ∃ G ∈ (h.coefficients), G ν ≠ 0 := by
  by_contra! hh
  obtain ⟨Z,hz,hz',_⟩ := h.best
  refine hn (h.chart_inj hz hz' ?_)
  rw [map_zero]
  apply Matrix.ext_of_mulVec_single
  intro l
  rw [zero_mulVec]
  exact hh _ (h.col_le hz (show Ax.col (h.chart Z) (Pi.single l 1) ∈ (Ax.col (h.chart Z)).range from ⟨_,rfl⟩))

theorem singular_basis (hf : F ∈ (h.coefficients)) (hn : F ≠ 0) (he : F ν = 0)
    (hg : G ∈ (h.coefficients)) (hh : G ν ≠ 0) : Apart F₃ F G ∧ (finrank F₃ h.coefficients) = 2 := by
  have ha : Apart F₃ F G := by
    refine ⟨hn,?_⟩
    intro ht
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp ht
    exact hh (by rw [LinearMap.smul_apply,he,smul_zero])
  have hd := finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr hf)
    ((span_singleton_le_iff_mem _ _).mpr hg))
  rw [ha.dim] at hd
  exact ⟨ha,Nat.le_antisymm h.coefficient_bound hd⟩

end AtAxis

structure AxEigen (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (ν : (Ax.parameters a c P T s)) (L : Lines F₃) : Prop
    extends AtAxis a b c Z₀ i P s u T where
  live : ν ≠ 0
  one : finrank F₃ L = 1
  sub_p : L ≤ P
  eigen : ∀ F ∈ toAtAxis.coefficients, F ν ∈ L

namespace AtAxis

variable (h : AtAxis a b c Z₀ i P s u T)
include h

theorem has_eigen (hs : (finrank F₃ (Ax.dep b c ⊤ T s)) ≤ 7) :
    (finrank F₃ h.coefficients) = 2 ∧ ∃ ν : (Ax.parameters a c P T s), ∃ L, AxEigen a b c Z₀ i P s u T ν L := by
  obtain ⟨F,hf,hn,ν,hv,he⟩ := h.singular hs
  obtain ⟨G,hg,hh⟩ := h.coeff_live hv
  obtain ⟨ha,ht⟩ := h.singular_basis hf hn he hg hh
  refine ⟨ht,ν,F₃ ∙ G ν,h,hv,finrank_span_singleton hh,
    (span_singleton_le_iff_mem _ _).mpr (h.coeff_in hg ν),?_⟩
  intro H hH
  obtain ⟨r,t,rfl⟩ := ha.expand ht hf hg hH
  rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,he,smul_zero,zero_add]
  exact mem_span_singleton.mpr ⟨_,rfl⟩

end AtAxis

namespace AxEigen

open Ax

variable {ν : (Ax.parameters a c P T s)}
variable (h : AxEigen a b c Z₀ i P s u T ν L)
include h

theorem eigen_chart (hz : Z ∈ T) : (h.chart Z ν) ∈ (byCols L) := by
  apply cPart_le.mp
  rintro _ ⟨p,rfl⟩
  exact h.eigen _ (h.col_le hz (show Ax.col (h.chart Z) p ∈ (Ax.col (h.chart Z)).range from ⟨_,rfl⟩))

theorem code_sub : (byRows (normal L)).map ((scale ν.val).comp (readout c)) ≤ (Ax.dep b c ⊤ T s) := by
  rintro _ ⟨X,hx,rfl⟩
  have hh : weave c ν.val ν.val (X,0) ∈ (Ax.dep b c ⊤ T s) := by
    refine weave_mem h.toAtAxis ?_
    intro Z hz
    change X * (h.chart Z ν) + 0 * _ = 0
    rw [normal_product (h.eigen_chart hz) hx,zero_mul,zero_add]
  simpa only [weave,LinearMap.coprod_apply,map_zero,add_zero] using hh

theorem code_dim : 12 ≤ finrank F₃ ((byRows (normal L) ⊓ ((byCols P).map (readout a)).comap ((scale ν.val).comp (readout c)) : Family F₃)) + (finrank F₃ (Ax.dep b c ⊤ T s)) := by
  have hh := h.word_kernel h.code_sub
  rw [rows_dim,plane_normal h.one] at hh
  exact hh

theorem code_read (hx : X ∈ ((byRows (normal L) ⊓ ((byCols P).map (readout a)).comap ((scale ν.val).comp (readout c)) : Family F₃))) : ((h.undo.comp ((scale ν.val).comp (readout c)))) X ∈ byCols P ∧ readout a (((h.undo.comp ((scale ν.val).comp (readout c)))) X) = ((scale ν.val).comp (readout c)) X := by
  obtain ⟨Y,hy,he⟩ := (show ((scale ν.val).comp (readout c)) X ∈ ((byCols P).map (readout a)) from hx.2)
  rw [LinearMap.comp_apply,← he,h.undo_read]
  exact ⟨hy,rfl⟩

theorem code_swap (hx : X ∈ ((byRows (normal L) ⊓ ((byCols P).map (readout a)).comap ((scale ν.val).comp (readout c)) : Family F₃))) (hy : Y ∈ ((byRows (normal L) ⊓ ((byCols P).map (readout a)).comap ((scale ν.val).comp (readout c)) : Family F₃))) : X * ((h.undo.comp ((scale ν.val).comp (readout c)))) Y = Y * ((h.undo.comp ((scale ν.val).comp (readout c)))) X := by
  rw [h.formula.cycle.cycle.output,h.formula.cycle.cycle.output]
  refine sum_congr rfl fun j _ => ?_
  have h₁ : trace (a j * ((h.undo.comp ((scale ν.val).comp (readout c)))) X) = ν.val j * trace (c j * X) := congrFun (h.code_read hx).2 j
  have h₂ : trace (a j * ((h.undo.comp ((scale ν.val).comp (readout c)))) Y) = ν.val j * trace (c j * Y) := congrFun (h.code_read hy).2 j
  rw [h₁,h₂];congr 1;ring

theorem code_line (hs : (finrank F₃ (Ax.dep b c ⊤ T s)) ≤ 7) (hx : X ∈ ((byRows (normal L) ⊓ ((byCols P).map (readout a)).comap ((scale ν.val).comp (readout c)) : Family F₃))) : ((h.undo.comp ((scale ν.val).comp (readout c)))) X ∈ (byCols L) := by
  apply cPart_le.mp
  rintro _ ⟨p,rfl⟩
  let w := ((h.undo.comp ((scale ν.val).comp (readout c)))) X *ᵥ p
  change w ∈ L
  by_contra hn
  have hw : w ∈ P := column_value (h.code_read hx).1 p
  have he : L ⊔ F₃ ∙ w = P := by
    refine eq_of_le_of_finrank_le (sup_le h.sub_p ((span_singleton_le_iff_mem _ _).mpr hw)) ?_
    rw [dim_extend hn,h.one,h.plane]
  have hk : ((byRows (normal L) ⊓ ((byCols P).map (readout a)).comap ((scale ν.val).comp (readout c)) : Family F₃)) ⊓ (evalColumn w).ker ≤ (byRows (normal P)) := by
    intro Y hy
    refine vanish_iff.mpr fun x h₀ => ?_
    rw [← he] at h₀
    obtain ⟨_,hr,_,ht,rfl⟩ := mem_sup.mp h₀
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp ht
    rw [mulVec_add,mulVec_smul,vanish_iff.mp hy.1.1 _ hr,show Y *ᵥ w = 0 from hy.2,smul_zero,zero_add]
  have hl : ((byRows (normal L) ⊓ ((byCols P).map (readout a)).comap ((scale ν.val).comp (readout c)) : Family F₃)).map (evalColumn w) ≤ P.map X.mulVecLin := by
    rintro _ ⟨Y,hy,rfl⟩
    refine ⟨_,column_value (h.code_read hy).1 p,?_⟩
    change X *ᵥ (((h.undo.comp ((scale ν.val).comp (readout c)))) Y *ᵥ p) = Y *ᵥ (((h.undo.comp ((scale ν.val).comp (readout c)))) X *ᵥ p)
    rw [mulVec_mulVec,h.code_swap hx hy,mulVec_mulVec]
  have hh : L ≤ P ⊓ X.mulVecLin.ker :=
    le_inf h.sub_p (fun _ hp => vanish_iff.mp hx.1 _ hp)
  have := finrank_mono hl
  have ht := finrank_mono hk
  rw [rows_dim,h.line] at ht
  have ht' : finrank F₃ L ≤ finrank F₃ (P ⊓ LinearMap.ker (X.mulVecLin : V F₃ →ₗ[F₃] V F₃) : Lines F₃) := finrank_mono hh
  rw [h.one] at ht'
  have hu := dim_map X.mulVecLin P
  rw [h.plane] at hu
  have := (Nat.add_le_add (finrank_mono hl) ht').trans hu.le
  have := dim_map (evalColumn w) ((byRows (normal L) ⊓ ((byCols P).map (readout a)).comap ((scale ν.val).comp (readout c)) : Family F₃))
  have := h.code_dim;omega

theorem code_image (hs : (finrank F₃ (Ax.dep b c ⊤ T s)) ≤ 7) : ((byRows (normal L) ⊓ ((byCols P).map (readout a)).comap ((scale ν.val).comp (readout c)) : Family F₃).map (h.undo.comp ((scale ν.val).comp (readout c)))) ≤ (byCols L) := by
  rintro _ ⟨X,hx,rfl⟩
  exact h.code_line hs hx

end AxEigen

namespace AtAxis

variable (h : AtAxis a b c Z₀ i P s u T)
include h

open Ax

variable {ν : (Ax.parameters a c P T s)}

theorem lead_chart (hn : ν ≠ 0) : finrank F₃ (T.map (h.chart.flip ν)) = 2 := by
  have hh : T ⊓ (h.chart.flip ν).ker = ⊥ := by
    refine eq_bot_iff.mpr fun Z hz => ?_
    by_contra ht
    exact hn (h.chart_inj hz.1 ht ((show (h.chart Z ν) = 0 from hz.2).trans (map_zero _).symm))
  have := dim_map (h.chart.flip ν) T
  rwa [hh,finrank_bot,add_zero,h.two] at this

theorem lead_active (ν : (Ax.parameters a c P T s)) : active a (T.map (h.chart.flip ν)) ⊆ (Function.support ν.val) := by
  rintro j ⟨_,⟨Z,hz,rfl⟩,hj⟩
  intro hn
  change ν.val j = 0 at hn
  exact hj (by rw [LinearMap.flip_apply,(h.chart_read hz ν).2,hn,mul_zero])

end AtAxis

namespace AxEigen

open Ax

variable {ν : (Ax.parameters a c P T s)}
variable (h : AxEigen a b c Z₀ i P s u T ν L)
include h

theorem ten_active : 10 ≤ (Function.support ν.val).ncard := by
  have hh : T.map (h.chart.flip ν) ≤ (byCols L) := by
    rintro _ ⟨Z,hz,rfl⟩
    exact h.eigen_chart hz
  exact (h.caps.pencil h.formula h.one hh (h.lead_chart h.live).ge rfl).1.trans
    (Set.ncard_mono (h.lead_active ν))

theorem code_scope : active a ((byRows (normal L) ⊓ ((byCols P).map (readout a)).comap ((scale ν.val).comp (readout c)) : Family F₃).map (h.undo.comp ((scale ν.val).comp (readout c)))) ⊆ (Function.support ν.val) := by
  rintro j ⟨_,⟨X,hx,rfl⟩,hj⟩ hn
  change ν.val j = 0 at hn
  have he : trace (a j * ((h.undo.comp ((scale ν.val).comp (readout c)))) X) = ν.val j * trace (c j * X) := congrFun (h.code_read hx).2 j
  exact hj (he.trans (by rw [hn,zero_mul]))

theorem code_high (hh : (byCols L) ≤ ((byRows (normal L) ⊓ ((byCols P).map (readout a)).comap ((scale ν.val).comp (readout c)) : Family F₃).map (h.undo.comp ((scale ν.val).comp (readout c))))) : 15 ≤ (Function.support ν.val).ncard := by
  have he : hull a ((Function.support ν.val))ᶜ ≤ (byRows (normal L)) := by
    rw [← perp_cols]
    exact hull_le.mpr fun j hj => inactive.mp fun ht => hj (h.code_scope
      (by obtain ⟨X,hx,he⟩ := ht;exact ⟨X,hh hx,he⟩))
  have := h.caps.physical h.formula (plane_normal h.one) he
  have := Near.twenty_two h.formula
  have := ncard_parts (Function.support ν.val)
  omega

omit h [Fintype I] in
theorem code_inside : active c ((byRows (normal L) ⊓ ((scale ν.val).comp (readout c)).ker : Family F₃)) ⊆ ((Function.support ν.val))ᶜ := by
  rintro j ⟨X,hx,hj⟩ hv
  have he : ν.val j * trace (c j * X) = 0 := congrFun (LinearMap.mem_ker.mp hx.2) j
  exact mul_ne_zero hv hj he

theorem code_low : (3 ≤ finrank F₃ ((byRows (normal L) ⊓ ((scale ν.val).comp (readout c)).ker : Family F₃)) → (Function.support ν.val).ncard ≤ 11) ∧ finrank F₃ ((byRows (normal L) ⊓ ((scale ν.val).comp (readout c)).ker : Family F₃)) ≤ 3 := by
  have he := h.caps.block' h.formula.cycle.cycle (plane_normal h.one) inf_le_left (code_inside (ν := ν))
  have := h.length;have := h.ten_active;have := ncard_parts (Function.support ν.val)
  constructor <;> omega

theorem code_sum : 12 ≤ finrank F₃ ((byRows (normal L) ⊓ ((byCols P).map (readout a)).comap ((scale ν.val).comp (readout c)) : Family F₃).map (h.undo.comp ((scale ν.val).comp (readout c)))) + finrank F₃ ((byRows (normal L) ⊓ ((scale ν.val).comp (readout c)).ker : Family F₃)) + (finrank F₃ (Ax.dep b c ⊤ T s)) := by
  have he : ((byRows (normal L) ⊓ ((byCols P).map (readout a)).comap ((scale ν.val).comp (readout c)) : Family F₃)) ⊓ ((h.undo.comp ((scale ν.val).comp (readout c)))).ker ≤ ((byRows (normal L) ⊓ ((scale ν.val).comp (readout c)).ker : Family F₃)) := by
    intro X hx
    refine ⟨hx.1.1,?_⟩
    exact (h.code_read hx.1).2.symm.trans (by rw [LinearMap.mem_ker.mp hx.2,map_zero])
  have := finrank_mono he
  have := dim_map ((h.undo.comp ((scale ν.val).comp (readout c)))) ((byRows (normal L) ⊓ ((byCols P).map (readout a)).comap ((scale ν.val).comp (readout c)) : Family F₃))
  have := h.code_dim
  omega

theorem code_three (hs : (finrank F₃ (Ax.dep b c ⊤ T s)) ≤ 7) :
    finrank F₃ ((byRows (normal L) ⊓ ((byCols P).map (readout a)).comap ((scale ν.val).comp (readout c)) : Family F₃).map (h.undo.comp ((scale ν.val).comp (readout c)))) ≤ 3 ∧ (3 ≤ finrank F₃ ((byRows (normal L) ⊓ ((byCols P).map (readout a)).comap ((scale ν.val).comp (readout c)) : Family F₃).map (h.undo.comp ((scale ν.val).comp (readout c)))) → (byCols L) = ((byRows (normal L) ⊓ ((byCols P).map (readout a)).comap ((scale ν.val).comp (readout c)) : Family F₃).map (h.undo.comp ((scale ν.val).comp (readout c))))) := by
  have hh : finrank F₃ (byCols L) = 3 := by rw [cols_dim,h.one]
  have hl := h.code_image hs
  exact ⟨(finrank_mono hl).trans hh.le,fun h₀ => (eq_of_le_of_finrank_le hl (hh.le.trans h₀)).symm⟩

theorem code_seven : 7 ≤ (finrank F₃ (Ax.dep b c ⊤ T s)) := by
  by_contra! h₀
  obtain ⟨hu,hv⟩ := h.code_three (by omega)
  obtain ⟨hl,ht⟩ := h.code_low
  have := h.code_sum
  have := h.code_high (hv (by omega)).le
  omega

theorem code_cases (hs : (finrank F₃ (Ax.dep b c ⊤ T s)) ≤ 7) : (Function.support ν.val).ncard ≤ 11 ∨ (byCols L) = ((byRows (normal L) ⊓ ((byCols P).map (readout a)).comap ((scale ν.val).comp (readout c)) : Family F₃).map (h.undo.comp ((scale ν.val).comp (readout c)))) := by
  obtain ⟨hu,hv⟩ := h.code_three hs
  obtain ⟨hl,ht⟩ := h.code_low
  have := h.code_sum
  exact or_iff_not_imp_left.mpr fun hh => hv (by omega)

end AxEigen

namespace AtAxis

variable (h : AtAxis a b c Z₀ i P s u T)
include h

theorem extra_seven : 7 ≤ (finrank F₃ (Ax.dep b c ⊤ T s)) := by
  by_contra! hh
  obtain ⟨_,ν,L,he⟩ := h.has_eigen (by omega)
  exact hh.not_ge he.code_seven

end AtAxis

namespace AtGroup

variable (h : AtGroup a b c Z₀ i P s u T g)
include h

variable {ν : (Ax.parameters a c P T s)}

theorem cut_seen (hz : Z ∈ T) (hg : g = u \ seen (maskList c s) Z) :
    seen a (h.chart Z ν) = (Function.support ν.val) \ g := by
  rw [h.chart_seen hz ν,hg,h.all,mask_seen]
  have hs : (Function.support ν.val) ⊆ s := ν.property.1
  grind

theorem cut_weight (hn : ν ≠ 0) : ((Function.support ν.val).ncard) = 7 + ((g ∩ Function.support ν.val).ncard) ∨ 9 + ((g ∩ Function.support ν.val).ncard) ≤ ((Function.support ν.val).ncard) := by
  obtain ⟨Z,hz,hz',hg⟩ := h.word
  have hh := h.weights (h.chart_read hz ν).1
    (fun he => hn (h.chart_inj hz hz' (he.trans (map_zero _).symm)))
  have ht := Set.ncard_sdiff_add_ncard_of_subset (show g ∩ Function.support ν.val ⊆ Function.support ν.val from Set.inter_subset_right)
  rw [show Function.support ν.val \ (g ∩ Function.support ν.val) = Function.support ν.val \ g by grind] at ht
  unfold wt at hh
  rw [h.cut_seen hz hg] at hh
  omega

end AtGroup

namespace AxPack

variable (h : AxPack a b c Z₀ i P s u T d e f g)
include h

variable {ν : (Ax.parameters a c P T s)}

theorem cut_total (ν : (Ax.parameters a c P T s)) : ((d ∩ Function.support ν.val).ncard) + ((e ∩ Function.support ν.val).ncard) + ((f ∩ Function.support ν.val).ncard) + ((g ∩ Function.support ν.val).ncard) = ((Function.support ν.val).ncard) := by
  have he : (Function.support ν.val) = (d ∪ e ∪ f ∪ g) ∩ (Function.support ν.val) := by
    rw [h.part.cover,h.all,Set.inter_eq_self_of_subset_right (show (Function.support ν.val) ⊆ s from ν.property.1)]
  have ha := Set.disjoint_union_left.mpr ⟨h.part.sv,h.part.tv⟩
  have hb := Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨h.part.sw,h.part.tw⟩,h.part.vw⟩
  have hd : ∀ x y z : Set I, (x ∪ y) ∩ z = x ∩ z ∪ y ∩ z := by grind
  rw [hd,hd,hd] at he
  conv => rhs; rw [he]
  rw [Set.ncard_union_eq (hb.mono (by grind) Set.inter_subset_left),
    Set.ncard_union_eq (ha.mono (by grind) Set.inter_subset_left),
    Set.ncard_union_eq (h.part.st.mono Set.inter_subset_left Set.inter_subset_left)]

theorem missed_twelve (hn : ν ≠ 0) (hd : Disjoint d (Function.support ν.val)) : 12 ≤ ((Function.support ν.val).ncard) := by
  have he := h.cut_total ν
  rw [Set.disjoint_iff_inter_eq_empty.mp hd,Set.ncard_empty] at he
  have := h.second.cut_weight hn;have := h.third.cut_weight hn;have := h.last.cut_weight hn
  omega

end AxPack

namespace AtAxis

variable (h : AtAxis a b c Z₀ i P s u T)
include h

open Ax

section

variable {F : (((Ax.parameters a c P T s) →ₗ[F₃] V F₃))}

theorem chart_no_zero (hz : Z ∈ T) (hz' : Z ≠ 0) :
    ∃ F ∈ ((Ax.col (h.chart Z)).range), F ≠ 0 := by
  obtain ⟨ν,_,hn⟩ := nonzero_of_dim (A := (⊤ : Submodule F₃ (Ax.parameters a c P T s))) (by rw [finrank_top,h.two_j];decide)
  by_contra! hh
  refine hn (h.chart_inj hz hz' ?_)
  rw [map_zero]
  apply Matrix.ext_of_mulVec_single
  intro l
  rw [zero_mulVec]
  exact DFunLike.congr_fun (hh _ (show (Ax.col (h.chart Z)) (Pi.single l 1) ∈ ((Ax.col (h.chart Z)).range) from ⟨_,rfl⟩)) ν

theorem chart_one (hz : Z ∈ T) (hz' : Z ≠ 0) (hd : (finrank F₃ (Ax.col (h.chart Z)).range) ≤ 1) (hf : F ∈ ((Ax.col (h.chart Z)).range))
    (hn : F ≠ 0) : Function.Injective F := by
  have he : F₃ ∙ F = ((Ax.col (h.chart Z)).range) := by
    refine eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr hf) ?_
    rwa [finrank_span_singleton hn]
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro ν hν
  refine h.chart_inj hz hz' ?_
  rw [map_zero]
  apply Matrix.ext_of_mulVec_single
  intro l
  obtain ⟨t,ht⟩ := mem_span_singleton.mp (he.ge
    (show (Ax.col (h.chart Z)) (Pi.single l 1) ∈ ((Ax.col (h.chart Z)).range) from ⟨_,rfl⟩))
  have hh := DFunLike.congr_fun ht ν
  rw [LinearMap.smul_apply,LinearMap.mem_ker.mp hν,smul_zero,Ax.col_apply] at hh
  rw [zero_mulVec];exact hh.symm

end

theorem no_flat_chart (hz : Z ∈ T) (hz' : Z ≠ 0) (hl : finrank F₃ L = 1)
    (ht : (h.chart Z).range ≤ (byCols L)) : False := by
  have hh : ∀ F ∈ ((Ax.col (h.chart Z)).range), ∀ ν : (Ax.parameters a c P T s), F ν ∈ L := by
    rintro _ ⟨p,rfl⟩ ν
    exact column_value (ht ⟨ν,rfl⟩) p
  by_cases hd : (finrank F₃ (Ax.col (h.chart Z)).range) ≤ 1
  · obtain ⟨F,hf,hn⟩ := h.chart_no_zero hz hz'
    have hF : F.range ≤ L := by rintro _ ⟨ν,rfl⟩;exact hh F hf ν
    have := finrank_mono hF
    rw [LinearMap.finrank_range_of_inj (h.chart_one hz hz' hd hf hn),h.two_j,hl] at this
    omega
  have he : ((Ax.col (h.chart Z)).range) = (h.coefficients) := by
    refine eq_of_le_of_finrank_le (h.col_le hz) ?_
    have := h.coefficient_bound;omega
  have hu : h.charts ≤ (byCols L) := by
    apply iSup_le
    rintro Y _ ⟨ν,rfl⟩
    apply cPart_le.mp
    rintro _ ⟨p,rfl⟩
    exact hh _ (he.ge (h.col_le Y.property (show Ax.col (h.chart Y.val) p ∈
      (Ax.col (h.chart Y.val)).range from ⟨_,rfl⟩))) ν
  obtain ⟨_,_,_,_,hp⟩ := h.pack
  have := finrank_mono hu
  rw [hp.independent,cols_dim,hl] at this
  omega

end AtAxis

namespace AxPack

variable (h : AxPack a b c Z₀ i P s u T d e f g)
include h

variable {ν : (Ax.parameters a c P T s)}

theorem eigen_group (hs : (finrank F₃ (Ax.dep b c ⊤ T s)) ≤ 7) (he : AxEigen a b c Z₀ i P s u T ν L)
    (hw : 3 ≤ readWidth a (byCols P) d) : ¬ Disjoint d (Function.support ν.val) := by
  intro hd
  have hh := h.missed_twelve he.live hd
  have hu := (he.code_cases hs).resolve_left (by omega)
  have hl : (byCols L) ≤ omitOn a (byCols P) d := by
    intro X hx
    refine ⟨cPart_le.mp ((cPart_le.mpr hx).trans he.sub_p),mem_perp_hull.mpr ?_⟩
    exact fun j hj => not_not.mp fun ht => Set.disjoint_left.mp hd hj
      (he.code_scope (seen_active a (hu.le hx) ht))
  have hk : (byCols L) = omitOn a (byCols P) d := by
    refine eq_of_le_of_finrank_le hl ?_
    have ht := read_sum a (byCols P) d
    rw [h.six] at ht
    rw [cols_dim,he.one]
    unfold omitOn;omega
  obtain ⟨Z,hz,hz',hg⟩ := h.first.word
  exact h.no_flat_chart hz hz' he.one ((h.first.chart_sub hz hg).trans hk.ge)

theorem local_four : 4 ≤ (finrank F₃ (perp (hull b (u \ d)))) + (finrank F₃ (perp (hull b (u \ e)))) + (finrank F₃ (perp (hull b (u \ f)))) + (finrank F₃ (perp (hull b (u \ g)))) := by
  have := h.extra_seven;have := h.extra_count;omega

end AxPack

structure AxDark (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (d e f g : Set I) : Prop
    extends AxPack a b c Z₀ i P s u T d e f g where
  hide : ∀ ν : (Ax.parameters a c P T s), Disjoint g (Function.support ν.val)

namespace AxDark

open Ax

variable (h : AxDark a b c Z₀ i P s u T d e f g)
include h

variable {ν μ : (Ax.parameters a c P T s)}

theorem flip_first : AxDark a b c Z₀ i P s u T e d f g := ⟨h.swap,h.hide⟩
theorem flip_second : AxDark a b c Z₀ i P s u T d f e g := ⟨h.switch,h.hide⟩

theorem hits_total (ν : (Ax.parameters a c P T s)) : ((d ∩ Function.support ν.val).ncard) + ((e ∩ Function.support ν.val).ncard) + ((f ∩ Function.support ν.val).ncard) = ((Function.support ν.val).ncard) := by
  have hh := h.cut_total ν
  rwa [Set.disjoint_iff_inter_eq_empty.mp (h.hide ν),Set.ncard_empty,add_zero] at hh

theorem numbers (hn : ν ≠ 0) : ((d ∩ Function.support ν.val).ncard) + ((e ∩ Function.support ν.val).ncard) = 7 ∨ 9 ≤ ((d ∩ Function.support ν.val).ncard) + ((e ∩ Function.support ν.val).ncard) := by
  have := h.third.cut_weight hn;have := h.hits_total ν;omega

theorem covers (ν : (Ax.parameters a c P T s)) (hz : Z ∈ T) (hf : f = u \ seen (maskList c s) Z) :
    seen a (h.chart Z ν) = (d ∩ (Function.support ν.val)) ∪ (e ∩ (Function.support ν.val)) := by
  rw [h.third.cut_seen hz hf]
  have hs : (Function.support ν.val) ⊆ s := ν.property.1
  have ht := h.hide ν
  have hu := h.off_last
  rw [h.all] at hu
  rw [show ∀ x y z : Set I, x ∩ z ∪ y ∩ z = (x ∪ y) ∩ z by grind,← hu];grind

theorem size (ν : Ax.parameters a c P T s) : (d ∩ Function.support ν.val).ncard ≤ 6 := (Set.ncard_mono Set.inter_subset_left).trans h.first.size_cap

theorem lower (hn : ν ≠ 0) : 3 ≤ ((d ∩ Function.support ν.val).ncard) := by
  by_contra! hh
  obtain ⟨Z,hz,hz',hf⟩ := h.third.word
  have hw : wt a (h.chart Z ν) = ((d ∩ Function.support ν.val).ncard) + ((e ∩ Function.support ν.val).ncard) := by
    rw [wt,h.covers ν hz hf,Set.ncard_union_eq (h.part.st.mono Set.inter_subset_left Set.inter_subset_left)]
  obtain ⟨Y,hy,hy',_,he,_⟩ := h.second.covered
  have := h.flip_first.size ν
  have ht := h.short_hit (h.chart_read hz ν).1
    (fun hx => hn (h.chart_inj hz hz' (hx.trans (map_zero _).symm))) (by omega) hy hy'
  have hu : seen a (h.chart Z ν) ∩ seen c Y ⊆ d ∩ (Function.support ν.val) := fun j hj =>
    ((h.covers ν hz hf).le hj.1).resolve_right (fun hs => he hs.1 hj.2)
  exact hh.not_ge (ht.trans (Set.ncard_mono hu))

theorem thirteen (hn : ν ≠ 0) : 13 ≤ ((d ∩ Function.support ν.val).ncard) + ((e ∩ Function.support ν.val).ncard) + ((f ∩ Function.support ν.val).ncard) := by
  have := h.lower hn
  have := h.flip_first.lower hn
  have := h.flip_second.flip_first.lower hn
  have := h.numbers hn
  have := h.flip_second.numbers hn
  have := h.flip_first.flip_second.numbers hn
  omega

end AxDark

namespace Ax

variable {v w : I → F₃}

def counted (d : Set I) (v : I → F₃) : ℕ := (d ∩ Function.support v).ncard

omit [Fintype I] in
theorem insert_count (v : I → F₃) (hj : j ∉ d) (hd : d.Finite) :
    counted (insert j d) v = counted d v + if v j ≠ 0 then 1 else 0 := by
  unfold counted
  split
  next hh =>
    rw [Set.insert_inter_of_mem (show j ∈ Function.support v from hh),
      Set.ncard_insert_of_notMem (fun hj' => hj hj'.1) (hd.inter_of_left _)]
  next hh =>
    rw [Set.insert_inter_of_notMem (show j ∉ Function.support v from hh),add_zero]

theorem four_counts (v w : I → F₃) (d : Set I) :
    counted d v + counted d w + counted d (v+w) + counted d (v-w) ≤ 3*d.ncard := by
  induction d, Set.toFinite d using Set.Finite.induction_on with
  | empty => simp [counted]
  | @insert j d hj hd ih =>
    rw [insert_count _ hj hd,insert_count _ hj hd,insert_count _ hj hd,insert_count _ hj hd,
      Set.ncard_insert_of_notMem hj,Pi.add_apply,Pi.sub_apply]
    have := (show ∀ x y : F₃, (if x ≠ 0 then 1 else 0) + (if y ≠ 0 then 1 else 0) +
      (if x+y ≠ 0 then 1 else 0) + (if x-y ≠ 0 then 1 else 0) ≤ 3 by decide) (v j) (w j)
    omega

end Ax

namespace AxDark

open Ax

variable (h : AxDark a b c Z₀ i P s u T d e f g)
include h

variable {ν μ : (Ax.parameters a c P T s)}

theorem totals (hb : Apart F₃ ν μ) :
    counted d ν.val + counted d μ.val + counted d (ν+μ).val + counted d (ν-μ).val ≤ 3*d.ncard ∧
    13 ≤ counted d (ν+μ).val + counted e (ν+μ).val + counted f (ν+μ).val ∧
    13 ≤ counted d (ν-μ).val + counted e (ν-μ).val + counted f (ν-μ).val := by
  refine ⟨four_counts ν.val μ.val d,h.thirteen ?_,h.thirteen ?_⟩
  · intro hn
    exact hb.2 (mem_span_singleton.mpr ⟨-1,by
      rw [neg_one_smul,add_eq_zero_iff_eq_neg.mp hn,neg_neg]⟩)
  intro hn
  exact hb.2 (mem_span_singleton.mpr ⟨1,by rw [one_smul,sub_eq_zero.mp hn]⟩)

theorem sizes : d.ncard = 6 ∧ e.ncard = 6 ∧ f.ncard = 6 ∧ g.ncard = 1 := by
  obtain ⟨ν,_,μ,_,ha⟩ := some_pair (A := (⊤ : Submodule F₃ (Ax.parameters a c P T s))) (by rw [finrank_top,h.two_j])
  obtain ⟨hd,h₁,h₂⟩ := h.totals ha
  have he := (h.flip_first.totals ha).1
  have hf := (h.flip_second.flip_first.totals ha).1
  unfold counted at *
  have := h.thirteen ha.1
  have := h.thirteen ha.ne
  have := h.first.size_cap;have := h.second.size_cap;have := h.third.size_cap
  have := h.total;omega

theorem narrow (hd : ¬ (∃ η : Ax.parameters a c P T s, η ≠ 0 ∧ d ⊆ Function.support η.val)) (hn : ν ≠ 0) : ((d ∩ Function.support ν.val).ncard) ≤ 5 := by
  by_contra! hh
  exact hd ⟨ν,hn,(Set.eq_of_subset_of_ncard_le Set.inter_subset_left
    (h.first.size_cap.trans hh)).ge.trans Set.inter_subset_right⟩

theorem over (hd : ¬ (∃ η : Ax.parameters a c P T s, η ≠ 0 ∧ d ⊆ Function.support η.val)) (he : ¬ (∃ η : Ax.parameters a c P T s, η ≠ 0 ∧ e ⊆ Function.support η.val)) (hn : ν ≠ 0) :
    32 ≤ 2*(((d ∩ Function.support ν.val).ncard)+((e ∩ Function.support ν.val).ncard)) + 3*((f ∩ Function.support ν.val).ncard) := by
  have := h.narrow hd hn
  have := h.flip_first.narrow he hn
  have := h.flip_second.flip_first.size ν
  have := h.lower hn
  have := h.flip_first.lower hn
  have := h.flip_second.flip_first.lower hn
  have := h.numbers hn
  have := h.flip_second.numbers hn
  have := h.flip_first.flip_second.numbers hn
  omega

theorem wide : (∃ η : Ax.parameters a c P T s, η ≠ 0 ∧ d ⊆ Function.support η.val) ∨ (∃ η : Ax.parameters a c P T s, η ≠ 0 ∧ e ⊆ Function.support η.val) := by
  by_contra! hn
  obtain ⟨ν,_,μ,_,ha⟩ := some_pair (A := (⊤ : Submodule F₃ (Ax.parameters a c P T s))) (by rw [finrank_top,h.two_j])
  have hd := (h.totals ha).1
  have he := (h.flip_first.totals ha).1
  have hf := (h.flip_second.flip_first.totals ha).1
  unfold counted at *
  have hh : ¬ (∃ η : Ax.parameters a c P T s, η ≠ 0 ∧ d ⊆ Function.support η.val) := by simpa only [not_exists,not_and] using hn.1
  have hg : ¬ (∃ η : Ax.parameters a c P T s, η ≠ 0 ∧ e ⊆ Function.support η.val) := by simpa only [not_exists,not_and] using hn.2
  have := h.over hh hg ha.1
  have := h.over hh hg ha.ne
  have := h.over hh hg (show ν+μ ≠ 0 from fun ht => ha.2 (mem_span_singleton.mpr
    ⟨-1,by rw [neg_one_smul,add_eq_zero_iff_eq_neg.mp ht,neg_neg]⟩))
  have := h.over hh hg (show ν-μ ≠ 0 from fun ht => ha.2 (mem_span_singleton.mpr
    ⟨1,by rw [one_smul,sub_eq_zero.mp ht]⟩))
  have := h.first.size_cap;have := h.second.size_cap;have := h.third.size_cap
  omega

end AxDark

namespace AtFrame

variable (h : AtFrame a b c Z₀ i P s u)
include h

theorem omitted_slot (hb : (sᶜ ∩ seen b B).ncard = 2) :
    ∃ j ∈ sᶜ, (sᶜ ∩ seen b B) = sᶜ \ {j} := by
  have hh : (sᶜ ∩ seen b B) ⊆ sᶜ := Set.inter_subset_left
  have ht := Set.ncard_sdiff_add_ncard_of_subset hh
  rw [h.inside,hb] at ht
  obtain ⟨j,hj⟩ := Set.ncard_eq_one.mp (show (sᶜ \ (sᶜ ∩ seen b B)).ncard = 1 by omega)
  exact ⟨j,(hj.ge (Set.mem_singleton j)).1,by rw [← hj,Set.sdiff_sdiff_cancel_left hh]⟩

theorem no_four_pairs (hb : (Ax.Short b s B)) (hc : (Ax.Short b s C)) (hd : (Ax.Short b s A)) (hx : (Ax.Short b s X))
    (ha : Apart F₃ B C) (hu : Apart F₃ B A) (hv : Apart F₃ C A)
    (h₁ : Apart F₃ B X) (h₂ : Apart F₃ C X) (h₃ : Apart F₃ A X)
    (hb' : (sᶜ ∩ seen b B).ncard = 2) (hc' : (sᶜ ∩ seen b C).ncard = 2)
    (hd' : (sᶜ ∩ seen b A).ncard = 2) (hx' : (sᶜ ∩ seen b X).ncard = 2) : False := by
  obtain ⟨m,hm,hm'⟩ := h.omitted_slot hb'
  obtain ⟨n,hn,hn'⟩ := h.omitted_slot hc'
  obtain ⟨o,ho,ho'⟩ := h.omitted_slot hd'
  obtain ⟨p,hp,hp'⟩ := h.omitted_slot hx'
  have ht : ({m,n,o,p} : Set I).ncard = 4 := by
    refine Set.ncard_eq_four.mpr ⟨m,n,o,p,?_,?_,?_,?_,?_,?_,rfl⟩
    · exact fun he => h.distinct_hits hb hc ha (by rw [hm',hn',he])
    · exact fun he => h.distinct_hits hb hd hu (by rw [hm',ho',he])
    · exact fun he => h.distinct_hits hb hx h₁ (by rw [hm',hp',he])
    · exact fun he => h.distinct_hits hc hd hv (by rw [hn',ho',he])
    · exact fun he => h.distinct_hits hc hx h₂ (by rw [hn',hp',he])
    · exact fun he => h.distinct_hits hd hx h₃ (by rw [ho',hp',he])
  have := Set.ncard_mono (show ({m,n,o,p} : Set I) ⊆ sᶜ by grind)
  have := h.inside;omega

end AtFrame

namespace AtGroup

variable (h : AtGroup a b c Z₀ i P s u T g)
include h

theorem first_pair (hm : g.ncard = 6) :
    ∃ B ∈ (perp (hull b (u \ g))), B.rank = 1 ∧ (sᶜ ∩ seen b B).ncard = 2 := by
  obtain ⟨B,hB,C,hC,hb,hc,ha⟩ := h.split_six hm
  rcases h.has_triple hB hC hb hc ha with hh|hh
  · have := h.site_size hB hb;exact ⟨B,hB,hb,by omega⟩
  have := h.site_size hC hc;exact ⟨C,hC,hc,by omega⟩

end AtGroup

namespace AxPack

variable (h : AxPack a b c Z₀ i P s u T d e f g)
include h

theorem three_sixes (hd : d.ncard = 6) (he : e.ncard = 6) (hf : f.ncard = 6) :
    ∃ B ∈ (perp (hull b (u \ d))), B.rank = 1 ∧ (s ∩ seen b B).ncard = 4 := by
  obtain ⟨B,hB,C,hC,hb,hc,ha⟩ := h.first.split_six hd
  rcases h.first.site_size hB hb with ⟨_,hh⟩|⟨hh,_⟩
  · rcases h.first.site_size hC hc with ⟨_,ht⟩|⟨ht,_⟩
    · obtain ⟨A,hA,h₁,h₁'⟩ := h.second.first_pair he
      obtain ⟨X,hX,h₂,h₂'⟩ := h.third.first_pair hf
      have hB' := h.first.dyad_short hB hb
      have hC' := h.first.dyad_short hC hc
      have hA' := h.second.dyad_short hA h₁
      have hX' := h.third.dyad_short hX h₂
      exact False.elim (h.no_four_pairs hB' hC' hA' hX' ha (h.cross_apart hB hA hB'.ne hA'.ne)
        (h.cross_apart hC hA hC'.ne hA'.ne) (h.switch.cross_apart hB hX hB'.ne hX'.ne)
        (h.switch.cross_apart hC hX hC'.ne hX'.ne) (h.roll.cross_apart hA hX hA'.ne hX'.ne)
        hh ht h₁' h₂')
    exact ⟨C,hC,hc,ht⟩
  exact ⟨B,hB,hb,hh⟩

end AxPack

namespace AtFrame

variable (h : AtFrame a b c Z₀ i P s u)
include h

open Ax

theorem short_adjust (hb : (Ax.Short b s B)) (hy : Y ∈ (byRows (normal P))) : ∃ t : F₃, B * (Y - t • Z₀) = 0 := by
  have he {X : M F₃} (hx : X ∈ (byRows (normal P))) : B * X ∈ rectangle (cPart B) (normal P) :=
    ⟨cols_sends le_rfl (cPart_le.mp le_rfl) _,prod_in hx _⟩
  have hh : F₃ ∙ (B * Z₀) = rectangle (cPart B) (normal P) := by
    refine eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr
      (he (by rw [h.normal_eq];exact row_space _))) ?_
    rw [rect_line _ h.line,hb.left,finrank_span_singleton (h.hits_nonzero hb)]
  obtain ⟨t,ht⟩ := mem_span_singleton.mp (hh.ge (he hy))
  exact ⟨t,by rw [Matrix.mul_sub,mul_smul_comm,ht,sub_self]⟩

theorem short_difference (hb : (Ax.Short b s B)) (hy : Y ∈ (byRows (normal P))) (hj : j ∈ (s ∩ seen b B))
    (hj' : j ∈ seen c Y) (hx : X ∈ hull c (seen b B)) (h₀ : trace (X * Z₀) = 0)
    (h₁ : trace (X * Y) = 0) : X ∈ byRows (rPart B) := by
  obtain ⟨t,ht⟩ := h.short_adjust hb hy
  let R := hull c (seen b B)
  let H := R ⊓ perp (F₃ ∙ (Y - t • Z₀))
  have he {A : M F₃} (ha : trace (A * (Y - t • Z₀)) = 0) :
      A ∈ perp (F₃ ∙ (Y - t • Z₀)) := by
    apply mem_perp.mpr
    intro W hw
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hw
    rw [mul_smul_comm,trace_smul,ha,smul_zero]
  have hl : byRows (rPart B) ≤ H := by
    refine le_inf (h.formula.cycle.gives (Set.Subset.refl _)).right_space ?_
    intro A ha
    apply he
    rw [normal_product (at_zero_cols ht) (by rwa [normal_normal]),trace_zero]
  have hu : H ≠ R := by
    intro hu
    have hm : c j ∈ H := hu.ge (mem_hull c hj.2)
    have hh := mem_perp.mp hm.2 _ (mem_span_singleton_self _)
    have ho : trace (c j * Z₀) = 0 := not_not.mp fun hk => (h.seen_eq.le hk) hj.1
    rw [Matrix.mul_sub,mul_smul_comm,trace_sub,trace_smul,ho,smul_zero,sub_zero] at hh
    exact hj' hh
  have hv := Submodule.finrank_lt_finrank_of_lt (show H < R from lt_of_le_of_ne inf_le_left hu)
  have hr : finrank F₃ R = 4 := (h.formula.cycle.five_width h.length hb.rank hb.weight).1
  have hh : byRows (rPart B) = H := by
    refine eq_of_le_of_finrank_le hl ?_
    rw [rows_dim,hb.right];omega
  exact hh.ge ⟨hx,he (by rw [Matrix.mul_sub,mul_smul_comm,trace_sub,trace_smul,h₀,h₁,smul_zero,sub_zero])⟩

end AtFrame

namespace AtAxis

variable (h : AtAxis a b c Z₀ i P s u T)
include h

variable {ν μ : (Ax.parameters a c P T s)}

theorem pair_ratio (hn : ν ≠ 0) (ht : t.ncard = 4) (hv : t ⊆ (Function.support ν.val)) :
    ∃ (j k : I) (μ : (Ax.parameters a c P T s)), j ∈ t ∧ k ∈ t ∧ j ≠ k ∧ Apart F₃ ν μ ∧
      μ.val j = ν.val j ∧ μ.val k = ν.val k := by
  obtain ⟨η,_,ha⟩ := pair_inside (A := (⊤ : Submodule F₃ (Ax.parameters a c P T s))) (by rw [finrank_top,h.two_j])
    (show ν ∈ (⊤ : Submodule F₃ (Ax.parameters a c P T s)) from Submodule.mem_top) hn
  let f : I → F₃ := fun j => η.val j / ν.val j
  have hh : ¬ Set.InjOn f t := by
    intro hi
    have hu := Fintype.card_le_of_injective _ (Set.injOn_iff_injective.mp hi)
    rw [Set.fintypeCard_eq_ncard,ht,show Fintype.card F₃ = 3 by decide] at hu
    omega
  unfold Set.InjOn at hh
  push Not at hh
  obtain ⟨j,hj,k,hk,he,hne⟩ := hh
  refine ⟨j,k,η + (1 - f j) • ν,hj,hk,hne,AxRegular.shift ha _,?_,?_⟩
  · change η.val j + (1 - η.val j / ν.val j) * ν.val j = _
    rw [sub_mul,one_mul,div_mul_cancel₀ _ (hv hj)];ring
  rw [he]
  change η.val k + (1 - η.val k / ν.val k) * ν.val k = _
  rw [sub_mul,one_mul,div_mul_cancel₀ _ (hv hk)];ring

end AtAxis

structure AxPulse (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (Z : M F₃) (d : Set I) (B : M F₃) (v : I → F₃) : Prop
    extends AtAxis a b c Z₀ i P s u T where
  local_b : B ∈ perp (hull b (u \ d))
  short_b : (Ax.Short b s B)
  supported : Function.support v ⊆ d
  live : v ≠ 0
  through : ∀ ν : (Ax.parameters a c P T s), Ax.response a c (toAtAxis.chart Z ν) v ∈ byRows (rPart B)
  active_pair : ∃ ν μ : (Ax.parameters a c P T s), Apart F₃ ν μ ∧ Ax.response a c (toAtAxis.chart Z ν) v ≠ 0 ∧
    Ax.response a c (toAtAxis.chart Z μ) v = Ax.response a c (toAtAxis.chart Z ν) v

namespace AtAxis

open Ax

variable (h : AtAxis a b c Z₀ i P s u T) {ν μ : (Ax.parameters a c P T s)}
include h

theorem point_response (hz : Z ∈ T) (hj : ν.val j ≠ 0) (he : μ.val j = ν.val j) :
    (Ax.response a c (h.chart Z μ)) (Pi.single j (ν.val j)) = trace (c j * Z) • c j := by
  change (∑ l, (trace (a l * h.chart Z μ) * (Pi.single j (ν.val j) : I → F₃) l) • c l) = _
  rw [sum_eq_single j]
  · rw [Pi.single_eq_same,(h.chart_read hz μ).2,he,mul_assoc,Scalar.square hj,mul_one]
  · intro l _ hl;rw [Pi.single_eq_of_ne hl,mul_zero,zero_smul]
  simp

theorem two_response (hz : Z ∈ T) (hj : ν.val j ≠ 0) (hk : ν.val k ≠ 0)
    (he : μ.val j = ν.val j) (hf : μ.val k = ν.val k) : (Ax.response a c (h.chart Z μ)) ((Pi.single j (ν.val j) - Pi.single k (ν.val k) : I → F₃)) = ((trace (c j * Z) • c j - trace (c k * Z) • c k)) := by
  rw [map_sub,h.point_response hz hj he,h.point_response hz hk hf]

end AtAxis

namespace AtFrame

variable (h : AtFrame a b c Z₀ i P s u)
include h

open Ax

theorem pair_direction (hb : (Ax.Short b s B)) (hz : Z ∈ (byRows (normal P))) (hj : j ∈ (s ∩ seen b B))
    (hk : k ∈ (s ∩ seen b B)) (hj' : j ∈ seen c Z) (hk' : k ∈ seen c Z) (hne : j ≠ k) :
    ((trace (c j * Z) • c j - trace (c k * Z) • c k)) ∈ byRows (rPart B) ∧ ((trace (c j * Z) • c j - trace (c k * Z) • c k)) ≠ 0 := by
  constructor
  · have hh {l : I} (hl : l ∈ s) : trace (c l * Z₀) = 0 :=
      not_not.mp fun hm => (h.seen_eq.le hm) hl
    refine h.short_difference hb hz hj hj'
      (sub_mem (smul_mem _ _ (mem_hull c hj.2)) (smul_mem _ _ (mem_hull c hk.2))) ?_ ?_
    · rw [Matrix.sub_mul,smul_mul_assoc,smul_mul_assoc,trace_sub,trace_smul,trace_smul,
        hh hj.1,hh hk.1,smul_zero,smul_zero,sub_zero]
    rw [Matrix.sub_mul,smul_mul_assoc,smul_mul_assoc,trace_sub,trace_smul,trace_smul,
      smul_eq_mul,smul_eq_mul,Scalar.square hj',Scalar.square hk',sub_self]
  intro he
  apply (h.formula.cycle.five_apart h.length hb.rank hb.weight hj.2 hk.2 hne).2
  exact mem_span_singleton.mpr ⟨_,by rw [mul_smul,← sub_eq_zero.mp he,smul_smul,Scalar.square hj',one_smul]⟩

end AtFrame

namespace AtAxis

variable (h : AtAxis a b c Z₀ i P s u T)
include h

open Ax

variable {ν μ : (Ax.parameters a c P T s)} {v : I → F₃}

theorem pulse_make (hb : B ∈ perp (hull b (u \ d))) (hh : (Ax.Short b s B))
    (hv : (Function.support v) ⊆ d) (ha : Apart F₃ ν μ) (hr : (Ax.response a c (h.chart Z ν)) v = X) (ht : (Ax.response a c (h.chart Z μ)) v = X)
    (hx : X ∈ byRows (rPart B)) (hn : X ≠ 0) : (AxPulse a b c Z₀ i P s u T Z d B v) := by
  refine ⟨h,hb,hh,hv,?_,?_,ν,μ,ha,fun h₀ => hn (hr.symm.trans h₀),ht.trans hr.symm⟩
  · intro h₀;apply hn;rw [← hr,h₀,map_zero]
  intro η
  obtain ⟨r,t,rfl⟩ := ha.expand (A := (⊤ : Submodule F₃ (Ax.parameters a c P T s))) (by rw [finrank_top,h.two_j])
    Submodule.mem_top Submodule.mem_top (z := η) Submodule.mem_top
  change Ax.action a c v (h.chart Z (r • ν + t • μ)) ∈ _
  change Ax.action a c v (h.chart Z ν) = X at hr
  change Ax.action a c v (h.chart Z μ) = X at ht
  rw [map_add,map_smul,map_smul,map_add,map_smul,map_smul,hr,ht]
  exact add_mem (smul_mem _ r hx) (smul_mem _ t hx)

end AtAxis

namespace AxDark

open Ax

variable (h : AxDark a b c Z₀ i P s u T d e f g)
include h

variable {ν μ : (Ax.parameters a c P T s)}

theorem pulse (hd : (∃ η : Ax.parameters a c P T s, η ≠ 0 ∧ d ⊆ Function.support η.val)) (hz : Z ∈ T) (ht : d ⊆ seen c Z) :
    ∃ B v, (AxPulse a b c Z₀ i P s u T Z d B v) := by
  obtain ⟨ν,hν,hv⟩ := hd
  obtain ⟨B,hB,hb,hb'⟩ := h.three_sixes h.sizes.1 h.sizes.2.1 h.sizes.2.2.1
  have hh := h.first.dyad_short hB hb
  have hi := h.first.on_group hB
  obtain ⟨j,k,μ,hj,hk,hne,ha,he,hf⟩ := h.pair_ratio hν hb' (hi.trans hv)
  obtain ⟨hm,hn⟩ := h.pair_direction (j := j) (k := k) hh (h.pencil hz) hj hk (ht (hi hj)) (ht (hi hk)) hne
  have h₁ := h.two_response (ν := ν) (j := j) (k := k) hz (hv (hi hj)) (hv (hi hk)) (μ := ν) rfl rfl
  have h₂ := h.two_response (ν := ν) (j := j) (k := k) hz (hv (hi hj)) (hv (hi hk)) he hf
  refine ⟨B,_,h.pulse_make (d := d) hB hh ?_ ha h₁ h₂ hm hn⟩
  · intro l hl
    by_contra hl'
    have h₀ : l ≠ j := by rintro rfl;exact hl' (hi hj)
    have h₀' : l ≠ k := by rintro rfl;exact hl' (hi hk)
    exact hl (by rw [Pi.sub_apply,Pi.single_eq_of_ne h₀,Pi.single_eq_of_ne h₀',sub_zero])

theorem input_bound : 7 ≤ finrank F₃ ((Ax.input b (d ∪ e)).range) := by
  obtain ⟨X,hx,_,hx',hn,Y,hy,hy'⟩ := h.third.covered
  rw [mask_seen] at hx'
  have hu : g ⊆ seen c X := fun j hj =>
    (hx'.ge ⟨h.last.small hj,Set.disjoint_right.mp h.part.vw hj⟩).2
  have hh := rank_pair a c (byCols P) (Set.subset_union_left (t := g)) hy hy' hx
    Set.subset_union_right hu hn
  rw [h.third.large_four (by have := h.sizes;omega)] at hh
  have hv := Ax.dep_dim a c P T (f ∪ g)
  rw [← h.input_dim (Set.union_subset h.third.out h.last.out),h.off_last,
    Set.ncard_union_eq h.part.vw,h.sizes.2.2.1,h.sizes.2.2.2] at hv
  have hk : (Ax.input b (d ∪ e)).ker ≤ perp (hull b (d ∪ e)) := by
    refine fun B hB => mem_perp_hull.mpr fun j hj => ?_
    rw [← input_on b B hj,LinearMap.mem_ker.mp hB];rfl
  have := finrank_mono hk
  have ht := (Ax.input b (d ∪ e)).finrank_range_add_finrank_ker
  rw [show finrank F₃ (M F₃) = 9 by unfold M;rw [finrank_matrix,finrank_self];decide] at ht
  have hr : 1 ≤ readWidth a (byCols P) g := by
    have := h.last.cut_dim (Set.Subset.refl _)
    by_contra! h₀
    obtain ⟨B,hB,hb⟩ := nonzero_of_dim (A := perp (hull b (u \ g))) (by have := h.sizes;omega)
    have := h.last.site_lower hB hb
    have := rank_nonzero hb
    have := Set.ncard_mono (h.last.on_group hB)
    have := h.sizes;omega
  omega

end AxDark

namespace AtGroup

variable (h : AtGroup a b c Z₀ i P s u T g)
include h

open Ax

variable {v : I → F₃}

theorem piece_of_input (hv : v ∈ (Ax.dep a c P T s)) : (Ax.moment (Ax.parameters a c P T s)) (g.indicator v) = (Ax.moment (Ax.parameters a c P T s)) v := by
  obtain ⟨Z,hz,_,hg⟩ := h.word
  obtain ⟨_,_,_,_,hp⟩ := h.pack
  have he := congrArg (Ax.moment (Ax.parameters a c P T s)) (hp.square_piece (supported hv) Z)
  rw [← hg,map_add] at he
  change Ax.square (Ax.parameters a c P T s) c Z v + _ = _ at he
  rwa [square_zero h.toAtAxis hz hv,zero_add] at he

end AtGroup

namespace AxDark

open Ax

variable (h : AxDark a b c Z₀ i P s u T d e f g)
include h

variable {ν μ : (Ax.parameters a c P T s)}

theorem null_dim : finrank F₃ (((Ax.pad d).range ⊓ (Ax.moment (Ax.parameters a c P T s)).ker : Space F₃ I)) = 4 := by
  have hh : (momentSpan (Ax.parameters a c P T s) d).dualCoannihilator = ⊥ := by
    refine eq_bot_iff.mpr fun ν hν => ?_
    by_contra ht
    have hu := h.lower ht
    rw [Set.disjoint_iff_inter_eq_empty.mp (missing hν).symm,Set.ncard_empty] at hu
    omega
  have he := Subspace.finrank_add_finrank_dualCoannihilator_eq (momentSpan (Ax.parameters a c P T s) d)
  rw [hh,finrank_bot,h.two_j] at he
  have hh' := dim_moment (Ax.parameters a c P T s) d
  rw [h.sizes.1] at hh'
  omega

theorem null_word (B : M F₃) : input b d B ∈ (((Ax.pad d).range ⊓ (Ax.moment (Ax.parameters a c P T s)).ker : Space F₃ I)) := by
  have hv := actual_dep h.toAtAxis (show input b s B ∈ (input b s).range from ⟨B,rfl⟩)
  have he : input b d B = d.indicator (input b s B) := by
    funext j
    by_cases hj : j ∈ d
    · rw [input_on b B hj,Set.indicator_of_mem hj,input_on b B (h.first.out hj)]
    rw [Set.indicator_of_notMem hj]
    exact not_not.mp fun ht => hj (((input_scope b d B).le ht).1)
  refine ⟨padded.mpr (by rw [input_scope];exact Set.inter_subset_left),?_⟩
  apply LinearMap.mem_ker.mpr
  rw [he,h.first.piece_of_input hv,← h.last.piece_of_input hv]
  apply LinearMap.ext
  intro ν
  rw [moment_apply]
  refine sum_eq_zero fun j _ => ?_
  by_cases hj : j ∈ g
  · rw [show ν.val j = 0 from not_not.mp (Set.disjoint_left.mp (h.hide ν) hj),mul_zero]
  rw [Set.indicator_of_notMem hj,zero_mul]

end AxDark

namespace AxPulse

open Ax

variable {v w : I → F₃} (h : (AxPulse a b c Z₀ i P s u T Z d B v))
include h

theorem null_word (hz : Z ∈ T) (ht : d ⊆ seen c Z) (hs : d ⊆ s) : v ∈ (((Ax.pad d).range ⊓ (Ax.moment (Ax.parameters a c P T s)).ker : Space F₃ I)) := by
  refine ⟨padded.mpr h.supported,LinearMap.mem_ker.mpr ?_⟩
  apply LinearMap.ext
  intro ν
  obtain ⟨t,he⟩ := h.short_adjust h.short_b (h.pencil hz)
  have hh : (Ax.response a c (h.chart Z ν)) v * (Z - t • Z₀) = 0 :=
    normal_product (at_zero_cols he) (by rw [normal_normal];exact h.through ν)
  have hm := congrArg trace hh
  change trace ((∑ j, (trace (a j * (h.chart Z ν)) * v j) • c j) * _) = _ at hm
  rw [Matrix.sum_mul,trace_sum,trace_zero] at hm
  rw [moment_apply]
  refine Eq.trans (sum_congr rfl fun j _ => ?_) hm
  rw [smul_mul_assoc,trace_smul,(h.chart_read hz ν).2,smul_eq_mul]
  by_cases hv : v j = 0
  · rw [hv,zero_mul,mul_zero,zero_mul]
  have hj := h.supported hv
  have h₀ : trace (c j * Z₀) = 0 := not_not.mp fun hm => h.seen_eq.le hm (hs hj)
  rw [Matrix.mul_sub,mul_smul_comm,trace_sub,trace_smul,h₀,smul_zero,sub_zero]
  exact (show ∀ x y z : F₃, z ≠ 0 → x*y=z*y*x*z by decide) _ _ _ (ht hj)

end AxPulse

namespace AxDark

open Ax

variable (h : AxDark a b c Z₀ i P s u T d e f g)
include h

variable {ν μ : (Ax.parameters a c P T s)}

section

variable {v w : I → F₃}

theorem want_pair (h₁ : v ∈ (((Ax.pad d).range ⊓ (Ax.moment (Ax.parameters a c P T s)).ker : Space F₃ I))) (h₂ : w ∈ (((Ax.pad e).range ⊓ (Ax.moment (Ax.parameters a c P T s)).ker : Space F₃ I))) (hv : (Function.support v) ⊆ d) (hw : Function.support w ⊆ e) (hv' : v ≠ 0) (hw' : w ≠ 0) :
    ∃ (A : M F₃) (r t : F₃), (Ax.input b (d ∪ e)) A = r • v + t • w ∧ r • v + t • w ≠ 0 := by
  have ha : Apart F₃ v w := by
    refine ⟨hv',?_⟩
    intro he
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp he
    apply hw'
    funext j
    by_cases hj : (r • v) j = 0
    · exact hj
    exact (Set.disjoint_left.mp h.part.st (hv (show v j ≠ 0 from
      fun ht => hj (by rw [Pi.smul_apply,ht,smul_zero]))) (hw hj)).elim
  have hl : ((F₃ ∙ v ⊔ F₃ ∙ w : Space F₃ I)) ⊔ ((Ax.input b (d ∪ e)).range) ≤ (((Ax.pad d).range ⊓ (Ax.moment (Ax.parameters a c P T s)).ker : Space F₃ I)) ⊔ (((Ax.pad e).range ⊓ (Ax.moment (Ax.parameters a c P T s)).ker : Space F₃ I)) := by
    refine sup_le (sup_le ((span_singleton_le_iff_mem _ _).mpr (mem_sup_left h₁))
      ((span_singleton_le_iff_mem _ _).mpr (mem_sup_right h₂))) ?_
    rintro _ ⟨B,rfl⟩
    refine mem_sup.mpr ⟨_,h.null_word B,_,h.flip_first.null_word B,?_⟩
    funext j
    rw [Pi.add_apply]
    have off {t : Set I} (hj : j ∉ t) : input b t B j = 0 :=
      not_not.mp fun ht => hj (((input_scope b t B).le ht).1)
    by_cases hj : j ∈ d
    · rw [input_on b B hj,off (Set.disjoint_left.mp h.part.st hj),add_zero,
        input_on b B (show j ∈ d ∪ e from .inl hj)]
    by_cases hk : j ∈ e
    · rw [off hj,zero_add,input_on b B hk,input_on b B (show j ∈ d ∪ e from .inr hk)]
    rw [off hj,off hk,off (show j ∉ d ∪ e by grind),zero_add]
  have ht := (finrank_mono hl).trans (dim_join _ _)
  rw [h.null_dim,h.flip_first.null_dim] at ht
  have hh := finrank_sup_add_finrank_inf_eq ((F₃ ∙ v ⊔ F₃ ∙ w : Space F₃ I)) ((Ax.input b (d ∪ e)).range)
  rw [ha.dim] at hh
  have := h.input_bound
  obtain ⟨x,⟨hx,⟨A,hA⟩⟩,hn⟩ := nonzero_of_dim (A := ((F₃ ∙ v ⊔ F₃ ∙ w : Space F₃ I)) ⊓ ((Ax.input b (d ∪ e)).range)) (by omega)
  obtain ⟨_,hr,_,ht,rfl⟩ := mem_sup.mp hx
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hr
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp ht
  exact ⟨A,r,t,hA,hn⟩

end

variable {v w : I → F₃} {r' t' : F₃}

theorem read_combined (hz : Z ∈ T) (hf : f = u \ seen (maskList c s) Z)
    (he : (Ax.input b (d ∪ e)) A = r' • v + t' • w) (ν : (Ax.parameters a c P T s)) :
    (h.chart Z ν) * A = r' • ((Ax.response a c (h.chart Z ν)) v) + t' • ((Ax.response a c (h.chart Z ν)) w) := by
  rw [← map_smul,← map_smul,← map_add,← he,h.formula.output]
  refine sum_congr rfl fun j _ => ?_
  change (trace (a j * (h.chart Z ν)) * trace (b j * A)) • c j =
    (trace (a j * (h.chart Z ν)) * (Ax.input b (d ∪ e)) A j) • c j
  by_cases hj : j ∈ d ∪ e
  · rw [input_on b A hj]
  have hu : trace (a j * (h.chart Z ν)) = 0 := by
    refine not_not.mp fun ht => hj ?_
    exact ((h.covers ν hz hf).le ht).elim (fun h => .inl h.1) (fun h => .inr h.1)
  rw [hu,zero_mul,zero_mul]

end AxDark

namespace AxPulse

open Ax

variable {v w : I → F₃} (h : (AxPulse a b c Z₀ i P s u T Z d B v))
include h

variable {r' t' : F₃}

theorem split (hs : (finrank F₃ (Ax.col (h.chart Z)).range) ≤ 1) (hz : Z ∈ T) (hz' : Z ≠ 0)
    (hc : (AxPulse a b c Z₀ i P s u T Z e C w)) (hne : rPart B ≠ rPart C)
    (he : ∀ ν : (Ax.parameters a c P T s), (h.chart Z ν) * A = r' • ((Ax.response a c (h.chart Z ν)) v) + t' • ((Ax.response a c (h.chart Z ν)) w)) : r' = 0 := by
  by_contra hn
  obtain ⟨ν,μ,ha,h₁,h₂⟩ := h.active_pair
  have hh : (Ax.response a c (h.chart Z ν)) v ∈ byRows (normal (normal (rPart C))) := by
    refine vanish_iff.mpr fun p hp => ?_
    have ht (ν : (Ax.parameters a c P T s)) : (Ax.col (h.chart Z)) (A *ᵥ p) ν = r' • ((Ax.response a c (h.chart Z ν)) v *ᵥ p) := by
      have hy : (Ax.response a c (h.chart Z ν)) w ∈ byRows (normal (normal (rPart C))) := by rw [normal_normal];exact hc.through ν
      rw [Ax.col_apply,mulVec_mulVec,he,add_mulVec,smul_mulVec,smul_mulVec,
        vanish_iff.mp hy p hp,smul_zero,add_zero]
    have hm : (Ax.col (h.chart Z)) (A *ᵥ p) = 0 := by
      by_contra hu
      have hm := h.chart_one hz hz' hs (show (Ax.col (h.chart Z)) (A *ᵥ p) ∈ ((Ax.col (h.chart Z)).range) from ⟨_,rfl⟩) hu
      apply ha.2
      refine mem_span_singleton.mpr ⟨1,?_⟩
      rw [one_smul]
      exact hm (by rw [ht,ht,h₂])
    have hv := (ht ν).symm
    rw [hm,LinearMap.zero_apply] at hv
    exact (smul_eq_zero.mp hv).resolve_left hn
  rw [normal_normal] at hh
  have hu : 1 ≤ finrank F₃ (rPart ((Ax.response a c (h.chart Z ν)) v)) := by rw [rPart_dim];exact rank_nonzero h₁
  exact hne ((eq_of_le_of_finrank_le (rPart_le.mpr (h.through ν))
    (h.short_b.right.le.trans hu)).symm.trans
    (eq_of_le_of_finrank_le (rPart_le.mpr hh) (hc.short_b.right.le.trans hu)))

end AxPulse

namespace AtGroup

variable (h : AtGroup a b c Z₀ i P s u T g)
include h

theorem chart_six (hm : g.ncard = 6) (hz : Z ∈ T) (hg : g = u \ seen (maskList c s) Z) :
    (finrank F₃ (Ax.col (h.chart Z)).range) ≤ 1 := by
  have hh := finrank_mono (h.col_zero hz hg)
  have he := h.cut_dim (Set.Subset.refl _)
  have := h.col_count;have := h.order_four
  have ht := (Ax.col (h.chart Z)).finrank_range_add_finrank_ker
  rw [show finrank F₃ (V F₃) = 3 by unfold V;rw [finrank_pi];decide] at ht
  have := (Nat.add_le_add (le_refl (finrank F₃ (Ax.col (h.chart Z)).range)) hh).trans ht.le
  omega

end AtGroup

namespace AxDark

open Ax

variable (h : AxDark a b c Z₀ i P s u T d e f g)
include h

variable {ν μ : (Ax.parameters a c P T s)}

theorem no_wide (hd : (∃ η : Ax.parameters a c P T s, η ≠ 0 ∧ d ⊆ Function.support η.val)) (he : (∃ η : Ax.parameters a c P T s, η ≠ 0 ∧ e ⊆ Function.support η.val)) : False := by
  obtain ⟨Z,hz,hz',hf⟩ := h.third.word
  have ht := h.third.chart_six h.sizes.2.2.1 hz hf
  have hl := h.switch.seen_rest hf
  obtain ⟨B,v,hB⟩ := h.pulse hd hz hl.1
  obtain ⟨C,w,hC⟩ := h.flip_first.pulse he hz (h.flip_first.switch.seen_rest hf).1
  obtain ⟨A,r,t,hA,hn⟩ := h.want_pair (hB.null_word hz hl.1 h.first.out)
    (hC.null_word hz (h.flip_first.switch.seen_rest hf).1 h.second.out)
    hB.supported hC.supported hB.live hC.live
  have hu := h.read_combined hz hf hA
  have hh := h.short_rows hB.short_b hC.short_b
    (h.cross_apart hB.local_b hC.local_b hB.short_b.ne hC.short_b.ne)
  have hr := hB.split ht hz hz' hC hh hu
  have hs := hC.split (r' := t) (t' := r) (A := A) ht hz hz' hB hh.symm
    (fun ν => (hu ν).trans (add_comm _ _))
  exact hn (by rw [hr,hs,zero_smul,zero_smul,zero_add])

theorem impossible : False := by
  rcases h.wide with hh|hh
  · rcases h.flip_first.flip_second.wide with ht|ht
    · exact h.no_wide hh ht
    exact h.flip_second.no_wide hh ht
  rcases h.flip_second.wide with ht|ht
  · exact h.no_wide ht hh
  exact h.flip_first.flip_second.no_wide hh ht

end AxDark

end

end Lemmata.MatmulRank23.Ternary
