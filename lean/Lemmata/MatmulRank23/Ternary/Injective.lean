module

public import Lemmata.MatmulRank23.Ternary.CommonKernel2

/-!
# The injective case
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

namespace AxBand

open Ax

variable {ν μ : (Ax.parameters a c P T s)} (h : (AxBand a b c Z₀ i P s u T d e f g ν Z))
include h

theorem site_five (hf : f.ncard = 6) : ∃ B, (Ax.SiteRow b s u d B) ∧ ¬ cPart B ≤ (normal (rightDirs h.charts)) := by
  obtain ⟨B,hB,hb⟩ := h.first.pick_short (h.final_sizes hf).2.2.2.1.ge
    (h.first.not_phys (h.no_phys hf)).1
  refine ⟨B,⟨hb,hB⟩,fun ht => ?_⟩
  have hh := finrank_mono ht
  rw [h.common_zero hf,hb.left] at hh
  omega

theorem final_seven (hf : f.ncard = 6) : wt a (h.chart Z ν) = 7 := by
  obtain ⟨B,hb,hn⟩ := h.site_five hf
  obtain ⟨C,hc,hm⟩ := h.swapB.site_five hf
  have hp := h.third.phys_six hf
  exact h.slim_seven hp (h.one_each hp hb hc hn hm)

theorem final_six (hf : f.ncard = 6) (hd : ((d ∩ Function.support ν.val).ncard) = 3) : f ⊆ (Function.support ν.val) := by
  have he := h.swapG.no_phys hf
  unfold AtAxis.physical at he
  push Not at he
  obtain ⟨Y,hy,hn,hh,ht⟩ := he
  have H : (AxBand a b c Z₀ i P s u T d f e g ν Y) := ⟨h.flipG,hy,hn,hh⟩
  have hw := (H.weights H.chart_mem H.chart_live).resolve_left fun hw => by
    rw [← h.char_rank hy,hw.2] at ht
    omega
  rw [H.weight_pair] at hw
  exact (Set.eq_of_subset_of_ncard_le (Set.inter_subset_left (s := f) (t := (Function.support ν.val)))
    (by omega)).ge.trans Set.inter_subset_right

end AxBand

structure AxLast (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (d e f g : Set I) (ν : (Ax.parameters a c P T s)) (Z Y : M F₃) : Prop
    extends (AxBand a b c Z₀ i P s u T d e f g ν Z) where
  other : (AxBand a b c Z₀ i P s u T d f e g ν Y)
  size_f : f.ncard = 6
  on_d : ((d ∩ Function.support ν.val).ncard) = 3
  on_e : ((e ∩ Function.support ν.val).ncard) = 4
  y_rank : (toAxBand.chart Y ν).rank = 2

theorem AxBand.choose_last {ν : (Ax.parameters a c P T s)} (h : (AxBand a b c Z₀ i P s u T d e f g ν Z)) (hf : f.ncard = 6)
    (hd : ((d ∩ Function.support ν.val).ncard) = 3) : ∃ Y, (AxLast a b c Z₀ i P s u T d e f g ν Z Y) := by
  have he := h.swapG.no_phys hf
  unfold AtAxis.physical at he
  push Not at he
  obtain ⟨Y,hy,hn,hh,ht⟩ := he
  have hw := h.final_seven hf
  rw [h.weight_pair] at hw
  refine ⟨Y,h,⟨h.flipG,hy,hn,hh⟩,hf,hd,by omega,?_⟩
  rw [h.char_rank hy]
  exact le_antisymm (h.coeff_size hy hn).2 ht

theorem AtAxis.last_case (h : AtAxis a b c Z₀ i P s u T) : ∃ d e f g ν Z Y, (AxLast a b c Z₀ i P s u T d e f g ν Z Y) := by
  obtain ⟨f,_,_,_,H,h₁,h₂,h₃⟩ := h.sorted Set.ncard
  have hf := H.six_exists h₃ h₂ h₁
  obtain ⟨d,e,g,ν,hg⟩ := H.gap hf
  obtain ⟨Z,hz,hn,hc⟩ := hg.first.word
  have k : (AxBand a b c Z₀ i P s u T d e f g ν Z) := ⟨hg.turnG,hz,hn,hc⟩
  have hh := k.final_seven hf
  have ha := k.hit_three (by omega)
  have hb := k.swapB.hit_three (by omega)
  rw [k.weight_pair] at hh
  by_cases hd : ((d ∩ Function.support ν.val).ncard) = 3
  · exact ⟨_,_,_,_,_,_,k.choose_last hf hd⟩
  exact ⟨_,_,_,_,_,_,k.swapB.choose_last hf (by omega)⟩

namespace AxGap

open Ax

variable {ν μ : (Ax.parameters a c P T s)} (h : (AxGap a b c Z₀ i P s u T d e f g ν))
include h

theorem input_bound : finrank F₃ (Ax.input b d).range + 1 ≤ d.ncard := by
  have hh : (Ax.input b d).range ≤ (Ax.vanish (Ax.parameters a c P T s) ν d) := by
    rintro _ ⟨B,rfl⟩
    refine ⟨padded.mpr ((input_scope b d B).le.trans Set.inter_subset_left),?_⟩
    change (Ax.moment (Ax.parameters a c P T s)) ((Ax.input b d) B) ν = 0
    rw [h.piece,h.piece_null]
  exact (Nat.add_le_add_right (finrank_mono hh) 1).trans h.vanish_bound

theorem single_lift {v : I → F₃} (hv : Function.support v ⊆ d) (hν : (Ax.moment (Ax.parameters a c P T s)) v ν = 0) :
    ∃ B, (Ax.input b d) B = v := by
  obtain ⟨w,hw,hh⟩ := h.swapG.moment_full ((Ax.moment (Ax.parameters a c P T s)) v)
  obtain ⟨B,hB,_⟩ := h.pair_lift hv hw hν hh.symm
  exact ⟨B,hB⟩

theorem input_off (hb : B ∈ perp (hull b (u \ e))) : (Ax.input b d) B = 0 := by
  apply Function.support_eq_empty_iff.mp
  rw [input_scope]
  exact Set.eq_empty_of_forall_notMem fun j hj => hj.2 (mem_perp_hull.mp hb j
    ⟨h.first.small hj.1,Set.disjoint_left.mp h.part.st hj.1⟩)

end AxGap

namespace AxBand

open Ax

variable {ν μ : (Ax.parameters a c P T s)} (h : (AxBand a b c Z₀ i P s u T d e f g ν Z))
include h

theorem first_range (B : M F₃) (hs : h.slim) : ((Ax.response a c (h.chart Z ν)).comp (Ax.input b d)) B ∈ (byCols (cPart (h.chart Z ν))) := by
  apply hs ((input_scope b d B).le.trans Set.inter_subset_left)
  rw [h.piece,h.piece_null]

theorem first_mul (hb : B ∈ perp (hull b (u \ d))) : ((Ax.response a c (h.chart Z ν)).comp (Ax.input b d)) B = (h.chart Z ν) * B := by
  rw [h.combined,h.swapG.input_off hb,map_zero,add_zero]
  rfl

theorem first_zero (hb : B ∈ perp (hull b (u \ e))) : ((Ax.response a c (h.chart Z ν)).comp (Ax.input b d)) B = 0 := by
  rw [LinearMap.comp_apply,h.input_off hb,map_zero]

theorem first_slope (k : (AxBand a b c Z₀ i P s u T d f e g ν Y)) :
    ∃ α : F₃, ∀ B, ((Ax.response a c (h.chart Y ν)).comp (Ax.input b d)) B = α • ((Ax.response a c (h.chart Z ν)).comp (Ax.input b d)) B := by
  obtain ⟨α,hα⟩ := h.first.slope h.memZ k.memZ h.cover
  exact ⟨α,fun B => h.chart_scale k.memZ ((input_scope b d B).le.trans Set.inter_subset_left) hα⟩

theorem first_all (hb : (Ax.SiteRow b s u d B)) (ht : d ⊆ (Function.support ν.val)) (hx : X ∈ byCols P) :
    X * B ∈ ((Ax.response a c (h.chart Z ν)).comp (Ax.input b d)).range := by
  obtain ⟨v,hv,he⟩ := h.active_lift hb ht X hx
  have hh := hv.trans (h.first.on_group hb.loc)
  have hν : (Ax.moment (Ax.parameters a c P T s)) v ν = 0 := by
    rw [← h.chart_response hh,he]
    exact mem_perp'.mp (h.annihilator h.memZ) _ (cols_sends le_rfl hx _)
  obtain ⟨C,hC⟩ := h.single_lift hh hν
  exact ⟨C,by rw [LinearMap.comp_apply,hC,he]⟩

theorem small_ranges (he : e.ncard = 6) (hz : (h.chart Z ν).rank = 2) (hd : (finrank F₃ ((Ax.response a c (h.chart Z ν)).comp (Ax.input b d)).range) ≤ 1) :
    Disjoint ((Ax.response a c (h.chart Z ν)).comp (Ax.input b d)).range ((Ax.response a c (h.chart Z ν)).comp (Ax.input b e)).range ∧ finrank F₃ (Ax.input b e).range = (finrank F₃ ((Ax.response a c (h.chart Z ν)).comp (Ax.input b e)).range) := by
  have hh : (LinearMap.mulLeft F₃ (h.chart Z ν)).range ≤ ((Ax.response a c (h.chart Z ν)).comp (Ax.input b d)).range ⊔ ((Ax.response a c (h.chart Z ν)).comp (Ax.input b e)).range := by
    rintro _ ⟨B,rfl⟩
    exact mem_sup.mpr ⟨_,⟨B,rfl⟩,_,⟨B,rfl⟩,(h.combined B).symm⟩
  have ht := finrank_mono hh
  rw [image_left,cols_dim,cPart_dim,hz] at ht
  have hu := h.swapG.input_bound
  have hv : (finrank F₃ ((Ax.response a c (h.chart Z ν)).comp (Ax.input b e)).range) ≤ finrank F₃ (Ax.input b e).range := by rw [LinearMap.range_comp];exact finrank_map_le _ _
  have := finrank_sup_add_finrank_inf_eq ((Ax.response a c (h.chart Z ν)).comp (Ax.input b d)).range ((Ax.response a c (h.chart Z ν)).comp (Ax.input b e)).range
  exact ⟨disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega)),by omega⟩

theorem small_kernel (he : e.ncard = 6) (hz : (h.chart Z ν).rank = 2) (hd : (finrank F₃ ((Ax.response a c (h.chart Z ν)).comp (Ax.input b d)).range) ≤ 1)
    (hb : (h.chart Z ν) * B = 0) : ((Ax.response a c (h.chart Z ν)).comp (Ax.input b d)) B = 0 ∧ (Ax.input b e) B = 0 := by
  obtain ⟨ha,ht⟩ := h.small_ranges he hz hd
  have heq : ((Ax.response a c (h.chart Z ν)).comp (Ax.input b d)) B + ((Ax.response a c (h.chart Z ν)).comp (Ax.input b e)) B = 0 := (h.combined B).symm.trans hb
  have hh : ((Ax.response a c (h.chart Z ν)).comp (Ax.input b d)) B = 0 := Submodule.disjoint_def.mp ha _ ⟨B,rfl⟩
    (by rw [eq_neg_of_add_eq_zero_left heq];exact neg_mem ⟨B,rfl⟩)
  rw [hh,zero_add] at heq
  have hk : (Ax.input b e).ker = ((Ax.response a c (h.chart Z ν)).comp (Ax.input b e)).ker := by
    refine eq_of_le_of_finrank_le (fun X hX => LinearMap.mem_ker.mpr ?_) ?_
    · rw [LinearMap.comp_apply,LinearMap.mem_ker.mp hX,map_zero]
    have := (Ax.input b e).finrank_range_add_finrank_ker
    have := ((Ax.response a c (h.chart Z ν)).comp (Ax.input b e)).finrank_range_add_finrank_ker
    omega
  exact ⟨hh,LinearMap.mem_ker.mp (hk.ge (LinearMap.mem_ker.mpr heq))⟩

end AxBand

namespace Ax

theorem factor_one (F : M F₃ →ₗ[F₃] M F₃) (h : finrank F₃ F.range ≤ 1) :
    ∃ B C : M F₃, ∀ Y : M F₃, F Y = trace (B * Y) • C ∧ (F Y = 0 → trace (B * Y) = 0) := by
  by_cases hh : finrank F₃ F.range = 0
  · rw [Submodule.finrank_eq_zero,LinearMap.range_eq_bot] at hh
    exact ⟨0,0,by simp [hh]⟩
  obtain ⟨C,hC,hc⟩ := nonzero_of_dim (A := F.range) (by omega)
  have he : F₃ ∙ C = F.range := by
    refine eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr hC) ?_
    rwa [finrank_span_singleton hc]
  obtain ⟨A,ha⟩ : ∃ A, trace (A * C) ≠ 0 := by
    by_contra! h₀
    exact hc (Matrix.ext_iff_trace_mul_right.mpr fun A => by rw [trace_mul_comm,h₀,zero_mul,trace_zero])
  obtain ⟨B,hB⟩ := traceDual.surjective ((trace (A * C))⁻¹ • (traceDual A).comp F)
  refine ⟨B,C,fun Y => ?_⟩
  have hb : trace (B * Y) = (trace (A * C))⁻¹ * trace (A * F Y) := DFunLike.congr_fun hB Y
  obtain ⟨t,ht⟩ := mem_span_singleton.mp (he.ge (show F Y ∈ F.range from ⟨_,rfl⟩))
  rw [hb]
  constructor
  · rw [← ht,mul_smul_comm,trace_smul,smul_eq_mul,mul_comm t,inv_mul_cancel_left₀ ha]
  intro hy
  rw [hy,mul_zero,trace_zero,mul_zero]

end Ax

/-- Change one label to the first factor of a one-dimensional response.
The correction in the other slot leaves the trilinear form unchanged. -/
theorem Formula.use_response (h : Formula a b c) (v : I → F₃) (hj : v j ≠ 0)
    (he : ∀ Y : M F₃, ∑ k, (v k * trace (b k * Y)) • c k = trace (B * Y) • C) :
    ∃ a' c', Formula a' (fun k => if k = j then B else b k) c' := by
  let A := (v j)⁻¹ • a j
  have ha : v j • A = a j := smul_inv_smul₀ hj _
  refine ⟨fun k => if k = j then A else a k - v k • A,
    fun k => if k = j then C else c k,formula_output.mpr fun X Y => ?_⟩
  let R := (trace (A * X) * trace (B * Y)) • C
  rw [h.output]
  refine Eq.trans (b := ∑ k, ((trace (a k * X) * trace (b k * Y)) • c k -
    trace (A * X) • (v k * trace (b k * Y)) • c k + (if k = j then R else 0))) ?_ ?_
  · rw [sum_add_distrib,sum_sub_distrib,← Finset.smul_sum,he]
    simp [R,mul_smul]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k = j
  · subst k
    simp only [ite_true,← ha,smul_mul_assoc,trace_smul,smul_eq_mul,← mul_smul]
    rw [mul_assoc,mul_left_comm,sub_self,zero_add]
  simp only [ite_eq_right hk,add_zero,smul_mul_assoc,trace_sub,
    trace_smul,smul_eq_mul,sub_mul,sub_smul,← mul_smul]
  rw [mul_assoc,mul_left_comm]

namespace AtFrame

variable (h : AtFrame a b c Z₀ i P s u)
include h

theorem inner_miss (hc : Ax.Short b s C) :
    ∃ k ∈ sᶜ, b k ∈ byRows (normal (cPart C)) := by
  obtain ⟨k,hk,hk'⟩ : ∃ k ∈ sᶜ, k ∉ seen b C := by
    by_contra! hh
    have := Set.ncard_mono (show sᶜ ⊆ sᶜ ∩ seen b C from fun k hk => ⟨hk,hh k hk⟩)
    have := hc.miss
    have := h.inside
    omega
  refine ⟨k,hk,?_⟩
  rw [← perp_cols]
  refine mem_perp.mpr fun A hA => ?_
  have he {X : M F₃} (hx : X ∈ byCols (cPart C)) :
      X * Z₀ ∈ rectangle (cPart C) (normal P) :=
    ⟨cols_sends le_rfl hx _,prod_in (by rw [h.normal_eq];exact row_space _) _⟩
  have hh : F₃ ∙ (C * Z₀) = rectangle (cPart C) (normal P) := by
    refine eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr (he (columns C))) ?_
    rw [rect_line _ h.line,hc.left,finrank_span_singleton (h.hits_nonzero hc)]
  obtain ⟨t,ht⟩ := mem_span_singleton.mp (hh.ge (he hA))
  have hz : (A - t • C) * Z₀ = 0 := by rw [Matrix.sub_mul,smul_mul_assoc,ht,sub_self]
  by_contra hn
  apply h.product_hit (j := k) ⟨hk,?_⟩ hz
  change trace _ ≠ 0
  rwa [Matrix.mul_sub,mul_smul_comm,trace_sub,trace_smul,
    show trace (b k * C) = 0 from not_not.mp hk',smul_zero,sub_zero]

end AtFrame

namespace AxLast

open Ax

variable {ν μ : (Ax.parameters a c P T s)} (h : AxLast a b c Z₀ i P s u T d e f g ν Z Y)
include h

theorem left_null (hc : (Ax.SiteRow b s u e C)) (hx : X ∈ byCols (cPart C)) : (h.chart Y ν) * X = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← mulVec_mulVec,zero_mulVec]
  have hp := cPart_le.mpr ((left_min.mp le_rfl) hc.loc) (column_value hx (Pi.single j 1))
  exact DFunLike.congr_fun (LinearMap.mem_ker.mp (h.second.col_zero h.other.memZ h.other.cut hp)) ν

theorem large : 2 ≤ finrank F₃ ((Ax.response a c (h.chart Y ν)).comp (Ax.input b d)).range := by
  by_contra! hd
  obtain ⟨C,hc,_⟩ := h.swapB.site_five h.size_f
  obtain ⟨k,hk,hk'⟩ := h.inner_miss hc.toShort
  obtain ⟨j,hj,hv⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show 0 < (d ∩ (Function.support ν.val)).ncard by rw [h.on_d];decide)
  obtain ⟨A,B,hAB⟩ := factor_one ((Ax.response a c (h.chart Y ν)).comp (Ax.input b d)) (by omega)
  let v := d.indicator (readout a (h.chart Y ν))
  have hjv : v j ≠ 0 := by
    rw [show v j = trace (a j * (h.chart Y ν)) from Set.indicator_of_mem hj _]
    exact h.other.active_pair.ge (.inl ⟨hj,hv⟩)
  have he (X : M F₃) : ∑ l, (v l * trace (b l * X)) • c l = trace (A * X) • B := by
    rw [← (hAB X).1]
    refine sum_congr rfl fun l _ => ?_
    by_cases hl : l ∈ d
    · rw [input_on b _ hl];simp [v,hl]
    have hn : (Ax.input b d) X l = 0 := not_not.mp fun ht => hl (((input_scope b d X).le ht).1)
    simp [hn,v,hl]
  obtain ⟨a',c',hf⟩ := h.formula.use_response v hjv he
  have hh {X} (hx : X ∈ byCols (cPart C)) := h.other.small_kernel h.size_f h.y_rank
    (by omega) (h.left_null hc hx)
  have hA : A ∈ byRows (normal (cPart C)) := by
    rw [← perp_cols]
    exact mem_perp.mpr fun X hx => (hAB X).2 (hh hx).1
  have hl : hull (fun l => if l = j then A else b l) (insert j (insert k f)) ≤ byRows (normal (cPart C)) := by
    apply hull_le.mpr
    intro l hl
    by_cases hlj : l = j
    · rwa [ite_eq_left hlj]
    rw [ite_eq_right hlj]
    rcases (Set.mem_insert_iff.mp hl).resolve_left hlj with rfl|hl
    · exact hk'
    rw [← perp_cols]
    refine mem_perp.mpr fun X hx => ?_
    rw [← input_on b X hl,(hh hx).2];rfl
  have ht := h.caps.physical hf.cycle (plane_normal hc.left) hl
  have hkn : k ∉ f := fun hm => hk (h.third.out hm)
  have hjn : j ∉ insert k f := by
    rintro (rfl|hm)
    · exact hk (h.first.out hj)
    exact Set.disjoint_left.mp h.part.sv hj hm
  rw [Set.ncard_insert_of_notMem hjn,Set.ncard_insert_of_notMem hkn,h.size_f] at ht
  omega

end AxLast

namespace AxBand

open Ax

variable {ν μ : (Ax.parameters a c P T s)} (h : AxBand a b c Z₀ i P s u T d e f g ν Z)
include h

theorem four_large (hw : wt a (h.chart Z ν) = 7) (hd : (d ∩ (Function.support ν.val)).ncard = 4) :
    2 ≤ finrank F₃ ((Ax.response a c (h.chart Z ν)).comp (Ax.input b d)).range := by
  by_contra! hsmall
  obtain ⟨A,C,hAC⟩ := factor_one ((Ax.response a c (h.chart Z ν)).comp (Ax.input b d)) (by omega)
  obtain ⟨k,hk⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show 0 < (d ∩ (Function.support ν.val)).ncard by omega)
  let W := Ax.response a c (h.chart Z ν)
  let v (j : I) : I → F₃ := Pi.single j (ν.val j)
  have he (j : ↥(d ∩ (Function.support ν.val))) : ∃ t : F₃, W (v j - v k) = t • C := by
    obtain ⟨B,hB⟩ := h.single_lift (v := v j - v k)
      (padded.mp (sub_mem (padded.mpr (point j.property).1) (padded.mpr (point hk).1)))
      (by unfold v;rw [map_sub,LinearMap.sub_apply,(point j.property).2,(point hk).2,sub_self])
    exact ⟨_,by rw [← hB];exact (hAC B).1⟩
  choose t ht using he
  have hi : Function.Injective t := by
    intro x y heq
    apply Subtype.ext
    by_contra hn
    have hh := ht x
    rw [heq,← ht y,map_sub,map_sub,sub_left_inj] at hh
    exact h.difference_ne hw x.property y.property hn (by change W (v x - v y) = 0;rw [map_sub,hh,sub_self])
  have := Fintype.card_le_of_injective t hi
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,hd,show Fintype.card F₃ = 3 by decide] at this
  omega

end AxBand

namespace AxEigen

open Ax

variable {μ : (Ax.parameters a c P T s)} (h : (AxEigen a b c Z₀ i P s u T μ L))
include h

theorem code_proper (hs : finrank F₃ (Ax.dep b c ⊤ T s) ≤ 7) :
    ¬ (byRows (normal L)).map ((scale μ.val).comp (readout c)) ≤ ((byCols P).map (readout a)) := by
  intro hh
  have he : finrank F₃ (byRows (normal L) ⊓ ((byCols P).map (readout a)).comap ((scale μ.val).comp (readout c)) : Family F₃) = 6 := by
    have hu : byRows (normal L) ≤ (byRows (normal L) ⊓ ((byCols P).map (readout a)).comap ((scale μ.val).comp (readout c)) : Family F₃) :=
      fun X hx => ⟨hx,hh ⟨X,hx,rfl⟩⟩
    rw [le_antisymm inf_le_left hu,rows_dim,plane_normal h.one]
  have hw : (byRows (normal L) ⊓ ((byCols P).map (readout a)).comap ((scale μ.val).comp (readout c)) : Family F₃) ⊓ (h.undo.comp ((scale μ.val).comp (readout c))).ker ≤ (byRows (normal L) ⊓ ((scale μ.val).comp (readout c)).ker : Family F₃) := by
    intro X hx
    refine ⟨hx.1.1,?_⟩
    exact (h.code_read hx.1).2.symm.trans (by rw [LinearMap.mem_ker.mp hx.2,map_zero])
  have := finrank_mono hw
  have := dim_map (h.undo.comp ((scale μ.val).comp (readout c))) (byRows (normal L) ⊓ ((byCols P).map (readout a)).comap ((scale μ.val).comp (readout c)) : Family F₃)
  obtain ⟨hu,hv⟩ := h.code_three hs
  obtain ⟨hl,ht⟩ := h.code_low
  have := h.code_high (hv (by omega)).le
  omega

theorem code_span (hs : finrank F₃ (Ax.dep b c ⊤ T s) ≤ 7) :
    (Ax.dep b c ⊤ T s) ≤ ((byCols P).map (readout a)) ⊔ (byRows (normal L)).map ((scale μ.val).comp (readout c)) := by
  have he := sup_le h.extra_base h.code_sub
  have hh : ((byCols P).map (readout a)) < ((byCols P).map (readout a)) ⊔ (byRows (normal L)).map ((scale μ.val).comp (readout c)) :=
    lt_of_le_of_ne le_sup_left fun ht => h.code_proper hs (ht.ge.trans' le_sup_right)
  have := Submodule.finrank_lt_finrank_of_lt hh
  have := h.base_six
  exact (eq_of_le_of_finrank_le he (by omega)).ge

end AxEigen

namespace AxLast

open Ax

variable {ν μ : (Ax.parameters a c P T s)} (h : AxLast a b c Z₀ i P s u T d e f g ν Z Y)
include h

theorem left_word : (fun j => if j ∈ d then trace (a j * (h.chart Z ν)) else 0) ∈ (Ax.dep b c ⊤ T s) := by
  refine mem_dep.mpr ⟨?_,?_⟩
  · intro j hj
    exact h.first.out (by_contra fun ht => hj (ite_eq_right ht))
  intro B _ X hx
  have ht := h.first_range B (h.seven_slim (h.final_seven h.size_f))
  have hh := mem_perp'.mp (h.annihilator hx) _
    (cols_sub (cPart_le.mpr h.chart_mem) ht)
  refine Eq.trans (congrArg (fun A => trace (A * X)) ?_) hh
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ d
  · rw [ite_eq_left hj,input_on b _ hj,mul_comm]
  have hu : (Ax.input b d) B j = 0 := not_not.mp fun ht => hj (((input_scope b d B).le ht).1)
  rw [ite_eq_right hj,hu,mul_zero,mul_zero]

theorem decomposition (he : (AxEigen a b c Z₀ i P s u T μ L)) :
    ∃ M₀ ∈ byCols P, ∃ A ∈ byRows (normal L),
      ∀ j, (if j ∈ d then trace (a j * (h.chart Z ν)) else 0) =
        trace (a j * M₀) + μ.val j * trace (c j * A) := by
  obtain ⟨_,⟨M₀,hm,rfl⟩,_,⟨A,ha,rfl⟩,hw⟩ :=
    mem_sup.mp (he.code_span h.seven.le h.left_word)
  exact ⟨M₀,hm,A,ha,fun j => (congrFun hw j).symm⟩

theorem compare {D₀ : M F₃} (he : (AxEigen a b c Z₀ i P s u T μ L)) (ha : A ∈ byRows (normal L))
    (hw : ∀ j, (if j ∈ d then trace (a j * (h.chart Z ν)) else 0) =
      trace (a j * X) + μ.val j * trace (c j * A))
    (hy : D₀ ∈ (byRows (normal L) ⊓ ((byCols P).map (readout a)).comap ((scale μ.val).comp (readout c)) : Family F₃)) :
    (∑ j, (trace (c j * D₀) * (if j ∈ d then trace (a j * (h.chart Z ν)) else 0)) • b j) = D₀ * X := by
  have hh : A * ((h.undo.comp ((scale μ.val).comp (readout c))) D₀) = 0 := normal_product (he.code_line h.seven.le hy) ha
  rw [← add_zero (D₀ * X),← hh,h.formula.cycle.cycle.output,h.formula.cycle.cycle.output,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h₁ : trace (a j * ((h.undo.comp ((scale μ.val).comp (readout c))) D₀)) = μ.val j * trace (c j * D₀) := congrFun (he.code_read hy).2 j
  rw [hw,h₁,← add_smul]
  congr 1;ring

theorem error_space (he : (AxEigen a b c Z₀ i P s u T μ L)) :
    ∃ M₀ ∈ byCols P, ∀ B, ((Ax.response a c (h.chart Z ν)).comp (Ax.input b d)) B - M₀ * B ∈ perp (byRows (normal L) ⊓ ((byCols P).map (readout a)).comap ((scale μ.val).comp (readout c)) : Family F₃) := by
  obtain ⟨M₀,hm,A,ha,hw⟩ := h.decomposition he
  refine ⟨M₀,hm,fun B => mem_perp'.mpr fun X hx => ?_⟩
  have hh := congrArg (fun M => trace (M * B)) (h.compare he ha hw hx)
  rw [Matrix.sum_mul,trace_sum,Matrix.mul_assoc] at hh
  rw [Matrix.mul_sub,trace_sub,sub_eq_zero,← hh,trace_mul_comm]
  change trace ((∑ j, (trace (a j * (h.chart Z ν)) * (Ax.input b d) B j) • c j) * X) = _
  rw [Matrix.sum_mul,trace_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc,trace_smul,smul_eq_mul,smul_mul_assoc,trace_smul,smul_eq_mul]
  by_cases hj : j ∈ d
  · rw [ite_eq_left hj,input_on b _ hj];ring
  have hu : (Ax.input b d) B j = 0 := not_not.mp fun ht => hj (((input_scope b d B).le ht).1)
  simp [hu,hj]

theorem left_one : finrank F₃ (cPart (h.chart Z ν)) = 1 :=
  (cPart_dim _).trans (h.one_rank (h.third.phys_six h.size_f))

theorem eigen_apart (he : (AxEigen a b c Z₀ i P s u T μ L)) : (cPart (h.chart Z ν)) ≠ L := by
  intro hk
  obtain ⟨F,hF,hn⟩ := h.chart_no_zero h.memZ h.nz
  have hi := h.chart_one h.memZ h.nz (h.third.phys_six h.size_f h.memZ h.nz h.cut) hF hn
  have hμ : F μ ≠ 0 := fun hh => he.live (hi (hh.trans (map_zero _).symm))
  have hl : F₃ ∙ F μ = L := by
    refine eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr
      (he.eigen F (h.col_le h.memZ hF))) ?_
    rw [finrank_span_singleton hμ,he.one]
  have hv : F ν ∈ L := by
    obtain ⟨p,rfl⟩ := hF
    rw [← hk]
    exact column_value (columns (h.chart Z ν)) p
  obtain ⟨t,ht⟩ := mem_span_singleton.mp (hl.ge hv)
  have heq : ν = t • μ := hi (by rw [map_smul,ht])
  have hu : (h.chart Y ν) ∈ byCols L := by
    rw [congrArg (h.chart Y) heq,map_smul]
    exact smul_mem _ _ (he.eigen_chart h.other.memZ)
  have := rank_le_cols hu
  rw [h.y_rank,he.one] at this
  omega

theorem plane_split (he : (AxEigen a b c Z₀ i P s u T μ L)) : byCols P = byCols (cPart (h.chart Z ν)) ⊔ byCols L := by
  have hd := AtPort.line_disjoint h.left_one he.one (h.eigen_apart he)
  refine (eq_of_le_of_finrank_le (sup_le (cols_sub (cPart_le.mpr h.chart_mem)) (cols_sub he.sub_p)) ?_).symm
  have ht := finrank_sup_add_finrank_inf_eq (byCols (cPart (h.chart Z ν))) (byCols L)
  rw [disjoint_iff.mp hd,finrank_bot,cols_dim,cols_dim,h.left_one,he.one] at ht
  rw [h.six];omega

theorem left_approx :
    ∃ M₀ ∈ byCols (cPart (h.chart Z ν)), ∃ W : Family F₃, finrank F₃ W ≤ 1 ∧ ∀ B, ((Ax.response a c (h.chart Z ν)).comp (Ax.input b d)) B - M₀ * B ∈ W := by
  obtain ⟨_,μ,L,he⟩ := h.has_eigen h.seven.le
  obtain ⟨X,hx,ht⟩ := h.error_space he
  obtain ⟨M₀,hm,N,hn,rfl⟩ := mem_sup.mp ((h.plane_split he).le hx)
  have hl : byCols L ≤ perp (byRows (normal L) ⊓ ((byCols P).map (readout a)).comap ((scale μ.val).comp (readout c)) : Family F₃) := by
    refine fun A ha => mem_perp'.mpr fun B hb => ?_
    rw [normal_product ha hb.1,trace_zero]
  refine ⟨M₀,hm,byCols (cPart (h.chart Z ν)) ⊓ perp (byRows (normal L) ⊓ ((byCols P).map (readout a)).comap ((scale μ.val).comp (readout c)) : Family F₃),?_,fun B => ⟨?_,?_⟩⟩
  · have hh : Disjoint (byCols (cPart (h.chart Z ν)) ⊓ perp (byRows (normal L) ⊓ ((byCols P).map (readout a)).comap ((scale μ.val).comp (readout c)) : Family F₃)) (byCols L) :=
      (AtPort.line_disjoint h.left_one he.one (h.eigen_apart he)).mono_left inf_le_left
    have hu := finrank_mono (sup_le (inf_le_right (a := byCols (cPart (h.chart Z ν)))) hl)
    have hv := finrank_sup_add_finrank_inf_eq (byCols (cPart (h.chart Z ν)) ⊓ perp (byRows (normal L) ⊓ ((byCols P).map (readout a)).comap ((scale μ.val).comp (readout c)) : Family F₃)) (byCols L)
    rw [disjoint_iff.mp hh,finrank_bot,cols_dim,he.one] at hv
    have := perp_dim (byRows (normal L) ⊓ ((byCols P).map (readout a)).comap ((scale μ.val).comp (readout c)) : Family F₃)
    have := he.code_dim
    have := h.seven
    omega
  · exact sub_mem (h.first_range _ (h.seven_slim (h.final_seven h.size_f))) (cols_sends le_rfl hm _)
  have hh := add_mem (ht B) (hl (cols_sends le_rfl hn B))
  rwa [Matrix.add_mul,← sub_sub,sub_add_cancel] at hh

theorem left_large : 2 ≤ finrank F₃ ((Ax.response a c (h.chart Z ν)).comp (Ax.input b d)).range := by
  obtain ⟨α,hα⟩ := h.first_slope h.other
  have he : ((Ax.response a c (h.chart Y ν)).comp (Ax.input b d)).range ≤ ((Ax.response a c (h.chart Z ν)).comp (Ax.input b d)).range := by
    rintro _ ⟨B,rfl⟩
    rw [hα]
    exact smul_mem _ _ ⟨_,rfl⟩
  exact h.large.trans (finrank_mono he)

theorem right_large : 2 ≤ finrank F₃ ((Ax.response a c (h.chart Z ν)).comp (Ax.input b e)).range :=
  h.swapB.four_large (h.final_seven h.size_f) h.on_e

theorem right_approx (ht : ∀ B, ((Ax.response a c (h.chart Z ν)).comp (Ax.input b d)) B - X * B ∈ W) (B : M F₃) :
    ((Ax.response a c (h.chart Z ν)).comp (Ax.input b e)) B - ((h.chart Z ν) - X) * B ∈ W := by
  rw [Matrix.sub_mul,h.combined]
  convert neg_mem (ht B) using 1
  simp only [LinearMap.comp_apply]
  abel

theorem both_nonzero (hw : finrank F₃ W ≤ 1) (ht : ∀ B, ((Ax.response a c (h.chart Z ν)).comp (Ax.input b d)) B - X * B ∈ W) :
    X ≠ 0 ∧ (h.chart Z ν) - X ≠ 0 := by
  constructor
  · intro hx
    have hu : ((Ax.response a c (h.chart Z ν)).comp (Ax.input b d)).range ≤ W := by
      rintro _ ⟨B,rfl⟩
      simpa only [hx,zero_mul,sub_zero] using ht B
    have := h.left_large.trans ((finrank_mono hu).trans hw)
    omega
  intro hx
  have hu : ((Ax.response a c (h.chart Z ν)).comp (Ax.input b e)).range ≤ W := by
    rintro _ ⟨B,rfl⟩
    simpa only [hx,zero_mul,sub_zero] using h.right_approx ht B
  have := h.right_large.trans ((finrank_mono hu).trans hw)
  omega

end AxLast

namespace AtFrame

variable (h : AtFrame a b c Z₀ i P s u)
include h

theorem error_zero (hw : finrank F₃ W ≤ 1) (hb : Ax.Short b s B) (hc : Ax.Short b s C)
    (ha : Apart F₃ B C) (ht : X * B ∈ W) (hn : X * B ≠ 0) (hy : Y * C ∈ W) :
    Y * C = 0 := by
  have he : F₃ ∙ (X * B) = W := by
    refine eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr ht) ?_
    rwa [finrank_span_singleton hn]
  have hr {D E : M F₃} : D * E ∈ byRows (rPart E) := by
    apply flip_cols.mp
    rw [transpose_mul]
    exact cols_sends le_rfl (flip_cols.mpr (row_space _)) _
  have hu := (span_singleton_le_iff_mem _ _).mpr (hr (D := X) (E := B)) (he.ge hy)
  have hz : (Y * C)ᵀ = 0 := (AtPort.line_disjoint hb.right hc.right (h.short_rows hb hc ha)).le_bot
    (show (Y * C)ᵀ ∈ byCols (rPart B) ⊓ byCols (rPart C) from
      ⟨flip_cols.mpr hu,flip_cols.mpr hr⟩)
  exact Matrix.transpose_injective (hz.trans transpose_zero.symm)

theorem two_killed (hb : Ax.Short b s B) (hc : Ax.Short b s C) (ha : Apart F₃ B C)
    (ht : X * B = 0) (hu : X * C = 0) : X.rank ≤ 1 := by
  have hh : cPart B ≤ normal (rPart X) := cPart_le.mpr (at_zero_cols ht)
  have hl : cPart C ≤ normal (rPart X) := cPart_le.mpr (at_zero_cols hu)
  have := normal_dim (rPart X)
  rw [rPart_dim] at this
  by_contra! hbig
  have h₀ : finrank F₃ (normal (rPart X)) ≤ 1 := by omega
  exact h.short_cols hb hc ha ((eq_of_le_of_finrank_le hh (h₀.trans hb.left.ge)).trans
    (eq_of_le_of_finrank_le hl (h₀.trans hc.left.ge)).symm)

theorem same_killed (hb : Ax.Short b s B) (hc : Ax.Short b s C) (ha : Apart F₃ B C)
    (ht : X * B = 0) (hu : X * C = 0) (hv : Y * B = 0) (hw : Y * C = 0)
    (hn : X ≠ 0) : normal (rPart X) ≤ normal (rPart Y) := by
  let R := normal (rPart X) ⊓ normal (rPart Y)
  have hh : cPart B ≤ R := le_inf (cPart_le.mpr (at_zero_cols ht)) (cPart_le.mpr (at_zero_cols hv))
  have hl : cPart C ≤ R := le_inf (cPart_le.mpr (at_zero_cols hu)) (cPart_le.mpr (at_zero_cols hw))
  have hr : 2 ≤ finrank F₃ R := by
    by_contra! hsmall
    have h₀ : finrank F₃ R ≤ 1 := by omega
    exact h.short_cols hb hc ha ((eq_of_le_of_finrank_le hh (h₀.trans hb.left.ge)).trans
      (eq_of_le_of_finrank_le hl (h₀.trans hc.left.ge)).symm)
  have := normal_dim (rPart X)
  rw [rPart_dim] at this
  have := rank_nonzero hn
  have he : R = normal (rPart X) := eq_of_le_of_finrank_le inf_le_left (by omega)
  exact he.ge.trans inf_le_right

end AtFrame

namespace AxBand

open Ax

variable {ν μ : (Ax.parameters a c P T s)} (h : AxBand a b c Z₀ i P s u T d e f g ν Z)
include h

theorem left_live (hb : (Ax.SiteRow b s u d B)) (hn : ¬ cPart B ≤ (normal (rightDirs h.charts))) : (h.chart Z ν) * B ≠ 0 := by
  obtain ⟨p,hp,hp'⟩ := Set.not_subset.mp (show ¬ (cPart B : Set (V F₃)) ⊆ ↑(normal (rightDirs h.charts)) from hn)
  have he := h.turnG.turnG.no_core_col h.cut h.memZ h.nz
    (cPart_le.mpr ((left_min.mp le_rfl) hb.loc) hp) hp'
  intro hh
  apply he
  refine LinearMap.mem_ker.mp (h.char_zero h.memZ ?_)
  obtain ⟨q,rfl⟩ := hp
  rw [mulVecLin_apply,mulVec_mulVec,hh,zero_mulVec]

theorem off_third (ha : A ∈ perp (hull b (u \ f))) :
    ((Ax.response a c (h.chart Z ν)).comp (Ax.input b d)) A = 0 ∧ (h.chart Z ν) * A = 0 := by
  have hh : ((Ax.response a c (h.chart Z ν)).comp (Ax.input b d)) A = 0 := by
    rw [LinearMap.comp_apply,h.flipG.input_off ha,map_zero]
  refine ⟨hh,?_⟩
  rw [h.combined,h.turnG.input_off ha,map_zero,add_zero]
  exact hh

theorem six_sites (hf : f.ncard = 6) :
    ∃ A B, (Ax.SiteRow b s u f A) ∧ Ax.SiteRow b s u f B ∧ Apart F₃ A B := by
  obtain ⟨A,hA,B,hB,ha,hb,hh⟩ := h.third.split_six hf
  exact ⟨A,B,⟨h.third.dyad_short hA ha,hA⟩,⟨h.third.dyad_short hB hb,hB⟩,hh⟩

theorem exact_at (hf : f.ncard = 6) (hc : (Ax.SiteRow b s u e C))
    (hw : finrank F₃ W ≤ 1) (ht : ∀ B, ((Ax.response a c (h.chart Z ν)).comp (Ax.input b d)) B - X * B ∈ W) (hn : (h.chart Z ν) - X ≠ 0) : X * C = 0 := by
  by_contra he
  have hh : X * C ∈ W := by
    have := ht C
    rwa [h.first_zero hc.loc,zero_sub,neg_mem_iff] at this
  obtain ⟨B,hb,hb'⟩ := h.site_five hf
  have hu : ((h.chart Z ν) - X) * B ∈ W := by
    rw [Matrix.sub_mul,← h.first_mul hb.loc]
    exact ht B
  have hv := h.error_zero hw hc.toShort hb.toShort
    (h.swap.cross_apart hc.loc hb.loc hc.ne hb.ne) hh he hu
  have hz {A} (ha : (Ax.SiteRow b s u f A)) : ((h.chart Z ν) - X) * A = 0 := by
    apply h.error_zero hw hc.toShort ha.toShort (h.turnG.cross_apart hc.loc ha.loc hc.ne ha.ne) hh he
    rw [Matrix.sub_mul,(h.off_third ha.loc).2,← (h.off_third ha.loc).1]
    exact ht A
  obtain ⟨A,D₀,hA,hD,hAD⟩ := h.six_sites hf
  have hi := h.same_killed hA.toShort hD.toShort hAD (hz hA) (hz hD)
    (h.off_third hA.loc).2 (h.off_third hD.loc).2 hn
  exact h.left_live hb hb' (normal_product (cols_sub hi (at_zero_cols hv))
    (by rw [normal_normal];exact row_space _))

end AxBand

namespace AxLast

open Ax

variable {ν μ : (Ax.parameters a c P T s)} (h : AxLast a b c Z₀ i P s u T d e f g ν Z Y)
include h

theorem tail_limit :
    ∃ (L : Lines F₃) (W : Family F₃), finrank F₃ L ≤ 1 ∧ finrank F₃ W ≤ 1 ∧
      ((Ax.response a c (h.chart Y ν)).comp (Ax.input b f)).range ≤ byCols L ⊔ W := by
  obtain ⟨X,_,W,hw,ht⟩ := h.left_approx
  obtain ⟨B,hb,_⟩ := h.site_five h.size_f
  obtain ⟨C,hc,_⟩ := h.swapB.site_five h.size_f
  obtain ⟨hx,hn⟩ := h.both_nonzero hw ht
  have he := h.exact_at h.size_f hc hw ht hn
  have hd := h.swapB.exact_at h.size_f hb hw (h.right_approx ht) (by rwa [sub_sub_cancel])
  obtain ⟨α,hα⟩ := h.first_slope h.other
  let M₀ := (h.chart Y ν) - α • X
  have htB : M₀ * B = 0 := by
    rw [Matrix.sub_mul,sub_eq_zero] at hd
    rw [show M₀ = _ from rfl,Matrix.sub_mul,smul_mul_assoc,← hd,
      ← h.other.first_mul hb.loc,← h.first_mul hb.loc,hα,sub_self]
  have htC : M₀ * C = 0 := by
    unfold M₀
    rw [Matrix.sub_mul,smul_mul_assoc,he,h.left_null hc (columns C),smul_zero,sub_zero]
  refine ⟨cPart M₀,W,?_,hw,?_⟩
  · rw [cPart_dim]
    exact h.two_killed hb.toShort hc.toShort
      (h.cross_apart hb.loc hc.loc hb.ne hc.ne) htB htC
  rintro _ ⟨A,rfl⟩
  refine mem_sup.mpr ⟨_,cols_sends le_rfl (columns M₀) A,_,neg_mem (smul_mem _ α (ht A)),?_⟩
  unfold M₀
  rw [Matrix.sub_mul,smul_mul_assoc,smul_sub,← hα,h.other.combined]
  simp only [LinearMap.comp_apply]
  abel

theorem full_six (ha : (Ax.SiteRow b s u f A)) (hl : finrank F₃ L ≤ 1) :
    ∃ B ∈ ((Ax.response a c (h.chart Y ν)).comp (Ax.input b f)).range, B ∈ byRows (rPart A) ∧ B ∉ byCols L := by
  obtain ⟨p,hp,hp'⟩ : ∃ p ∈ P, p ∉ L := by
    by_contra! hh
    have := (finrank_mono (show P ≤ L from fun _ hx => hh _ hx)).trans hl
    rw [h.plane] at this
    omega
  obtain ⟨q,hq⟩ : ∃ q, q ᵥ* A ≠ 0 := by
    by_contra! hh
    exact ha.ne (Matrix.ext fun j k => by simpa using congrFun (hh (Pi.single j 1)) k)
  refine ⟨dy p q * A,h.other.swapB.first_all ha (h.final_six h.size_f h.on_d)
    (dy_cols hp _),flip_cols.mp ?_,?_⟩
  · rw [transpose_mul]
    exact cols_sends le_rfl (flip_cols.mpr (row_space _)) _
  rw [dy,vecMulVec_mul]
  exact fun ht => hp' ((dy_cols_iff hq).mp ht)

theorem tail_uses (ha : (Ax.SiteRow b s u f A)) (hl : finrank F₃ L ≤ 1) (hw : finrank F₃ W ≤ 1)
    (ht : ((Ax.response a c (h.chart Y ν)).comp (Ax.input b f)).range ≤ byCols L ⊔ W) :
    W ≤ byCols L ⊔ byRows (rPart A) ∧ ¬ W ≤ byCols L := by
  obtain ⟨B,hB,hb,hb'⟩ := h.full_six ha hl
  obtain ⟨X,hx,U,hu,hU⟩ := mem_sup.mp (ht hB)
  have hn : U ≠ 0 := by rintro rfl;rw [add_zero] at hU;exact hb' (hU ▸ hx)
  have he : F₃ ∙ U = W := by
    refine eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr hu) ?_
    rwa [finrank_span_singleton hn]
  refine ⟨he.ge.trans ((span_singleton_le_iff_mem _ _).mpr ?_),
    fun hh => hb' (hU ▸ add_mem hx (hh hu))⟩
  exact mem_sup.mpr ⟨_,neg_mem hx,_,hb,by rw [← hU,neg_add_cancel_left]⟩

end AxLast

theorem AxLast.impossible {ν : (Ax.parameters a c P T s)} (h : AxLast a b c Z₀ i P s u T d e f g ν Z Y) : False := by
  obtain ⟨L,W,hl,hw,ht⟩ := h.tail_limit
  obtain ⟨A,B,ha,hb,hab⟩ := h.six_sites h.size_f
  obtain ⟨hA,hn⟩ := h.tail_uses ha hl hw ht
  have hB := (h.tail_uses hb hl hw ht).1
  exact hn fun X hx => Ax.cols_from_pair ha.right hb.right
    (h.short_rows ha.toShort hb.toShort hab) (hA hx) (hB hx)

theorem AtAxis.impossible (h : AtAxis a b c Z₀ i P s u T) : False := by
  obtain ⟨d,e,f,g,ν,Z,Y,hh⟩ := h.last_case
  exact hh.impossible

theorem AtCaps.no_pin (hc : AtCaps I) (hn : Fintype.card I ≤ 22) : ¬ AtPin I := by
  intro hp
  obtain ⟨_,_,_,_,_,_,_,_,hh⟩ := AtPin.frame hc hn hp
  obtain ⟨_,ha⟩ := hh.pencil
  exact ha.impossible

end

end Lemmata.MatmulRank23.Ternary
