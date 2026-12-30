module

public import Lemmata.MatmulRank23.Ternary.SixPositions2

/-!
# Six remaining positions (3 of 4)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Splice

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

open Side

variable {I : Type} [Fintype I] {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {s t u : Set I} {f x y z v w p q r g h d e : V F₃} {i j k l m n o : I}

section

variable {v₀ : V F₃}

namespace Crest

variable (D : Crest a b c P s f m n k x v₀ Y v g)
include D

theorem lit_eq (hi : i ∈ D.lit) : D.lit = {i} :=
  Set.Subset.antisymm (fun _ hj => D.one_lit D.different hj hi) (Set.singleton_subset_iff.mpr hi)

theorem high_eq : D.high = hull b (D.lit ∪ D.spare) := by
  obtain ⟨i,hi⟩ := D.lit_exists
  apply Submodule.eq_of_le_of_finrank_le D.high_hull
  rw [D.high_two]
  refine (width_le _ _).trans ((Set.ncard_union_le _ _).trans ?_)
  rw [D.lit_eq hi,Set.ncard_singleton]
  exact Nat.add_le_add (le_refl _) D.one_spare

theorem spare_exists : D.spare.Nonempty := by
  by_contra hn
  obtain ⟨i,hi⟩ := D.lit_exists
  have hh := D.high_hull
  rw [Set.not_nonempty_iff_eq_empty.mp hn,Set.union_empty,D.lit_eq hi] at hh
  have ht := (finrank_mono hh).trans (width_le _ _)
  rw [D.high_two,Set.ncard_singleton] at ht
  omega

theorem spare_high (hi : i ∈ D.spare) : b i ∈ D.high :=
  D.high_eq.ge (mem_hull b (Or.inr hi))

theorem lit_high (hi : i ∈ D.lit) : b i ∈ D.high :=
  D.high_eq.ge (mem_hull b (Or.inl hi))

theorem inactive :
    ∃ i ∈ D.band, trace (b i*Y) ≠ 0 ∧ i ∉ D.lit ∧ ∃ y ∈ D.left, D.shade i *ᵥ y ∉ F₃ ∙ v := by
  by_contra! h
  refine D.cancelled (fun i hi ht y hy => ?_) (fun i hi => Or.inr (D.spare_high hi))
  by_cases hh : i ∈ D.lit
  · exact D.lit_left hh hy
  exact h _ hi ht hh y hy

theorem band_two : D.band.ncard = 2 := by
  obtain ⟨i,hi⟩ := D.lit_exists
  obtain ⟨j,hj,_,hj',_⟩ := D.inactive
  obtain ⟨l,hl⟩ := D.spare_exists
  have hh := Set.ncard_mono (show ({i,j} : Set I) ⊆ D.band from
    Set.insert_subset (D.lit_sub hi) (Set.singleton_subset_iff.mpr hj))
  rw [Set.ncard_pair (show i ≠ j from fun h => hj' (h ▸ hi))] at hh
  have hu := D.band_thin D.one
  have ht := Set.ncard_mono (show D.ridge ⊆ D.regular \ {l} from
    fun _ hk => ⟨hk.1,D.ridge_ne hl hk⟩)
  have := delete_size hl.1
  have := D.six
  omega

theorem spare_source (hl : l ∈ D.spare) : D.source l ⊔ D.source n = ⊤ := by
  have hh : ¬ D.source n ≤ D.source l := by
    intro h
    apply D.chosen hl _ (h (D.point D.hn.1.1).1) (D.point D.hn.1.1).2
    rw [show b l *ᵥ D.lead n = 0 from (D.spare_high hl).2]
    exact zero_mem _
  have he := finrank_lt_finrank_of_lt (show D.source l < D.source l ⊔ D.source n from
    lt_of_le_not_ge le_sup_left (fun h => hh (le_sup_right.trans h)))
  rw [D.source_dim hl.1] at he
  exact eq_top_of_finrank_eq (Nat.le_antisymm (Submodule.finrank_le _) (by rw [dimV];exact he))

theorem image_inside (hi : i ∈ D.lit) (hl : l ∈ D.spare) (y : V F₃) :
    b i *ᵥ y ∈ D.target l := by
  obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp (show y ∈ D.source l ⊔ D.source n by
    rw [D.spare_source hl];exact Submodule.mem_top)
  rw [mulVec_add,D.vanish (D.lit_high hi) hw,add_zero]
  exact D.in_target hl (mem_hull b hi.1) hz

theorem image_spare (hi : i ∈ D.lit) (hl : l ∈ D.spare) (y : V F₃) :
    D.shade l *ᵥ b i *ᵥ y = 0 := by
  have hu : D.label l = 0 := by_contra (fun he => hl.2 ((D.flag_live D.hf hl.1.1).mp he))
  rw [shade,coeff,hu,zero_dotProduct,zero_smul,sub_zero]
  exact D.image_inside hi hl y

theorem base_ne (hi : i ∈ D.lit) : b i *ᵥ D.pos ≠ 0 :=
  fun h => D.term_live hi.1.1.1
    (D.dbl.joint_zero (D.lit_high hi).1 h (D.lit_high hi).2)

theorem image_line (hi : i ∈ D.lit) (y : V F₃) : b i *ᵥ y ∈ F₃ ∙ (b i *ᵥ D.pos) := by
  obtain ⟨l,hl⟩ := D.spare_exists
  exact Twin.line_of_mem (D.target_small hl) (D.image_inside hi hl D.pos)
    (D.base_ne hi) (D.image_inside hi hl y)

theorem image_out (hi : i ∈ D.lit) : b i *ᵥ a k *ᵥ v₀ ≠ 0 := by
  intro hh
  obtain ⟨j,hj⟩ := D.other
  obtain ⟨Z,r,t,hZ⟩ := D.key_pair D.hk.1.1.1 hj.1.1
    (D.toPalette.flip.free_pair hj D.hk.1).symm hi.1.1
  have hik : i ≠ k := fun he => D.hk.2.2 (he ▸ (D.lit_sub hi).2)
  have hij : i ≠ j := fun he => (D.sub (D.lit_sub hi)).2 (he.symm ▸ hj.2)
  have he : b i *ᵥ a j *ᵥ v₀ = 0 := by
    have hu := D.vanish (D.lit_high hi) (D.flip.pace_shift (D.toPalette.flip.sub hj) D.hv)
    rw [mulVec_sub,mulVec_smul,hh,smul_zero,sub_zero] at hu
    exact hu
  have ht := D.high_filter (D.lit_high hi) D.hv Z
  rw [D.three_vanish D.hk.1.1.1 hj.1.1 hi.1.1 hZ,he,hh,mulVec_zero,mulVec_zero,smul_zero,
    smul_zero,sub_zero,sub_zero,hZ _ hi.1.1,ite_eq_left rfl,ite_eq_right hik,ite_eq_right hij,
    sub_zero,sub_zero,one_smul] at ht
  apply D.off
  rw [← ht]
  exact D.lit_left hi (((span_singleton_le_iff_mem _ _).mpr
    (show b i *ᵥ D.pos ∈ D.left from ⟨_,(D.lit_high hi).1,rfl⟩)) (D.image_line hi _))

theorem drop (hi : i ∈ D.band) :
    ∃ r : F₃, ∀ X ∈ D.high, X *ᵥ a i *ᵥ v₀ =
      D.pace i • X *ᵥ a k *ᵥ v₀ + r • X *ᵥ D.pos := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp
    ((D.generated D.hm.1).le (D.pace_shift (D.sub hi) D.hv))
  refine ⟨r,fun X _ => ?_⟩
  rw [← mulVec_smul,← mulVec_smul X r,← mulVec_add,pos,hr,add_sub_cancel]

theorem pace_ne (hi : i ∈ D.band) : D.pace i ≠ 0 := by
  obtain ⟨r,hr,hu⟩ := D.line_shift D.other (D.sub hi) D.hk.1
  have hh := D.here _ (mem_sup_left (hu _ D.hv))
  rw [dotProduct_sub,dotProduct_smul,D.hit,smul_eq_mul,mul_one,sub_eq_zero] at hh
  exact ne_of_eq_of_ne hh hr

def jump (D : Crest a b c P s f m n k x v₀ Y v g) (X : M F₃) (i : I) :=
  D.shade i *ᵥ X *ᵥ a i *ᵥ v₀ - D.pace i • D.shade i *ᵥ X *ᵥ a k *ᵥ v₀

theorem jump_sum (hX : X ∈ D.high) :
    (∑ l ∈ D.regular.toFinset, trace (b l*Y) • D.jump X l) = trace (X * Y) • v₀ := by
  simp only [jump,smul_sub,sum_sub_distrib,D.cancel,sub_zero]
  exact D.high_filter hX D.hv Y

theorem jump_null (hX : X ∈ D.high) (hl : l ∈ D.ridge) (hl' : l ∉ D.band) :
    D.jump X l = 0 := by
  have hh := D.flip.pace_shift (show l ∈ D.toPalette.flip.front from
    ⟨hl,fun h => hl' ⟨hl,h⟩⟩) D.hv
  rw [jump,← mulVec_smul,← mulVec_smul,← mulVec_sub,← mulVec_sub,D.vanish hX hh,mulVec_zero]

theorem band_eq (hi : i ∈ D.band) (hj : j ∈ D.band) (hij : i ≠ j) : D.band = {i,j} :=
  (Set.eq_of_subset_of_ncard_le (Set.insert_subset hi (Set.singleton_subset_iff.mpr hj))
    (by rw [D.band_two,Set.ncard_pair hij])).symm

theorem jump_pair (hi : i ∈ D.lit) (hj : j ∈ D.band) (hij : i ≠ j) :
    trace (b i*Y) • D.jump (b i) i + trace (b j*Y) • D.jump (b i) j = trace (b i * Y) • v₀ := by
  rw [← D.jump_sum (D.lit_high hi),← sum_pair hij
    (f := fun l => trace (b l*Y) • D.jump (b i) l)]
  refine sum_subset (by simp only [insert_subset_iff,singleton_subset_iff,Set.mem_toFinset,hi.1.1,
    hj.1.1,and_self]) ?_
  intro l hl hh
  have hl' := Set.mem_toFinset.mp hl
  by_cases hu : l ∈ labels c P s
  · rw [D.jump_null (D.lit_high hi) ⟨hl',hu⟩ (by rw [D.band_eq (D.lit_sub hi) hj hij];simpa using hh),smul_zero]
  rw [jump,D.image_spare hi ⟨hl',hu⟩,D.image_spare hi ⟨hl',hu⟩,smul_zero,sub_zero,smul_zero]

theorem jump_ne (hj : j ∈ D.band) (hh : j ∉ D.lit) :
    ∃ X ∈ D.high, trace (b j * Y) • D.jump X j ∉ F₃ ∙ v := by
  by_contra! h
  obtain ⟨i,hi⟩ := D.lit_exists
  have hij : i ≠ j := fun he => hh (he ▸ hi)
  obtain ⟨X,hX,ht⟩ := D.loud
  apply D.off
  apply ((F₃ ∙ v).smul_mem_iff ht).mp
  rw [← D.jump_sum hX]
  refine sum_mem fun l hl => ?_
  have hl' := Set.mem_toFinset.mp hl
  by_cases hu : l ∈ labels c P s
  · by_cases hm : l ∈ D.band
    · rcases (D.band_eq (D.lit_sub hi) hj hij).le hm with he|he
      · rw [show l = i from he]
        exact smul_mem _ _ (D.left_drop hX (fun _ hy => D.lit_left hi hy))
      rw [show l = j from he]
      exact h _ hX
    rw [D.jump_null hX ⟨hl',hu⟩ hm,smul_zero]
    exact zero_mem _
  by_cases hh : trace (b l*Y) = 0
  · rw [hh,zero_smul];exact zero_mem _
  exact smul_mem _ _ (D.left_drop hX
    (fun _ hy => D.spare_left ⟨hl',hu⟩ hh hy (Or.inr (D.spare_high ⟨hl',hu⟩))))

theorem jump_factor (hj : j ∈ D.band) :
    ∃ r : F₃, ∀ X ∈ D.high, D.jump X j = r • D.shade j *ᵥ X *ᵥ D.pos := by
  obtain ⟨r,hr⟩ := D.drop hj
  exact ⟨r,fun X hX => by rw [jump,hr _ hX,mulVec_add,mulVec_smul,mulVec_smul,add_sub_cancel_left]⟩

theorem song (hi : i ∈ D.lit) (hj : j ∈ D.band) (hij : i ≠ j) :
    ∃ r : F₃, ∀ w ∈ P, D.shade i *ᵥ b i *ᵥ a i *ᵥ w -
      r • D.shade j *ᵥ b i *ᵥ a j *ᵥ w = w := by
  obtain ⟨σ,τ,U⟩ := D.unison D.one
  have hi' := D.lit_sub hi
  refine ⟨(U.cost i)⁻¹ * U.cost j,fun w hw => ?_⟩
  have he := D.high_filter (D.lit_high hi) hw (U.test i j)
  rw [U.select hi' hj (fun _ _ => rfl),← Unison.delta,U.value hi' hj hi.1.1,
    ite_eq_left rfl,ite_eq_right hij,sub_zero] at he
  have hh := congrArg ((U.cost i)⁻¹ • ·) he
  simp only [smul_sub,inv_smul_smul₀ (U.bright hi')] at hh
  rw [mul_smul]
  exact hh

theorem lit_shade_ne (hi : i ∈ D.lit) (hj : j ∈ D.band) (hh : j ∉ D.lit) :
    D.shade i *ᵥ b i *ᵥ D.pos ≠ 0 := by
  obtain ⟨r,hr⟩ := D.song hi hj (fun he => hh (he ▸ hi))
  obtain ⟨t,_,ht⟩ := D.lit_load hi
  have he := hr _ D.in_v
  have hu : a j *ᵥ v ∈ D.source n := by_contra (fun he => hh ⟨hj.1,he⟩)
  intro h
  rw [D.vanish (D.lit_high hi) hu,mulVec_zero,smul_zero,sub_zero,
    ht _ (D.lit_high hi),mulVec_smul,h,smul_zero] at he
  exact D.nonzero he.symm

theorem dark_shade (hi : i ∈ D.lit) (hj : j ∈ D.band) (hh : j ∉ D.lit) :
    D.shade j *ᵥ b i *ᵥ D.pos ∉ F₃ ∙ v := by
  obtain ⟨r,hr⟩ := D.song hi hj (fun he => hh (he ▸ hi))
  obtain ⟨d,hd⟩ := mem_span_singleton.mp (D.image_line hi (a i *ᵥ v₀))
  obtain ⟨e,he⟩ := mem_span_singleton.mp (D.image_line hi (a j *ᵥ v₀))
  intro h
  apply D.off
  have hu := hr _ D.hv
  rw [← hd,← he,mulVec_smul,mulVec_smul] at hu
  rw [← hu]
  exact sub_mem (smul_mem _ _ (D.lit_left hi ⟨_,(D.lit_high hi).1,rfl⟩))
    (smul_mem _ _ (smul_mem _ _ h))

theorem lit_trace (hi : i ∈ D.lit) (hj : j ∈ D.band) (hh : j ∉ D.lit) :
    trace (b i * Y) ≠ 0 := by
  obtain ⟨r,hr⟩ := D.jump_factor hj
  obtain ⟨X,hX,ht⟩ := D.jump_ne hj hh
  intro h
  have he := D.jump_pair hi hj (fun he => hh (he ▸ hi))
  rw [h,zero_smul,zero_smul,zero_add,hr _ (D.lit_high hi),← mul_smul] at he
  have hu : D.shade j *ᵥ b i *ᵥ D.pos ≠ 0 := fun h =>
    D.dark_shade hi hj hh (h ▸ zero_mem _)
  apply ht
  rw [hr _ hX,← mul_smul,(smul_eq_zero_iff_left hu).mp he,zero_smul]
  exact zero_mem _

theorem jump_mod (hi : i ∈ D.lit) (hj : j ∈ D.band) (hh : j ∉ D.lit) :
    v₀ - D.jump (b i) i ∈ F₃ ∙ (D.shade j *ᵥ b i *ᵥ D.pos) := by
  have he := D.jump_pair hi hj (fun he => hh (he ▸ hi))
  obtain ⟨r,hr⟩ := D.jump_factor hj
  apply ((F₃ ∙ _).smul_mem_iff (D.lit_trace hi hj hh)).mp
  rw [smul_sub,← he,add_sub_cancel_left,hr _ (D.lit_high hi)]
  exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _))

theorem song_mod (hi : i ∈ D.lit) (hj : j ∈ D.band) (hh : j ∉ D.lit) :
    v₀ - D.shade i *ᵥ b i *ᵥ a i *ᵥ v₀ ∈ F₃ ∙ (D.shade j *ᵥ b i *ᵥ D.pos) := by
  obtain ⟨r,hr⟩ := D.song hi hj (fun he => hh (he ▸ hi))
  have he := hr _ D.hv
  obtain ⟨t,ht⟩ := mem_span_singleton.mp (D.image_line hi (a j *ᵥ v₀))
  rw [← ht,mulVec_smul] at he
  have hu := (show v₀ - D.shade i *ᵥ b i *ᵥ a i *ᵥ v₀ =
      -(r • t • D.shade j *ᵥ b i *ᵥ D.pos) from by
    exact (by nth_rw 1 [← he];abel))
  rw [hu]
  exact neg_mem (smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _)))

theorem impossible : False := by
  obtain ⟨i,hi⟩ := D.lit_exists
  obtain ⟨j,hj,_,hh,_⟩ := D.inactive
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.image_line hi (a k *ᵥ v₀))
  have hr' : r ≠ 0 := fun h => D.image_out hi (by rw [← hr,h,zero_smul])
  have he := sub_mem (D.jump_mod hi hj hh) (D.song_mod hi hj hh)
  rw [sub_sub_sub_cancel_left,jump,sub_sub_cancel,← hr,mulVec_smul,← mul_smul] at he
  have ht := ((F₃ ∙ _).smul_mem_iff (mul_ne_zero (D.pace_ne (D.lit_sub hi)) hr')).mp he
  exact D.dark_shade hi hj hh (((span_singleton_le_iff_mem _ _).mpr
    (D.lit_left hi (show b i *ᵥ D.pos ∈ D.left from ⟨_,(D.lit_high hi).1,rfl⟩)))
    (Twin.other_eq (D.lit_shade_ne hi hj hh) ht))

end Crest

namespace Arch

variable (D : Arch a b c P s f m n k x v₀ Y)
include D

theorem quiet_full (G : DoubleSix a b c P s f m n) (hf : G.classAt m ⊆ G.painted)
    (hX : X ∈ D.host) : trace (X * Y) = 0 := by
  by_contra ht
  have hn := D.flip.one_only G.flip hf
  obtain ⟨A,hA,B,hB,rfl⟩ := Submodule.mem_sup.mp (G.decompose.le hX)
  rw [add_mul,trace_add,D.flip.silent G.flip.toSplitSix hn hA,zero_add] at ht
  obtain ⟨v,hv,he⟩ := D.flip.required G.flip hf (D.point D.hn.1.1).1
  obtain ⟨g,hg⟩ := dual_vector D.apart.1
  exact Crest.impossible (show Crest a b c P s f m n k x v₀ Y v g from
    ⟨D,G.hm,G.hn',hv,he,hg,_,hB,ht⟩)

end Arch

namespace DoubleSix

variable (D : DoubleSix a b c P s f m n)
include D

theorem not_both (ha : D.palette.band.Nonempty) (hb : D.palette.flip.band.Nonempty) : False := by
  obtain ⟨k,x,v₀,Y,H,X,hX,hy⟩ := D.need_y ha hb
  rcases D.one_full ha hb with h|h
  · exact hy (H.quiet_full D h hX)
  exact hy (H.flip.quiet_full D.flip h hX)

end DoubleSix

end

structure Orphan (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m n k : I) (x v₀ v w g h : V F₃) : Prop
    extends Arch a b c P s f m n k x v₀ 0, Hinge a b c P s f m n g h where
  hmark : toArch.toPalette.toSextet.toFiveLeaves.mark m
  hsolo : ¬ toArch.toPalette.toSextet.toFiveLeaves.mark n
  in_v : v ∈ P
  vne : v ≠ 0
  vdead : a n *ᵥ v = 0
  in_w : w ∈ P
  wlive : a n *ᵥ w ≠ 0
section

variable {v₀ : V F₃}

namespace Orphan

open Hinge

variable (D : Orphan a b c P s f m n k x v₀ v w g h)
include D

theorem split : SplitSix a b c P s f m n := ⟨D.toSextet,D.hmark,D.hn,D.apart.2⟩

abbrev pt (D : Orphan a b c P s f m n k x v₀ v w g h) := D.lead m
abbrev tip (D : Orphan a b c P s f m n k x v₀ v w g h) := D.lead n
abbrev zed (_D : Orphan a b c P s f m n k x v₀ v w g h) := a k *ᵥ v
abbrev rod (_D : Orphan a b c P s f m n k x v₀ v w g h) := a k *ᵥ w
abbrev low (D : Orphan a b c P s f m n k x v₀ v w g h) := D.atPoint D.pt
abbrev east (D : Orphan a b c P s f m n k x v₀ v w g h) := D.low.map (BasisCase.pick D.zed)
abbrev west (D : Orphan a b c P s f m n k x v₀ v w g h) := D.low.map (BasisCase.pick D.tip)
abbrev high (D : Orphan a b c P s f m n k x v₀ v w g h) := D.atPoint D.zed
abbrev start (D : Orphan a b c P s f m n k x v₀ v w g h) (i : I) := c i - D.first i • c m

theorem ridge_all (hi : i ∈ D.regular) : i ∈ D.ridge :=
  ⟨hi,by_contra (fun he => D.hsolo (D.split.spare_mark ⟨hi,he⟩))⟩

theorem same (hi : i ∈ D.toPalette.flip.front) : a i *ᵥ v = D.pace i • D.zed :=
  D.flip.axis_same hi D.in_v (fun _ hl he => by rw [D.split.unique_n D.hsolo hl he,D.vdead])

theorem basis : Apart F₃ v w := by
  refine ⟨D.vne,fun h => ?_⟩
  obtain ⟨r,hr⟩ := mem_span_singleton.mp h
  exact D.wlive (by rw [← hr,mulVec_smul,D.vdead,smul_zero])

theorem pace_ne (hi : i ∈ D.regular) : D.pace i ≠ 0 := by
  have hh (hi : i ∈ D.front) : D.pace i ≠ 0 := by
    obtain ⟨r,hr,hu⟩ := D.line_shift D.other hi D.hk.1
    have hh := D.here _ (mem_sup_left (hu _ D.hv))
    rw [dotProduct_sub,dotProduct_smul,D.hit,smul_eq_mul,mul_one,sub_eq_zero] at hh
    exact ne_of_eq_of_ne hh hr
  rcases D.side (D.ridge_all hi) with hi'|hi'
  · exact hh hi'
  exact fun h => D.point_nonzero hi D.in_v D.vne (by rw [D.same hi',h,zero_smul])

theorem split_move (hi : i ∈ D.regular) :
    ∃ r : F₃, (r ≠ 0 → i ∈ D.toPalette.flip.band) ∧
      a i *ᵥ w - D.pace i • D.rod - r • D.tip ∈ D.source m := by
  by_cases hh : i ∈ D.toPalette.flip.band
  · have ht := D.flip.pace_shift (D.toPalette.flip.sub hh) D.in_w
    obtain ⟨r,hr⟩ := mem_span_singleton.mp ((D.generated D.hn.1).le ht)
    exact ⟨r,fun _ => hh,by rw [tip,hr,rod,sub_self];exact zero_mem _⟩
  have hh' : i ∈ D.front := ⟨D.ridge_all hi,fun h => hh ⟨D.ridge_all hi,h⟩⟩
  exact ⟨0,fun h => (h rfl).elim,by rw [zero_smul,sub_zero];exact D.pace_shift hh' D.in_w⟩

def fall (D : Orphan a b c P s f m n k x v₀ v w g h) (i : I) :=
  if hi : i ∈ D.regular then (D.split_move hi).choose else 0

abbrev alive (D : Orphan a b c P s f m n k x v₀ v w g h) :=
  {i ∈ D.regular | D.fall i ≠ 0}

theorem alive_band : D.alive ⊆ D.toPalette.flip.band := by
  intro i hi
  apply (D.split_move hi.1).choose_spec.1
  simpa only [fall,dite_eq_left hi.1] using hi.2

theorem fall_eq (hi : i ∈ D.regular) :
    a i *ᵥ w - D.pace i • D.rod - D.fall i • D.tip ∈ D.source m := by
  rw [fall,dite_eq_left hi]
  exact (D.split_move hi).choose_spec.2

theorem fall_band (hi : i ∈ D.toPalette.flip.band) :
    a i *ᵥ w = D.pace i • D.rod + D.fall i • D.tip := by
  have he := D.flip.pace_shift (D.toPalette.flip.sub hi) D.in_w
  have hh := D.separate (D.fall_eq hi.1.1) (sub_mem he
    (smul_mem _ _ (D.point D.hn.1.1).1))
  rw [sub_eq_zero,sub_eq_iff_eq_add',eq_comm] at hh
  exact hh.symm

theorem fall_front (hi : i ∈ D.front) : D.fall i = 0 :=
  by_contra (fun he => hi.2 (D.alive_band ⟨hi.1.1,he⟩).2)

theorem fall_ne (hi : i ∈ D.toPalette.flip.band) : D.last i ≠ 0 := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp hi.2
  rw [last,← hr,smul_dotProduct,D.hh,smul_eq_mul,mul_one]
  exact fun h => D.tag hi.1 (by rw [← hr,h,zero_smul])

theorem low_mute (hX : X ∈ D.low) (hy : y ∈ D.source m) : X *ᵥ y = 0 := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp ((D.generated D.hm.1).le hy)
  rw [← hr,mulVec_smul,show X *ᵥ D.lead m = 0 from hX.2,smul_zero]

theorem low_v (hX : X ∈ D.low) (hi : i ∈ D.regular) :
    X *ᵥ a i *ᵥ v = D.pace i • X *ᵥ D.zed := by
  rcases D.side (D.ridge_all hi) with h|h
  · have hh := D.low_mute hX (D.pace_shift h D.in_v)
    rw [mulVec_sub,mulVec_smul,sub_eq_zero] at hh
    exact hh
  rw [D.same h,mulVec_smul]

theorem low_w (hX : X ∈ D.low) (hi : i ∈ D.regular) :
    X *ᵥ a i *ᵥ w = D.pace i • X *ᵥ D.rod + D.fall i • X *ᵥ D.tip := by
  have hh := D.low_mute hX (D.fall_eq hi)
  rw [mulVec_sub,mulVec_sub,mulVec_smul,mulVec_smul,sub_eq_zero,sub_eq_iff_eq_add'] at hh
  exact hh

theorem on_v (hX : X ∈ D.low) (Y : M F₃) :
    D.gather Y *ᵥ X *ᵥ D.zed = trace (X*Y) • v := by
  rw [D.gather_shade D.toHinge,← D.filter D.hh hX.1 hX.2 D.in_v Y]
  exact sum_congr rfl fun i hi => by rw [D.low_v hX (Set.mem_toFinset.mp hi),mulVec_smul]

theorem on_w (hX : X ∈ D.low) (Y : M F₃) :
    D.gather Y *ᵥ X *ᵥ D.rod +
      (∑ i ∈ D.regular.toFinset, trace (b i*Y) • D.fall i • D.shade i *ᵥ X *ᵥ D.tip) =
      trace (X*Y) • w := by
  rw [D.gather_shade D.toHinge,← sum_add_distrib,← D.filter D.hh hX.1 hX.2 D.in_w Y]
  exact sum_congr rfl fun i hi => by
    rw [D.low_w hX (Set.mem_toFinset.mp hi),mulVec_add,mulVec_smul,mulVec_smul,smul_add]

theorem fall_applied (hi : i ∈ D.regular) :
    D.last i • a i *ᵥ w = D.pace i • D.last i • D.rod +
      (D.fall i * D.last i) • D.tip := by
  by_cases hh : i ∈ D.toPalette.flip.front
  · have hh' : a i *ᵥ w = D.pace i • D.rod + D.fall i • D.tip := by
      by_cases hl : i ∈ D.toPalette.flip.band
      · exact D.fall_band hl
      have hf : i ∈ D.front := ⟨D.ridge_all hi,fun he => hl ⟨D.ridge_all hi,he⟩⟩
      rw [D.fall_front hf,zero_smul,add_zero]
      exact D.pace_turn ⟨hf,hh⟩ D.in_w
    rw [hh',smul_add,mul_smul,smul_comm (D.last i),smul_comm (D.last i)]
  have he : D.last i = 0 := D.toPalette.flip.mute ⟨D.ridge_all hi,
    by_contra (fun he => hh ⟨D.ridge_all hi,he⟩)⟩ D.hh'
  rw [he,zero_smul,zero_smul,smul_zero,mul_zero,zero_smul,add_zero]

theorem hit_label (Y : M F₃) :
    (∑ i ∈ D.regular.toFinset, trace (b i*Y) • D.last i • a i *ᵥ w) +
      trace (b n*Y) • a n *ᵥ w = 0 := by
  have he := D.project_label D.in_w Y h
  have hs : D.regular.toFinset ⊆ s.toFinset :=
    fun m hm => Set.mem_toFinset.mpr (Set.mem_toFinset.mp hm).1
  rw [← sum_sdiff hs,add_comm,sum_eq_single_of_mem n
    (mem_sdiff.mpr ⟨Set.mem_toFinset.mpr D.hn.1.1,fun ht => (Set.mem_toFinset.mp ht).2 D.hn.1⟩)] at he
  · rw [D.hh,one_smul] at he
    exact he
  intro i hi hin
  have hm : i ∈ D.planePart := by_contra (fun he => (mem_sdiff.mp hi).2
    (Set.mem_toFinset.mpr ⟨Set.mem_toFinset.mp (mem_sdiff.mp hi).1,he⟩))
  by_cases hh : i ∈ D.painted
  · have hu := D.split.palette.no_tip D.hh' hm
      (fun hl => hin (D.split.unique_n D.hsolo hh (D.same_face (D.one_source D.hn.1) hl)))
    rw [hu,zero_smul,smul_zero]
  rw [Sextet.label,D.flag_dead hm hh,zero_dotProduct,zero_smul,smul_zero]

theorem pulse_size : ∃ t : F₃, t ≠ 0 ∧ a n *ᵥ w = t • D.tip := by
  obtain ⟨t,ht⟩ := D.read_lead D.hn.1 D.in_w
  exact ⟨t,fun he => D.wlive (by rw [← ht,he,zero_smul]),ht.symm⟩

theorem fall_sum {t : F₃} (ht : a n *ᵥ w = t • D.tip) (Y : M F₃) :
    (∑ i ∈ D.regular.toFinset, trace (b i*Y) • (D.fall i * D.last i)) +
      trace (b n*Y) * t = 0 := by
  have he := D.hit_label Y
  rw [sum_congr rfl (fun i hi => congrArg (trace (b i*Y) • ·)
    (D.fall_applied (Set.mem_toFinset.mp hi))),ht] at he
  simp only [smul_add,sum_add_distrib,← mul_smul,← sum_smul] at he
  have hh := D.gather_label Y h
  simp only [smul_eq_mul] at hh
  simp only [last] at he
  rw [hh,zero_smul,zero_add,← add_smul] at he
  exact (smul_eq_zero_iff_left (D.point D.hn.1.1).2).mp he

theorem along_alive (hu : ∀ i ∈ D.alive, trace (b i*Y) = 0) : trace (b n*Y) = 0 := by
  obtain ⟨t,ht,he⟩ := D.pulse_size
  have hh := D.fall_sum he Y
  rw [sum_eq_zero (fun i hi => ?_),zero_add] at hh
  · exact (mul_eq_zero.mp hh).resolve_right ht
  by_cases h : D.fall i = 0
  · rw [h,zero_mul,smul_zero]
  rw [hu i ⟨Set.mem_toFinset.mp hi,h⟩,zero_smul]

theorem two_alive : ∃ i ∈ D.alive, ∃ j ∈ D.alive, j ≠ i := by
  by_contra! h
  have hh : b n ∈ hull b D.alive := by
    rw [← perp_perp (hull _ _),mem_perp]
    exact fun _ hy => D.along_alive (mem_perp_hull.mp hy)
  by_cases he : D.alive.Nonempty
  · obtain ⟨i,hi⟩ := he
    exact D.no_partner D.hn.1 hi.1
      ((hull_le.mpr (fun k hk => by rw [h i hi k hk];exact mem_span_singleton_self _)) hh)
  rw [Set.not_nonempty_iff_eq_empty.mp he,hull,Set.image_empty,span_empty,
    Submodule.mem_bot] at hh
  exact D.term_live D.hn.1.1 hh

abbrev norm (D : Orphan a b c P s f m n k x v₀ v w g h) (i : I) :=
  (D.last i)⁻¹ • D.shade i

theorem norm_eq (hi : i ∈ D.toPalette.flip.band)
    {σ τ : I → F₃} (U : Unison a b c P s f n D.toPalette.flip.band σ τ) :
    U.output i = D.norm i := by
  have he : τ i * D.last i = 1 := by rw [last,← smul_eq_mul,← smul_dotProduct,U.tone hi,D.hh]
  have ht := eq_inv_of_mul_eq_one_left he
  rw [norm,shade,smul_sub,inv_smul_smul₀ (D.fall_ne hi),Unison.output,ht]

theorem same_pace (hi : i ∈ D.toPalette.flip.band) (hj : j ∈ D.toPalette.flip.band)
    {σ τ : I → F₃} (U : Unison a b c P s f n D.toPalette.flip.band σ τ) :
    σ i * D.pace i = σ j * D.pace j := by
  have he := D.here _ (mem_sup_right ((D.generated D.hn.1).ge (U.shift hi hj D.hv)))
  rw [Unison.input,Unison.input,smul_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,
    dotProduct_smul,smul_eq_mul,smul_eq_mul,sub_eq_zero] at he
  exact he

theorem pure_z (hi : i ∈ D.toPalette.flip.band) (hj : j ∈ D.toPalette.flip.band)
    {σ τ : I → F₃} (U : Unison a b c P s f n D.toPalette.flip.band σ τ)
    (hX : X ∈ D.host) :
    (σ j * D.pace j) • (D.norm i - D.norm j) *ᵥ X *ᵥ D.zed = U.delta i j X • v := by
  have he := U.sound hi hj D.in_v hX
  rw [Unison.input,Unison.input,smul_mulVec,smul_mulVec,D.same (D.toPalette.flip.sub hi),
    D.same (D.toPalette.flip.sub hj),← mul_smul,← mul_smul,D.same_pace hi hj U,← sub_mulVec,
    D.norm_eq hi U,D.norm_eq hj U,mulVec_smul,mulVec_smul] at he
  exact he

theorem pure_east (hi : i ∈ D.toPalette.flip.band) (hj : j ∈ D.toPalette.flip.band)
    (hy : y ∈ D.east) : (D.norm i - D.norm j) *ᵥ y ∈ F₃ ∙ v := by
  obtain ⟨σ,τ,U⟩ := D.toPalette.flip.unison D.other
  obtain ⟨X,hX,rfl⟩ := hy
  apply ((F₃ ∙ v).smul_mem_iff (mul_ne_zero (U.left hj) (D.pace_ne hj.1.1))).mp
  change _ • (D.norm i - D.norm j) *ᵥ X *ᵥ D.zed ∈ _
  rw [D.pure_z hi hj U hX.1]
  exact smul_mem _ _ (mem_span_singleton_self _)

theorem gather_east (hy : y ∈ D.east) (Y : M F₃) : D.gather Y *ᵥ y ∈ F₃ ∙ v := by
  obtain ⟨X,hX,rfl⟩ := hy
  rw [show BasisCase.pick D.zed X = X *ᵥ D.zed from rfl,D.on_v hX Y]
  exact smul_mem _ _ (mem_span_singleton_self _)

theorem fall_east (hy : y ∈ D.east) (hj : j ∈ D.toPalette.flip.band)
    (hi : i ∈ D.regular) :
    D.fall i • D.shade i *ᵥ y - (D.fall i * D.last i) • D.norm j *ᵥ y ∈ F₃ ∙ v := by
  by_cases hu : D.fall i = 0
  · rw [hu,zero_smul,zero_mul,zero_smul,sub_zero]
    exact zero_mem _
  have hi' := D.alive_band ⟨hi,hu⟩
  have hh := smul_mem (F₃ ∙ v) (D.fall i * D.last i) (D.pure_east hi' hj hy)
  rw [sub_mulVec,smul_sub,show D.norm i = _ from rfl] at hh
  rw [smul_mulVec,mul_smul,smul_inv_smul₀ (D.fall_ne hi')] at hh
  exact hh

theorem east_on_sum (hy : y ∈ D.east) (hY : trace (b n*Y) = 0) :
    (∑ i ∈ D.regular.toFinset, trace (b i*Y) • D.fall i • D.shade i *ᵥ y) ∈ F₃ ∙ v := by
  obtain ⟨j,hj⟩ := D.other
  obtain ⟨t,_,ht⟩ := D.pulse_size
  have he := D.fall_sum ht Y
  rw [hY,zero_mul,add_zero] at he
  have hh := sum_mem (t := D.regular.toFinset)
    (fun i hi => smul_mem (F₃ ∙ v) (trace (b i*Y)) (D.fall_east hy hj (Set.mem_toFinset.mp hi)))
  simp only [smul_sub,sum_sub_distrib,← mul_smul,← sum_smul] at hh
  simp only [smul_eq_mul] at he
  rw [he,zero_smul,sub_zero] at hh
  simp only [mul_smul] at hh
  exact hh

theorem east_at (hX : X ∈ D.low) (he : ∀ y, X *ᵥ y ∈ D.east) : X ∈ F₃ ∙ b n := by
  rw [← perp_perp (F₃ ∙ b n),mem_perp]
  intro Y hY
  by_contra ht
  apply D.basis.2
  apply ((F₃ ∙ v).smul_mem_iff ht).mp
  rw [← D.on_w hX Y]
  exact add_mem (D.gather_east (he _) _) (D.east_on_sum (he _)
    (mem_perp'.mp hY _ (mem_span_singleton_self _)))

theorem east_inj (hX : X ∈ D.low) (hz : X *ᵥ D.zed = 0) : X = 0 := by
  apply (Submodule.mem_bot F₃).mp
  rw [← perp_perp (⊥ : Family F₃),mem_perp]
  intro Z _
  have he := D.on_v hX Z
  rw [hz,mulVec_zero] at he
  exact (smul_eq_zero_iff_left D.vne).mp he.symm

theorem east_rank : finrank F₃ D.east = finrank F₃ D.low := by
  have hh : D.low ⊓ (BasisCase.pick D.zed).ker = ⊥ :=
    eq_bot_iff.mpr (fun _ hx => D.east_inj hx.1 hx.2)
  have he := dim_map (BasisCase.pick D.zed) D.low
  rw [hh,finrank_bot,add_zero] at he
  exact he

theorem east_two : finrank F₃ D.east = 2 := by
  have ht := D.two_hidden D.hmark
  refine Nat.le_antisymm ?_ (D.east_rank.ge.trans' ht)
  by_contra! h
  have he : D.east = ⊤ := Submodule.eq_top_of_finrank_eq
    (Nat.le_antisymm (D.east.finrank_le) (by rw [dimV];exact h))
  have hh : D.low ≤ F₃ ∙ b n := fun _ hX =>
    D.east_at hX (fun y => he.ge Submodule.mem_top)
  exact Nat.not_succ_le_self _ (ht.trans ((finrank_mono hh).trans (Twin.one _ _)))

theorem low_two : finrank F₃ D.low = 2 := D.east_rank.symm.trans D.east_two

theorem east_span {Q : Lines F₃} (h : ∀ X ∈ D.low, ∀ y, X *ᵥ y ∈ Q) : Q = ⊤ := by
  have he : D.east ≤ Q := by rintro _ ⟨X,hX,rfl⟩;exact h _ hX _
  by_contra hn
  have hh : D.east = Q := Submodule.eq_of_le_of_finrank_le he (by
    have := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hn)
    rw [finrank_top,dimV] at this
    rw [D.east_two]
    omega)
  have hu : D.low ≤ F₃ ∙ b n := fun _ hX => D.east_at hX (fun y => hh.ge (h _ hX _))
  exact Nat.not_succ_le_self _ (D.low_two.ge.trans ((finrank_mono hu).trans (Twin.one _ _)))

theorem zed_apart : Apart F₃ D.pt D.zed := by
  refine ⟨(D.point D.hm.1.1).2,fun hh => ?_⟩
  obtain ⟨X,hX,hx⟩ := nonzero_of_dim (A := D.low) (by rw [D.low_two];decide)
  exact hx (D.east_inj hX (D.low_mute hX ((D.generated D.hm.1).ge hh)))

theorem east_witness :
    ∃ X ∈ D.low, X ≠ 0 ∧ ∀ y, X *ᵥ y ∈ D.east := by
  let Q : Lines F₃ := F₃ ∙ D.pt ⊔ F₃ ∙ D.zed
  have hh : finrank F₃ Q = 2 := D.zed_apart.dim
  obtain ⟨y,_,hy⟩ := outside (A := ⊤) (B := Q) (by rw [finrank_top,dimV,hh];decide)
  have he : Q ⊔ F₃ ∙ y = ⊤ := by
    have hu := finrank_lt_finrank_of_lt (show Q < Q ⊔ F₃ ∙ y from lt_of_le_not_ge
      le_sup_left (fun h => hy (h (mem_sup_right (mem_span_singleton_self _)))))
    rw [hh] at hu
    exact Submodule.eq_top_of_finrank_eq (Nat.le_antisymm (Submodule.finrank_le _)
      (by rw [dimV];exact hu))
  let F := D.east.mkQ.comp (BasisCase.pick y)
  have ht := dim_map F D.low
  have hu := (D.low.map F).finrank_le
  have hz := D.east.finrank_quotient_add_finrank
  rw [D.east_two,dimV] at hz
  rw [D.low_two] at ht
  obtain ⟨X,hX,hx⟩ := nonzero_of_dim (A := D.low ⊓ F.ker) (by omega)
  have hm : X *ᵥ y ∈ D.east := (Submodule.Quotient.mk_eq_zero D.east).mp hX.2
  have hs : Q ⊔ F₃ ∙ y ≤ D.east.comap X.mulVecLin := by
    dsimp only [Q]
    rw [sup_le_iff,sup_le_iff,span_singleton_le_iff_mem,
      span_singleton_le_iff_mem,span_singleton_le_iff_mem]
    refine ⟨⟨?_,show X *ᵥ D.zed ∈ D.east from ⟨_,hX.1,rfl⟩⟩,hm⟩
    change X *ᵥ D.pt ∈ D.east
    rw [show X *ᵥ D.pt = 0 from hX.1.2]
    exact zero_mem _
  exact ⟨X,hX.1,hx,fun _ => hs (he.ge Submodule.mem_top)⟩

theorem tip_low : b n ∈ D.low ∧ ∀ y, b n *ᵥ y ∈ D.east := by
  obtain ⟨X,hX,hx,he⟩ := D.east_witness
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.east_at hX he)
  have ht : r ≠ 0 := fun h => hx (by rw [← hr,h,zero_smul])
  refine ⟨(D.low.smul_mem_iff ht).mp (by rwa [hr]),fun y => (D.east.smul_mem_iff ht).mp ?_⟩
  rw [← smul_mulVec,hr]
  exact he _

theorem first_pace (hi : i ∈ D.band) (hj : j ∈ D.band)
    {σ τ : I → F₃} (U : Unison a b c P s f m D.band σ τ) :
    σ i * D.pace i = σ j * D.pace j := by
  have he := D.here _ (mem_sup_left ((D.generated D.hm.1).ge (U.shift hi hj D.hv)))
  rw [Unison.input,Unison.input,smul_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,
    dotProduct_smul,smul_eq_mul,smul_eq_mul,sub_eq_zero] at he
  exact he

theorem unison_within (hi : i ∈ D.band) (hj : j ∈ D.band)
    {σ τ : I → F₃} (U : Unison a b c P s f m D.band σ τ) :
    D.within (U.test i j) :=
  fun _ hl ht => D.sub ⟨D.ridge_all hl,U.curtain hi hj hl ht⟩

theorem unison_gather (hi : i ∈ D.band) (hj : j ∈ D.band)
    {σ τ : I → F₃} (U : Unison a b c P s f m D.band σ τ) :
    D.gather (U.test i j) = (σ j * D.pace j) • U.gap i j := by
  rw [Arch.gather,U.select hi hj (fun _ _ => rfl),Unison.cost,Unison.cost,
    mul_smul,mul_smul,smul_comm (τ i),smul_comm (τ j),
    ← mul_smul,← mul_smul (σ j) (D.pace j),D.first_pace hi hj U,← smul_sub,
    Unison.gap,Unison.output,Unison.output,sub_sub_sub_cancel_right]

theorem front_test : ∃ Z, D.within Z ∧ D.gather Z ≠ 0 := by
  obtain ⟨i,hi⟩ := D.one
  by_cases hh : ∃ j ∈ D.band, j ≠ i
  · obtain ⟨j,hj,hji⟩ := hh
    obtain ⟨σ,τ,U⟩ := D.unison D.one
    refine ⟨_,D.unison_within hj hi U,?_⟩
    rw [D.unison_gather hj hi U]
    exact smul_ne_zero (mul_ne_zero (U.left hi) (D.pace_ne hi.1.1)) (U.gap_ne hj hi hji)
  obtain ⟨l,hl,hlk⟩ : ∃ l ∈ D.mixed, l ≠ k := by
    by_contra! h
    have he : D.front ⊆ ({i,k} : Set I) := by
      intro l hl
      by_cases hl' : l ∈ D.band
      · exact Or.inl (by_contra (fun he => hh ⟨_,hl',he⟩))
      exact Or.inr (show l = k from h _ ⟨hl,hl.1,fun hu => hl' ⟨hl.1,hu⟩⟩)
    have hik : i ≠ k := fun he => D.hk.2.2 (he ▸ hi.2)
    have ht := (D.front_many D.other).trans (Set.ncard_mono he)
    rw [Set.ncard_pair hik] at ht
    omega
  exact D.gather_key hl hlk

theorem front_zero (hY : D.within Y) : trace (b n*Y) = 0 := by
  apply D.along_alive
  intro i hi
  by_contra ht
  exact hi.2 (D.fall_front (hY _ hi.1 ht))

theorem front_low (hY : D.within Y) (hX : X ∈ D.low) (hy : y ∈ P) :
    D.gather Y *ᵥ X *ᵥ a k *ᵥ y = trace (X*Y) • y := by
  rw [D.gather_shade D.toHinge,← D.filter D.hh hX.1 hX.2 hy Y]
  refine sum_congr rfl fun i hi => ?_
  by_cases ht : trace (b i*Y) = 0
  · rw [ht,zero_smul,zero_smul]
  have hh := D.low_mute hX (D.pace_shift (hY i (Set.mem_toFinset.mp hi) ht) hy)
  rw [mulVec_sub,mulVec_smul,sub_eq_zero] at hh
  rw [hh,mulVec_smul]

theorem fill (hi : i ∈ D.regular) (hp : D.pt ∉ D.source i) :
    D.source i ⊔ D.source m = ⊤ := by
  have he := finrank_lt_finrank_of_lt (show D.source i < D.source i ⊔ D.source m from
    lt_of_le_not_ge le_sup_left (fun h => hp (h (mem_sup_right (D.point D.hm.1.1).1))))
  rw [D.source_dim hi] at he
  exact eq_top_of_finrank_eq (Nat.le_antisymm (Submodule.finrank_le _) (by rw [dimV];exact he))

theorem front_quiet (hp : D.pt ∉ D.source k) (hY : D.within Y)
    (hX : X ∈ D.low) (ht : trace (X*Y) = 0) (y : V F₃) :
    D.gather Y *ᵥ X *ᵥ y = 0 := by
  obtain ⟨_,⟨u,hu,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp
    (show y ∈ D.source k ⊔ D.source m from (D.fill D.hk.1.1.1 hp).ge Submodule.mem_top)
  rw [mulVec_add,D.low_mute hX hz,add_zero,mulVecLin_apply,D.front_low hY hX hu,ht,zero_smul]

theorem front_signal (hp : D.pt ∉ D.source k) (hY : D.within Y) (hy : D.gather Y ≠ 0) :
    ∃ X ∈ D.low, trace (X*Y) ≠ 0 := by
  by_contra! h
  have hh : (D.gather Y).mulVecLin.ker = ⊤ :=
    D.east_span (Q := (D.gather Y).mulVecLin.ker) (fun _ hX y => D.front_quiet hp hY hX (h _ hX) y)
  apply hy
  exact Matrix.ext_of_mulVec_single fun j => by
    rw [zero_mulVec]
    exact hh.ge Submodule.mem_top

abbrev aim (D : Orphan a b c P s f m n k x v₀ v w g h) := b n *ᵥ D.zed

theorem aim_ne : D.aim ≠ 0 :=
  fun he => D.term_live D.hn.1.1 (D.east_inj D.tip_low.1 he)

theorem ker_small (hZ : P ≤ Z.mulVecLin.range) : finrank F₃ Z.mulVecLin.ker ≤ 1 := by
  have he := Z.mulVecLin.finrank_range_add_finrank_ker
  rw [dimV] at he
  have hh := D.plane.ge.trans (finrank_mono hZ)
  exact Nat.le_of_add_le_add_left (show 2 + finrank F₃ Z.mulVecLin.ker ≤ 2 + 1 from
    (Nat.add_le_add_right hh _).trans he.le)

theorem front_rank (hp : D.pt ∉ D.source k) (hY : D.within Y) (hy : D.gather Y ≠ 0) :
    finrank F₃ (D.gather Y).mulVecLin.ker ≤ 1 := by
  obtain ⟨X,hX,ht⟩ := D.front_signal hp hY hy
  apply D.ker_small
  intro u hu
  exact ⟨(trace (X*Y))⁻¹ • X *ᵥ a k *ᵥ u,by rw [mulVecLin_apply,mulVec_smul,
    D.front_low hY hX hu,inv_smul_smul₀ ht]⟩

abbrev pointed (D : Orphan a b c P s f m n k x v₀ v w g h) :=
  ∀ y, b n *ᵥ y ∈ F₃ ∙ D.aim

theorem pointed_off (hp : D.pt ∉ D.source k) : D.pointed := by
  obtain ⟨Y,hY,hy⟩ := D.front_test
  have hh (y) : b n *ᵥ y ∈ (D.gather Y).mulVecLin.ker :=
    D.front_quiet hp hY D.tip_low.1 (D.front_zero hY) y
  exact fun y => Twin.line_of_mem (D.front_rank hp hY hy) (hh D.zed) D.aim_ne (hh y)

theorem aim_tip : b n *ᵥ D.tip ≠ 0 :=
  fun he => D.term_live D.hn.1.1 (D.split.joint_zero D.tip_low.1.1 D.tip_low.1.2 he)

theorem solo (hi : i ∈ D.toPalette.flip.band) :
    ∃ Z, trace (b i*Z) = 1 ∧ ∀ l ∈ D.toPalette.flip.band, l ≠ i → trace (b l*Z) = 0 := by
  obtain ⟨j,hj⟩ := D.one
  obtain ⟨Z,r,t,hZ⟩ := D.key_pair hj.1.1 D.hk.1.1.1 (D.free_pair hj D.hk.2) hi.1.1
  have hn (l) (hl : l ∈ D.toPalette.flip.band) : trace (b l*Z) =
      if l = i then 1 else 0 := by
    have hlj : l ≠ j := fun he => (D.sub hj).2 (he ▸ hl.2)
    have hlk : l ≠ k := fun he => D.hk.1.2 (he ▸ hl.2)
    rw [hZ _ hl.1.1,ite_eq_right hlj,ite_eq_right hlk,sub_zero,sub_zero]
  exact ⟨Z,by rw [hn _ hi,ite_eq_left rfl],fun l hl he => by rw [hn _ hl,ite_eq_right he]⟩

theorem single_sum (hi : i ∈ D.toPalette.flip.band)
    (hZ : trace (b i*Z) = 1)
    (hz : ∀ l ∈ D.toPalette.flip.band, l ≠ i → trace (b l*Z) = 0)
    {A : Type} [AddCommGroup A] [Module F₃ A] (T : I → A) :
    (∑ l ∈ D.regular.toFinset, trace (b l*Z) • D.fall l • T l) =
      D.fall i • T i := by
  rw [sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi.1.1),hZ,one_smul]
  intro l hl hli
  by_cases hh : D.fall l = 0
  · rw [hh,zero_smul,smul_zero]
  rw [hz _ (D.alive_band ⟨Set.mem_toFinset.mp hl,hh⟩) hli,zero_smul]

theorem single_ratio (hi : i ∈ D.toPalette.flip.band)
    (hZ : trace (b i*Z) = 1)
    (hz : ∀ l ∈ D.toPalette.flip.band, l ≠ i → trace (b l*Z) = 0)
    {t : F₃} (ht : a n *ᵥ w = t • D.tip) :
    D.fall i * D.last i = -(trace (b n*Z) * t) := by
  have he := D.fall_sum ht Z
  change (∑ l ∈ D.regular.toFinset, trace (b l*Z) • D.fall l • D.last l) + _ = 0 at he
  rw [D.single_sum hi hZ hz] at he
  exact eq_neg_of_add_eq_zero_left he

theorem single_signal (hi : i ∈ D.alive)
    (hZ : trace (b i*Z) = 1)
    (hz : ∀ l ∈ D.toPalette.flip.band, l ≠ i → trace (b l*Z) = 0) : trace (b n*Z) ≠ 0 := by
  obtain ⟨t,_,ht⟩ := D.pulse_size
  exact fun h => mul_ne_zero hi.2 (D.fall_ne (D.alive_band hi)) <|
    (D.single_ratio (D.alive_band hi) hZ hz ht).trans (by rw [h,zero_mul,neg_zero])

theorem pointed_value {t r : F₃} (ht : a n *ᵥ w = t • D.tip) (hr : b n *ᵥ D.rod = r • D.aim)
    (hi : i ∈ D.alive) :
    r • v - t • D.norm i *ᵥ b n *ᵥ D.tip = w := by
  obtain ⟨Z,hZ,hz⟩ := D.solo (D.alive_band hi)
  have he := D.on_w D.tip_low.1 Z
  rw [hr,mulVec_smul,D.single_sum (D.alive_band hi) hZ hz,
    show D.gather Z *ᵥ D.aim = _ from D.on_v D.tip_low.1 Z] at he
  have hh : D.shade i = D.last i • D.norm i := by
    rw [norm,smul_inv_smul₀ (D.fall_ne (D.alive_band hi))]
  rw [hh,smul_mulVec,← mul_smul (D.fall i),
    D.single_ratio (D.alive_band hi) hZ hz ht,neg_smul,← sub_eq_add_neg,
    mul_smul,smul_comm r,← smul_sub] at he
  exact smul_right_injective _ (D.single_signal hi hZ hz) he

theorem equal_aim (hp : D.pointed) (hi : i ∈ D.alive) (hj : j ∈ D.alive) :
    D.norm i *ᵥ D.aim = D.norm j *ᵥ D.aim := by
  obtain ⟨t,ht,he⟩ := D.pulse_size
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (hp D.rod)
  have hu := (D.pointed_value he hr.symm hi).trans (D.pointed_value he hr.symm hj).symm
  have hh := smul_right_injective _ ht (sub_right_injective hu)
  obtain ⟨d,hd⟩ := mem_span_singleton.mp (hp D.tip)
  have hd' : d ≠ 0 := fun h => D.aim_tip (by rw [← hd,h,zero_smul])
  rw [← hd,mulVec_smul,mulVec_smul] at hh
  exact smul_right_injective _ hd' hh

theorem pure_zero (hi : i ∈ D.toPalette.flip.band) (hj : j ∈ D.toPalette.flip.band)
    {σ τ : I → F₃} (U : Unison a b c P s f n D.toPalette.flip.band σ τ)
    (hX : X ∈ D.host) :
    U.delta i j X = 0 ↔ (D.norm i - D.norm j) *ᵥ X *ᵥ D.zed = 0 := by
  have he := D.pure_z hi hj U hX
  rw [← smul_eq_zero_iff_left D.vne,← he,smul_eq_zero_iff_right
    (mul_ne_zero (U.left hj) (D.pace_ne hj.1.1))]

theorem pure_fall (hi : i ∈ D.toPalette.flip.band) (hj : j ∈ D.toPalette.flip.band)
    {σ τ : I → F₃} (U : Unison a b c P s f n D.toPalette.flip.band σ τ)
    {t : F₃} (ht : a n *ᵥ w = t • D.tip) :
    σ i * D.fall i - σ j * D.fall j = -(U.delta i j (b n) * t) := by
  have he := D.fall_sum ht (U.test i j)
  rw [U.select hi hj (fun _ _ => rfl)] at he
  have hτ (l) (hl : l ∈ D.toPalette.flip.band) : τ l * D.last l = 1 := by
    rw [last,← smul_eq_mul,← smul_dotProduct,U.tone hl,D.hh]
  simp only [Unison.cost,smul_eq_mul] at he
  rw [mul_assoc,mul_left_comm (τ i),hτ _ hi,mul_one,mul_assoc (σ j),
    mul_left_comm (τ j),hτ _ hj,mul_one] at he
  exact eq_neg_of_add_eq_zero_left he

theorem equal_fall (hp : D.pointed) (hi : i ∈ D.alive) (hj : j ∈ D.alive)
    {σ τ : I → F₃} (U : Unison a b c P s f n D.toPalette.flip.band σ τ) :
    σ i * D.fall i = σ j * D.fall j := by
  obtain ⟨t,_,ht⟩ := D.pulse_size
  have hi' := D.alive_band hi
  have hj' := D.alive_band hj
  have hh := D.pure_fall hi' hj' U ht
  have hu : U.delta i j (b n) = 0 :=
    (D.pure_zero hi' hj' U D.tip_low.1.1).mpr (by rw [sub_mulVec];exact sub_eq_zero.mpr (D.equal_aim hp hi hj))
  rw [hu,zero_mul,neg_zero] at hh
  exact sub_eq_zero.mp hh

abbrev even (D : Orphan a b c P s f m n k x v₀ v w g h) :=
  ∀ X ∈ D.host, X *ᵥ D.zed ∈ D.east

theorem lift (hi : i ∈ D.toPalette.flip.band) (hj : j ∈ D.toPalette.flip.band)
    (hy : (D.norm i - D.norm j) *ᵥ y ∉ F₃ ∙ v) : D.even := by
  let L := (F₃ ∙ v).comap (D.norm i - D.norm j).mulVecLin
  have hh : D.east ≤ L := fun _ hz => D.pure_east hi hj hz
  have ht : D.east = L := Submodule.eq_of_le_of_finrank_le hh (by
    have hu := finrank_lt_finrank_of_lt (show L < ⊤ from
      lt_top_iff_ne_top.mpr (fun he => hy (show y ∈ L from he.ge Submodule.mem_top)))
    rw [finrank_top,dimV] at hu
    rw [D.east_two]
    exact Nat.le_of_lt_succ hu)
  obtain ⟨σ,τ,U⟩ := D.toPalette.flip.unison D.other
  intro X hX
  apply ht.ge
  change (D.norm i - D.norm j) *ᵥ X *ᵥ D.zed ∈ F₃ ∙ v
  apply ((F₃ ∙ v).smul_mem_iff (mul_ne_zero (U.left hj) (D.pace_ne hj.1.1))).mp
  rw [D.pure_z hi hj U hX]
  exact smul_mem _ _ (mem_span_singleton_self _)

theorem high_two (he : D.even) : finrank F₃ D.high = 2 := by
  have hh : D.host.map (BasisCase.pick D.zed) = D.east :=
    le_antisymm (by rintro _ ⟨X,hX,rfl⟩;exact he _ hX) (map_mono inf_le_left)
  have ht := dim_map (BasisCase.pick D.zed) D.host
  rw [hh,D.east_two,D.host_dim] at ht
  change 2 + finrank F₃ D.high = 4 at ht
  omega

theorem joined (he : D.even) : D.host = D.high ⊔ D.low := by
  refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  intro X hX
  obtain ⟨A,hA,hz⟩ := he _ hX
  refine Submodule.mem_sup.mpr ⟨X-A,⟨sub_mem hX hA.1,?_⟩,A,hA,sub_add_cancel _ _⟩
  change (X-A) *ᵥ D.zed = 0
  rw [sub_mulVec]
  exact sub_eq_zero.mpr hz.symm

theorem high_hull : D.high ≤ hull b D.band := by
  intro X hX
  rw [← perp_perp (hull b _),mem_perp]
  intro Z hZ
  apply (smul_eq_zero_iff_left D.vne).mp
  rw [← D.adjusted_all hX.1 D.in_v Z]
  refine sum_eq_zero fun i hi => ?_
  by_cases hh : i ∈ D.band
  · rw [mem_perp_hull.mp hZ _ hh,zero_smul]
  have hu : i ∈ D.toPalette.flip.front := by
    have hl := D.ridge_all (Set.mem_toFinset.mp hi)
    exact ⟨hl,fun h => hh ⟨hl,h⟩⟩
  rw [D.same hu,mulVec_smul,show X *ᵥ D.zed = 0 from hX.2,smul_zero,mulVec_zero,smul_zero]

theorem thin (he : D.even) : 2 ≤ D.band.ncard :=
  (D.high_two he).ge.trans ((finrank_mono D.high_hull).trans (width_le _ _))

theorem common_ratio (hp : D.pointed) (hi : i ∈ D.alive) (hj : j ∈ D.alive) :
    D.fall j = D.fall i / D.pace i * D.pace j := by
  obtain ⟨σ,τ,U⟩ := D.toPalette.flip.unison D.other
  apply mul_left_cancel₀ (U.left (D.alive_band hj))
  rw [← D.equal_fall hp hi hj U,mul_left_comm (σ j),
    ← D.same_pace (D.alive_band hi) (D.alive_band hj) U,mul_left_comm (_ / _),
    div_mul_cancel₀ _ (D.pace_ne hi.1)]

theorem missing_alive (hp : D.pointed) :
    ∃ l ∈ D.toPalette.flip.front, l ≠ k ∧ l ∉ D.alive := by
  obtain ⟨i,hi,_⟩ := D.two_alive
  obtain ⟨t,ht,hu⟩ := D.pulse_size
  let r := D.fall i / D.pace i
  by_contra! hv
  apply D.no_partner D.hn.1 D.hk.1.1.1
  rw [← perp_perp (F₃ ∙ b k),mem_perp]
  intro Z hZ
  have hh := D.fall_sum hu Z
  have hn := D.gather_label Z h
  have hf : (∑ l ∈ D.regular.toFinset, trace (b l*Z) • (D.fall l * D.last l)) =
      r • (∑ l ∈ D.regular.toFinset, trace (b l*Z) • D.pace l • (D.label l ⬝ᵥ h)) := by
    rw [Finset.smul_sum]
    refine sum_congr rfl fun l hl => ?_
    by_cases hL : l = k
    · rw [hL,mem_perp'.mp hZ _ (mem_span_singleton_self _),zero_smul,zero_smul,smul_zero]
    by_cases hm : l ∈ D.toPalette.flip.front
    · rw [D.common_ratio hp hi (hv _ hm hL),smul_comm r,smul_eq_mul r,mul_assoc]
      rfl
    have hu : D.label l ⬝ᵥ h = 0 := D.toPalette.flip.mute ⟨D.ridge_all (Set.mem_toFinset.mp hl),
      by_contra (fun he => hm ⟨D.ridge_all (Set.mem_toFinset.mp hl),he⟩)⟩ D.hh'
    rw [last,hu,mul_zero,smul_zero,smul_zero,smul_zero,smul_zero]
  rw [hf,hn,smul_zero,zero_add] at hh
  exact (mul_eq_zero.mp hh).resolve_right ht

theorem pointed_small (hp : D.pointed) : D.band.ncard ≤ 2 := by
  obtain ⟨i,hi,j,hj,hji⟩ := D.two_alive
  obtain ⟨l,hl,hlk,hl'⟩ := D.missing_alive hp
  have hk : k ∉ D.alive := fun hh => hh.2 (D.fall_front D.hk.1)
  have he : 4 ≤ D.toPalette.flip.front.ncard := by
    have hh := Set.ncard_mono (show ({k,l,j,i} : Set I) ⊆ D.toPalette.flip.front from
      Set.insert_subset D.hk.2 (Set.insert_subset hl (Set.insert_subset
        (D.toPalette.flip.sub (D.alive_band hj))
        (Set.singleton_subset_iff.mpr (D.toPalette.flip.sub (D.alive_band hi))))))
    rw [Set.ncard_insert_of_notMem (by simp [hlk.symm,
          show k ≠ j from fun h => hk (h.symm ▸ hj),show k ≠ i from fun h => hk (h.symm ▸ hi)]),
        Set.ncard_insert_of_notMem (by simp [show l ≠ j from fun h => hl' (h.symm ▸ hj),
          show l ≠ i from fun h => hl' (h.symm ▸ hi)]),
        Set.ncard_pair hji] at hh
    exact hh
  have hs : D.toPalette.flip.front ⊆ D.regular \ D.band :=
    fun _ hi => ⟨hi.1.1,fun hh => hi.2 hh.2⟩
  have := he.trans (Set.ncard_mono hs)
  have := Set.ncard_sdiff_add_ncard_of_subset (show D.band ⊆ D.regular from fun _ hi => hi.1.1)
  have := D.six
  omega

theorem small_eq (he : D.even) (ht : D.band.ncard ≤ 2) : D.high = hull b D.band :=
  Submodule.eq_of_le_of_finrank_le D.high_hull
    ((width_le b D.band).trans (ht.trans (D.high_two he).ge))

theorem first_ink (hi : i ∈ D.band) : D.ink i = D.start i := by
  have hh : D.last i = 0 := D.toPalette.flip.mute hi D.hh'
  rw [ink,shade,hh,zero_smul,sub_zero,start]

theorem low_first (_hi : i ∈ D.band) (hX : X ∈ D.high)
    (hx : X *ᵥ a i *ᵥ v = 0) : ∀ Z, (∀ l ∈ D.band, l ≠ i → trace (b l*Z) = 0) →
      trace (X*Z) = 0 := by
  intro Z hZ
  apply (smul_eq_zero_iff_left D.vne).mp
  rw [← D.adjusted_all hX.1 D.in_v Z]
  refine sum_eq_zero fun j hj => ?_
  by_cases hh : j ∈ D.band
  · by_cases h : j = i
    · rw [h,hx,mulVec_zero,smul_zero]
    rw [hZ _ hh h,zero_smul]
  have hu : j ∈ D.toPalette.flip.front := by
    have hl := D.ridge_all (Set.mem_toFinset.mp hj)
    exact ⟨hl,fun h => hh ⟨hl,h⟩⟩
  rw [D.same hu,mulVec_smul,show X *ᵥ D.zed = 0 from hX.2,smul_zero,mulVec_zero,smul_zero]

theorem solo_first (hi : i ∈ D.band) :
    ∃ Z, trace (b i*Z) = 1 ∧ ∀ l ∈ D.band, l ≠ i → trace (b l*Z) = 0 := by
  obtain ⟨j,hj⟩ := D.other
  obtain ⟨Z,r,t,hZ⟩ := D.key_pair hj.1.1 D.hk.1.1.1 (D.toPalette.flip.free_pair hj D.hk.1) hi.1.1
  have hn (l) (hl : l ∈ D.band) : trace (b l*Z) = if l = i then 1 else 0 := by
    have hlj : l ≠ j := fun he => (D.sub hl).2 (he.symm ▸ hj.2)
    have hlk : l ≠ k := fun he => D.hk.2.2 (he ▸ hl.2)
    rw [hZ _ hl.1.1,ite_eq_right hlj,ite_eq_right hlk,sub_zero,sub_zero]
  exact ⟨Z,by rw [hn _ hi,ite_eq_left rfl],fun l hl he => by rw [hn _ hl,ite_eq_right he]⟩

theorem lit_first (he : D.even) (ht : D.band.ncard ≤ 2) (hi : i ∈ D.band) :
    ∃ r : F₃, r ≠ 0 ∧ ∀ X ∈ D.high, X *ᵥ a i *ᵥ v = r • X *ᵥ D.pt := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp
    ((D.generated D.hm.1).le (D.pace_shift (D.sub hi) D.in_v))
  have hh (X) (hX : X ∈ D.high) : X *ᵥ a i *ᵥ v = r • X *ᵥ D.pt := by
    rw [← mulVec_smul,pt,hr,mulVec_sub,mulVec_smul,show X *ᵥ a k *ᵥ v = 0 from hX.2,
      smul_zero,sub_zero]
  refine ⟨r,fun h => ?_,hh⟩
  have hu := (D.small_eq he ht).ge (mem_hull b hi)
  obtain ⟨Z,hZ,hz⟩ := D.solo_first hi
  exact one_ne_zero (show (1 : F₃) = 0 from hZ.symm.trans
    (D.low_first hi hu (by rw [hh _ hu,h,zero_smul]) Z hz))

theorem first_line (he : D.even) (ht : D.band.ncard ≤ 2) (hi : i ∈ D.band) (hX : X ∈ D.host) :
    D.ink i *ᵥ X *ᵥ D.pt ∈ F₃ ∙ v := by
  obtain ⟨A,hA,B,hB,rfl⟩ := Submodule.mem_sup.mp ((D.joined he).le hX)
  rw [add_mulVec,show B *ᵥ D.pt = 0 from hB.2,add_zero]
  obtain ⟨r,hr,hu⟩ := D.lit_first he ht hi
  obtain ⟨Z,hZ,hz⟩ := D.solo_first hi
  have hh := D.adjusted_all hA.1 D.in_v Z
  rw [sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi.1.1),hZ,one_smul,hu _ hA,mulVec_smul] at hh
  · apply ((F₃ ∙ v).smul_mem_iff hr).mp
    rw [hh]
    exact smul_mem _ _ (mem_span_singleton_self _)
  intro j hj hji
  by_cases hh : j ∈ D.band
  · rw [hz _ hh hji,zero_smul]
  have hl := D.ridge_all (Set.mem_toFinset.mp hj)
  rw [D.same ⟨hl,fun h => hh ⟨hl,h⟩⟩,mulVec_smul,show A *ᵥ D.zed = 0 from hA.2,
    smul_zero,mulVec_zero,smul_zero]

theorem first_ink_norm (hi : i ∈ D.band) {σ τ : I → F₃}
    (U : Unison a b c P s f m D.band σ τ) : U.output i = τ i • D.ink i := by
  have he : τ i * D.first i = 1 := by rw [first,← smul_eq_mul,← smul_dotProduct,U.tone hi,D.hg]
  rw [D.first_ink hi,start,smul_sub,← mul_smul,he,one_smul,Unison.output]

theorem same_band (he : D.even) (_ht : D.band.ncard ≤ 2) :
    ∃ i ∈ D.band, ∃ j ∈ D.band, j ≠ i := by
  obtain ⟨i,hi⟩ := D.one
  by_contra! h
  have hh := Set.ncard_mono (show D.band ⊆ {i} from fun _ hj => h _ hi _ hj)
  rw [Set.ncard_singleton] at hh
  exact Nat.not_succ_le_self _ ((D.thin he).trans hh)

theorem line_jump (he : D.even) (ht : D.band.ncard ≤ 2)
    (hX : X ∈ D.high) (hi : i ∈ D.regular) :
    D.ink i *ᵥ X *ᵥ a i *ᵥ w - D.pace i • D.ink i *ᵥ X *ᵥ D.rod -
      D.fall i • D.shade i *ᵥ X *ᵥ D.tip ∈ F₃ ∙ v := by
  by_cases hh : i ∈ D.band
  · obtain ⟨r,hr⟩ := mem_span_singleton.mp
      ((D.generated D.hm.1).le (D.pace_shift (D.sub hh) D.in_w))
    rw [D.fall_front (D.sub hh),zero_smul,sub_zero,← mulVec_smul,← mulVec_smul,
      ← mulVec_sub,← mulVec_sub,rod,← hr,mulVec_smul,mulVec_smul]
    exact smul_mem _ _ (D.first_line he ht hh hX.1)
  have hl : i ∈ D.toPalette.flip.front := ⟨D.ridge_all hi,fun h => hh ⟨D.ridge_all hi,h⟩⟩
  by_cases hg : i ∈ D.toPalette.flip.band
  · have hh : D.first i = 0 := D.mute hg D.hg'
    rw [D.fall_band hg,mulVec_add,mulVec_smul,mulVec_smul,mulVec_add,mulVec_smul,
      mulVec_smul,add_sub_cancel_left,ink,hh,zero_smul,sub_zero,sub_self]
    exact zero_mem _
  have hf : i ∈ D.front := ⟨D.ridge_all hi,fun h => hg ⟨D.ridge_all hi,h⟩⟩
  rw [D.fall_front hf,zero_smul,sub_zero,D.pace_turn ⟨hf,hl⟩ D.in_w,
    mulVec_smul,mulVec_smul,rod,sub_self]
  exact zero_mem _

theorem jump_sum_line (he : D.even) (ht : D.band.ncard ≤ 2)
    (hX : X ∈ D.high) (Y : M F₃) :
    trace (X*Y) • w - D.gather Y *ᵥ X *ᵥ D.rod -
      (∑ i ∈ D.regular.toFinset, trace (b i*Y) • D.fall i • D.shade i *ᵥ X *ᵥ D.tip)
      ∈ F₃ ∙ v := by
  rw [← D.adjusted_all hX.1 D.in_w Y,D.gather_ink D.toHinge,← sum_sub_distrib,← sum_sub_distrib]
  exact sum_mem fun i hi => by
    rw [← smul_sub,← smul_sub]
    exact smul_mem _ _ (D.line_jump he ht hX (Set.mem_toFinset.mp hi))

theorem fall_common (hy : ∀ i ∈ D.alive, ∀ j ∈ D.alive,
    (D.norm i - D.norm j) *ᵥ y ∈ F₃ ∙ v) (hj : j ∈ D.alive)
    (hi : i ∈ D.regular) :
    D.fall i • D.shade i *ᵥ y - (D.fall i * D.last i) • D.norm j *ᵥ y ∈ F₃ ∙ v := by
  by_cases hu : D.fall i = 0
  · rw [hu,zero_smul,zero_mul,zero_smul,sub_zero]
    exact zero_mem _
  have hi' := D.alive_band ⟨hi,hu⟩
  have hh := smul_mem (F₃ ∙ v) (D.fall i * D.last i) (hy _ ⟨hi,hu⟩ _ hj)
  rw [sub_mulVec,smul_sub,show D.norm i = _ from rfl] at hh
  rw [smul_mulVec,mul_smul,smul_inv_smul₀ (D.fall_ne hi')] at hh
  exact hh

theorem common_sum (hy : ∀ i ∈ D.alive, ∀ j ∈ D.alive,
    (D.norm i - D.norm j) *ᵥ y ∈ F₃ ∙ v) (hY : trace (b n*Y) = 0) :
    (∑ i ∈ D.regular.toFinset, trace (b i*Y) • D.fall i • D.shade i *ᵥ y) ∈ F₃ ∙ v := by
  obtain ⟨j,hj,_⟩ := D.two_alive
  obtain ⟨t,_,ht⟩ := D.pulse_size
  have he := D.fall_sum ht Y
  rw [hY,zero_mul,add_zero] at he
  have hh := sum_mem (t := D.regular.toFinset)
    (fun i hi => smul_mem (F₃ ∙ v) (trace (b i*Y)) (D.fall_common hy hj (Set.mem_toFinset.mp hi)))
  simp only [smul_sub,sum_sub_distrib,← mul_smul,← sum_smul] at hh
  simp only [smul_eq_mul] at he
  rw [he,zero_smul,sub_zero] at hh
  simp only [mul_smul] at hh
  exact hh

theorem rod_lift (hr : D.rod = D.pt) : D.even := by
  by_contra hn
  have hh (i) (hi : i ∈ D.alive) (j) (hj : j ∈ D.alive) (y) :
      (D.norm i - D.norm j) *ᵥ y ∈ F₃ ∙ v :=
    by_contra (fun he => hn (D.lift (D.alive_band hi) (D.alive_band hj) he))
  have he : D.low ≤ F₃ ∙ b n := by
    intro X hX
    rw [← perp_perp (F₃ ∙ b n),mem_perp]
    intro Z hZ
    by_contra ht
    apply D.basis.2
    apply ((F₃ ∙ v).smul_mem_iff ht).mp
    rw [← D.on_w hX Z,hr,show X *ᵥ D.pt = 0 from hX.2,mulVec_zero,zero_add]
    exact D.common_sum (fun i hi j hj => hh i hi j hj _) (mem_perp'.mp hZ _ (mem_span_singleton_self _))
  exact Nat.not_succ_le_self _ (D.low_two.ge.trans ((finrank_mono he).trans (Twin.one _ _)))

theorem rod_quiet (hr : D.rod = D.pt) (hY : D.within Y) (hX : X ∈ D.low) :
    trace (X*Y) = 0 := by
  have hh := D.front_low hY hX D.in_w
  rw [show a k *ᵥ w = D.pt from hr,show X *ᵥ D.pt = 0 from hX.2,mulVec_zero] at hh
  exact (smul_eq_zero_iff_left D.basis.ne).mp hh.symm

theorem rod_east (hr : D.rod = D.pt) (hY : D.within Y) (hy : y ∈ D.east) :
    D.gather Y *ᵥ y = 0 := by
  obtain ⟨X,hX,rfl⟩ := hy
  exact (D.on_v hX Y).trans (by rw [D.rod_quiet hr hY hX,zero_smul])

theorem rod_output (hr : D.rod = D.pt) (hi : i ∈ D.band) (hj : j ∈ D.band)
    {σ τ : I → F₃} (U : Unison a b c P s f m D.band σ τ)
    (hy : y ∈ D.east) : U.output i *ᵥ y = U.output j *ᵥ y := by
  have hh := D.rod_east hr (D.unison_within hi hj U) hy
  rw [D.unison_gather hi hj U,smul_mulVec,smul_eq_zero_iff_right
    (mul_ne_zero (U.left hj) (D.pace_ne hj.1.1)),Unison.gap,sub_mulVec] at hh
  exact sub_eq_zero.mp hh

theorem rod_mean (hr : D.rod = D.pt) (hi : i ∈ D.band) (hj : j ∈ D.band)
    (hy : y ∈ D.east) : D.ink i *ᵥ y ∈ F₃ ∙ (D.ink j *ᵥ y) := by
  obtain ⟨σ,τ,U⟩ := D.unison D.one
  have hh := D.rod_output hr hi hj U hy
  rw [D.first_ink_norm hi U,D.first_ink_norm hj U,smul_mulVec,smul_mulVec] at hh
  apply ((F₃ ∙ _).smul_mem_iff (U.right hi)).mp
  rw [hh]
  exact smul_mem _ _ (mem_span_singleton_self _)

theorem rod_not_small (hr : D.rod = D.pt) : ¬ D.band.ncard ≤ 2 := by
  intro ht
  obtain ⟨i,hi,j,hj,hji⟩ := D.same_band (D.rod_lift hr) ht
  obtain ⟨σ,τ,U⟩ := D.unison D.one
  have hh (l) (hl : l ∈ D.band) : U.output l *ᵥ b j *ᵥ U.input l *ᵥ w ∈ F₃ ∙ v := by
    have hl' : a l *ᵥ w ∈ D.source m := by
      have hh := D.pace_shift (D.sub hl) D.in_w
      rw [show a k *ᵥ w = D.pt from hr] at hh
      exact (Submodule.sub_mem_iff_left _ (smul_mem _ _ (D.point D.hm.1.1).1)).mp hh
    obtain ⟨t,ht'⟩ := mem_span_singleton.mp ((D.generated D.hm.1).le hl')
    rw [D.first_ink_norm hl U,Unison.input,smul_mulVec,smul_mulVec,← ht',
      mulVec_smul,mulVec_smul,mulVec_smul,mulVec_smul]
    exact smul_mem _ _ (smul_mem _ _ (smul_mem _ _
      (D.first_line (D.rod_lift hr) ht hl (mem_hull b hj.1.1))))
  have hu := sub_mem (hh j hj) (hh i hi)
  rw [U.sound hj hi D.in_w (mem_hull b hj.1.1)] at hu
  exact D.basis.2 (((F₃ ∙ v).smul_mem_iff (U.loud hj hi hji)).mp hu)

theorem rod_value (hr : D.rod = D.pt) (hj : j ∈ D.band)
    (hY : D.within Y) (hX : X ∈ D.host) (hp : X *ᵥ D.pt ∈ D.east)
    (hy : y ∈ P) (hu : X *ᵥ a k *ᵥ y ∈ D.east) :
    trace (X*Y) • y ∈ F₃ ∙ (D.ink j *ᵥ X *ᵥ D.pt) := by
  rw [← D.adjusted_all hX hy Y]
  have hh := D.rod_east hr hY hu
  rw [D.gather_ink D.toHinge] at hh
  rw [← sub_zero (∑ i ∈ D.regular.toFinset, trace (b i*Y) • D.ink i *ᵥ X *ᵥ a i *ᵥ y),
    ← hh,← sum_sub_distrib]
  refine sum_mem fun i hi => ?_
  rw [← smul_sub]
  by_cases ht : trace (b i*Y) = 0
  · rw [ht,zero_smul];exact zero_mem _
  have hf := hY _ (Set.mem_toFinset.mp hi) ht
  by_cases hg : i ∈ D.band
  · obtain ⟨r,hu⟩ := mem_span_singleton.mp
      ((D.generated D.hm.1).le (D.pace_shift hf hy))
    rw [← mulVec_smul,← mulVec_smul,← mulVec_sub,← mulVec_sub,← hu,mulVec_smul,mulVec_smul]
    exact smul_mem _ _ (smul_mem _ _ (D.rod_mean hr hg hj hp))
  have hl : i ∈ D.mixed := ⟨hf,hf.1,fun h => hg ⟨hf.1,h⟩⟩
  rw [D.pace_turn hl hy,mulVec_smul,mulVec_smul,sub_self,smul_zero]
  exact zero_mem _

theorem rod_side (hr : D.rod = D.pt) (hX : X ∈ D.host) (hp : X *ᵥ D.pt ∈ D.east) :
    X ∈ hull b D.toPalette.flip.band := by
  rw [← perp_perp (hull _ _),mem_perp]
  intro Z hZ
  by_contra ht
  have hh : D.within Z := fun _ hi hu =>
    ⟨D.ridge_all hi,fun he => hu (mem_perp_hull.mp hZ _ ⟨D.ridge_all hi,he⟩)⟩
  obtain ⟨j,hj⟩ := D.one
  have he := ((F₃ ∙ _).smul_mem_iff ht).mp
    (D.rod_value hr hj hh hX hp D.in_v (D.rod_lift hr _ hX))
  have hf := ((F₃ ∙ _).smul_mem_iff ht).mp
    (D.rod_value hr hj hh hX hp D.in_w (show X *ᵥ D.rod ∈ D.east from hr.symm ▸ hp))
  exact D.basis.2 (((span_singleton_le_iff_mem _ _).mpr (Twin.other_eq D.vne he)) hf)

theorem pt_dim : finrank F₃ (D.level D.pt) = 2 := by
  have he := dim_map (BasisCase.pick D.pt) D.host
  change finrank F₃ (D.level D.pt) + finrank F₃ D.low = _ at he
  rw [D.low_two,D.host_dim] at he
  omega

theorem rod_end (hr : D.rod = D.pt) : False := by
  have hh : D.low ≤ hull b D.toPalette.flip.band := by
    intro X hX
    exact D.rod_side hr hX.1 (by rw [show X *ᵥ D.pt = 0 from hX.2];exact zero_mem _)
  have he := Submodule.finrank_sup_add_finrank_inf_eq (D.level D.pt) D.east
  rw [D.pt_dim,D.east_two] at he
  have hu := (D.level D.pt ⊔ D.east : Lines F₃).finrank_le
  rw [dimV] at hu
  obtain ⟨y,⟨⟨X,hX,hx⟩,hy⟩,hy'⟩ := nonzero_of_dim (A := D.level D.pt ⊓ D.east) (by omega)
  change X *ᵥ D.pt = y at hx
  have hl := finrank_lt_finrank_of_lt (lt_of_le_not_ge hh (fun h => hy' (hx.symm.trans
    (show X *ᵥ D.pt = 0 from (h (D.rod_side hr hX (hx.symm ▸ hy))).2))))
  have ht := hl.trans_le (width_le _ _)
  rw [D.low_two] at ht
  have ha := D.rod_not_small hr
  have hs : D.toPalette.flip.band ⊆ D.regular \ (insert k D.band) := by
    intro i hi
    refine ⟨hi.1.1,fun h => ?_⟩
    exact h.elim (fun h => D.hk.1.2 (h ▸ hi.2)) (fun h => (D.sub h).2 hi.2)
  have := ht.trans_le (Set.ncard_mono hs)
  have hb := Set.ncard_sdiff_add_ncard_of_subset (show insert k D.band ⊆ D.regular from
    Set.insert_subset D.hk.1.1.1 (fun _ hi => hi.1.1))
  rw [Set.ncard_insert_of_notMem (show k ∉ D.band from fun h => D.hk.2.2 h.2),D.six] at hb
  omega

section

variable (hp : D.pointed) (hi : i ∈ D.alive) (hj : j ∈ D.alive)
    {σ τ : I → F₃} (U : Unison a b c P s f n D.toPalette.flip.band σ τ)
include hp hi hj U

theorem echo_input (hy : y ∈ P) : U.input i *ᵥ y = U.input j *ᵥ y := by
  obtain ⟨r,t,rfl⟩ := D.basis.expand D.plane D.in_v D.in_w hy
  have hi' := D.alive_band hi
  have hj' := D.alive_band hj
  have hv : U.input i *ᵥ v = U.input j *ᵥ v := by
    rw [Unison.input,Unison.input,smul_mulVec,smul_mulVec,D.same (D.toPalette.flip.sub hi'),
      D.same (D.toPalette.flip.sub hj'),← mul_smul,← mul_smul,D.same_pace hi' hj' U]
  have hw : U.input i *ᵥ w = U.input j *ᵥ w := by
    rw [Unison.input,Unison.input,smul_mulVec,smul_mulVec,D.fall_band hi',D.fall_band hj',
      smul_add,smul_add,← mul_smul,← mul_smul,← mul_smul,← mul_smul,
      D.same_pace hi' hj' U,D.equal_fall hp hi hj U]
  rw [mulVec_add,mulVec_add,mulVec_smul,mulVec_smul,mulVec_smul,mulVec_smul,hv,hw]

theorem echo_value (hX : X ∈ D.host) (hy : y ∈ P) :
    (D.norm i - D.norm j) *ᵥ X *ᵥ U.input i *ᵥ y = U.delta i j X • y := by
  have hi' := D.alive_band hi
  have hj' := D.alive_band hj
  have he := U.sound hi' hj' hy hX
  rw [← D.echo_input hp hi hj U hy,D.norm_eq hi' U,D.norm_eq hj' U,← sub_mulVec] at he
  exact he

theorem echo_covers (hij : i ≠ j) : P ≤ (D.norm i - D.norm j).mulVecLin.range := by
  have hh := U.loud (D.alive_band hi) (D.alive_band hj) hij
  intro u hu
  exact ⟨(U.delta i j (b i))⁻¹ • b i *ᵥ U.input i *ᵥ u,by
    rw [mulVecLin_apply,mulVec_smul,D.echo_value hp hi hj U (mem_hull b hi.1) hu,
      inv_smul_smul₀ hh]⟩

theorem echo_even (hij : i ≠ j) : D.even := by
  obtain ⟨y,hy⟩ := D.echo_covers hp hi hj U hij D.in_w
  exact D.lift (y := y) (D.alive_band hi) (D.alive_band hj)
    (fun h => D.basis.2 (hy ▸ h))

theorem echo_signal (hij : i ≠ j) : ∃ X ∈ D.low, U.delta i j X ≠ 0 := by
  by_contra! h
  have hh : D.east ≤ (D.norm i - D.norm j).mulVecLin.ker := by
    rintro _ ⟨X,hX,rfl⟩
    exact (D.pure_zero (D.alive_band hi) (D.alive_band hj) U hX.1).mp (h _ hX)
  exact Nat.not_succ_le_self _ (D.east_two.ge.trans ((finrank_mono hh).trans
    (D.ker_small (D.echo_covers hp hi hj U hij))))

theorem echo_out (hij : i ≠ j) : D.pt ∉ D.source i := by
  obtain ⟨X,hX,hx⟩ := D.echo_signal hp hi hj U hij
  rw [← U.image (D.alive_band hi)]
  rintro ⟨y,hy,hu⟩
  have he := D.echo_value hp hi hj U hX.1 hy
  rw [← mulVecLin_apply (U.input i),hu,show X *ᵥ D.pt = 0 from hX.2,mulVec_zero] at he
  rw [(smul_eq_zero_iff_right hx).mp he.symm,map_zero] at hu
  exact (D.point D.hm.1.1).2 hu.symm

theorem echo_target (hij : i ≠ j) (hX : X ∈ D.high) (hy : y ∈ D.source i) :
    X *ᵥ y ∈ F₃ ∙ D.aim := by
  have hl : D.aim ∈ (D.norm i - D.norm j).mulVecLin.ker := by
    change (D.norm i - D.norm j) *ᵥ D.aim = 0
    rw [sub_mulVec,D.equal_aim hp hi hj,sub_self]
  apply Twin.line_of_mem (D.ker_small (D.echo_covers hp hi hj U hij)) hl D.aim_ne
  rw [← U.image (D.alive_band hi)] at hy
  obtain ⟨u,hu,rfl⟩ := hy
  have hz : U.delta i j X = 0 := (D.pure_zero (D.alive_band hi) (D.alive_band hj) U hX.1).mpr
    (by rw [show X *ᵥ D.zed = 0 from hX.2,mulVec_zero])
  exact (D.echo_value hp hi hj U hX.1 hu).trans (by rw [hz,zero_smul])

theorem echo_pin (hij : i ≠ j) (hX : X ∈ D.high) (he : X *ᵥ D.pt = D.aim) (y : V F₃) :
    X *ᵥ y ∈ D.east := by
  obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp (show y ∈ D.source i ⊔ D.source m from
    (D.fill hi.1 (D.echo_out hp hi hj U hij)).ge Submodule.mem_top)
  have he' : D.aim ∈ D.east := ⟨_,D.tip_low.1,rfl⟩
  obtain ⟨r,hr⟩ := mem_span_singleton.mp ((D.generated D.hm.1).le hw)
  rw [mulVec_add,← hr,mulVec_smul,show X *ᵥ D.lead m = D.aim from he]
  exact add_mem (((span_singleton_le_iff_mem _ _).mpr he')
    (D.echo_target hp hi hj U hij hX hz)) (smul_mem _ _ he')

theorem echo_off (hij : i ≠ j) : D.aim ∉ D.level D.pt := by
  rintro ⟨X,hX,he⟩
  have huv := D.echo_even hp hi hj U hij
  obtain ⟨A,hA,B,hB,rfl⟩ := Submodule.mem_sup.mp ((D.joined huv).le hX)
  change (A + B) *ᵥ D.pt = D.aim at he
  rw [add_mulVec,show B *ᵥ D.pt = 0 from hB.2,add_zero] at he
  have hl := D.echo_pin hp hi hj U hij hA he
  have ht : A ∈ F₃ ∙ b n := by
    rw [← perp_perp (F₃ ∙ b n),mem_perp]
    intro Z hZ
    by_contra ht
    apply D.basis.2
    apply ((F₃ ∙ v).smul_mem_iff ht).mp
    have hh := D.jump_sum_line huv (D.pointed_small hp) hA Z
    exact (Submodule.sub_mem_iff_left _ (D.gather_east (hl _) _)).mp
      ((Submodule.sub_mem_iff_left _ (D.east_on_sum (hl _) (mem_perp'.mp hZ _
        (mem_span_singleton_self _)))).mp hh)
  have ha : A ∈ D.low := (span_singleton_le_iff_mem _ _).mpr D.tip_low.1 ht
  exact D.aim_ne (he.symm.trans ha.2)

end

theorem gap_target (he : D.even) (ht : D.band.ncard ≤ 2) (ha : D.aim ∉ D.level D.pt)
    (hi : i ∈ D.band) (hj : j ∈ D.band) {σ τ : I → F₃}
    (U : Unison a b c P s f m D.band σ τ) (y : V F₃) :
    U.gap i j *ᵥ y ∈ F₃ ∙ v := by
  have hh : D.level D.pt ⊔ F₃ ∙ D.aim = ⊤ := by
    have hu := finrank_lt_finrank_of_lt (show D.level D.pt < D.level D.pt ⊔ F₃ ∙ D.aim from
      lt_of_le_not_ge le_sup_left (fun h => ha (h (mem_sup_right (mem_span_singleton_self _)))))
    rw [D.pt_dim] at hu
    exact eq_top_of_finrank_eq (Nat.le_antisymm (Submodule.finrank_le _) (by rw [dimV];exact hu))
  have hz : U.gap i j *ᵥ D.aim = 0 := by
    have hu := D.on_v D.tip_low.1 (U.test i j)
    rw [D.front_zero (D.unison_within hi hj U),zero_smul,D.unison_gather hi hj U,
      smul_mulVec] at hu
    exact (smul_eq_zero_iff_right (mul_ne_zero (U.left hj) (D.pace_ne hj.1.1))).mp hu
  obtain ⟨_,⟨X,hX,rfl⟩,_,hr,rfl⟩ := Submodule.mem_sup.mp (hh.ge (Submodule.mem_top (x := y)))
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hr
  rw [mulVec_add,mulVec_smul,hz,smul_zero,add_zero,Unison.gap,sub_mulVec,D.first_ink_norm hi U,
    D.first_ink_norm hj U,smul_mulVec,smul_mulVec]
  exact sub_mem (smul_mem _ _ (D.first_line he ht hi hX)) (smul_mem _ _ (D.first_line he ht hj hX))

theorem echo_end (hp : D.pointed) : False := by
  obtain ⟨l,hl,o,ho,h⟩ := D.two_alive
  obtain ⟨σ,τ,E⟩ := D.toPalette.flip.unison D.other
  have he := D.echo_even hp ho hl E h
  have ha := D.echo_off hp ho hl E h
  have ht := D.pointed_small hp
  obtain ⟨i,hi,j,hj,hji⟩ := D.same_band he ht
  obtain ⟨σ',τ',U⟩ := D.unison D.one
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (U.shift hj hi D.in_w)
  have hh : U.output j *ᵥ b j *ᵥ (U.input j *ᵥ w - U.input i *ᵥ w) ∈ F₃ ∙ v := by
    rw [← hr,mulVec_smul,mulVec_smul,D.first_ink_norm hj U,smul_mulVec]
    exact smul_mem _ _ (smul_mem _ _ (D.first_line he ht hj (mem_hull b hj.1.1)))
  have hu := add_mem hh (D.gap_target he ht ha hj hi U (b j *ᵥ U.input i *ᵥ w))
  rw [Unison.gap,mulVec_sub,mulVec_sub,sub_mulVec (U.output j) (U.output i),
    sub_add_sub_cancel,U.sound hj hi D.in_w (mem_hull b hj.1.1)] at hu
  exact D.basis.2 (((F₃ ∙ v).smul_mem_iff (U.loud hj hi hji)).mp hu)

end Orphan

end

namespace SplitSix

variable (D : SplitSix a b c P s f m n)
include D

theorem solo_both (hn : ¬ D.mark n) (ha : D.palette.band.Nonempty)
    (hb : D.palette.flip.band.Nonempty) : False := by
  obtain ⟨k,hk⟩ := D.palette.turns D.mixed
  have hh := D.palette.apical ha hb (D.outside hb) hk
  obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp
    (show ¬ (D.source k : Set (V F₃)) ⊆ D.deck from hh)
  obtain ⟨v₀,hv₀,rfl⟩ := hz
  change (a k).mulVecLin v₀ ∉ D.deck at hz'
  rw [← normal_normal D.deck,normal_mem] at hz'
  push Not at hz'
  obtain ⟨x,hx,hx'⟩ := hz'
  rw [mulVecLin_apply,dotProduct_comm] at hx'
  let u := (x ⬝ᵥ a k *ᵥ v₀)⁻¹ • x
  have E : Arch a b c P s f m n k u v₀ 0 :=
    ⟨D.palette,ha,hb,hk,hv₀,by dsimp only [u];rw [smul_dotProduct,smul_eq_mul,inv_mul_cancel₀ hx'],
      normal_mem.mp (smul_mem _ _ hx),fun _ _ _ _ => by rw [mul_zero,trace_zero]⟩
  obtain ⟨v,hv,hv',hv''⟩ := D.zero_on D.hn.1
  obtain ⟨g,h,B⟩ := D.palette.hinge
  have F (w) (hw : w ∈ P) (hu : a n *ᵥ w ≠ 0) : Orphan a b c P s f m n k u v₀ v w g h :=
    ⟨E,B.hg,B.hg',B.hh,B.hh',D.hm,hn,hv,hv',hv'',hw,hu⟩
  obtain ⟨w,hw,he⟩ := (D.point D.hn.1.1).1
  have J := F w hw (fun h => (D.point D.hn.1.1).2 (he.symm.trans h))
  by_cases hp : D.peg ∈ D.source k
  · obtain ⟨w,hw,he⟩ := hp
    have hu : a n *ᵥ w ≠ 0 := by
      intro h
      have hh := dim_map (a n).mulVecLin P
      rw [D.plane,show finrank F₃ (P.map (a n).mulVecLin) = 1 from D.one_source D.hn.1] at hh
      obtain ⟨t,ht⟩ := mem_span_singleton.mp (Twin.line_of_mem
        (show finrank F₃ (P ⊓ (a n).mulVecLin.ker : Lines F₃) ≤ 1 from Nat.le_of_add_le_add_left hh.le)
        (show v ∈ P ⊓ (a n).mulVecLin.ker from ⟨hv,hv''⟩) hv'
        (show w ∈ P ⊓ (a n).mulVecLin.ker from ⟨hw,h⟩))
      apply J.zed_apart.2
      apply Twin.other_eq (D.point D.hm.1.1.1).2
      rw [← show a k *ᵥ w = D.lead m from he,← ht,mulVec_smul]
      exact smul_mem _ _ (mem_span_singleton_self _)
    exact (F w hw hu).rod_end he
  exact J.echo_end (J.pointed_off hp)

theorem not_both (ha : D.palette.band.Nonempty) (hb : D.palette.flip.band.Nonempty) : False := by
  by_cases hn : D.mark n
  · exact DoubleSix.not_both ⟨D,hn⟩ ha hb
  exact D.solo_both hn ha hb

end SplitSix

namespace Hinge

variable (D : Hinge a b c P s f m n g h)
include D

theorem dyad_spare (hi : i ∈ D.spare) (hX : dy y x ∈ D.host) (hv : v ∈ P) :
    D.ink i *ᵥ dy y x *ᵥ a i *ᵥ v = 0 := by
  obtain ⟨Z,hZ,hz⟩ := D.toFiveLeaves.solo hi
  have hh (u) (hu : u ∈ P) :
      trace (b i*Z) • D.ink i *ᵥ dy y x *ᵥ a i *ᵥ u = trace (dy y x*Z) • u := by
    have he := D.adjusted_all hX hu Z
    rw [sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi.1)
      (fun j hj hji => by rw [hz _ (Set.mem_toFinset.mp hj) hji,zero_smul])] at he
    exact he
  have he : trace (dy y x*Z) = 0 := by
    by_contra ht
    have hu : P ≤ F₃ ∙ (D.ink i *ᵥ y) := by
      intro u hu
      apply ((F₃ ∙ _).smul_mem_iff ht).mp
      rw [← hh _ hu,dy_project,mulVec_smul]
      exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _))
    exact Nat.not_succ_le_self _ (D.plane.ge.trans ((finrank_mono hu).trans (Twin.one _ _)))
  exact (smul_eq_zero_iff_right hZ).mp ((hh _ hv).trans (by rw [he,zero_smul]))

theorem dyad_sum (hX : dy y x ∈ D.host) (hv : v ∈ P) (Y : M F₃) :
    (∑ i ∈ D.ridge.toFinset, trace (b i*Y) • D.ink i *ᵥ dy y x *ᵥ a i *ᵥ v) =
      trace (dy y x*Y) • v := by
  rw [← D.adjusted_all hX hv Y]
  refine sum_subset (fun _ hi => Set.mem_toFinset.mpr (Set.mem_toFinset.mp hi).1) ?_
  intro i hi hh
  have hl := Set.mem_toFinset.mp hi
  rw [D.dyad_spare ⟨hl,fun hm => hh (Set.mem_toFinset.mpr ⟨hl,hm⟩)⟩ hX hv,smul_zero]

theorem dyad_read (hX : dy y x ∈ D.host) (hv : v ∈ P) (Y : M F₃) (q : V F₃) :
    (∑ i ∈ D.ridge.toFinset, (trace (b i*Y) * (q ⬝ᵥ D.ink i *ᵥ y)) • (x ⬝ᵥ a i *ᵥ v)) =
      trace (dy y x*Y) * (q ⬝ᵥ v) := by
  have hh := congrArg (q ⬝ᵥ ·) (D.dyad_sum hX hv Y)
  simp only [dotProduct_sum,dotProduct_smul,dy_project,mulVec_smul,smul_eq_mul] at hh
  rw [← hh]
  exact sum_congr rfl fun _ _ => by rw [smul_eq_mul,mul_assoc,mul_comm (q ⬝ᵥ _)]

end Hinge

namespace Sextet

variable (D : Sextet a b c P s f)
include D

abbrev form (_D : Sextet a b c P s f) (v w : V F₃) (i : I) := (a i *ᵥ v, a i *ᵥ w)

abbrev reads (D : Sextet a b c P s f) (v w : V F₃) :=
  Submodule.span F₃ (D.form v w '' D.ridge)

theorem read_member (hi : i ∈ D.ridge) (v w : V F₃) : D.form v w i ∈ D.reads v w :=
  subset_span ⟨_,hi,rfl⟩

abbrev columnTest (_D : Sextet a b c P s f) (x z : V F₃) :
    (V F₃ × V F₃) →ₗ[F₃] (F₃ × F₃) × (F₃ × F₃) :=
  ⟨⟨fun y => ((x ⬝ᵥ y.1,x ⬝ᵥ y.2),(z ⬝ᵥ y.1,z ⬝ᵥ y.2)),fun u v => by
    simp [dotProduct_add]⟩,fun d u => by simp [dotProduct_smul]⟩

omit D in
theorem dyad_weight (hy : y ≠ 0) (ha : z ∉ F₃ ∙ x) :
    ∃ Y, trace (dy y x * Y) = 0 ∧ trace (dy y z * Y) = 1 := by
  have hh : dy y z ∉ F₃ ∙ dy y x := by
    intro ht
    have hu : dy y z ∈ byRows (F₃ ∙ x) :=
      (span_singleton_le_iff_mem _ _).mpr (dy_rows (mem_span_singleton_self x) y) ht
    exact ha ((dy_rows_iff hy).mp hu)
  obtain ⟨Z,hZ,hz⟩ := separator hh
  exact ⟨(trace (dy y z*Z))⁻¹ • Z,by
    rw [Matrix.mul_smul,trace_smul,mem_perp'.mp hZ _ (mem_span_singleton_self _),smul_zero],by
    rw [Matrix.mul_smul,trace_smul,smul_eq_mul,inv_mul_cancel₀ hz]⟩

end Sextet

namespace Hinge

variable (D : Hinge a b c P s f m n g h)
include D

theorem dyad_form (hx : dy y x ∈ D.host) (hz : dy y z ∈ D.host)
    (hv : v ∈ P) (hw : w ∈ P) (Y : M F₃) (q : V F₃) :
    ((trace (dy y x*Y) * (q ⬝ᵥ v), trace (dy y x*Y) * (q ⬝ᵥ w)),
      (trace (dy y z*Y) * (q ⬝ᵥ v), trace (dy y z*Y) * (q ⬝ᵥ w))) ∈
      (D.reads v w).map (D.columnTest x z) := by
  let d (i : I) := trace (b i*Y) * (q ⬝ᵥ D.ink i *ᵥ y)
  refine ⟨∑ i ∈ D.ridge.toFinset, d i • D.form v w i,
    sum_mem (fun i hi => smul_mem _ _ (D.read_member (Set.mem_toFinset.mp hi) v w)),?_⟩
  rw [map_sum]
  simp only [map_smul]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · simp only [Prod.fst_sum,Prod.smul_fst]
    exact D.dyad_read hx hv Y q
  · simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd]
    exact D.dyad_read hx hw Y q
  · simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd]
    exact D.dyad_read hz hv Y q
  · simp only [Prod.snd_sum,Prod.smul_snd]
    exact D.dyad_read hz hw Y q

omit D in
theorem dual_at (ha : Apart F₃ v w) (r t : F₃) : ∃ q, q ⬝ᵥ v = r ∧ q ⬝ᵥ w = t := by
  obtain ⟨x,hx,hx'⟩ := Sextet.dual ha.2
  obtain ⟨z,hz,hz'⟩ := Sextet.dual ha.symm.2
  refine ⟨(r / (v ⬝ᵥ z)) • z + (t / (w ⬝ᵥ x)) • x,?_,?_⟩
  · rw [dotProduct_comm,dotProduct_add,dotProduct_smul,dotProduct_smul,hx,smul_zero,
      add_zero,smul_eq_mul,div_mul_cancel₀ _ hz']
  rw [dotProduct_comm,dotProduct_add,dotProduct_smul,hz,smul_zero,zero_add,
    dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ hx']

theorem dyad_min (hx : dy y x ∈ D.host) (hz : dy y z ∈ D.host)
    (hy : y ≠ 0) (ha : Apart F₃ x z) (hv : v ∈ P) (hw : w ∈ P) (hb : Apart F₃ v w) :
    4 ≤ finrank F₃ (D.reads v w) := by
  obtain ⟨Y,hY,hY'⟩ := Sextet.dyad_weight hy ha.2
  obtain ⟨Z,hZ,hZ'⟩ := Sextet.dyad_weight hy ha.symm.2
  have he : (D.reads v w).map (D.columnTest x z) = ⊤ := by
    refine eq_top_iff.mpr ?_
    rintro ⟨⟨r,t⟩,s,u⟩ _
    obtain ⟨q,hq,hq'⟩ := dual_at hb r t
    obtain ⟨p,hp,hp'⟩ := dual_at hb s u
    have hh := add_mem (D.dyad_form hx hz hv hw Z q) (D.dyad_form hx hz hv hw Y p)
    simpa only [hY,hY',hZ,hZ',hq,hq',hp,hp',one_mul,zero_mul,Prod.mk_add_mk,
      add_zero,zero_add] using hh
  have hh := Submodule.finrank_map_le (D.columnTest x z) (D.reads v w)
  rw [he,finrank_top,finrank_prod,finrank_prod,finrank_self] at hh
  exact hh

theorem dyad_seen (hx : dy y x ∈ D.host) (hy : y ≠ 0) (hx' : x ≠ 0)
    (hv : v ∈ P) (hv' : v ≠ 0) : ∃ i ∈ D.ridge, x ⬝ᵥ a i *ᵥ v ≠ 0 := by
  by_contra! h
  have he : dy y x ∈ perp (perp (⊥ : Family F₃)) := by
    rw [mem_perp]
    intro Z _
    apply (smul_eq_zero_iff_left hv').mp
    rw [← D.dyad_sum hx hv]
    exact sum_eq_zero fun i hi => by
      rw [dy_project,h _ (Set.mem_toFinset.mp hi),zero_smul,mulVec_zero,smul_zero]
  rw [perp_perp,Submodule.mem_bot] at he
  exact dy_ne hy hx' he

theorem tones (hi : i ∈ s) : D.label i = D.first i • D.label m + D.last i • D.label n := by
  obtain ⟨r,t,he⟩ := D.apart.expand (D.full_flag D.hf) (D.tag_space D.hm.1.1)
    (D.tag_space D.hn.1.1) (D.tag_space hi)
  simp only [first,last,he,add_dotProduct,smul_dotProduct,D.hg,D.hg',D.hh,D.hh',
    smul_eq_mul,mul_one,mul_zero,zero_add,add_zero]

theorem fronted (hi : i ∈ D.ridge) : i ∈ D.front ↔ D.first i ≠ 0 := by
  refine ⟨fun h he => h.2 ?_,fun h => ⟨hi,fun hh => h (D.mute ⟨hi,hh⟩ D.hg')⟩⟩
  have hh := D.tones hi.1.1
  rw [he,zero_smul,zero_add] at hh
  exact mem_span_singleton.mpr ⟨_,hh.symm⟩

theorem absent_first (hi : i ∈ D.ridge) : i ∈ D.flip.band ↔ D.first i = 0 := by
  refine ⟨fun hh => D.mute hh D.hg',fun h => ⟨hi,?_⟩⟩
  by_contra he
  exact (D.fronted hi).mp ⟨hi,he⟩ h

theorem pulse_mate (hi : i ∈ D.ridge) :
    ∃ k ∈ D.regular, Apart F₃ (D.pulse i) (D.pulse k) := by
  by_contra! h
  have he : D.fabric ≤ F₃ ∙ D.pulse i := by
    rintro _ ⟨r,rfl⟩
    rw [Sextet.weave,Fintype.linearCombination_apply]
    apply sum_mem
    intro k _
    exact smul_mem _ _ (by_contra fun hh => h k k.property ⟨D.live hi,hh⟩)
  exact Nat.not_succ_le_self _ (D.fabric_dim.ge.trans ((finrank_mono he).trans (Twin.one _ _)))

theorem second (hv : v ≠ 0) : ∃ w ∈ P, Apart F₃ v w := by
  by_contra! h
  have he : P ≤ F₃ ∙ v := fun w hw => by_contra fun hh => h _ hw ⟨hv,hh⟩
  exact Nat.not_succ_le_self _ (D.plane.ge.trans ((finrank_mono he).trans (Twin.one _ _)))

end Hinge

structure Wash (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m n : I) (g h v₀ : V F₃) : Prop extends Hinge a b c P s f m n g h where
  blank : ¬ toHinge.toPalette.band.Nonempty
  hv : v₀ ∈ P
  hv' : v₀ ≠ 0
  zero : ∀ i ∈ toHinge.toPalette.toSextet.toFiveLeaves.painted,
    toHinge.toPalette.toSextet.toFiveLeaves.source i =
    toHinge.toPalette.toSextet.toFiveLeaves.source n → a i *ᵥ v₀ = 0

section

variable {v₀ : V F₃}

namespace Wash

variable (D : Wash a b c P s f m n g h v₀)
include D

theorem past (hi : i ∈ D.ridge) : D.last i ≠ 0 :=
  fun h => D.blank ⟨i,(D.flip.absent_first hi).mpr h⟩

theorem steady (hi : i ∈ D.regular) (hk : k ∈ D.regular) (hl : l ∈ D.regular)
    {r t : F₃} (he : D.pulse l = r • D.pulse i + t • D.pulse k) :
    D.last l • a l *ᵥ v₀ - r • D.last i • a i *ᵥ v₀ - t • D.last k • a k *ᵥ v₀ = 0 := by
  obtain ⟨Y,hY⟩ := D.pulse_surprise D.fabric_dim hi hk hl he
  have hh := D.on_shade D.hn D.hm D.axes.symm D.hh' D.hv D.zero Y
  rw [D.three_vanish hi hk hl hY] at hh
  exact hh

theorem low (hw : w ∈ P) : finrank F₃ (D.reads v₀ w) ≤ 3 := by
  obtain ⟨i,hi⟩ := D.front_exists
  obtain ⟨k,hk,hik⟩ := D.pulse_mate hi.1
  let A := F₃ ∙ D.form v₀ w i
  let B := F₃ ∙ D.form v₀ w k
  let C := F₃ ∙ ((0,D.lead n) : V F₃ × V F₃)
  have he : D.reads v₀ w ≤ A ⊔ B ⊔ C := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l,hl,rfl⟩
    obtain ⟨r,t,he⟩ := D.key hi.1.1 hk hik hl.1
    have hh := D.toPalette.flip.piece he D.hh' hw
    rw [D.generated D.hn.1] at hh
    obtain ⟨d,hd⟩ := mem_span_singleton.mp hh
    have ht : D.last l • D.form v₀ w l - r • D.last i • D.form v₀ w i -
        t • D.last k • D.form v₀ w k = d • ((0,D.lead n) : V F₃ × V F₃) := by
      refine Prod.ext ?_ hd.symm
      simp only [Sextet.form,Prod.smul_fst,Prod.fst_sub,smul_zero,D.steady hi.1.1 hk hl.1 he]
    apply ((A ⊔ B ⊔ C).smul_mem_iff (D.past hl)).mp
    rw [sub_eq_iff_eq_add,sub_eq_iff_eq_add] at ht
    rw [ht]
    exact add_mem (add_mem (mem_sup_right (smul_mem _ _ (mem_span_singleton_self _)))
      (mem_sup_left (mem_sup_right (smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _))))))
      (mem_sup_left (mem_sup_left (smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _)))))
  refine (finrank_mono he).trans ?_
  have h₁ : finrank F₃ A ≤ 1 := Twin.one _ _
  have h₂ : finrank F₃ B ≤ 1 := Twin.one _ _
  have h₃ : finrank F₃ C ≤ 1 := Twin.one _ _
  refine le_trans (Nat.le.intro (finrank_sup_add_finrank_inf_eq (A ⊔ B) C)) ?_
  exact Nat.add_le_add (le_trans (Nat.le.intro (finrank_sup_add_finrank_inf_eq A B))
    (Nat.add_le_add h₁ h₂)) h₃

theorem no_pair (hx : dy y x ∈ D.host) (hz : dy y z ∈ D.host)
    (hy : y ≠ 0) (ha : Apart F₃ x z) : False := by
  obtain ⟨w,hw,hb⟩ := D.second D.hv'
  exact Nat.not_succ_le_self _ ((D.dyad_min hx hz hy ha D.hv hw hb).trans (D.low hw))

end Wash

end

structure Echo (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (i j : I) (B Y : M F₃) : Prop extends Sextet a b c P s f where
  hi : i ∈ toSextet.toFiveLeaves.ridge
  same : toSextet.toFiveLeaves.source j = toSextet.toFiveLeaves.source i
  cols : B ∈ byCols P
  one : trace (b i*Y) = 1
  quiet : ∀ y, ∀ v ∈ P, (∑ l ∈ toSextet.toFiveLeaves.regular.toFinset, trace (b l*Y) •
    (toSextet.label l ⬝ᵥ y) • a l *ᵥ v) = 0
  respond : ∀ X, ∀ ⦃v⦄, v ∈ P → (∑ l ∈ toSextet.toFiveLeaves.regular.toFinset,
    trace (b l*Y) • c l *ᵥ X *ᵥ a l *ᵥ v) = B *ᵥ X *ᵥ a i *ᵥ v
  sound : ∀ ⦃X⦄, X ∈ toSextet.host → ∀ ⦃v⦄, v ∈ P → B *ᵥ X *ᵥ a i *ᵥ v = trace (X * Y) • v

section

variable {B : M F₃}

namespace Echo

variable (D : Echo a b c P s f i j B Y)
include D

theorem spoke (G : DoubleSix a b c P s f m n) (hf : G.classAt n ⊆ G.painted) :
    ∃ Z, Spoke a b c P s f m n i B Z := by
  obtain ⟨y,hy,hy'⟩ := Sextet.dual G.cross
  obtain ⟨Z,hZ,hz⟩ := G.palette.blank_purge G.hn' hy hy' (Y := Y) (D.quiet y)
  refine ⟨Z,G,D.hi.1,D.cols,fun z w hw v hv => ?_⟩
  rw [← G.leave (Y := Z) (fun _ hl => hz _ hl (hf hl)) hw hv]
  congr 1
  rw [← mulVec_smul,← dy_project z w,← D.respond (dy z w) hv]
  exact sum_congr rfl fun l hl => by rw [hZ _ (Set.mem_toFinset.mp hl)]

theorem full : P ≤ B.mulVecLin.range := by
  intro v hv
  refine ⟨b i *ᵥ a i *ᵥ v,?_⟩
  rw [mulVecLin_apply,D.sound (mem_hull b D.hi.1) hv,D.one,one_smul]

theorem rank : B.mulVecLin.range = P := le_antisymm (cPart_le.mpr D.cols) D.full

theorem kernel : finrank F₃ B.mulVecLin.ker = 1 := by
  have hh := B.mulVecLin.finrank_range_add_finrank_ker
  rw [D.rank,D.plane,dimV] at hh
  omega

theorem live : B ≠ 0 := by
  obtain ⟨x,hx,hx'⟩ := nonzero_of_dim (A := P) (by rw [D.plane];decide)
  obtain ⟨z,hz⟩ := D.full hx
  exact fun h => hx' (by rw [← hz,h,mulVecLin_apply,zero_mulVec])

end Echo

end

namespace Sextet

variable (D : Sextet a b c P s f)
include D

abbrev copies (D : Sextet a b c P s f) (i j : I) := D.label i ∈ F₃ ∙ D.label j ∧
  ∃ r : F₃, ∀ v ∈ P, a i *ᵥ v = r • a j *ᵥ v

theorem echo (hi : i ∈ D.ridge) (hj : j ∈ D.ridge) (hij : i ≠ j) (h : D.copies i j) :
    ∃ B Y, Echo a b c P s f i j B Y ∧
      ∀ l ∈ D.regular, l ≠ i → l ≠ j → trace (b l*Y) = 0 := by
  obtain ⟨hl,r,hr⟩ := h
  obtain ⟨t,ht⟩ := mem_span_singleton.mp hl
  have he (v) (hv : v ∈ P) : D.transit f i v = (r*t) • D.transit f j v := by
    change dy _ (D.label i) = (r*t) • dy _ (D.label j)
    rw [hr v hv,← ht,dy,smul_vecMulVec,vecMulVec_smul,mul_smul]
  have hp : D.pulse i = (r*t) • D.pulse j := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.smul_apply,D.pulse_eval,D.pulse_eval,← map_smul]
    exact congrArg D.network.mkQ (he _ v.property)
  obtain ⟨Y,hY⟩ := D.pulse_pair D.fabric_dim hi.1 hj.1 hp
  let B := c i - t • c j
  have hc : B ∈ byCols P := by
    rw [mem_cols]
    intro l
    apply (normal_normal P).le
    rw [D.hf,normal_mem]
    intro x hx
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp hx
    have hu : f ᵥ* B = 0 := by
      rw [show B = _ from rfl,vecMul_sub,vecMul_smul]
      exact sub_eq_zero.mpr ht.symm
    rw [dotProduct_smul,dotProduct_comm,show f ⬝ᵥ Bᵀ l = 0 from congrFun hu l,smul_zero]
  have hs : D.source j = D.source i := by
    symm
    refine Submodule.eq_of_le_of_finrank_le ?_ (by rw [D.source_dim hi.1,D.source_dim hj.1])
    rintro _ ⟨v,hv,rfl⟩
    rw [mulVecLin_apply,hr v hv]
    exact (D.source j).smul_mem _ ⟨_,hv,rfl⟩
  have hu {E : Type} [AddCommGroup E] [Module F₃ E] (T : I → E) :
      ∑ l ∈ D.regular.toFinset, trace (b l*Y) • T l = T i - (r*t) • T j := by
    rw [sum_congr rfl (fun l hl => congrArg (· • T l) (hY _ (Set.mem_toFinset.mp hl)))]
    simp only [sub_smul,sum_sub_distrib,ite_smul,one_smul,zero_smul,sum_ite_eq',
      Set.mem_toFinset,hi.1,hj.1,ite_true]
  have ha (X : M F₃) (v) (hv : v ∈ P) : (∑ l ∈ D.regular.toFinset,
      trace (b l*Y) • c l *ᵥ X *ᵥ a l *ᵥ v) = B *ᵥ X *ᵥ a i *ᵥ v := by
    rw [hu,show B = _ from rfl,sub_mulVec,smul_mulVec,hr _ hv,mulVec_smul,
      mulVec_smul,mulVec_smul,mul_smul,smul_comm r t]
  have hz (l) (hl : l ∈ D.regular) (hli : l ≠ i) (hlj : l ≠ j) : trace (b l*Y) = 0 :=
    by rw [hY _ hl,ite_eq_right hli,ite_eq_right hlj,sub_zero]
  refine ⟨B,Y,?_,hz⟩
  refine ⟨D,hi,hs,hc,by rw [hY _ hi.1,ite_eq_left_iff.mpr (by simp),
    ite_eq_right hij,sub_zero],fun y v hv => ?_,fun X _ hv => ha X _ hv,fun X hX v hv => ?_⟩
  · rw [hu,← ht,hr v hv,smul_dotProduct,smul_eq_mul,smul_comm (t * _),mul_smul,mul_smul,sub_self]
  obtain ⟨F,hF⟩ := D.interpolate D.hf hX
  have hh := D.aligned_sum D.hf hv hF Y
  simp only [smul_sub,sum_sub_distrib,← map_smul F,← map_sum F] at hh
  rw [ha X v hv,hu,he v hv,sub_self,map_zero,sub_zero] at hh
  exact hh

end Sextet

section

variable {B : M F₃}

namespace Echo

variable (D : Echo a b c P s f i j B Y)
include D

theorem miss (hm : D.mark m) : ∃ X ∈ D.atPoint (D.lead m), X ≠ 0 ∧ trace (X * Y) = 0 := by
  let A := D.atPoint (D.lead m)
  have he := dim_map (pairing Y) A
  have hh := (A.map (pairing Y)).finrank_le
  rw [finrank_self] at hh
  have h₀ : 2 ≤ finrank F₃ A := D.two_hidden hm
  obtain ⟨X,hX,hx⟩ := nonzero_of_dim (A := A ⊓ (pairing Y).ker) (by omega)
  exact ⟨X,hX.1,hx,by rw [trace_mul_comm];exact hX.2⟩

theorem neutral (hX : X ∈ D.host) (ht : trace (X * Y) = 0) (hy : y ∈ D.source i) :
    X *ᵥ y ∈ B.mulVecLin.ker := by
  obtain ⟨v,hv,rfl⟩ := hy
  change B *ᵥ X *ᵥ a i *ᵥ v = 0
  rw [D.sound hX hv,ht,zero_smul]

theorem off (hm : D.mark m) (hp : D.lead m ∉ D.source i)
    (hy : y ∈ B.mulVecLin.ker) (hy' : y ≠ 0) :
    ∃ x, x ≠ 0 ∧ dy y x ∈ D.host ∧ x ⬝ᵥ D.lead m = 0 := by
  obtain ⟨X,hX,hx,ht⟩ := D.miss hm
  have he : D.source i ⊔ F₃ ∙ D.lead m = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    rw [dimV]
    by_contra! h
    have hu := Submodule.eq_of_le_of_finrank_le
      (show D.source i ≤ D.source i ⊔ F₃ ∙ D.lead m from le_sup_left)
      (by rw [D.source_dim D.hi.1];omega)
    exact hp (hu.ge (mem_sup_right (mem_span_singleton_self _)))
  have hh : X ∈ byCols B.mulVecLin.ker := by
    apply cPart_le.mp
    rintro _ ⟨v,rfl⟩
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp (he.ge (show v ∈ (⊤ : Lines F₃) from Submodule.mem_top))
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp hw
    rw [mulVecLin_apply,mulVec_add,mulVec_smul,show X *ᵥ D.lead m = 0 from hX.2,
      smul_zero,add_zero]
    exact D.neutral hX.1 ht hu
  obtain ⟨z,x,_,hx',rfl⟩ := as_dy (pure_cols D.kernel le_rfl _ hh hx)
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (Twin.line_of_mem D.kernel.le hy hy'
    ((dy_cols_iff hx').mp hh))
  have hu : dy y (r • x) = dy z x := by rw [← hr,dy,vecMulVec_smul,dy,smul_vecMulVec]
  refine ⟨_,fun h => hx (by rw [← hu,h,dy,vecMulVec_zero]),hu.symm ▸ hX.1,?_⟩
  apply (smul_eq_zero_iff_left hy').mp
  rw [← dy_project,hu]
  exact hX.2

theorem at_axis (hm : D.mark m) (hp : D.lead m ∈ D.source i)
    (hX : X ∈ D.atPoint (D.lead m)) : trace (X * Y) = 0 := by
  obtain ⟨v,hv,he⟩ := hp
  rw [mulVecLin_apply] at he
  have hv' : v ≠ 0 := fun h => (D.point hm.1.1.1).2 (by rw [← he,h,mulVec_zero])
  apply (smul_eq_zero_iff_left hv').mp
  rw [← D.sound hX.1 hv,he,show X *ᵥ D.lead m = 0 from hX.2,mulVec_zero]

theorem hit (hm : D.mark m) (hp : D.lead m ∈ D.source i) :
    ∃ x ∈ normal (D.source i), x ≠ 0 ∧ ∃ y ≠ 0, dy y x ∈ D.host := by
  let A := D.atPoint (D.lead m)
  have he : ¬ D.source i ≤ F₃ ∙ D.lead m := fun h => Nat.not_succ_le_self _
    ((D.source_dim D.hi.1).ge.trans ((finrank_mono h).trans (Twin.one _ _)))
  obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp he
  have ha : Apart F₃ (D.lead m) z := ⟨(D.point hm.1.1.1).2,hz'⟩
  have hh : A.map (BasisCase.pick z) ≤ B.mulVecLin.ker := by
    rintro _ ⟨X,hX,rfl⟩
    exact D.neutral hX.1 (D.at_axis hm hp hX) hz
  have hd := (finrank_mono hh).trans D.kernel.le
  have hd' := dim_map (BasisCase.pick z) A
  have h₀ : 2 ≤ finrank F₃ A := D.two_hidden hm
  obtain ⟨X,hX,hx⟩ := nonzero_of_dim (A := A ⊓ (BasisCase.pick z).ker) (by omega)
  have hu : X ∈ byRows (normal (D.source i)) := by
    refine mem_rows.mpr fun l => normal_mem.mpr fun u hu => ?_
    obtain ⟨r,t,rfl⟩ := ha.expand (D.source_dim D.hi.1) hp hz hu
    exact congrFun (show X *ᵥ _ = 0 by rw [mulVec_add,mulVec_smul,mulVec_smul,
      show X *ᵥ D.lead m = 0 from hX.1.2,show X *ᵥ z = 0 from hX.2,smul_zero,smul_zero,
      zero_add]) l
  obtain ⟨y,x,hy,hx',rfl⟩ := as_dy (pure_rows (normal_line (D.source_dim D.hi.1)) le_rfl _ hu hx)
  exact ⟨x,(dy_rows_iff hy).mp hu,hx',y,hy,hX.1.1⟩

theorem on_one (G : DoubleSix a b c P s f m n) {v₀ : V F₃} (H : Wash a b c P s f m n g h v₀) :
    D.lead m ∈ D.source i ∨ D.lead n ∈ D.source i := by
  by_contra! h
  obtain ⟨y,hy,hy'⟩ := nonzero_of_dim (A := B.mulVecLin.ker) (by rw [D.kernel];decide)
  obtain ⟨x,hx,hX,hp⟩ := D.off G.hm h.1 hy hy'
  obtain ⟨z,hz,hZ,hq⟩ := D.off G.hn' h.2 hy hy'
  refine H.no_pair hX hZ hy' ⟨hx,fun hu => ?_⟩
  obtain ⟨r,hr⟩ := mem_span_singleton.mp hu
  exact dy_ne hy' hz (G.joint_zero hZ (by
    rw [dy_project,← hr,smul_dotProduct,show x ⬝ᵥ G.peg = 0 from hp,smul_zero,zero_smul])
    (by rw [dy_project,show z ⬝ᵥ G.tip = 0 from hq,zero_smul]))

end Echo

end

namespace Hinge

variable (D : Hinge a b c P s f m n g h)
include D

theorem invisible (hi : i ∈ D.ridge) (hb : ¬ D.flip.band.Nonempty)
    (hx : x ∈ normal (D.source i)) (hx' : x ≠ 0)
    (hy : y ≠ 0) (hX : dy y x ∈ D.host) (hp : D.lead m ∈ D.source i) : False := by
  obtain ⟨k,hk,hik⟩ := D.pulse_mate hi
  let F := (High.dotDual x).comp (a k).mulVecLin
  have hh := dim_map F P
  have hl := (P.map F).finrank_le
  rw [finrank_self] at hl
  rw [D.plane] at hh
  obtain ⟨u,hu,hu'⟩ := nonzero_of_dim (A := P ⊓ F.ker) (by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,add_zero] at hh
    omega)
  obtain ⟨l,hl,hl'⟩ := D.dyad_seen hX hy hx' hu.1 hu'
  obtain ⟨r,t,he⟩ := D.key hi.1 hk hik hl.1
  have hp' : D.source m ≤ D.source i := by
    rw [D.generated D.hm.1,span_singleton_le_iff_mem]
    exact hp
  have he' := normal_mem.mp hx _ (hp' (D.piece he D.hg' hu.1))
  have hz : x ⬝ᵥ a i *ᵥ u = 0 := normal_mem.mp hx _ ⟨_,hu.1,rfl⟩
  have ht : D.label l ⬝ᵥ g ≠ 0 := fun h => hb ⟨l,(D.absent_first hl).mpr h⟩
  rw [dotProduct_sub,dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_smul,
    dotProduct_smul,dotProduct_smul,hz,show x ⬝ᵥ a k *ᵥ u = 0 from hu.2,smul_zero,smul_zero,
    smul_zero,smul_zero,sub_zero,sub_zero] at he'
  exact smul_ne_zero ht hl' he'

theorem equal_pulse (hi : i ∈ D.mixed) (_hj : j ∈ D.ridge)
    (hp : D.pulse i ∈ F₃ ∙ D.pulse j) (hl : D.label i ∈ F₃ ∙ D.label j) : D.copies i j := by
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hp
  obtain ⟨t,ht⟩ := mem_span_singleton.mp hl
  have ht' : t ≠ 0 := fun h => D.tag hi.1.1 (by rw [← ht,h,zero_smul])
  have hg : D.label j ⬝ᵥ g ≠ 0 :=
    fun h => (D.fronted hi.1.1).mp hi.1 (by rw [first,← ht,smul_dotProduct,h,smul_zero])
  have hh : D.label j ⬝ᵥ h ≠ 0 :=
    fun h' => (D.flip.fronted hi.2.1).mp hi.2 (by rw [first,← ht,smul_dotProduct,h',smul_zero])
  refine ⟨hl,d/t,fun v hv => ?_⟩
  have he : D.pulse i = d • D.pulse j + (0 : F₃) • D.pulse j := by rw [zero_smul,add_zero,hd]
  have hv₁ := D.piece he D.hg' hv
  have hv₂ := D.toPalette.flip.piece he D.hh' hv
  rw [← ht,smul_dotProduct,smul_eq_mul,mul_comm t,mul_smul,smul_comm d,zero_smul,sub_zero,
    ← smul_sub] at hv₁ hv₂
  have hz := D.separate (((D.source m).smul_mem_iff hg).mp hv₁)
    (((D.source n).smul_mem_iff hh).mp hv₂)
  apply smul_right_injective _ ht'
  dsimp only
  rw [sub_eq_zero.mp hz,← mul_smul,mul_div_cancel₀ _ ht']

end Hinge

section

variable {v₀ : V F₃}

namespace Wash

variable (D : Wash a b c P s f m n g h v₀)
include D

theorem turns (hi : i ∈ D.front) : i ∈ D.mixed :=
  ⟨hi,hi.1,fun h => D.blank ⟨i,hi.1,h⟩⟩

theorem pulse_spread (G : SplitSix a b c P s f m n) (hi : i ∈ D.front)
    (hb : D.toPalette.flip.band.Nonempty) (hq : D.lead n ∉ D.source i) :
    ∃ k ∈ D.front, Apart F₃ (D.pulse i) (D.pulse k) := by
  by_contra! h
  have he (k) (hk : k ∈ D.front) : D.copies k i := by
    have hh : D.pulse k ∈ F₃ ∙ D.pulse i := by_contra fun hp => h _ hk ⟨D.live hi.1,hp⟩
    refine D.equal_pulse (D.turns hk) hi.1 hh ?_
    by_contra hl
    have ht : D.label i ∉ F₃ ∙ D.label k := fun hu => hl (Twin.other_eq (D.tag hi.1) hu)
    exact hq ((G.carry hi.1 hk.1 (Twin.other_eq (D.live hk.1) hh) ht).2 (D.point D.hn.1.1).1)
  have hh : D.front.ncard ≤ 2 := D.one_read (fun _ hl => hl.1.1.1) (Edge.one_read_of_one_form
    ⟨a i,fun k hk => by
      obtain ⟨r,hr⟩ := (he k hk).2
      exact ⟨r,fun v hv => (hr v hv).symm⟩⟩)
  exact Nat.not_succ_le_self _ ((D.front_many hb).trans hh)

theorem dry (G : SplitSix a b c P s f m n) (hi : i ∈ D.front)
    (hx : x ∈ normal (D.source i)) (hx' : x ≠ 0)
    (hy : y ≠ 0) (hX : dy y x ∈ D.host) (hp : D.lead m ∈ D.source i) : False := by
  by_cases hb : D.toPalette.flip.band.Nonempty
  · have hq : D.lead n ∉ D.source i := D.flip.invisible hi.1 D.blank hx hx' hy hX
    obtain ⟨k,hk,hik⟩ := D.pulse_spread G hi hb hq
    have hp' : D.source m ≤ D.source i := by
      rw [D.generated D.hm.1,span_singleton_le_iff_mem]
      exact hp
    obtain ⟨l,hl,hl'⟩ := D.dyad_seen hX hy hx' D.hv D.hv'
    obtain ⟨r,t,he⟩ := D.key hi.1.1 hk.1.1 hik hl.1
    have hh := D.steady hi.1.1 hk.1.1 hl.1 he
    have hk' : a k *ᵥ v₀ ∈ D.source i := (D.common_axis hb hk hi hp').le
      (show a k *ᵥ v₀ ∈ D.source k from ⟨_,D.hv,rfl⟩)
    have hl'' : a l *ᵥ v₀ ∈ D.source i := by
      apply ((D.source i).smul_mem_iff (D.past hl)).mp
      rw [sub_eq_zero,sub_eq_iff_eq_add] at hh
      rw [hh]
      exact add_mem (smul_mem _ _ (smul_mem _ _ hk')) (smul_mem _ _ (smul_mem _ _ ⟨_,D.hv,rfl⟩))
    exact hl' (normal_mem.mp hx _ hl'')
  exact D.invisible hi.1 hb hx hx' hy hX hp

theorem no_echo (G : DoubleSix a b c P s f m n) (hi : i ∈ D.front)
    {B : M F₃} (E : Echo a b c P s f i j B Y) : False := by
  rcases E.on_one G D with hm|hn
  · obtain ⟨x,hx,hx',y,hy,hX⟩ := E.hit G.hm hm
    exact D.dry G.toSplitSix hi hx hx' hy hX hm
  obtain ⟨x,hx,hx',y,hy,hX⟩ := E.hit G.hn' hn
  exact D.flip.invisible hi.1 D.blank hx hx' hy hX hn

end Wash

end

variable {B : M F₃}

namespace Spoke

variable (D : Spoke a b c P s f m n k B Y)
include D

theorem rank_two (hB : B ≠ 0) (hR : P ≤ B.mulVecLin.range) :
    4 ≤ {i ∈ D.awayPart | D.source i ≤ D.source k}.ncard := by
  by_contra! h
  have ht := Nat.le_of_lt_succ h
  obtain ⟨i,hi,y,hy,hy'⟩ := D.isolate D.cols hB
  have hi' : D.source i ≤ D.source k := le_sup_right.trans (D.linked hi hy hy').ge
  have hh := Set.ncard_mono (show D.classAt i ⊆ {i ∈ D.awayPart | D.source i ≤ D.source k}
    from fun _ hl => ⟨D.apart_face hi hl,(D.same_face (D.one_source hi.1) hl).le.trans hi'⟩)
  have he := D.rack_dim hi
  have hu := (D.bare_size D.hf hi.1 (D.outside_bare hi)).1.trans (D.bare_size D.hf hi.1 (D.outside_bare hi)).2
  have hs : (D.classAt i).ncard = 2 := by omega
  have hv : P ≤ F₃ ∙ B *ᵥ y := by
    intro v hv
    obtain ⟨z,rfl⟩ := hR hv
    exact D.line hi hi' ht hs hy' z
  exact Nat.not_succ_le_self _ (D.plane.ge.trans ((finrank_mono hv).trans (Twin.one _ _)))

theorem rank_two_size (hB : B ≠ 0) (hR : P ≤ B.mulVecLin.range)
    (hj : j ∈ D.regular) (hjk : j ≠ k) (hj' : D.source j = D.source k) :
    9 ≤ (D.near (D.source k)).ncard := by
  let t := {i ∈ D.awayPart | D.source i ≤ D.source k}
  have hsub : D.classAt m ∪ t ⊆ D.planePart := Set.union_subset
    (fun _ hm => covers_linear (D.one_source D.hm.1.1) hm) (fun _ hu => hu.1.1)
  have he : Disjoint (D.classAt m) t := Set.disjoint_left.mpr fun _ h h' =>
    h'.1.2 ((D.same_face (D.one_source D.hm.1.1) h).le.trans le_sup_left)
  have hs : ({j,k} : Set I) ⊆ D.regular :=
    Set.insert_subset hj (Set.singleton_subset_iff.mpr D.center)
  have hu : ({j,k} : Set I) ∪ (D.classAt m ∪ t) ⊆ D.near (D.source k) := by
    refine Set.union_subset ?_ (Set.union_subset ?_ ?_)
    · exact Set.insert_subset ⟨hj.1,hj'.le⟩ (Set.singleton_subset_iff.mpr ⟨D.center.1,le_rfl⟩)
    · exact fun _ h => ⟨h.1,(D.same_face (D.one_source D.hm.1.1) h).le.trans (D.close hB).1⟩
    exact fun _ h => ⟨h.1.1.1,h.2⟩
  apply le_trans _ (Set.ncard_mono hu)
  rw [Set.ncard_union_eq (Set.disjoint_left.mpr fun _ h h' => (hs h).2 (hsub h')),
    Set.ncard_pair hjk,Set.ncard_union_eq he]
  exact Nat.add_le_add_left (Nat.add_le_add (show 3 ≤ (D.classAt m).ncard from
    D.hit_count D.hm.1 D.hm.2) (D.rank_two hB hR)) _

theorem front_three : 3 ≤ D.palette.front.ncard := by
  by_cases hb : D.palette.flip.band.Nonempty
  · exact D.palette.front_many hb
  exact le_trans (show 3 ≤ D.ridge.ncard by have := D.ridge_size;omega)
    (Set.ncard_mono (fun _ hl => ⟨hl,fun hh => hb ⟨_,hl,hh⟩⟩))

theorem far (hB : B ≠ 0) (hR : P ≤ B.mulVecLin.range)
    (hj : j ∈ D.regular) (hjk : j ≠ k) (hj' : D.source j = D.source k) :
    ∃ l ∈ D.palette.front, l ∈ D.away (D.source k) := by
  by_contra! h
  have he : ¬ D.palette.front ⊆ ({j,k} : Set I) := fun hu => Nat.not_succ_le_self _
    (D.front_three.trans ((Set.ncard_mono hu).trans (Set.ncard_pair hjk).le))
  obtain ⟨l,hl,hl'⟩ := Set.not_subset.mp he
  have hs : D.source l = D.source k := by
    refine Submodule.eq_of_le_of_finrank_le ?_ (by rw [D.source_dim D.center,D.source_dim hl.1.1])
    exact by_contra fun hn => h _ hl ⟨hl.1.1.1,hn⟩
  have hu := D.small hj hl.1.1 hjk (fun h => hl' (Or.inr h)) (fun h => hl' (Or.inl h.symm)) hj' hs hB
  exact Nat.not_succ_le_self _ ((D.rank_two hB hR).trans hu)

theorem no_pair (hB : B ≠ 0) (hR : P ≤ B.mulVecLin.range)
    (hj : j ∈ D.regular) (hjk : j ≠ k) (hj' : D.source j = D.source k) : False := by
  obtain ⟨l,hl,hl'⟩ := D.far hB hR hj hjk hj'
  have hu := D.near_two (D.source_dim D.center)
      (show n ∈ D.away (D.source k) from ⟨D.hn.1.1,(D.close hB).2⟩)
      hl' ((D.flag_live D.hf D.hn.1.1).mpr D.hn.2) hl.2
  exact Nat.not_succ_le_self _ ((D.rank_two_size hB hR hj hjk hj').trans hu)

end Spoke

end

end Lemmata.MatmulRank23.Ternary.Splice
