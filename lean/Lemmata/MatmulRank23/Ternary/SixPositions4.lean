module

public import Lemmata.MatmulRank23.Ternary.SixPositions3

/-!
# Six remaining positions (4 of 4)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Splice

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

open Side

variable {I : Type} [Fintype I] {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {s t u : Set I} {f x y z v w p q r g h d e : V F₃} {i j k l m n o : I}

namespace DoubleSix

variable (D : DoubleSix a b c P s f m n)
include D

theorem wash (G : Hinge a b c P s f m n g h) (hb : ¬ D.palette.band.Nonempty)
    (hf : ¬ D.classAt n ⊆ D.painted) : ∃ v, Wash a b c P s f m n g h v := by
  obtain ⟨i,hi,hi'⟩ := Set.not_subset.mp hf
  obtain ⟨v,hv,hv',he⟩ := D.zero_on D.hn.1
  exact ⟨v,G,hb,hv,hv',fun _ hl hl' => D.pale D.hn' hi hi' hv he hl hl'⟩

theorem no_echo (hb : ¬ D.palette.band.Nonempty) (hi : i ∈ D.palette.front)
    (hj : j ∈ D.ridge) (hij : i ≠ j) (h : D.copies i j) : False := by
  obtain ⟨B,Y,E,_⟩ := D.echo hi.1 hj hij h
  by_cases hf : D.classAt n ⊆ D.painted
  · obtain ⟨Z,H⟩ := E.spoke D hf
    exact H.no_pair E.live E.full hj.1 hij.symm E.same
  obtain ⟨g,h,G⟩ := D.palette.hinge
  obtain ⟨v,H⟩ := D.wash G hb hf
  exact H.no_echo D hi E

theorem pulse_zero_at (hi : i ∈ D.palette.front) (hj : j ∈ D.ridge)
    (hp : D.pulse i ∈ F₃ ∙ D.pulse j) (hs : D.source m ≤ D.source j)
    (hY : ∀ l ∈ D.regular, l ≠ i → l ≠ j → trace (b l*Y) = 0)
    (hX : X ∈ D.atPoint D.peg) : trace (X * Y) = 0 := by
  obtain ⟨v,hv,he⟩ := hs (D.point D.hm.1.1.1).1
  rw [mulVecLin_apply] at he
  have hv' : v ≠ 0 := fun h => (D.point D.hm.1.1.1).2 (by rw [← he,h,mulVec_zero])
  obtain ⟨g,h,H⟩ := D.palette.hinge
  have hz (y) (hy : y ∈ D.source m) : X *ᵥ y = 0 := by
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp ((D.generated D.hm.1.1).le hy)
    rw [mulVec_smul,show X *ᵥ D.lead m = 0 from hX.2,smul_zero]
  have ha : a j *ᵥ v ∈ D.source m := he.symm ▸ (D.point D.hm.1.1.1).1
  apply (smul_eq_zero_iff_left hv').mp
  rw [← H.adjusted_all hX.1 hv Y]
  refine sum_eq_zero fun l hl => ?_
  by_cases hli : l = i
  · rw [hli,hz _ (D.narrow hi.1 hj hp hi.2 hv ha),mulVec_zero,smul_zero]
  by_cases hlj : l = j
  · rw [hlj,hz _ ha,mulVec_zero,smul_zero]
  rw [hY _ (Set.mem_toFinset.mp hl) hli hlj,zero_smul]

theorem clash (hb : ¬ D.palette.band.Nonempty) (hi : i ∈ D.palette.front)
    (hj : j ∈ D.ridge) (hij : i ≠ j) (hp : D.pulse i ∈ F₃ ∙ D.pulse j) : False := by
  have hi' : i ∈ D.palette.flip.front := ⟨hi.1,fun h => hb ⟨_,hi.1,h⟩⟩
  by_cases hl : D.label i ∈ F₃ ∙ D.label j
  · obtain ⟨g,h,H⟩ := D.palette.hinge
    exact D.no_echo hb hi hj hij (H.equal_pulse ⟨hi,hi'⟩ hj hp hl)
  have he := D.carry hj hi.1 (Twin.other_eq (D.pulse_live hi.1) hp)
    (fun h => hl (Twin.other_eq (D.tag hj) h))
  obtain ⟨r,hr⟩ := mem_span_singleton.mp hp
  obtain ⟨Y,hY⟩ := D.pulse_pair D.fabric_dim hi.1.1 hj.1 hr.symm
  have ht (l) (hl : l ∈ D.regular) (hli : l ≠ i) (hlj : l ≠ j) : trace (b l*Y) = 0 :=
    by rw [hY _ hl,ite_eq_right hli,ite_eq_right hlj,sub_zero]
  obtain ⟨X,hX,Z,hZ,hxz⟩ := Submodule.mem_sup.mp
    (D.decompose.le (show b i ∈ D.host from mem_hull _ hi.1.1))
  have hu := hY _ hi.1.1
  rw [ite_eq_right hij,ite_eq_left rfl,sub_zero,← hxz,add_mul,trace_add,
    D.pulse_zero_at hi hj hp he.1 ht hX,D.flip.pulse_zero_at hi' hj hp he.2 ht hZ,zero_add] at hu
  exact zero_ne_one hu

end DoubleSix

namespace Palette

variable (D : Palette a b c P s f m n)
include D

theorem pulse_count (ht : t ⊆ D.ridge)
    (hu : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → D.pulse i ∉ F₃ ∙ D.pulse j) : t.ncard ≤ 4 := by
  let L : t × F₃ˣ → D.fabric := fun r => ⟨(r.2 : F₃) • D.pulse r.1,
    smul_mem _ _ (D.pulse_in (ht r.1.property).1)⟩
  have he : Function.Injective L := by
    rintro ⟨⟨i,hi⟩,r⟩ ⟨⟨j,hj⟩,u⟩ hh
    have hh : (r : F₃) • D.pulse i = (u : F₃) • D.pulse j := congrArg Subtype.val hh
    have hij : i = j := by
      by_contra hn
      apply hu i hi j hj hn
      apply ((F₃ ∙ D.pulse j).smul_mem_iff r.ne_zero).mp
      rw [hh]
      exact smul_mem _ _ (mem_span_singleton_self _)
    subst j
    rw [show r = u from Units.ext (smul_left_injective F₃ (D.live (ht hi)) hh)]
  have hh := Fintype.card_le_of_injective L he
  rw [Fintype.card_prod,Set.fintypeCard_eq_ncard,Fintype.card_units,
    Module.card_eq_pow_finrank (K := F₃) (V := D.fabric),D.fabric_dim,ZMod.card] at hh
  omega

theorem front_all (hb : ¬ D.flip.band.Nonempty) : D.front = D.ridge :=
  Set.Subset.antisymm (Set.sep_subset _ _) fun _ hi => ⟨hi,fun h => hb ⟨_,hi,h⟩⟩

theorem band_count : D.band.ncard + D.flip.front.ncard = D.ridge.ncard := by
  have he : D.ridge \ D.band = D.flip.front := by
    ext i
    exact ⟨fun h => ⟨h.1,fun hh => h.2 ⟨h.1,hh⟩⟩,fun h => ⟨h.1,fun hh => h.2 hh.2⟩⟩
  rw [add_comm,← he,Set.ncard_sdiff_add_ncard_of_subset (show D.band ⊆ D.ridge from Set.sep_subset _ _)]

end Palette

namespace DoubleSix

variable (D : DoubleSix a b c P s f m n)
include D

theorem occupied (ha : ¬ D.palette.band.Nonempty) : D.palette.flip.band.Nonempty := by
  by_contra hb
  have he := D.palette.pulse_count (show D.palette.front ⊆ D.ridge from Set.sep_subset _ _)
      (fun _ hi _ hj hij => D.clash ha hi hj.1 hij)
  rw [D.palette.front_all hb] at he
  exact Nat.not_succ_le_self _ (D.ridge_size.trans he)

theorem exact_three (ha : ¬ D.palette.band.Nonempty) : D.palette.front.ncard = 3 := by
  obtain ⟨k,hk⟩ := D.occupied ha
  have hk' : k ∉ D.palette.front := fun h => h.2 hk.2
  have he : insert k D.palette.front ⊆ D.ridge :=
    Set.insert_subset hk.1 (Set.sep_subset _ _)
  have hh := D.palette.pulse_count he (fun i hi j hj hij => by
    rcases hi with h|hi
    · rcases hj with h'|hj
      · exact (hij ((show i = k from h).trans (show j = k from h').symm)).elim
      rw [show i = k from h]
      exact (D.palette.flip.free_pair hk hj).symm.2
    exact D.clash ha hi (he hj) hij)
  rw [Set.ncard_insert_of_notMem hk'] at hh
  exact Nat.le_antisymm (Nat.le_of_succ_le_succ hh) (D.palette.front_many (D.occupied ha))

theorem other_two (ha : ¬ D.palette.band.Nonempty) : 2 ≤ D.palette.flip.band.ncard := by
  have hh : D.palette.flip.band.ncard + D.palette.front.ncard = D.ridge.ncard :=
    D.palette.flip.band_count
  rw [D.exact_three ha] at hh
  have := D.ridge_size
  omega

theorem turning (ha : ¬ D.palette.band.Nonempty) (hi : i ∈ D.palette.front) :
    i ∈ D.palette.mixed := ⟨hi,hi.1,fun h => ha ⟨i,hi.1,h⟩⟩

end DoubleSix

namespace Hinge

variable (D : Hinge a b c P s f m n g h)
include D

abbrev ratio (D : Hinge a b c P s f m n g h) (i : I) := D.last i / D.first i

theorem first_ne (hi : i ∈ D.front) : D.first i ≠ 0 := (D.fronted hi.1).mp hi

theorem last_ne (hi : i ∈ D.toPalette.flip.front) : D.last i ≠ 0 := D.flip.first_ne hi

theorem ratio_ne (hi : i ∈ D.mixed) : D.ratio i ≠ 0 :=
  div_ne_zero (D.last_ne hi.2) (D.first_ne hi.1)

theorem normalized (hi : i ∈ D.front) :
    D.label i = D.first i • (D.label m + D.ratio i • D.label n) := by
  rw [smul_add,← mul_smul,ratio,mul_div_cancel₀ _ (D.first_ne hi)]
  exact D.tones hi.1.1.1

theorem same_ratio (hi : i ∈ D.front) (hj : j ∈ D.front) (he : D.ratio i = D.ratio j) :
    D.label i ∈ F₃ ∙ D.label j := by
  exact mem_span_singleton.mpr ⟨D.first i / D.first j,by
    rw [D.normalized hi,D.normalized hj,he,← mul_smul,div_mul_cancel₀ _ (D.first_ne hj)]⟩

theorem hue_pair (ht : t ⊆ D.mixed) (hc : 3 ≤ t.ncard) :
    ∃ i ∈ t, ∃ j ∈ t, i ≠ j ∧ D.label i ∈ F₃ ∙ D.label j := by
  let L : t → F₃ˣ := fun i => Units.mk0 (D.ratio i) (D.ratio_ne (ht i.property))
  by_contra! h
  have he : Function.Injective L := by
    intro i j hh
    apply Subtype.ext
    by_contra hn
    exact h _ i.property _ j.property hn (D.same_ratio (ht i.property).1 (ht j.property).1
      (congrArg (fun u : F₃ˣ => (u : F₃)) hh))
  have hh := Fintype.card_le_of_injective L he
  rw [Set.fintypeCard_eq_ncard,Fintype.card_units,ZMod.card] at hh
  omega

end Hinge

namespace SplitSix

variable (D : SplitSix a b c P s f m n)
include D

theorem label_deck (hi : i ∈ D.ridge) (hj : j ∈ D.ridge)
    (ha : Apart F₃ (D.pulse i) (D.pulse j)) (he : D.label i ∈ F₃ ∙ D.label j)
    (hl : l ∈ D.ridge) (hh : D.label l ∉ F₃ ∙ D.label j) : D.source l ≤ D.deck := by
  obtain ⟨r,t,h⟩ := D.key hi.1 hj.1 ha hl.1
  obtain ⟨y,hy,hy'⟩ := Sextet.dual hh
  obtain ⟨d,hd⟩ := mem_span_singleton.mp he
  have hz : D.network.map (BasisCase.pick y) ≤ D.deck := by
    rw [map_le_iff_le_comap,D.net_span D.hm.1 D.hn D.apart,sup_le_iff,span_singleton_le_iff_mem,
      span_singleton_le_iff_mem,Submodule.mem_comap,Submodule.mem_comap]
    change dy _ _ *ᵥ y ∈ _ ∧ dy _ _ *ᵥ y ∈ _
    rw [dy_project,dy_project]
    exact ⟨mem_sup_left (smul_mem _ _ (D.point D.hm.1.1.1).1),
      mem_sup_right (smul_mem _ _ (D.point D.hn.1.1).1)⟩
  rintro _ ⟨v,hv,rfl⟩
  apply (D.deck.smul_mem_iff hy').mp
  apply hz
  refine ⟨_,D.palette.fraction h hv,?_⟩
  rw [map_sub,map_sub,map_smul,map_smul]
  change dy _ _ *ᵥ y - r • dy _ (D.label i) *ᵥ y - t • dy _ (D.label j) *ᵥ y = _
  rw [dy_project,dy_project,dy_project,← hd,smul_dotProduct,hy,smul_zero,zero_smul,zero_smul,
    smul_zero,smul_zero,sub_zero,sub_zero]
  rfl

end SplitSix

namespace DoubleSix

variable (D : DoubleSix a b c P s f m n)
include D

theorem front_basis (ha : ¬ D.palette.band.Nonempty) :
    ∃ i ∈ D.palette.front, ∃ j ∈ D.palette.front, Apart F₃ (D.pulse i) (D.pulse j) ∧
      D.label i ∈ F₃ ∙ D.label j := by
  obtain ⟨g,h,H⟩ := D.palette.hinge
  obtain ⟨i,hi,j,hj,hij,he⟩ := H.hue_pair (fun _ hi => D.turning ha hi) (D.exact_three ha).ge
  exact ⟨i,hi,j,hj,⟨D.pulse_live hi.1,D.clash ha hj hi.1 hij.symm⟩,he⟩

theorem band_deck (ha : ¬ D.palette.band.Nonempty) (hl : l ∈ D.palette.flip.band) :
    D.source l = D.deck := by
  obtain ⟨i,hi,j,hj,hp,he⟩ := D.front_basis ha
  have hh : D.label l ∉ F₃ ∙ D.label j :=
    fun h => hj.2 ((span_singleton_le_iff_mem _ _).mpr hl.2 (Twin.other_eq (D.tag hl.1) h))
  exact Submodule.eq_of_le_of_finrank_le (D.label_deck hi.1 hj.1 hp he hl.1 hh)
    (by rw [D.deck_dim,D.source_dim hl.1.1])

theorem front_out (ha : ¬ D.palette.band.Nonempty) (hl : l ∈ D.palette.front) :
    ¬ D.source l ≤ D.deck := by
  obtain ⟨k,hk,hk'⟩ := D.outside (D.occupied ha)
  by_cases hh : D.label k ∈ F₃ ∙ D.label n
  · exact (hk' (D.band_deck ha ⟨hk,hh⟩).le).elim
  exact fun h => hk' (D.palette.put (D.occupied ha) ⟨hk,hh⟩ hl le_sup_left h)

theorem one_color (ha : ¬ D.palette.band.Nonempty)
    (hk : k ∈ D.palette.front) (hl : l ∈ D.palette.front) :
    D.label l ∈ F₃ ∙ D.label k := by
  obtain ⟨i,hi,j,hj,hp,he⟩ := D.front_basis ha
  have hh (t) (ht : t ∈ D.palette.front) : D.label t ∈ F₃ ∙ D.label j :=
    by_contra fun h => D.front_out ha ht (D.label_deck hi.1 hj.1 hp he ht.1 h)
  exact (span_singleton_le_iff_mem _ _).mpr (Twin.other_eq (D.tag hk.1) (hh _ hk)) (hh _ hl)

end DoubleSix

section

variable {v₀ : V F₃}

namespace Wash

variable (D : Wash a b c P s f m n g h v₀)
include D

theorem band_value (G : DoubleSix a b c P s f m n) (hl : l ∈ D.toPalette.flip.band) :
    a l *ᵥ v₀ ∈ D.source m := by
  obtain ⟨i,hi,j,hj,hp,he⟩ := G.front_basis D.blank
  obtain ⟨r,t,hp'⟩ := D.key hi.1.1 hj.1.1 hp hl.1.1
  have hh := D.steady hi.1.1 hj.1.1 hl.1.1 hp'
  have hu := D.piece hp' D.hg' D.hv
  have hl' : D.label l ⬝ᵥ g = 0 := D.mute hl D.hg'
  obtain ⟨d,hd⟩ := mem_span_singleton.mp he
  rw [hl',zero_smul,zero_sub,← neg_add',neg_mem_iff,← hd,smul_dotProduct,
    smul_eq_mul,mul_smul,smul_comm r,smul_comm r (D.label j ⬝ᵥ g),smul_comm d (D.label j ⬝ᵥ g),smul_comm t,← smul_add] at hu
  have hj' : D.label j ⬝ᵥ g ≠ 0 := D.first_ne hj
  have hu' := ((D.source m).smul_mem_iff hj').mp hu
  apply ((D.source m).smul_mem_iff (D.past hl.1)).mp
  rw [sub_eq_zero,sub_eq_iff_eq_add,add_comm] at hh
  rw [hh,Hinge.last,← hd,smul_dotProduct,smul_eq_mul,mul_smul,smul_comm r,
    smul_comm r (D.label j ⬝ᵥ h),smul_comm d (D.label j ⬝ᵥ h),Hinge.last,smul_comm t,← smul_add]
  exact smul_mem _ _ hu'

end Wash

end

namespace DoubleSix

variable (D : DoubleSix a b c P s f m n)
include D

theorem band_silence (ha : ¬ D.palette.band.Nonempty) (hi : i ∈ D.palette.flip.band)
    (hj : j ∈ D.palette.flip.band)
    (hf : ¬ D.classAt n ⊆ D.painted)
    (hY : ∀ l ∈ D.regular, l ≠ i → l ≠ j → trace (b l*Y) = 0)
    (hX : X ∈ D.atPoint D.peg) : trace (X * Y) = 0 := by
  obtain ⟨g,h,H⟩ := D.palette.hinge
  obtain ⟨v,W⟩ := D.wash H ha hf
  have hz (l) (hl : l ∈ D.palette.flip.band) : X *ᵥ a l *ᵥ v = 0 := by
    obtain ⟨r,hr⟩ := mem_span_singleton.mp ((D.generated D.hm.1.1).le (W.band_value D hl))
    rw [← hr,mulVec_smul,show X *ᵥ D.lead m = 0 from hX.2,smul_zero]
  apply (smul_eq_zero_iff_left W.hv').mp
  rw [← H.adjusted_all hX.1 W.hv Y]
  refine sum_eq_zero fun l hl => ?_
  by_cases hli : l = i
  · rw [hli,hz _ hi,mulVec_zero,smul_zero]
  by_cases hlj : l = j
  · rw [hlj,hz _ hj,mulVec_zero,smul_zero]
  rw [hY _ (Set.mem_toFinset.mp hl) hli hlj,zero_smul]

theorem band_marked (ha : ¬ D.palette.band.Nonempty) : D.classAt n ⊆ D.painted := by
  by_contra hf
  obtain ⟨i,j,hi,hj,hij⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp (D.other_two ha)
  have hp := D.palette.flip.straight hj hi
  obtain ⟨r,hr⟩ := mem_span_singleton.mp hp
  obtain ⟨Y,hY⟩ := D.pulse_pair D.fabric_dim hi.1.1 hj.1.1 hr.symm
  have ht (l) (hl : l ∈ D.regular) (hli : l ≠ i) (hlj : l ≠ j) : trace (b l*Y) = 0 :=
    by rw [hY _ hl,ite_eq_right hli,ite_eq_right hlj,sub_zero]
  obtain ⟨X,hX,Z,hZ,hxz⟩ := Submodule.mem_sup.mp
    (D.decompose.le (show b i ∈ D.host from mem_hull _ hi.1.1))
  have hs : D.source n ≤ D.source j := le_sup_right.trans (D.band_deck ha hj).ge
  have hu := hY _ hi.1.1
  rw [ite_eq_right hij,ite_eq_left rfl,sub_zero,← hxz,add_mul,trace_add,
    D.band_silence ha hi hj hf ht hX,
    D.flip.pulse_zero_at (D.palette.flip.sub hi) hj.1 hp hs ht hZ,zero_add] at hu
  exact zero_ne_one hu

end DoubleSix

structure Triad (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m n i j k : I) (d e r t' : F₃) (Y : M F₃) : Prop extends DoubleSix a b c P s f m n where
  none : ¬ toDoubleSix.toSplitSix.palette.band.Nonempty
  hi : i ∈ toDoubleSix.toSplitSix.palette.front
  hj : j ∈ toDoubleSix.toSplitSix.palette.front
  hk : k ∈ toDoubleSix.toSplitSix.palette.front
  hij : i ≠ j
  hik : i ≠ k
  hjk : j ≠ k
  hd : d ≠ 0
  he : e ≠ 0
  left : d • toDoubleSix.toSplitSix.toSextet.label i = -(r • toDoubleSix.toSplitSix.toSextet.label j)
  right : e • toDoubleSix.toSplitSix.toSextet.label i = -(t' • toDoubleSix.toSplitSix.toSextet.label k)
  relation : toDoubleSix.toSplitSix.toSextet.pulse i =
    r • toDoubleSix.toSplitSix.toSextet.pulse j + t' • toDoubleSix.toSplitSix.toSextet.pulse k
  sample : ∀ l ∈ toDoubleSix.toSplitSix.toSextet.toFiveLeaves.regular, trace (b l*Y) =
    (if l = i then (1 : F₃) else 0) - (if l = j then r else 0) -
      (if l = k then t' else 0)

section

variable {d e r t' : F₃}

namespace Triad

variable (D : Triad a b c P s f m n i j k d e r t' Y)
include D

abbrev U (_D : Triad a b c P s f m n i j k d e r t' Y) := d • a j
abbrev W (_D : Triad a b c P s f m n i j k d e r t' Y) := e • a k
abbrev B (_D : Triad a b c P s f m n i j k d e r t' Y) :=
  c i - (r/d) • c j - (t'/e) • c k

theorem eqn (hv : v ∈ P) : a i *ᵥ v + D.U *ᵥ v + D.W *ᵥ v = 0 := by
  obtain ⟨g,h,H⟩ := D.palette.hinge
  have he (z) (hz : D.label i ⬝ᵥ z ≠ 0) (L : Lines F₃)
      (hh : (D.label i ⬝ᵥ z) • a i *ᵥ v - r • (D.label j ⬝ᵥ z) • a j *ᵥ v -
           t' • (D.label k ⬝ᵥ z) • a k *ᵥ v ∈ L) :
      a i *ᵥ v + D.U *ᵥ v + D.W *ᵥ v ∈ L := by
    apply (L.smul_mem_iff hz).mp
    rw [smul_add,smul_add,U,W,smul_mulVec,smul_mulVec,smul_comm _ d,smul_comm _ e,
      ← mul_smul d,← mul_smul e,← smul_eq_mul,← smul_eq_mul e,← smul_dotProduct,
      ← smul_dotProduct,D.left,D.right,neg_dotProduct,neg_dotProduct,
      smul_dotProduct,smul_dotProduct,neg_smul,neg_smul,smul_eq_mul,smul_eq_mul,mul_smul,mul_smul,
      ← sub_eq_add_neg,← sub_eq_add_neg]
    exact hh
  exact D.palette.separate (he g (H.first_ne D.hi) _ (H.piece D.relation H.hg' hv))
    (he h (H.last_ne (D.turning D.none D.hi).2) _ (H.toPalette.flip.piece D.relation H.hh' hv))

omit D in
theorem collapse (x : V F₃) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hy' : y ∈ F₃ ∙ x) (hz' : z ∈ F₃ ∙ x) (h : x + y + z = 0) : y = x ∧ z = x := by
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hy'
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hz'
  have hr : r ≠ 0 := fun h => hy (by rw [h,zero_smul])
  have ht : t ≠ 0 := fun h => hz (by rw [h,zero_smul])
  have hh : (1 : F₃) + r + t = 0 :=
    (smul_eq_zero_iff_left hx).mp (by rw [add_smul,add_smul,one_smul];exact h)
  obtain ⟨rfl,rfl⟩ := (show ∀ r t : F₃, r ≠ 0 → t ≠ 0 → 1 + r + t = 0 → r = 1 ∧ t = 1 by
    decide) r t hr ht hh
  exact ⟨one_smul _ _,one_smul _ _⟩

theorem lane (hv : v ∈ P) : D.U *ᵥ v - a i *ᵥ v ∈ D.source m ∧
    D.W *ᵥ v - a i *ᵥ v ∈ D.source m := by
  obtain ⟨u,hu,hu'⟩ := D.palette.line_shift (D.occupied D.none) D.hj D.hi
  obtain ⟨w,hw,hw'⟩ := D.palette.line_shift (D.occupied D.none) D.hk D.hi
  have he (z) (hz : z ∈ P) : D.U *ᵥ z - (d*u) • a i *ᵥ z ∈ D.source m ∧
      D.W *ᵥ z - (e*w) • a i *ᵥ z ∈ D.source m := by
    rw [U,W,smul_mulVec,smul_mulVec,mul_smul,mul_smul,← smul_sub,← smul_sub]
    exact ⟨smul_mem _ _ (hu' z hz),smul_mem _ _ (hw' z hz)⟩
  have hl : (1 : F₃) + d*u + e*w = 0 := by
    by_contra ht
    apply D.palette.off D.hi.1.1
    rintro _ ⟨z,hz,rfl⟩
    apply ((D.source m).smul_mem_iff ht).mp
    have hh := sub_mem (sub_mem ((D.eqn hz).symm ▸ (D.source m).zero_mem) (he z hz).1) (he z hz).2
    rw [mulVecLin_apply,add_smul,add_smul,one_smul]
    convert hh using 1
    abel
  obtain ⟨h₁,h₂⟩ := (show ∀ r t : F₃, r ≠ 0 → t ≠ 0 → 1 + r + t = 0 → r = 1 ∧ t = 1 by
    decide) _ _ (mul_ne_zero D.hd hu) (mul_ne_zero D.he hw) hl
  have hh := he v hv
  rw [h₁,h₂,one_smul] at hh
  exact hh

theorem one : trace (b i*Y) = 1 := by
  rw [D.sample _ D.hi.1.1,ite_eq_right D.hij,ite_eq_right D.hik,ite_eq_left rfl,sub_zero,sub_zero]

theorem blank (y : V F₃) : D.palette.blank Y y := by
  intro v hv
  rw [D.three_vanish D.hj.1.1 D.hk.1.1 D.hi.1.1 D.sample]
  have hh := D.eqn hv
  rw [← show (D.label i ⬝ᵥ y) • (0 : V F₃) = 0 from smul_zero _,← hh,smul_add,smul_add,U,W,smul_mulVec,
    smul_mulVec,smul_comm _ d,smul_comm _ e,← mul_smul d,← mul_smul e,← smul_eq_mul,
    ← smul_eq_mul e,← smul_dotProduct,← smul_dotProduct,D.left,D.right,neg_dotProduct,
    neg_dotProduct,smul_dotProduct,smul_dotProduct,neg_smul,neg_smul,smul_eq_mul,
    smul_eq_mul,mul_smul,mul_smul,← sub_eq_add_neg,← sub_eq_add_neg]

theorem cols : D.B ∈ byCols P := by
  have hh : f ᵥ* D.B = 0 := by
    have hl := congrArg (d⁻¹ • ·) D.left
    have hr := congrArg (e⁻¹ • ·) D.right
    rw [inv_smul_smul₀ D.hd,smul_neg,← mul_smul,mul_comm,← div_eq_mul_inv] at hl
    rw [inv_smul_smul₀ D.he,smul_neg,← mul_smul,mul_comm,← div_eq_mul_inv] at hr
    rw [B,vecMul_sub,vecMul_sub,vecMul_smul,vecMul_smul]
    change D.label i - (r/d) • D.label j - (t'/e) • D.label k = 0
    rw [sub_eq_add_neg,sub_eq_add_neg,← hl,← hr,Scalar.triple]
  rw [mem_cols]
  intro l
  apply (normal_normal P).le
  rw [D.hf,normal_mem]
  intro x hx
  obtain ⟨u,rfl⟩ := mem_span_singleton.mp hx
  rw [dotProduct_smul,dotProduct_comm,show f ⬝ᵥ D.Bᵀ l = 0 from congrFun hh l,smul_zero]

theorem read (_hv : v ∈ P) (hU : X *ᵥ D.U *ᵥ v = X *ᵥ a i *ᵥ v)
    (hW : X *ᵥ D.W *ᵥ v = X *ᵥ a i *ᵥ v)
    (hZ : ∀ l ∈ D.regular, trace (b l*Z) = trace (b l*Y)) :
    (∑ l ∈ D.regular.toFinset, trace (b l*Z) • c l *ᵥ X *ᵥ a l *ᵥ v) =
      D.B *ᵥ X *ᵥ a i *ᵥ v := by
  rw [D.three_vanish D.hj.1.1 D.hk.1.1 D.hi.1.1
    (fun l hl => (hZ l hl).trans (D.sample l hl)),B,sub_mulVec,sub_mulVec,smul_mulVec,smul_mulVec]
  have h₁ := congrArg (fun z => (r/d) • c j *ᵥ z) hU
  have h₂ := congrArg (fun z => (t'/e) • c k *ᵥ z) hW
  simp only [U,W,smul_mulVec,mulVec_smul,← mul_smul,div_mul_cancel₀ _ D.hd,div_mul_cancel₀ _ D.he] at h₁ h₂
  rw [h₁,h₂]

theorem spoke : ∃ Z, Spoke a b c P s f m n i D.B Z := by
  obtain ⟨y,hy,hy'⟩ := Sextet.dual D.cross
  obtain ⟨Z,hZ,hz⟩ := D.palette.blank_purge D.hn' hy hy' (D.blank y)
  refine ⟨Z,D.toDoubleSix,D.hi.1.1,D.cols,fun z w hw v hv => ?_⟩
  rw [← D.leave (Y := Z) (fun _ hl => hz _ hl (D.band_marked D.none hl)) hw hv]
  congr 1
  have he (u) (hu : u - a i *ᵥ v ∈ D.source m) : dy z w *ᵥ u = dy z w *ᵥ a i *ᵥ v := by
    obtain ⟨s,hs⟩ := mem_span_singleton.mp ((D.generated D.hm.1.1).le hu)
    rw [← sub_eq_zero,← mulVec_sub,← hs,mulVec_smul,dy_project,
      show w ⬝ᵥ D.lead m = 0 from hw,zero_smul,smul_zero]
  rw [D.read hv (he _ (D.lane hv).1) (he _ (D.lane hv).2) hZ,dy_project,mulVec_smul]

theorem fixed (hv : v ∈ P) (hU : D.U *ᵥ v = a i *ᵥ v) :
    D.B *ᵥ b i *ᵥ a i *ᵥ v = v := by
  have hW : D.W *ᵥ v = a i *ᵥ v := add_left_cancel ((D.eqn hv).trans
    (by rw [hU,Scalar.triple]))
  obtain ⟨g,h,H⟩ := D.palette.hinge
  have he := H.adjusted_all (mem_hull b D.hi.1.1) hv Y
  simp only [Hinge.ink,Hinge.shade,sub_mulVec,smul_mulVec,smul_sub,sum_sub_distrib,
    Hinge.first,Hinge.last] at he
  rw [← D.read hv (congrArg (b i *ᵥ ·) hU) (congrArg (b i *ᵥ ·) hW)
    (Z := Y) (fun _ _ => rfl)]
  have hh (z) (l : I) : (∑ o ∈ D.regular.toFinset, trace (b o*Y) •
      (D.label o ⬝ᵥ z) • c l *ᵥ b i *ᵥ a o *ᵥ v) = 0 := by
    simpa only [mulVec_sum,mulVec_smul,mulVec_zero] using
      congrArg (fun u => c l *ᵥ b i *ᵥ u) (D.blank z _ hv)
  rw [D.one,one_smul,hh h n,hh g m,sub_zero,sub_zero] at he
  exact he

theorem nonzero : D.B ≠ 0 := by
  let F := (D.U - a i).mulVecLin
  have hh : P.map F ≤ D.source m := by
    rintro _ ⟨v,hv,rfl⟩
    change (D.U - a i) *ᵥ v ∈ D.source m
    rw [sub_mulVec]
    exact (D.lane hv).1
  have hd := dim_map F P
  rw [D.plane] at hd
  have := (finrank_mono hh).trans (D.one_source D.hm.1.1).le
  obtain ⟨v,hv,hv'⟩ := nonzero_of_dim (A := P ⊓ F.ker) (by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,add_zero] at hd
    omega)
  have he : (D.U - a i) *ᵥ v = 0 := hv.2
  rw [sub_mulVec,sub_eq_zero] at he
  intro hn
  exact hv' (by rw [← D.fixed hv.1 he,hn,zero_mulVec])

theorem impossible : False := by
  obtain ⟨Z,H⟩ := D.spoke
  have hp := (H.close D.nonzero).1
  obtain ⟨v,hv,he⟩ := hp (D.point D.hm.1.1.1).1
  rw [mulVecLin_apply] at he
  have hv' : v ≠ 0 := fun h => (D.point D.hm.1.1.1).2 (by rw [← he,h,mulVec_zero])
  have hm : a i *ᵥ v ∈ D.source m := he.symm ▸ (D.point D.hm.1.1.1).1
  have hu := collapse (a i *ᵥ v) (D.point_nonzero D.hi.1.1 hv hv')
    (show D.U *ᵥ v ≠ 0 by rw [U,smul_mulVec];exact smul_ne_zero D.hd (D.point_nonzero D.hj.1.1 hv hv'))
    (show D.W *ᵥ v ≠ 0 by rw [W,smul_mulVec];exact smul_ne_zero D.he (D.point_nonzero D.hk.1.1 hv hv'))
    (by rw [he,← D.generated D.hm.1.1]
        exact ((D.source m).sub_mem_iff_left hm).mp (D.lane hv).1)
    (by rw [he,← D.generated D.hm.1.1]
        exact ((D.source m).sub_mem_iff_left hm).mp (D.lane hv).2) (D.eqn hv)
  have hh := D.fixed hv hu.1
  refine H.no_nilpotent D.hj.1.1 D.hk.1.1 D.hij.symm D.hik.symm D.hjk
    (D.palette.common_axis (D.occupied D.none) D.hj D.hi hp)
    (D.palette.common_axis (D.occupied D.none) D.hk D.hi hp)
    (z := b i *ᵥ a i *ᵥ v) (by rw [hh];exact hv') (by rw [hh];exact hm)

end Triad

end

namespace DoubleSix

variable (D : DoubleSix a b c P s f m n)
include D

theorem first_band : D.palette.band.Nonempty := by
  by_contra ha
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ :=
    (Set.two_lt_ncard_iff (Set.toFinite _)).mp (D.exact_three ha).ge
  have hp : Apart F₃ (D.pulse j) (D.pulse k) :=
    ⟨D.pulse_live hj.1,D.clash ha hk hj.1 hjk.symm⟩
  obtain ⟨r,t,he⟩ := D.key hj.1.1 hk.1.1 hp hi.1.1
  have hr : r ≠ 0 := by
    intro h
    rw [h,zero_smul,zero_add] at he
    exact D.clash ha hi hk.1 hik (mem_span_singleton.mpr ⟨t,he.symm⟩)
  have ht : t ≠ 0 := by
    intro h
    rw [h,zero_smul,add_zero] at he
    exact D.clash ha hi hj.1 hij (mem_span_singleton.mpr ⟨r,he.symm⟩)
  obtain ⟨Y,hY⟩ := D.pulse_surprise D.fabric_dim hj.1.1 hk.1.1 hi.1.1 he
  obtain ⟨d,hd⟩ := mem_span_singleton.mp (neg_mem (smul_mem _ r (D.one_color ha hi hj)))
  obtain ⟨e,he'⟩ := mem_span_singleton.mp (neg_mem (smul_mem _ t (D.one_color ha hi hk)))
  have hd' : d ≠ 0 := fun h => neg_ne_zero.mpr (smul_ne_zero hr (D.tag hj.1))
    (by rw [← hd,h,zero_smul])
  have he'' : e ≠ 0 := fun h => neg_ne_zero.mpr (smul_ne_zero ht (D.tag hk.1))
    (by rw [← he',h,zero_smul])
  exact Triad.impossible (show Triad a b c P s f m n i j k d e r t Y from
    ⟨D,ha,hi,hj,hk,hij,hik,hjk,hd',he'',hd,he',he,hY⟩)

theorem impossible : False := D.not_both D.first_band D.flip.first_band

end DoubleSix

section

variable {B : M F₃}

namespace Echo

variable (D : Echo a b c P s f i j B Y)
include D

abbrev hushRoom (D : Echo a b c P s f i j B Y) := D.host ⊓ (pairing Y).ker

theorem room_dim : 3 ≤ finrank F₃ D.hushRoom := by
  have he := dim_map (pairing Y) D.host
  have hh := (D.host.map (pairing Y)).finrank_le
  rw [finrank_self] at hh
  rw [D.host_dim] at he
  unfold hushRoom
  omega

theorem quiet_beam (hX : X ∈ D.hushRoom) (hz : z ∈ D.source i) :
    X *ᵥ z ∈ B.mulVecLin.ker := D.neutral hX.1 (by rw [trace_mul_comm]; exact hX.2) hz

theorem beam_step {A : Family F₃} (hA : A ≤ D.hushRoom) (hz : z ∈ D.source i) :
    finrank F₃ A ≤ finrank F₃ (A ⊓ (BasisCase.pick z).ker : Family F₃) + 1 := by
  have he : A.map (BasisCase.pick z) ≤ B.mulVecLin.ker := by
    rintro _ ⟨X,hX,rfl⟩
    exact D.quiet_beam (hA hX) hz
  have := (finrank_mono he).trans D.kernel.le
  have := dim_map (BasisCase.pick z) A
  omega

theorem beam : ∃ x ∈ normal (D.source i), x ≠ 0 ∧ ∃ y ≠ 0, dy y x ∈ D.host := by
  obtain ⟨p,hp,hp'⟩ := nonzero_of_dim (A := D.source i) (by rw [D.source_dim D.hi.1]; decide)
  obtain ⟨q,hq,ha⟩ := pair_inside (D.source_dim D.hi.1).ge hp hp'
  let A := D.hushRoom ⊓ (BasisCase.pick p).ker
  have hh : 2 ≤ finrank F₃ A := by
    have := D.beam_step le_rfl hp
    have := D.room_dim
    unfold A
    omega
  have := D.beam_step (show A ≤ D.hushRoom from inf_le_left) hq
  obtain ⟨X,hX,hx⟩ := nonzero_of_dim (A := A ⊓ (BasisCase.pick q).ker) (by omega)
  have hu : X ∈ byRows (normal (D.source i)) := by
    refine mem_rows.mpr fun l => normal_mem.mpr fun u hu => ?_
    obtain ⟨r,t,rfl⟩ := ha.expand (D.source_dim D.hi.1) hp hq hu
    exact congrFun (show X *ᵥ _ = 0 by rw [mulVec_add,mulVec_smul,mulVec_smul,
      show X *ᵥ p = 0 from hX.1.2,show X *ᵥ q = 0 from hX.2,smul_zero,smul_zero,
      zero_add]) l
  obtain ⟨y,x,hy,hx',rfl⟩ := as_dy (pure_rows (normal_line (D.source_dim D.hi.1)) le_rfl _ hu hx)
  exact ⟨x,(dy_rows_iff hy).mp hu,hx',y,hy,hX.1.1.1⟩

theorem beam_zero (hX : dy y x ∈ D.host) : trace (dy y x * Y) = 0 := by
  by_contra ht
  have hh : P ≤ F₃ ∙ (B *ᵥ y) := by
    intro v hv
    apply ((F₃ ∙ _).smul_mem_iff ht).mp
    rw [← D.sound hX hv,dy_project,mulVec_smul]
    exact smul_mem _ _ (mem_span_singleton_self _)
  exact Nat.not_succ_le_self _ (D.plane.ge.trans ((finrank_mono hh).trans (Twin.one _ _)))

theorem beam_fixed {v₀ : V F₃} (W : Wash a b c P s f m n g h v₀)
    (hm : D.mark m) (hp : D.lead m ∉ D.source i) (hX : dy y x ∈ D.host)
    (hy : y ≠ 0) (hx : x ⬝ᵥ D.lead m ≠ 0) : x ∈ normal (D.source i) := by
  by_contra hh
  rw [normal_mem] at hh
  push Not at hh
  obtain ⟨z,hz,hz'⟩ := hh
  have he := D.neutral hX (D.beam_zero hX) hz
  rw [dy_project] at he
  obtain ⟨w,hw,hW,hw'⟩ := D.off hm hp ((B.mulVecLin.ker.smul_mem_iff hz').mp he) hy
  refine W.no_pair hW hX hy ⟨hw,fun hu => hx ?_⟩
  obtain ⟨r,hr⟩ := mem_span_singleton.mp hu
  rw [← hr,smul_dotProduct,hw',smul_zero]

end Echo

end

section

variable {v₀ : V F₃}

namespace Wash

variable (D : Wash a b c P s f m n g h v₀)
include D

theorem pure_quiet (hi : i ∈ D.toPalette.flip.band)
    (hx : x ∈ normal (D.source i)) (hX : dy y x ∈ D.host)
    (hl : l ∈ D.toPalette.flip.band) (hv : v ∈ P) :
    D.ink l *ᵥ dy y x *ᵥ a l *ᵥ v = 0 := by
  obtain ⟨σ,τ,U⟩ := D.toPalette.flip.unison ⟨i,hi⟩
  have he (z) (hz : z ∈ P) :
      U.output l *ᵥ dy y x *ᵥ U.input l *ᵥ z = U.delta l i (dy y x) • z := by
    have hh := U.sound hl hi hz hX
    have h₀ : U.input i *ᵥ z ∈ D.source i := (U.image hi).le ⟨_,hz,rfl⟩
    rw [dy_project y x (U.input i *ᵥ z),normal_mem.mp hx _ h₀,zero_smul,mulVec_zero,sub_zero] at hh
    exact hh
  have hd : U.delta l i (dy y x) = 0 := by
    by_contra ht
    have hh : P ≤ F₃ ∙ (U.output l *ᵥ y) := by
      intro z hz
      apply ((F₃ ∙ _).smul_mem_iff ht).mp
      rw [← he _ hz,dy_project,mulVec_smul]
      exact smul_mem _ _ (mem_span_singleton_self _)
    exact Nat.not_succ_le_self _ (D.plane.ge.trans ((finrank_mono hh).trans (Twin.one _ _)))
  have hb : τ l * D.last l = 1 := by
    rw [Hinge.last,← smul_eq_mul,← smul_dotProduct,U.tone hl]
    exact D.hh
  have ha : U.output l = τ l • D.ink l := by
    rw [Hinge.ink,Hinge.shade,(D.absent_first hl.1).mp hl,zero_smul,sub_zero,smul_sub,
      ← mul_smul,hb,one_smul]
  have hh := he _ hv
  rw [ha,smul_mulVec,Unison.input,smul_mulVec,mulVec_smul,mulVec_smul,hd,zero_smul] at hh
  exact (smul_eq_zero_iff_right (U.left hl)).mp ((smul_eq_zero_iff_right (U.right hl)).mp hh)

theorem dry_all (G : SplitSix a b c P s f m n) (hi : i ∈ D.ridge)
    (hx : x ∈ normal (D.source i)) (hx' : x ≠ 0)
    (hy : y ≠ 0) (hX : dy y x ∈ D.host) (hp : D.lead m ∈ D.source i) : False := by
  by_cases hu : i ∈ D.front
  · exact D.dry G hu hx hx' hy hX hp
  have hi' : i ∈ D.toPalette.flip.band := ⟨hi,by_contra fun ht => hu ⟨hi,ht⟩⟩
  obtain ⟨k,hk⟩ := D.front_exists
  let F := (High.dotDual x).comp (a k).mulVecLin
  have hh := dim_map F P
  have hl := (P.map F).finrank_le
  rw [finrank_self] at hl
  rw [D.plane] at hh
  obtain ⟨v,hv,hv'⟩ := nonzero_of_dim (A := P ⊓ F.ker) (by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,add_zero] at hh
    omega)
  have he : dy y x ∈ perp (perp (⊥ : Family F₃)) := by
    refine mem_perp.mpr fun Y _ => ?_
    apply (smul_eq_zero_iff_left hv').mp
    rw [← D.dyad_sum hX hv.1]
    refine sum_eq_zero fun l hl => ?_
    have ht := Set.mem_toFinset.mp hl
    by_cases h : D.label l ∈ F₃ ∙ D.label n
    · rw [D.pure_quiet hi' hx hX ⟨ht,h⟩ hv.1,smul_zero]
    obtain ⟨r,_,hr⟩ := D.line_shift ⟨i,hi'⟩ ⟨ht,h⟩ hk
    have hz : D.source m ≤ D.source i := by
      rwa [D.generated D.hm.1,span_singleton_le_iff_mem]
    have h₀ := normal_mem.mp hx _ (hz (hr _ hv.1))
    rw [dotProduct_sub,dotProduct_smul,show x ⬝ᵥ a k *ᵥ v = 0 from hv.2,smul_zero,sub_zero] at h₀
    rw [dy_project,h₀,zero_smul,mulVec_zero,smul_zero]
  rw [perp_perp,Submodule.mem_bot] at he
  exact dy_ne hy hx' he

end Wash

end

structure SoloSix (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m n : I) (g h v : V F₃) : Prop extends Hinge a b c P s f m n g h where
  marked_m : toHinge.toPalette.toSextet.toFiveLeaves.mark m
  hsolo : ¬ toHinge.toPalette.toSextet.toFiveLeaves.mark n
  hv : v ∈ P
  hv' : v ≠ 0
  vanish : a n *ᵥ v = 0

namespace SoloSix

variable (D : SoloSix a b c P s f m n g h v)
include D

theorem twin : SplitSix a b c P s f m n := ⟨D.toSextet,D.marked_m,D.hn,D.apart.2⟩

theorem ridge_all (hi : i ∈ D.regular) : i ∈ D.ridge := by
  refine ⟨hi,by_contra fun ht => D.hsolo (D.twin.spare_mark ⟨hi,ht⟩)⟩

theorem ridge_six : D.ridge.ncard = 6 := by
  rw [show D.ridge = D.regular from Set.Subset.antisymm (fun _ hi => hi.1) (fun _ hi =>
    D.ridge_all hi),D.six]

theorem wash (ha : ¬ D.band.Nonempty) : Wash a b c P s f m n g h v :=
  ⟨D.toHinge,ha,D.hv,D.hv',fun _ hi he => by rw [D.twin.unique_n D.hsolo hi he,D.vanish]⟩

theorem hit_label (hw : w ∈ P) (Y : M F₃) :
    (∑ i ∈ D.regular.toFinset, trace (b i*Y) • D.last i • a i *ᵥ w) +
      trace (b n*Y) • a n *ᵥ w = 0 := by
  have he := D.project_label hw Y h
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
  · have hu := D.twin.palette.no_tip D.hh' hm
      (fun hl => hin (D.twin.unique_n D.hsolo hh (D.same_face (D.one_source D.hn.1) hl)))
    rw [hu,zero_smul,smul_zero]
  rw [Sextet.label,D.flag_dead hm hh,zero_dotProduct,zero_smul,smul_zero]

theorem picked (hw : w ∈ P) (ht : x ⬝ᵥ a n *ᵥ w ≠ 0) (Y : M F₃)
    (hu : ∀ i ∈ D.regular, x ⬝ᵥ a i *ᵥ w ≠ 0 → D.last i ≠ 0 → trace (b i*Y) = 0) :
    trace (b n*Y) = 0 := by
  have hh := congrArg (x ⬝ᵥ ·) (D.hit_label hw Y)
  simp only [dotProduct_add,dotProduct_sum,dotProduct_smul,dotProduct_zero] at hh
  rw [sum_eq_zero (fun i hi => ?_),zero_add] at hh
  · exact (smul_eq_zero_iff_left ht).mp hh
  by_cases he : x ⬝ᵥ a i *ᵥ w = 0
  · rw [he,smul_zero,smul_zero]
  by_cases hl : D.last i = 0
  · rw [hl,zero_smul,smul_zero]
  rw [hu i (Set.mem_toFinset.mp hi) he hl,zero_smul]

theorem picked_two (hw : w ∈ P) (ht : x ⬝ᵥ a n *ᵥ w ≠ 0) :
    ∃ i ∈ D.regular, ∃ j ∈ D.regular, i ≠ j ∧ x ⬝ᵥ a i *ᵥ w ≠ 0 ∧
      x ⬝ᵥ a j *ᵥ w ≠ 0 ∧ D.last i ≠ 0 ∧ D.last j ≠ 0 := by
  have hh : ∃ i ∈ D.regular, x ⬝ᵥ a i *ᵥ w ≠ 0 ∧ D.last i ≠ 0 := by
    by_contra! h
    apply D.term_live D.hn.1.1
    rw [← Submodule.mem_bot F₃,← perp_perp (⊥ : Family F₃),mem_perp]
    exact fun Y _ => D.picked hw ht Y (fun l hl he hn => (hn (h _ hl he)).elim)
  obtain ⟨i,hi,he,hn⟩ := hh
  refine ⟨i,hi,?_⟩
  by_contra! h
  apply D.no_partner D.hn.1 hi
  rw [← perp_perp (F₃ ∙ b i),mem_perp]
  refine fun Y hY => D.picked hw ht Y fun l hl he' hn' => ?_
  have hi' : i = l := by_contra (fun hil => hn' (h _ hl hil he he' hn))
  rw [← hi']
  exact mem_perp'.mp hY _ (mem_span_singleton_self _)

end SoloSix

structure Glass (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m n : I) (g h v : V F₃) (i : I) (x y : V F₃) : Prop
    extends SoloSix a b c P s f m n g h v where
  blank : ¬ toSoloSix.toHinge.toPalette.band.Nonempty
  hi : i ∈ toSoloSix.toHinge.toPalette.mixed
  hx : x ∈ normal (toSoloSix.toHinge.toPalette.toSextet.toFiveLeaves.source i)
  hx' : x ≠ 0
  hy : y ≠ 0
  beam : dy y x ∈ toSoloSix.toHinge.toPalette.toSextet.host
  hp : x ⬝ᵥ toSoloSix.toHinge.toPalette.toSextet.toFiveLeaves.lead m ≠ 0
  hq : x ⬝ᵥ toSoloSix.toHinge.toPalette.toSextet.toFiveLeaves.lead n ≠ 0

namespace Glass

variable (D : Glass a b c P s f m n g h v i x y)
include D

theorem dry : Wash a b c P s f m n g h v := D.wash D.blank

theorem trace_i (hw : w ∈ P) : x ⬝ᵥ a i *ᵥ w = 0 := normal_mem.mp D.hx _ ⟨_,hw,rfl⟩

theorem blind (hl : l ∈ D.ridge) (hp : D.pulse l ∈ F₃ ∙ D.pulse i) :
    D.copies l i := by
  have he : D.label l ∈ F₃ ∙ D.label i := by
    by_contra ht
    have hu := D.twin.carry D.hi.1.1 hl (Twin.other_eq (D.live hl) hp)
      (fun hh => ht (Twin.other_eq (D.tag D.hi.1.1) hh))
    exact D.hp (normal_mem.mp D.hx _ (hu.1 (D.point D.hm.1.1).1))
  have hl' : l ∈ D.front := ⟨hl,fun hh => D.hi.1.2
    ((span_singleton_le_iff_mem _ _).mpr hh (Twin.other_eq (D.tag hl) he))⟩
  exact D.equal_pulse (D.dry.turns hl') D.hi.1.1 hp he

theorem blind_zero (hl : l ∈ D.ridge) (hp : D.pulse l ∈ F₃ ∙ D.pulse i)
    (hw : w ∈ P) : x ⬝ᵥ a l *ᵥ w = 0 := by
  obtain ⟨r,hr⟩ := (D.blind hl hp).2
  rw [hr _ hw,dotProduct_smul,D.trace_i hw,smul_zero]

theorem sees (hl : l ∈ D.ridge) (hp : D.pulse l ∉ F₃ ∙ D.pulse i) :
    x ⬝ᵥ a l *ᵥ v ≠ 0 := by
  intro he
  obtain ⟨j,hj,hj'⟩ := D.dyad_seen D.beam D.hy D.hx' D.hv D.hv'
  obtain ⟨r,t,he'⟩ := D.key D.hi.1.1.1 hl.1 ⟨D.live D.hi.1.1,hp⟩ hj.1
  have hh := congrArg (x ⬝ᵥ ·) (D.dry.steady D.hi.1.1.1 hl.1 hj.1 he')
  simp only [dotProduct_sub,dotProduct_smul,dotProduct_zero,D.trace_i D.hv,he,
    smul_zero,sub_zero] at hh
  exact smul_ne_zero (D.dry.past hj) hj' hh

theorem bright (hl : l ∈ D.ridge) (hj : j ∈ D.ridge) (hp : D.pulse l ∉ F₃ ∙ D.pulse i)
    (hlj : l ≠ j) (hh : D.copies l j) : False := by
  obtain ⟨B,Y,E,_⟩ := D.echo hl hj hlj hh
  obtain ⟨u,hu,hu',z,hz,hZ⟩ := E.beam
  have he : D.lead m ∉ D.source l := D.dry.dry_all D.twin hl hu hu' hz hZ
  exact D.sees hl hp (normal_mem.mp (E.beam_fixed D.dry D.marked_m he D.beam D.hy D.hp)
    _ ⟨_,D.hv,rfl⟩)

theorem off_deck : ¬ D.source i ≤ D.twin.deck := by
  intro he
  have hh := Submodule.eq_of_le_of_finrank_le he (by rw [D.source_dim D.hi.1.1.1,D.twin.deck_dim])
  exact D.hp (normal_mem.mp D.hx _ (hh.ge (mem_sup_left (D.point D.hm.1.1).1)))

theorem in_light (hl : l ∈ D.ridge) (hw : w ∈ P) (h : x ⬝ᵥ a l *ᵥ w ≠ 0) :
    D.pulse l ∉ F₃ ∙ D.pulse i := fun hp => h (D.blind_zero hl hp hw)

theorem not_together (hl : l ∈ D.front) (hj : j ∈ D.ridge)
    (hlj : l ≠ j) (he : D.label l ∈ F₃ ∙ D.label j)
    (hp : D.pulse l ∉ F₃ ∙ D.pulse i) :
    Apart F₃ (D.pulse j) (D.pulse l) :=
  ⟨D.live hj,fun h => D.bright hl.1 hj hp hlj (D.equal_pulse (D.dry.turns hl) hj h he)⟩

theorem pick : ∃ k ∈ D.ridge, D.pulse k ∉ F₃ ∙ D.pulse i ∧
    ∀ l ∈ D.ridge, D.pulse l ∉ F₃ ∙ D.pulse i →
      D.label l ∈ F₃ ∙ D.label i → D.label k ∈ F₃ ∙ D.label i := by
  by_cases hh : ∃ k ∈ D.ridge, D.pulse k ∉ F₃ ∙ D.pulse i ∧ D.label k ∈ F₃ ∙ D.label i
  · obtain ⟨k,hk,hk',hk''⟩ := hh
    exact ⟨k,hk,hk',fun _ _ _ _ => hk''⟩
  obtain ⟨k,hk,hk'⟩ := D.pulse_mate D.hi.1.1
  exact ⟨k,D.ridge_all hk,hk'.2,fun _ hl hl' he => (hh ⟨_,hl,hl',he⟩).elim⟩

theorem select (hk : k ∈ D.ridge) (hp : D.pulse k ∉ F₃ ∙ D.pulse i) :
    ∃ w ∈ P, Apart F₃ v w ∧ x ⬝ᵥ a k *ᵥ w = 0 ∧ x ⬝ᵥ a n *ᵥ w ≠ 0 := by
  obtain ⟨u,hu,hu'⟩ := (D.point D.hn.1.1).1
  rw [mulVecLin_apply] at hu'
  let d := (x ⬝ᵥ a k *ᵥ u) / (x ⬝ᵥ a k *ᵥ v)
  have he : x ⬝ᵥ a n *ᵥ (u - d • v) ≠ 0 := by
    rw [mulVec_sub,mulVec_smul,D.vanish,smul_zero,sub_zero,hu']
    exact D.hq
  refine ⟨_,P.sub_mem hu (P.smul_mem d D.hv),⟨D.hv',fun hh => he ?_⟩,?_,he⟩
  · obtain ⟨r,hr⟩ := mem_span_singleton.mp hh
    rw [← hr,mulVec_smul,D.vanish,smul_zero,dotProduct_zero]
  rw [mulVec_sub,mulVec_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul,show d = _ from rfl,
    div_mul_cancel₀ _ (D.sees hk hp),sub_self]

end Glass

structure Prism (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m n : I) (g h v : V F₃) (i : I) (x y : V F₃) (k : I) (w : V F₃) : Prop
    extends Glass a b c P s f m n g h v i x y where
  hk : k ∈ toGlass.toSoloSix.toHinge.toPalette.toSextet.toFiveLeaves.ridge
  hk' : toGlass.toSoloSix.toHinge.toPalette.toSextet.pulse k ∉
    F₃ ∙ toGlass.toSoloSix.toHinge.toPalette.toSextet.pulse i
  special : ∀ l ∈ toGlass.toSoloSix.toHinge.toPalette.toSextet.toFiveLeaves.ridge,
    toGlass.toSoloSix.toHinge.toPalette.toSextet.pulse l ∉ F₃ ∙ toGlass.toSoloSix.toHinge.toPalette.toSextet.pulse i →
      toGlass.toSoloSix.toHinge.toPalette.toSextet.label l ∈ F₃ ∙ toGlass.toSoloSix.toHinge.toPalette.toSextet.label i →
      toGlass.toSoloSix.toHinge.toPalette.toSextet.label k ∈ F₃ ∙ toGlass.toSoloSix.toHinge.toPalette.toSextet.label i
  hw : w ∈ P
  apart_vw : Apart F₃ v w
  hwk : x ⬝ᵥ a k *ᵥ w = 0
  hwn : x ⬝ᵥ a n *ᵥ w ≠ 0

namespace Prism

variable (D : Prism a b c P s f m n g h v i x y k w)
include D

abbrev awake (_D : Prism a b c P s f m n g h v i x y k w) (l : I) := x ⬝ᵥ a l *ᵥ w ≠ 0

theorem two : ∃ l ∈ D.ridge, ∃ j ∈ D.ridge, l ≠ j ∧ D.awake l ∧ D.awake j := by
  obtain ⟨l,hl,j,hj,hlj,hl',hj',_⟩ := D.picked_two D.hw D.hwn
  exact ⟨l,D.ridge_all hl,j,D.ridge_all hj,hlj,hl',hj'⟩

theorem basis : Apart F₃ (D.pulse i) (D.pulse k) := ⟨D.live D.hi.1.1,D.hk'⟩

theorem awake_off (hl : l ∈ D.ridge) (ha : D.awake l) : D.label l ∉ F₃ ∙ D.label i := by
  intro hh
  obtain ⟨u,hu⟩ := mem_span_singleton.mp (D.special l hl (D.in_light hl D.hw ha) hh)
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hh
  obtain ⟨r,t,he⟩ := D.key D.hi.1.1.1 D.hk.1 D.basis hl.1
  let z := d • a l *ᵥ w - r • a i *ᵥ w - t • u • a k *ᵥ w
  have hc (z' : V F₃) :
      (D.label i ⬝ᵥ z') • z =
      (D.label l ⬝ᵥ z') • a l *ᵥ w - r • (D.label i ⬝ᵥ z') • a i *ᵥ w -
        t • (D.label k ⬝ᵥ z') • a k *ᵥ w := by
    rw [show z = _ from rfl,smul_sub,smul_sub,← hu,← hd,smul_dotProduct,smul_dotProduct,
      smul_eq_mul,smul_eq_mul,mul_smul,mul_smul,smul_comm d,smul_comm r,smul_comm u,
      smul_comm (D.label i ⬝ᵥ z') t]
  have hm := D.piece he D.hg' D.hw
  have hn := D.toPalette.flip.piece he D.hh' D.hw
  rw [← hc] at hm hn
  have h₀ := D.separate (((D.source m).smul_mem_iff (D.first_ne D.hi.1)).mp hm)
    (((D.source n).smul_mem_iff (D.dry.past D.hi.1.1)).mp hn)
  have he' := congrArg (x ⬝ᵥ ·) h₀
  simp only [z,dotProduct_sub,dotProduct_smul,D.hwk,D.trace_i D.hw,dotProduct_zero,
    smul_zero,sub_zero] at he'
  have hd' : d ≠ 0 := fun h => D.tag hl (by rw [← hd,h,zero_smul])
  exact smul_ne_zero hd' ha he'

abbrev tint (D : Prism a b c P s f m n g h v i x y k w) (l : I) := D.ink l *ᵥ y

theorem flash (hl : l ∈ D.ridge) (ha : D.awake l) :
    ∃ r d : F₃, r ≠ 0 ∧ (x ⬝ᵥ a l *ᵥ w) • D.tint l = d • w ∧
      (x ⬝ᵥ a l *ᵥ v) • D.tint l - r • D.tint k = d • v := by
  obtain ⟨r,t,he⟩ := D.key D.hi.1.1.1 D.hk.1 D.basis hl.1
  obtain ⟨Y,hY⟩ := D.pulse_surprise D.fabric_dim D.hi.1.1.1 D.hk.1 hl.1 he
  have hh (u) (hu : u ∈ P) := D.adjusted_all D.beam hu Y
  have hd := hh _ D.hw
  have hv := hh _ D.hv
  rw [D.three_vanish D.hi.1.1.1 D.hk.1 hl.1 hY,dy_project,dy_project,dy_project,
    D.trace_i D.hw,D.hwk,zero_smul,mulVec_zero,mulVec_zero,smul_zero,
    smul_zero,sub_zero,sub_zero,mulVec_smul] at hd
  rw [D.three_vanish D.hi.1.1.1 D.hk.1 hl.1 hY,dy_project,dy_project,dy_project,
    D.trace_i D.hv,zero_smul,mulVec_zero,smul_zero,sub_zero,mulVec_smul,
    mulVec_smul,← mul_smul] at hv
  refine ⟨_,_,mul_ne_zero ?_ (D.sees D.hk D.hk'),hd,hv⟩
  intro ht
  rw [ht,zero_smul,add_zero] at he
  exact D.in_light hl D.hw ha (mem_span_singleton.mpr ⟨r,he.symm⟩)

theorem bright_k : D.tint k ≠ 0 := by
  intro h
  have hz : dy y x ∈ perp (perp (⊥ : Family F₃)) := by
    refine mem_perp.mpr fun Y _ => ?_
    have hh := D.dyad_sum D.beam D.hw Y
    have hw' : w ≠ 0 := fun h => D.apart_vw.2 (by rw [h];exact zero_mem _)
    apply (smul_eq_zero_iff_left hw').mp
    rw [← hh]
    refine sum_eq_zero fun l hl => ?_
    rw [dy_project,mulVec_smul]
    by_cases ha : D.awake l
    · obtain ⟨r,d,_,hd,he⟩ := D.flash (Set.mem_toFinset.mp hl) ha
      rw [h,smul_zero,sub_zero] at he
      have h₀ : d = 0 := by
        by_contra ht
        apply D.apart_vw.2
        apply ((F₃ ∙ v).smul_mem_iff ht).mp
        rw [← hd]
        refine smul_mem _ _ (((F₃ ∙ v).smul_mem_iff (D.sees (Set.mem_toFinset.mp hl)
          (D.in_light (Set.mem_toFinset.mp hl) D.hw ha))).mp ?_)
        rw [he]
        exact smul_mem _ _ (mem_span_singleton_self _)
      rw [show (x ⬝ᵥ a l *ᵥ w) • D.ink l *ᵥ y = _ from hd,h₀,zero_smul,smul_zero]
    rw [show x ⬝ᵥ a l *ᵥ w = 0 from not_not.mp ha,zero_smul,smul_zero]
  rw [perp_perp,Submodule.mem_bot] at hz
  exact dy_ne D.hy D.hx' hz

theorem glow (hl : l ∈ D.ridge) (ha : D.awake l) :
    (x ⬝ᵥ a l *ᵥ v) • w - (x ⬝ᵥ a l *ᵥ w) • v ∈ F₃ ∙ D.tint k := by
  obtain ⟨r,d,hr,hd,he⟩ := D.flash hl ha
  have hd' : d ≠ 0 := by
    intro ht
    rw [ht,zero_smul] at hd he
    rw [(smul_eq_zero_iff_right ha).mp hd,smul_zero,zero_sub,neg_eq_zero] at he
    exact smul_ne_zero hr D.bright_k he
  apply ((F₃ ∙ _).smul_mem_iff hd').mp
  rw [smul_sub,smul_comm d,smul_comm d,← hd,← he,smul_sub,
    smul_comm (x ⬝ᵥ a l *ᵥ w) (x ⬝ᵥ a l *ᵥ v),sub_sub_cancel]
  exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _))

theorem common (hl : l ∈ D.ridge) (hj : j ∈ D.ridge)
    (hp : D.pulse l ∉ F₃ ∙ D.pulse i)
    (ha : D.awake l ↔ D.awake j) {d : F₃}
    (hd : x ⬝ᵥ a j *ᵥ v = d • (x ⬝ᵥ a l *ᵥ v)) :
    x ⬝ᵥ a j *ᵥ w = d • (x ⬝ᵥ a l *ᵥ w) := by
  by_cases hu : D.awake l
  · have hh : (x ⬝ᵥ a l *ᵥ v) • w - (x ⬝ᵥ a l *ᵥ w) • v ≠ 0 := by
      intro h
      apply D.apart_vw.2
      apply ((F₃ ∙ _).smul_mem_iff (D.sees hl hp)).mp
      rw [sub_eq_zero.mp h]
      exact smul_mem _ _ (mem_span_singleton_self _)
    obtain ⟨r,hr⟩ := mem_span_singleton.mp
      (Twin.line_of_mem (Twin.one _ _) (D.glow hl hu) hh (D.glow hj (ha.mp hu)))
    rw [smul_sub,← mul_smul,← mul_smul] at hr
    have hr' : r = d := by
      apply mul_right_cancel₀ (D.sees hl hp)
      rw [← smul_eq_mul d,← hd]
      by_contra ht
      apply D.apart_vw.2
      apply ((F₃ ∙ _).smul_mem_iff (sub_ne_zero.mpr ht)).mp
      rw [sub_smul,sub_eq_sub_iff_sub_eq_sub.mp hr]
      exact sub_mem (smul_mem _ _ (mem_span_singleton_self _))
        (smul_mem _ _ (mem_span_singleton_self _))
    rw [hr',hd,smul_eq_mul] at hr
    exact smul_left_injective F₃ D.hv' (sub_right_inj.mp hr).symm
  rw [show x ⬝ᵥ a j *ᵥ w = 0 from not_not.mp (mt ha.mpr hu),
    show x ⬝ᵥ a l *ᵥ w = 0 from not_not.mp hu,smul_zero]

theorem compare_band (hl : l ∈ D.toPalette.flip.band) (hj : j ∈ D.toPalette.flip.band)
    (hlj : l ≠ j) (ha : D.awake l ↔ D.awake j) : False := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.toPalette.flip.straight hl hj)
  let d := (D.last j)⁻¹ * (r * D.last l)
  have he : D.pulse j = r • D.pulse l + (0 : F₃) • D.pulse i := by
    rw [hr,zero_smul,add_zero]
  have hw (z) (hz : z ∈ P) : a j *ᵥ z - d • a l *ᵥ z ∈ D.source n := by
    have hh := D.toPalette.flip.piece he D.hh' hz
    rw [zero_smul,sub_zero] at hh
    apply ((D.source n).smul_mem_iff (D.dry.past hj.1)).mp
    rw [smul_sub,← mul_smul (D.last j),show d = _ from rfl,
      mul_inv_cancel_left₀ (D.dry.past hj.1),mul_smul]
    exact hh
  have hv : a j *ᵥ v = d • a l *ᵥ v := by
    have hh := D.dry.steady hl.1.1 D.hi.1.1.1 hj.1.1 he
    rw [zero_smul,sub_zero,sub_eq_zero] at hh
    rw [show d = _ from rfl,mul_smul,mul_smul,← hh,inv_smul_smul₀ (D.dry.past hj.1)]
  have hp := (D.toPalette.flip.free_pair hl D.hi.1).symm.2
  have he' := D.common hl.1 hj.1 hp ha
    (d := d) (by rw [hv,dotProduct_smul])
  obtain ⟨t,ht⟩ := mem_span_singleton.mp ((D.generated D.hn.1).le (hw _ D.hw))
  have ht' := congrArg (x ⬝ᵥ ·) ht
  rw [dotProduct_smul,dotProduct_sub,dotProduct_smul,he',sub_self] at ht'
  rw [(smul_eq_zero_iff_left D.hq).mp ht',zero_smul,eq_comm,sub_eq_zero] at ht
  refine D.bright hj.1 hl.1 (D.toPalette.flip.free_pair hj D.hi.1).symm.2 hlj.symm
    ⟨(span_singleton_le_iff_mem _ _).mpr (Twin.other_eq (D.tag hl.1) hl.2) hj.2,d,?_⟩
  intro u hu
  obtain ⟨r,t,rfl⟩ := D.apart_vw.expand D.plane D.hv D.hw hu
  rw [mulVec_add,mulVec_add,mulVec_smul,mulVec_smul,mulVec_smul,mulVec_smul,hv,ht,
    smul_add,smul_comm d r,smul_comm d t]

theorem band_two : D.toPalette.flip.band.ncard ≤ 2 := by
  by_contra! h
  obtain ⟨j,l,o,hj,hl,ho,hjl,hjo,hlo⟩ := (Set.two_lt_ncard_iff (Set.toFinite _)).mp h
  by_cases hj' : D.awake j
  · have hl' : ¬ D.awake l := fun h => D.compare_band hj hl hjl ⟨fun _ => h,fun _ => hj'⟩
    have ho' : ¬ D.awake o := fun h => D.compare_band hj ho hjo ⟨fun _ => h,fun _ => hj'⟩
    exact D.compare_band hl ho hlo (iff_of_false hl' ho')
  have hl' : D.awake l := by_contra fun h => D.compare_band hj hl hjl (iff_of_false hj' h)
  have ho' : D.awake o := by_contra fun h => D.compare_band hj ho hjo (iff_of_false hj' h)
  exact D.compare_band hl ho hlo (iff_of_true hl' ho')

theorem different (hl : l ∈ D.front) (hj : j ∈ D.front)
    (hlj : l ≠ j) (hl' : D.label l ∉ F₃ ∙ D.label i) (hj' : D.label j ∉ F₃ ∙ D.label i) :
    False := by
  have he : D.label l ∈ F₃ ∙ D.label j := by
    have hr : D.ratio l = D.ratio j := by
      have hh := D.ratio_ne D.hi
      have hl' := Scalar.opposite (D.ratio_ne (D.dry.turns hl)) hh
        (fun h => hl' (D.same_ratio hl D.hi.1 h))
      have hj' := Scalar.opposite (D.ratio_ne (D.dry.turns hj)) hh
        (fun h => hj' (D.same_ratio hj D.hi.1 h))
      exact hl'.trans hj'.symm
    exact D.same_ratio hl hj hr
  have hp : D.pulse l ∉ F₃ ∙ D.pulse i := fun h => hl' (D.blind hl.1 h).1
  exact D.off_deck (D.twin.label_deck hj.1 hl.1 (D.not_together hl hj.1 hlj he hp)
    (Twin.other_eq (D.tag hl.1) he) D.hi.1.1 (fun h => hl' (Twin.other_eq (D.tag D.hi.1.1) h)))

theorem awake_pair : D.toPalette.flip.band.Nonempty ∧
    ∃ l ∈ D.front, D.label l ∉ F₃ ∙ D.label i := by
  obtain ⟨l,hl,j,hj,hlj,hl',hj'⟩ := D.two
  by_cases hu : D.label l ∈ F₃ ∙ D.label n
  · have hh : j ∈ D.front := ⟨hj,fun h => D.compare_band ⟨hl,hu⟩ ⟨hj,h⟩ hlj (iff_of_true hl' hj')⟩
    exact ⟨⟨l,hl,hu⟩,j,hh,D.awake_off hj hj'⟩
  have hh : D.label j ∈ F₃ ∙ D.label n := by_contra fun h =>
    D.different ⟨hl,hu⟩ ⟨hj,h⟩ hlj (D.awake_off hl hl') (D.awake_off hj hj')
  exact ⟨⟨j,hj,hh⟩,l,⟨hl,hu⟩,D.awake_off hl hl'⟩

theorem impossible : False := by
  obtain ⟨hb,l,hl,hl'⟩ := D.awake_pair
  have he : ¬ D.source l ≤ D.twin.deck :=
    fun h => D.off_deck (D.put hb D.hi.1 hl le_sup_left h)
  have hc : (D.front \ {l}).ncard ≤ 2 := by
    refine D.one_read (fun _ hj => hj.1.1.1.1) (Edge.one_read_of_one_form ⟨a i,fun j hj => ?_⟩)
    have hh : D.label j ∈ F₃ ∙ D.label i := by_contra (fun h => D.different hj.1 hl hj.2 h hl')
    have hp : D.pulse j ∈ F₃ ∙ D.pulse i := by_contra fun h =>
      he (D.twin.label_deck hj.1.1 D.hi.1.1 ⟨D.live hj.1.1,
        fun ht => h (Twin.other_eq (D.live D.hi.1.1) ht)⟩ hh hl.1 hl')
    obtain ⟨r,hr⟩ := (D.blind hj.1.1 hp).2
    exact ⟨r,fun u hu => (hr _ hu).symm⟩
  have hh : D.toPalette.flip.band.ncard + D.front.ncard = 6 :=
    D.toPalette.flip.band_count.trans D.ridge_six
  have := D.band_two
  have := delete_size hl
  omega

end Prism

namespace SoloSix

variable (D : SoloSix a b c P s f m n g h v)
include D

theorem fresh (ha : ¬ D.band.Nonempty) (hi : i ∈ D.front) {B : M F₃}
    (E : Echo a b c P s f i j B Y) : False := by
  obtain ⟨x,hx,hx',y,hy,hX⟩ := E.beam
  have W := D.wash ha
  have hp : D.lead m ∉ D.source i := W.dry D.twin hi hx hx' hy hX
  have hq : D.lead n ∉ D.source i := D.flip.invisible hi.1 ha hx hx' hy hX
  have ht (z) (hz : z ∉ D.source i) : x ⬝ᵥ z ≠ 0 := by
    intro he
    apply hz
    rw [← normal_normal (D.source i),normal_mem]
    intro r hr
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp
      (Twin.line_of_mem (normal_line (D.source_dim hi.1.1)).le hx hx' hr)
    rw [dotProduct_smul,dotProduct_comm,he,smul_zero]
  have H : Glass a b c P s f m n g h v i x y :=
    ⟨D,ha,W.turns hi,hx,hx',hy,hX,ht _ hp,ht _ hq⟩
  obtain ⟨k,hk,hk',hs⟩ := H.pick
  obtain ⟨w,hw,hvw,hwk,hwn⟩ := H.select hk hk'
  exact Prism.impossible (show Prism a b c P s f m n g h v i x y k w from
    ⟨H,hk,hk',hs,hw,hvw,hwk,hwn⟩)

theorem carry_v (hi : i ∈ D.regular) (hj : j ∈ D.regular) (hl : l ∈ D.regular)
    {r t : F₃} (he : D.pulse l = r • D.pulse i + t • D.pulse j) :
    D.last l • a l *ᵥ v - r • D.last i • a i *ᵥ v - t • D.last j • a j *ᵥ v = 0 := by
  obtain ⟨Y,hY⟩ := D.pulse_surprise D.fabric_dim hi hj hl he
  have hh := D.hit_label D.hv Y
  rw [D.three_vanish hi hj hl hY,D.vanish,smul_zero,add_zero] at hh
  exact hh

theorem color_span (hi : i ∈ D.front) (hj : j ∈ D.front)
    (he : D.label i ∈ F₃ ∙ D.label j) (hl : l ∈ D.ridge) {r t : F₃}
    (hp : D.pulse l = r • D.pulse i + t • D.pulse j) (hc : D.label l ∉ F₃ ∙ D.label j) : a l *ᵥ v ∈ D.source m := by
  have he' : D.last i = D.ratio j * D.first i := by
    obtain ⟨d,hd⟩ := mem_span_singleton.mp he
    rw [Hinge.last,Hinge.first,← hd,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,
      mul_left_comm,Hinge.ratio,div_mul_cancel₀ _ (D.first_ne hj)]
  have hj' : D.last j = D.ratio j * D.first j :=
    (div_mul_cancel₀ _ (D.first_ne hj)).symm
  have hl' : D.last l - D.ratio j * D.first l ≠ 0 := by
    intro h
    apply hc
    rw [D.tones hl.1.1,D.normalized hj]
    refine mem_span_singleton.mpr ⟨D.first l / D.first j,?_⟩
    rw [← mul_smul,div_mul_cancel₀ _ (D.first_ne hj),smul_add,← mul_smul,
      sub_eq_zero.mp h,mul_comm (D.ratio j)]
  have hh := D.carry_v hi.1.1 hj.1.1 hl.1 hp
  rw [he',hj',mul_smul,mul_smul,smul_comm r (D.ratio j),smul_comm t (D.ratio j)] at hh
  have hu : D.first l • a l *ᵥ v - r • D.first i • a i *ᵥ v -
      t • D.first j • a j *ᵥ v ∈ D.source m := D.piece hp D.hg' D.hv
  have ht := neg_mem ((D.source m).smul_mem (D.ratio j) hu)
  apply ((D.source m).smul_mem_iff hl').mp
  rw [sub_smul,mul_smul]
  convert ht using 1
  rw [smul_sub,smul_sub]
  rw [sub_eq_zero,sub_eq_iff_eq_add] at hh
  rw [hh]
  abel

theorem color_chord (hi : i ∈ D.front) (hj : j ∈ D.front)
    (hp : Apart F₃ (D.pulse i) (D.pulse j)) (he : D.label i ∈ F₃ ∙ D.label j)
    (hl : l ∈ D.ridge) (hc : D.label l ∉ F₃ ∙ D.label j) : a l *ᵥ v ∈ D.source m := by
  obtain ⟨r,t,ht⟩ := D.key hi.1.1 hj.1.1 hp hl.1
  exact D.color_span hi hj he hl ht hc

theorem same_hue_basis (ha : ¬ D.band.Nonempty) (hi : i ∈ D.front) (hj : j ∈ D.front)
    (hij : i ≠ j) (he : D.label i ∈ F₃ ∙ D.label j) : Apart F₃ (D.pulse i) (D.pulse j) := by
  refine ⟨D.live hi.1,fun hp => ?_⟩
  have hh := D.equal_pulse ((D.wash ha).turns hj) hi.1 hp (Twin.other_eq (D.tag hi.1) he)
  obtain ⟨_,_,E,_⟩ := D.echo hj.1 hi.1 hij.symm hh
  exact D.fresh ha hj E

theorem front_basis (ha : ¬ D.band.Nonempty) (hb : D.toPalette.flip.band.Nonempty) :
    ∃ i ∈ D.front, ∃ j ∈ D.front, Apart F₃ (D.pulse i) (D.pulse j) ∧
      D.label i ∈ F₃ ∙ D.label j := by
  obtain ⟨i,hi,j,hj,hij,he⟩ := D.hue_pair (fun _ hi => (D.wash ha).turns hi) (D.front_many hb)
  exact ⟨i,hi,j,hj,D.same_hue_basis ha hi hj hij he,he⟩

theorem back (ha : ¬ D.band.Nonempty) (hl : l ∈ D.toPalette.flip.band) :
    D.source l = D.twin.deck ∧ a l *ᵥ v ∈ D.source m := by
  obtain ⟨i,hi,j,hj,hp,he⟩ := D.front_basis ha ⟨l,hl⟩
  have hh : D.label l ∉ F₃ ∙ D.label j :=
    fun h => hj.2 ((span_singleton_le_iff_mem _ _).mpr hl.2 (Twin.other_eq (D.tag hl.1) h))
  exact ⟨Submodule.eq_of_le_of_finrank_le (D.twin.label_deck hi.1 hj.1 hp he hl.1 hh)
    (by rw [D.twin.deck_dim,D.source_dim hl.1.1]),D.color_chord hi hj hp he hl.1 hh⟩

theorem out_front (ha : ¬ D.band.Nonempty) (hb : D.toPalette.flip.band.Nonempty)
    (hi : i ∈ D.front) : ¬ D.source i ≤ D.twin.deck := by
  obtain ⟨k,hk,hk'⟩ := D.twin.outside hb
  by_cases hh : D.label k ∈ F₃ ∙ D.label n
  · exact (hk' (D.back ha ⟨hk,hh⟩).1.le).elim
  exact fun h => hk' (D.put hb ⟨hk,hh⟩ hi le_sup_left h)

theorem three_back (ha : ¬ D.band.Nonempty) (hb : D.toPalette.flip.band.Nonempty) :
    3 ≤ D.toPalette.flip.band.ncard := by
  obtain ⟨k,hk⟩ := hb
  have hh (i j) (hi : i ∈ D.front) (hj : j ∈ D.front)
      (hij : i ≠ j) : D.pulse i ∉ F₃ ∙ D.pulse j := by
    intro hp
    by_cases hu : D.label i ∈ F₃ ∙ D.label j
    · exact (D.same_hue_basis ha hj hi hij.symm (Twin.other_eq (D.tag hi.1) hu)).2 hp
    have hu := D.twin.carry hi.1 hj.1 hp hu
    exact D.out_front ha ⟨k,hk⟩ hi (Submodule.eq_of_le_of_finrank_le
      (show D.twin.deck ≤ D.source i from sup_le hu.1 hu.2)
      (by rw [D.source_dim hi.1.1,D.twin.deck_dim])).ge
  have ht : insert k D.front ⊆ D.ridge := Set.insert_subset hk.1 (Set.sep_subset _ _)
  have he := D.pulse_count ht (fun i hi j hj hij => by
    rcases hi with h|hi
    · rcases hj with h'|hj
      · exact (hij ((show i = k from h).trans (show j = k from h').symm)).elim
      rw [show i = k from h]
      exact (D.toPalette.flip.free_pair hk hj).symm.2
    rcases hj with h|hj
    · rw [show j = k from h]
      exact (D.toPalette.flip.free_pair hk hi).2
    exact hh i j hi hj hij)
  have hk' : k ∉ D.front := fun h => h.2 hk.2
  rw [Set.ncard_insert_of_notMem hk'] at he
  have hh : D.toPalette.flip.band.ncard + D.front.ncard = 6 :=
    D.toPalette.flip.band_count.trans D.ridge_six
  omega

section

variable {σ τ : I → F₃} (U : Unison a b c P s f n D.toPalette.flip.band σ τ)
include U

theorem unique_back (ha : ¬ D.band.Nonempty)
    (hi : i ∈ D.toPalette.flip.band) (hj : j ∈ D.toPalette.flip.band) (hij : i ≠ j)
    (hw : w ∈ P) (hb : Apart F₃ v w) (he : U.input i *ᵥ w = U.input j *ᵥ w) : False := by
  have hh : D.copies i j := by
    refine ⟨(span_singleton_le_iff_mem _ _).mpr (Twin.other_eq (D.tag hj.1) hj.2) hi.2,
      (σ i)⁻¹ * σ j,fun z hz => ?_⟩
    have hu : U.input i *ᵥ z = U.input j *ᵥ z := by
      obtain ⟨r,t,rfl⟩ := hb.expand D.plane D.hv hw hz
      have hv := U.fixed_input D.hm D.apart.symm.2 D.hv (D.wash ha).zero hi hj
      rw [mulVec_add,mulVec_add,mulVec_smul,mulVec_smul,mulVec_smul,mulVec_smul,hv,he]
    rw [Unison.input,Unison.input,smul_mulVec,smul_mulVec] at hu
    rw [mul_smul,← hu,inv_smul_smul₀ (U.left hi)]
  obtain ⟨_,_,E,_⟩ := D.echo hi.1 hj.1 hij hh
  obtain ⟨x,hx,hx',y,hy,hX⟩ := E.beam
  exact D.flip.invisible hi.1 ha hx hx' hy hX ((D.back ha hi).1.ge
    (mem_sup_right (D.point D.hn.1.1).1))

theorem back_opposite (ha : ¬ D.band.Nonempty)
    (hi : i ∈ D.toPalette.flip.band) (hj : j ∈ D.toPalette.flip.band) (hij : i ≠ j)
    (hw : w ∈ P) (hb : Apart F₃ v w) (he : U.input i *ᵥ w = U.pos) :
    U.input j *ᵥ w = -U.pos := by
  have hh := U.shift hj hi hw
  rw [he] at hh
  obtain ⟨r,hr⟩ := mem_span_singleton.mp
    ((Submodule.sub_mem_iff_left _ (mem_span_singleton_self _)).mp hh)
  have hw' : w ≠ 0 := fun h => hb.2 (by rw [h];exact zero_mem _)
  have hr' : r ≠ 0 := fun h => U.inject hj hw hw' (by rw [← hr,h,zero_smul])
  have ht : r ≠ 1 := fun h => D.unique_back U ha hi hj hij hw hb
    (by rw [he,← hr,h,one_smul])
  rw [← hr,Scalar.opposite hr' one_ne_zero ht,neg_one_smul]

end

theorem blank_back (ha : ¬ D.band.Nonempty) : ¬ D.toPalette.flip.band.Nonempty := by
  intro hb
  obtain ⟨σ,τ,U⟩ := D.toPalette.flip.unison hb
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := (Set.two_lt_ncard_iff (Set.toFinite _)).mp
    (D.three_back ha hb)
  obtain ⟨w,hw,he⟩ := (U.image hi).ge ((D.back ha hi).1.ge
    (mem_sup_right (D.point D.hn.1.1).1))
  change U.input i *ᵥ w = U.pos at he
  have hh : Apart F₃ v w := by
    refine ⟨D.hv',fun h => ?_⟩
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp h
    apply D.axes
    refine Submodule.eq_of_le_of_finrank_le ?_ (by rw [D.one_source D.hn.1,D.one_source D.hm.1])
    rw [D.generated D.hn.1,span_singleton_le_iff_mem]
    change U.pos ∈ D.source m
    rw [← he,mulVec_smul,Unison.input,smul_mulVec]
    exact smul_mem _ _ (smul_mem _ _ (D.back ha hi).2)
  exact D.unique_back U ha hj hk hjk hw hh
    ((D.back_opposite U ha hi hj hij hw hh he).trans
      (D.back_opposite U ha hi hk hik hw hh he).symm)

theorem blank_front (ha : ¬ D.band.Nonempty) (hi : i ∈ D.ridge) : i ∈ D.front :=
  (D.toPalette.front_all (D.blank_back ha)).ge hi

theorem collinear (ha : ¬ D.band.Nonempty) (hi : i ∈ D.ridge) (hj : j ∈ D.ridge)
    (hij : i ≠ j) (hp : D.pulse i ∈ F₃ ∙ D.pulse j) : a i *ᵥ v ∈ D.source m := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp hp
  have he : D.pulse i = r • D.pulse j + (0 : F₃) • D.pulse j :=
    by rw [hr,zero_smul,add_zero]
  let hj' := D.blank_front ha hj
  exact D.color_span hj' hj' (mem_span_singleton_self _) hi he
    (fun h => (D.same_hue_basis ha hj' (D.blank_front ha hi) hij.symm
      (Twin.other_eq (D.tag hi) h)).2 hp)

theorem one_ray (hi : i ∈ D.ridge) (hj : j ∈ D.ridge)
    (hi' : a i *ᵥ v ∈ D.source m) (hj' : a j *ᵥ v ∈ D.source m) :
    D.pulse j ∈ F₃ ∙ D.pulse i := by
  by_contra ht
  obtain ⟨l,hl,hl'⟩ := D.sight D.marked_m D.hv D.hv'
  obtain ⟨r,t,he⟩ := D.key hi.1 hj.1 ⟨D.live hi,ht⟩ hl.1
  by_cases hh : D.last l = 0
  · have hl'' : D.first l ≠ 0 := by
      intro h
      exact D.tag hl (by rw [D.tones hl.1.1,h,hh,zero_smul,zero_add,zero_smul])
    have hu := D.piece he D.hg' D.hv
    exact hl' (((D.source m).smul_mem_iff hl'').mp ((Submodule.sub_mem_iff_left _
      (smul_mem _ r (smul_mem _ _ hi'))).mp ((Submodule.sub_mem_iff_left _
      (smul_mem _ t (smul_mem _ _ hj'))).mp hu)))
  have hh' := D.carry_v hi.1 hj.1 hl.1 he
  rw [sub_eq_zero,sub_eq_iff_eq_add] at hh'
  apply hl'
  apply ((D.source m).smul_mem_iff hh).mp
  rw [hh']
  exact add_mem (smul_mem _ _ (smul_mem _ _ hj')) (smul_mem _ _ (smul_mem _ _ hi'))

theorem have_band : D.band.Nonempty := by
  by_contra ha
  let t := {i ∈ D.ridge | a i *ᵥ v ∈ D.source m}
  have ht : t ⊆ D.ridge := Set.sep_subset _ _
  have small : t.ncard ≤ 2 := by
    by_contra! h
    obtain ⟨i,hi,j,hj,hij,he⟩ := D.hue_pair (fun _ hi =>
      (D.wash ha).turns (D.blank_front ha (ht hi))) h
    exact (D.same_hue_basis ha (D.blank_front ha hi.1) (D.blank_front ha hj.1) hij he).2
      (D.one_ray hi.1 hj.1 hi.2 hj.2)
  have he := Set.ncard_sdiff_add_ncard_of_subset ht
  rw [D.ridge_six] at he
  have hh : ∀ i ∈ D.ridge \ t, ∀ j ∈ D.ridge, i ≠ j → D.pulse i ∉ F₃ ∙ D.pulse j :=
    fun i hi j hj hij hp => hi.2 ⟨hi.1,D.collinear ha hi.1 hj hij hp⟩
  rcases t.eq_empty_or_nonempty with h|⟨k,hk⟩
  · rw [h,Set.sdiff_empty] at hh
    exact Nat.not_succ_le_self _ (le_trans (show 5 ≤ D.ridge.ncard by rw [D.ridge_six]; decide)
      (D.pulse_count (Set.Subset.refl _) hh))
  have hk' : k ∉ D.ridge \ t := fun h => h.2 hk
  have hs : insert k (D.ridge \ t) ⊆ D.ridge := Set.insert_subset hk.1 Set.sdiff_subset
  have hu := D.pulse_count hs (fun i hi j hj hij => by
    rcases hi with h|hi
    · rcases hj with h'|hj
      · exact (hij ((show i = k from h).trans (show j = k from h').symm)).elim
      exact fun he => hh j hj i ((show i = k from h) ▸ hk.1) hij.symm
        (Twin.other_eq (D.live ((show i = k from h) ▸ hk.1)) he)
    exact hh i hi j (hs hj) hij)
  rw [Set.ncard_insert_of_notMem hk'] at hu
  omega

end SoloSix

namespace Sextet

variable (D : Sextet a b c P s f)
include D

variable {u₀ : V F₃}

omit D in
theorem spread_line (hQ : 2 ≤ finrank F₃ Q) (hu : u₀ ∉ Q) (y : V F₃) :
    ∃ r : F₃, y - r • u₀ ∈ Q := by
  have he : Q ⊔ F₃ ∙ u₀ = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have ht := finrank_lt_finrank_of_lt (show Q < Q ⊔ F₃ ∙ u₀ from
      lt_of_le_not_ge le_sup_left (fun h => hu (h (mem_sup_right (mem_span_singleton_self _)))))
    have hh := finrank_le (Q ⊔ F₃ ∙ u₀)
    rw [dimV] at hh ⊢
    omega
  obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp (he.ge (show y ∈ ⊤ from mem_top))
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hw
  exact ⟨r,by rwa [add_sub_cancel_right]⟩

omit D in
theorem collapse_line (hQ : 2 ≤ finrank F₃ Q) (hv : v ≠ 0)
    (hX : Q ≤ X.mulVecLin.ker) (hY : Q ≤ Y.mulVecLin.ker)
    (he : X *ᵥ u₀ = v) (z : V F₃) :
    ∃ r : F₃, X *ᵥ z = r • v ∧ Y *ᵥ z = r • Y *ᵥ u₀ := by
  have hu : u₀ ∉ Q := fun h => hv (he.symm.trans (hX h))
  obtain ⟨r,hr⟩ := spread_line hQ hu z
  have ht : X *ᵥ (z - r • u₀) = 0 := hX hr
  have hh : Y *ᵥ (z - r • u₀) = 0 := hY hr
  rw [mulVec_sub,mulVec_smul,he,sub_eq_zero] at ht
  rw [mulVec_sub,mulVec_smul,sub_eq_zero] at hh
  exact ⟨r,ht,hh⟩

omit D in
theorem mismatch (hQ : 2 ≤ finrank F₃ Q) (ha : Apart F₃ v w)
    (hY : Q ≤ (Y-X).mulVecLin.ker) (hZ : Q ≤ (Z-X).mulVecLin.ker)
    {r t e : F₃} (he : e ≠ 0)
    (hu : (Y-X) *ᵥ u₀ = v) (hz : (Y-X) *ᵥ z = 0)
    (hl : e • Z *ᵥ u₀ - X *ᵥ u₀ = 0) (hm : e • Z *ᵥ z - X *ᵥ z = v)
    (hx : (Y-X) *ᵥ x + r • Y *ᵥ u₀ = w) (hy : (Y-X) *ᵥ y + r • Y *ᵥ z = 0)
    (hy' : (Z-X) *ᵥ y + t • Z *ᵥ z = w) : False := by
  obtain ⟨a,ha',_⟩ := collapse_line hQ ha.1 hY hZ hu x
  obtain ⟨b,hb,hb'⟩ := collapse_line hQ ha.1 hY hZ hu y
  obtain ⟨d,hd,hd'⟩ := collapse_line hQ ha.1 hY hZ hu z
  have hd0 : d = 0 := (smul_eq_zero_iff_left ha.1).mp (hd.symm.trans hz)
  rw [hd0,zero_smul,sub_mulVec,sub_eq_zero] at hd'
  rw [sub_mulVec,sub_eq_zero] at hz
  have e0 : e ≠ 1 := fun h => ha.1 (by rw [← hm,h,one_smul,hd',sub_self])
  rw [Scalar.opposite he one_ne_zero e0,neg_one_smul] at hl hm
  have thrice (p : V F₃) : -p - p = p := by
    have hh := Scalar.triple p
    rw [sub_eq_add_neg,← neg_add,neg_eq_iff_add_eq_zero]
    exact hh
  rw [hd',thrice] at hm
  rw [hz,hm,hb,← add_smul] at hy
  have hb0 : b = -r := eq_neg_of_add_eq_zero_left ((smul_eq_zero_iff_left ha.1).mp hy)
  rw [sub_eq_zero,neg_eq_iff_eq_neg] at hl
  rw [hb',sub_mulVec,hl,thrice,hb0,neg_smul,hd',hm] at hy'
  rw [ha',show Y *ᵥ u₀ = v + X *ᵥ u₀ from sub_eq_iff_eq_add.mp (by rwa [← sub_mulVec]),
    smul_add] at hx
  have hw : w + w ∈ F₃ ∙ v := by
    have hh := congrArg₂ (· + ·) hx hy'
    rw [← hh,add_assoc,add_assoc (r • _),← add_assoc (r • X *ᵥ _),add_neg_cancel,zero_add]
    exact add_mem (smul_mem _ _ (mem_span_singleton_self _)) (add_mem
      (smul_mem _ _ (mem_span_singleton_self _)) (smul_mem _ _ (mem_span_singleton_self _)))
  exact ha.2 ((eq_neg_of_add_eq_zero_right (Scalar.triple w)).symm ▸ neg_mem hw)

end Sextet

section

variable {σ τ : I → F₃}

namespace Unison

variable (D : Unison a b c P s f m t σ τ)
include D

abbrev chord (D : Unison a b c P s f m t σ τ) (i : I) := (D.cost i)⁻¹ • b i

theorem chord_host (hi : i ∈ t) : D.chord i ∈ D.host :=
  smul_mem _ _ (mem_hull b (D.regulars hi))

theorem chord_hit (hi : i ∈ t) (hk : k ∈ t) (hik : i ≠ k) : D.delta i k (D.chord i) = 1 := by
  rw [chord,delta,smul_mul_assoc,trace_smul,← delta,D.value hi hk (D.regulars hi),
    ite_eq_left rfl,ite_eq_right hik,sub_zero,smul_eq_mul,inv_mul_cancel₀ (D.bright hi)]

theorem chord_hush (hi : i ∈ t) (hk : k ∈ t) (hl : l ∈ t) (hli : l ≠ i) (hlk : l ≠ k) :
    D.delta i k (D.chord l) = 0 := by
  rw [chord,delta,smul_mul_assoc,trace_smul,← delta,D.value hi hk (D.regulars hl),
    ite_eq_right hli,ite_eq_right hlk,sub_zero,smul_zero]

theorem chord_shift (hi : i ∈ t) (hj : j ∈ t) (hv : v ∈ P) (hv' : v ≠ 0)
    (hu : D.input i *ᵥ v ∈ F₃ ∙ D.pos) (hw : w ∈ P) :
    ∃ r : F₃, ∀ X ∈ D.host,
      D.gap j i *ᵥ X *ᵥ D.input i *ᵥ w +
      r • D.output j *ᵥ X *ᵥ D.input i *ᵥ v = D.delta j i X • w := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp
    (Twin.line_of_mem (Twin.one _ D.pos) hu (D.inject hi hv hv') (D.shift hj hi hw))
  refine ⟨r,fun X hX => ?_⟩
  have hh := D.sound hj hi hw hX
  rw [← eq_sub_iff_add_eq.mp hr,mulVec_add,mulVec_smul,mulVec_add,mulVec_smul] at hh
  rw [gap,sub_mulVec,← hh]
  abel

theorem chord_shade (hi : i ∈ t) (hj : j ∈ t) (hv : v ∈ P) (hv' : v ≠ 0)
    (hu : D.input i *ᵥ v ∈ F₃ ∙ D.pos) (hw : w ∈ P) :
    (D.atPoint D.pos).map (BasisCase.pick (D.input i *ᵥ w)) ≤ (D.gap j i).mulVecLin.ker := by
  rintro _ ⟨X,hX,rfl⟩
  have he (z) (hz : z ∈ F₃ ∙ D.pos) : X *ᵥ z = 0 := by
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp hz
    rw [mulVec_smul,show X *ᵥ D.pos = 0 from hX.2,smul_zero]
  have hh := D.sound hj hi hv hX.1
  have hj' := (Submodule.sub_mem_iff_left _ hu).mp (D.shift hj hi hv)
  rw [he _ hu,he _ hj',mulVec_zero,mulVec_zero,sub_zero] at hh
  obtain ⟨r,hr⟩ := D.chord_shift hi hj hv hv' hu hw
  change D.gap j i *ᵥ X *ᵥ D.input i *ᵥ w = 0
  have hs := hr X hX.1
  rw [he _ hu,mulVec_zero,smul_zero,add_zero,(smul_eq_zero_iff_left hv').mp hh.symm,zero_smul] at hs
  exact hs

theorem chord_clash (hi : i ∈ t) (hj : j ∈ t) (hk : k ∈ t)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hv : v ∈ P) (hv' : v ≠ 0) (hw : w ∈ P) (ha : Apart F₃ v w)
    (hQ : 2 ≤ finrank F₃ ((D.atPoint D.pos).map (BasisCase.pick (D.input i *ᵥ w))))
    (hu : D.input i *ᵥ v ∈ F₃ ∙ D.pos) (he : D.input j *ᵥ v = D.input i *ᵥ v) :
    False := by
  have hk' := (Submodule.sub_mem_iff_left _ hu).mp (D.shift hk hi hv)
  obtain ⟨e,he'⟩ := mem_span_singleton.mp
    (Twin.line_of_mem (Twin.one _ D.pos) hu (D.inject hi hv hv') hk')
  have he₀ : e ≠ 0 := fun h => D.inject hk hv hv' (by rw [← he',h,zero_smul])
  obtain ⟨r,hr⟩ := D.chord_shift hi hj hv hv' hu hw
  obtain ⟨d,hd⟩ := D.chord_shift hi hk hv hv' hu hw
  have h₁ := D.sound hj hi hv (D.chord_host hj)
  have h₂ := D.sound hj hi hv (D.chord_host hk)
  have h₃ := D.sound hk hi hv (D.chord_host hj)
  have h₄ := D.sound hk hi hv (D.chord_host hk)
  rw [he,D.chord_hit hj hi hij.symm,one_smul,← sub_mulVec] at h₁
  rw [he,D.chord_hush hj hi hk hjk.symm hik.symm,zero_smul,← sub_mulVec] at h₂
  rw [← he',D.chord_hush hk hi hj hjk hij.symm,zero_smul,mulVec_smul,mulVec_smul] at h₃
  rw [← he',D.chord_hit hk hi hik.symm,one_smul,mulVec_smul,mulVec_smul] at h₄
  have h₅ := hr _ (D.chord_host hj)
  have h₆ := hr _ (D.chord_host hk)
  have h₇ := hd _ (D.chord_host hk)
  rw [D.chord_hit hj hi hij.symm,one_smul] at h₅
  rw [D.chord_hush hj hi hk hjk.symm hik.symm,zero_smul] at h₆
  rw [D.chord_hit hk hi hik.symm,one_smul] at h₇
  exact Sextet.mismatch hQ ha (D.chord_shade hi hj hv hv' hu hw)
    (D.chord_shade hi hk hv hv' hu hw) he₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇

end Unison

end

namespace SoloSix

variable (D : SoloSix a b c P s f m n g h v)
include D

variable {σ τ : I → F₃} (U : Unison a b c P s f m D.band σ τ)
include U

omit U in
theorem dark_two :
    2 ≤ finrank F₃ ((D.atPoint (D.lead m)).map (BasisCase.pick (D.lead n))) := by
  have hh : D.atPoint (D.lead m) ⊓ (BasisCase.pick (D.lead n)).ker = ⊥ := by
    refine eq_bot_iff.mpr fun X hX => (Submodule.mem_bot _).mpr ?_
    exact D.twin.joint_zero hX.1.1 hX.1.2 hX.2
  have hu := dim_map (BasisCase.pick (D.lead n)) (D.atPoint (D.lead m))
  rw [hh,finrank_bot,add_zero] at hu
  rw [hu]
  exact D.two_hidden D.marked_m

theorem clasp (hi : i ∈ D.band) (hj : j ∈ D.band) (hk : k ∈ D.band)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hu : U.input i *ᵥ v ∈ D.source m) (he : U.input j *ᵥ v = U.input i *ᵥ v)
    (ht : D.source i = D.twin.deck) : False := by
  obtain ⟨w,hw,hw'⟩ := (U.image hi).ge (ht.ge (mem_sup_right (D.point D.hn.1.1).1))
  change U.input i *ᵥ w = D.lead n at hw'
  rw [D.generated D.hm.1] at hu
  refine U.chord_clash hi hj hk hij hik hjk D.hv D.hv' hw ⟨D.hv',?_⟩
      (by rw [hw'];exact D.dark_two) hu he
  intro hh
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hh
  apply D.twin.axis.2
  rw [SplitSix.tip,← hw',mulVec_smul]
  exact smul_mem _ _ hu

theorem clasp_small (ht : ∀ i ∈ D.band, D.source i = D.twin.deck ∧ a i *ᵥ v ∈ D.source m) :
    D.band.ncard ≤ 2 := by
  have he (i) (hi : i ∈ D.band) : U.input i *ᵥ v ∈ D.source m := by
    rw [Unison.input,smul_mulVec]
    exact smul_mem _ _ (ht i hi).2
  by_contra! h
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := (Set.two_lt_ncard_iff (Set.toFinite _)).mp h
  by_cases hh : U.input j *ᵥ v = U.input i *ᵥ v
  · exact D.clasp U hi hj hk hij hik hjk (he i hi) hh (ht i hi).1
  by_cases hh' : U.input k *ᵥ v = U.input i *ᵥ v
  · exact D.clasp U hi hk hj hik hij hjk.symm (he i hi) hh' (ht i hi).1
  have Scalar.opposite (l) (hl : l ∈ D.band) (hne : U.input l *ᵥ v ≠ U.input i *ᵥ v) :
      U.input l *ᵥ v = -(U.input i *ᵥ v) := by
    obtain ⟨r,hr⟩ := mem_span_singleton.mp (Twin.line_of_mem (D.one_source D.hm.1).le
      (he i hi) (U.inject hi D.hv D.hv') (he l hl))
    have hr' : r ≠ 0 := fun h => U.inject hl D.hv D.hv' (by rw [← hr,h,zero_smul])
    have hr₀ : r ≠ 1 := fun h => hne (by rw [← hr,h,one_smul])
    rw [← hr,Scalar.opposite hr' one_ne_zero hr₀,neg_one_smul]
  exact D.clasp U hj hk hi hjk hij.symm hik.symm (he j hj)
    ((Scalar.opposite k hk hh').trans (Scalar.opposite j hj hh).symm) (ht j hj).1

end SoloSix

namespace SoloSix

variable (D : SoloSix a b c P s f m n g h v)
include D

abbrev other (D : SoloSix a b c P s f m n g h v) := D.toPalette.flip.front

theorem no_back : ¬ D.toPalette.flip.band.Nonempty := D.twin.not_both D.have_band

theorem all_front (hi : i ∈ D.ridge) : i ∈ D.front :=
  (D.toPalette.front_all D.no_back).ge hi

theorem turn (hi : i ∈ D.other) : i ∈ D.mixed := ⟨D.all_front hi.1,hi⟩

theorem crest (hi : i ∈ D.regular) : i ∈ D.band ∨ i ∈ D.other := by
  by_cases hh : D.label i ∈ F₃ ∙ D.label m
  · exact Or.inl ⟨D.ridge_all hi,hh⟩
  exact Or.inr ⟨D.ridge_all hi,hh⟩

theorem mast (hi : i ∈ D.other) (hj : j ∈ D.other) :
    a j *ᵥ v ∈ F₃ ∙ a i *ᵥ v := by
  obtain ⟨k,hk⟩ := D.have_band
  obtain ⟨r,t,he⟩ := D.key hi.1.1 hk.1.1 (D.free_pair hk hi).symm hj.1.1
  have hh := D.carry_v hi.1.1 hk.1.1 hj.1.1 he
  rw [show D.last k = 0 from D.flip.mute hk D.hh',zero_smul,smul_zero,
    sub_zero,sub_eq_zero] at hh
  apply ((F₃ ∙ _).smul_mem_iff (D.last_ne hj)).mp
  rw [hh]
  exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _))

theorem mast_kill (hi : i ∈ D.other) (hj : j ∈ D.other)
    (hz : X *ᵥ a i *ᵥ v = 0) : X *ᵥ a j *ᵥ v = 0 := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.mast hi hj)
  rw [← hr,mulVec_smul,hz,smul_zero]

theorem miss_tip (hi : i ∈ D.other) :
    ∃ w ∈ P, ∃ z, z ⬝ᵥ a n *ᵥ w ≠ 0 ∧ z ⬝ᵥ a i *ᵥ w = 0 := by
  obtain ⟨w,hw,he⟩ := (D.point D.hn.1.1).1
  rw [mulVecLin_apply] at he
  have hh : ∃ t ∈ P, a n *ᵥ t = D.lead n ∧ a i *ᵥ t ∉ D.source n := by
    by_cases h : a i *ᵥ w ∈ D.source n
    · refine ⟨w + v,add_mem hw D.hv,by rw [mulVec_add,he,D.vanish,add_zero],fun h' => ?_⟩
      rw [mulVec_add] at h'
      have hb : Apart F₃ v w :=
        ⟨D.hv',fun hh => (D.point D.hn.1.1).2 (by
          obtain ⟨r,rfl⟩ := mem_span_singleton.mp hh
          rw [← he,mulVec_smul,D.vanish,smul_zero])⟩
      apply D.toPalette.flip.off hi.1.1
      rintro _ ⟨u,hu,rfl⟩
      obtain ⟨r,t,rfl⟩ := hb.expand D.plane D.hv hw hu
      rw [mulVecLin_apply,mulVec_add,mulVec_smul,mulVec_smul]
      exact add_mem (smul_mem _ _ ((Submodule.add_mem_iff_right _ h).mp h')) (smul_mem _ _ h)
    exact ⟨w,hw,he,h⟩
  obtain ⟨u,hu,hu',hu''⟩ := hh
  have ht : a n *ᵥ u ∉ F₃ ∙ a i *ᵥ u :=
    fun h => hu'' (by
      rw [D.generated D.hn.1,← hu']
      exact Twin.other_eq (by rw [hu'];exact (D.point D.hn.1.1).2) h)
  obtain ⟨z,hz,hz'⟩ := Sextet.dual ht
  exact ⟨u,hu,z,by rwa [dotProduct_comm],by rwa [dotProduct_comm]⟩

end SoloSix

structure Clip (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m n : I) (g h v : V F₃) (i j k l : I) (B C Y Z : M F₃) : Prop
    extends SoloSix a b c P s f m n g h v where
  hi : i ∈ toSoloSix.other
  hk : k ∈ toSoloSix.other
  e : Echo a b c P s f i j B Y
  e' : Echo a b c P s f k l C Z
  cross : trace (b k * Y) = 0
  flat : ∀ o ∈ toSoloSix.toHinge.toPalette.band, trace (b o * Y) = 0 ∧ trace (b o * Z) = 0
  pair : Apart F₃ (toSoloSix.toHinge.toPalette.toSextet.pulse i)
    (toSoloSix.toHinge.toPalette.toSextet.pulse k)

section

variable {B C : M F₃}

namespace Clip

variable (D : Clip a b c P s f m n g h v i j k l B C Y Z)
include D

section

variable {p₀ : I}

abbrev space (D : Clip a b c P s f m n g h v i j k l B C Y Z) :=
  D.atPoint (a i *ᵥ v)

abbrev left (D : Clip a b c P s f m n g h v i j k l B C Y Z) :=
  D.space.map (BasisCase.pick (D.lead m))

theorem beam_off {A E : M F₃} (H : Echo a b c P s f o p₀ A E) :
    D.lead m ∉ D.source o := by
  obtain ⟨x,hx,hx',y,hy,hX⟩ := H.beam
  exact D.invisible H.hi D.no_back hx hx' hy hX

theorem dual_signal (hX : X ∈ D.host) :
    X *ᵥ a i *ᵥ v = 0 ↔ trace (X * Y) = 0 ∧ trace (X * Z) = 0 := by
  constructor
  · intro hx
    refine ⟨(smul_eq_zero_iff_left D.hv').mp ?_,(smul_eq_zero_iff_left D.hv').mp ?_⟩
    · rw [← D.e.sound hX D.hv,hx,mulVec_zero]
    rw [← D.e'.sound hX D.hv,D.mast_kill D.hi D.hk hx,mulVec_zero]
  intro hh
  have he : X *ᵥ a i *ᵥ v ∈ B.mulVecLin.ker :=
    D.e.neutral hX hh.1 (show a i *ᵥ v ∈ D.source i from ⟨_,D.hv,rfl⟩)
  have he' : X *ᵥ a i *ᵥ v ∈ C.mulVecLin.ker := D.e'.neutral hX hh.2
    ((span_singleton_le_iff_mem _ _).mpr (show a k *ᵥ v ∈ D.source k from ⟨_,D.hv,rfl⟩)
      (D.mast D.hk D.hi))
  by_contra ht
  have ha : b k *ᵥ a k *ᵥ v ∈ C.mulVecLin.ker :=
    (span_singleton_le_iff_mem _ _).mpr he' (Twin.line_of_mem D.e.kernel.le he ht (D.e.neutral (mem_hull b D.hk.1.1) D.cross
      ((span_singleton_le_iff_mem _ _).mpr (show a i *ᵥ v ∈ D.source i from ⟨_,D.hv,rfl⟩)
        (D.mast D.hi D.hk))))
  change C *ᵥ b k *ᵥ a k *ᵥ v = 0 at ha
  rw [D.e'.sound (mem_hull b D.hk.1.1) D.hv,D.e'.one,one_smul] at ha
  exact D.hv' ha

end

theorem space_dim : 2 ≤ finrank F₃ D.space := by
  let L := D.host ⊓ (pairing Y).ker
  have hh : L ⊓ (pairing Z).ker ≤ D.space := by
    intro X hX
    exact ⟨hX.1.1,(D.dual_signal hX.1.1).mpr
      ⟨by rw [trace_mul_comm]; exact hX.1.2,by rw [trace_mul_comm]; exact hX.2⟩⟩
  have hu : 3 ≤ finrank F₃ L := D.e.room_dim
  have he := dim_map (pairing Z) L
  have hz := (L.map (pairing Z)).finrank_le
  rw [finrank_self] at hz
  have := finrank_mono hh
  omega

theorem space_of_band (ho : o ∈ D.band) : b o ∈ D.space :=
  ⟨mem_hull b ho.1.1,(D.dual_signal (mem_hull b ho.1.1)).mpr (D.flat o ho)⟩

theorem move (ho : o ∈ D.ridge) :
    ∃ r : F₃, ∀ X ∈ D.space, X *ᵥ a o *ᵥ v = r • X *ᵥ D.lead m := by
  obtain ⟨r,t,he⟩ := D.key D.hi.1.1 D.hk.1.1 D.pair ho.1
  obtain ⟨d,hd⟩ := mem_span_singleton.mp ((D.generated D.hm.1).le (D.piece he D.hg' D.hv))
  refine ⟨(D.first o)⁻¹ * d,fun X hX => ?_⟩
  have hh := congrArg (X *ᵥ ·) hd
  rw [mulVec_sub,mulVec_sub,mulVec_smul,mulVec_smul,mulVec_smul,mulVec_smul,
    mulVec_smul,mulVec_smul,show X *ᵥ a i *ᵥ v = 0 from hX.2,
    D.mast_kill D.hi D.hk hX.2,smul_zero,smul_zero,smul_zero,smul_zero,sub_zero,sub_zero] at hh
  rw [mul_smul,hh]
  exact (inv_smul_smul₀ (D.first_ne (D.all_front ho)) _).symm

theorem pin (hX : X ∈ D.space) (hp : X *ᵥ D.lead m = 0) : X = 0 := by
  rw [← Submodule.mem_bot F₃,← perp_perp (⊥ : Family F₃),mem_perp]
  refine fun T _ => (smul_eq_zero_iff_left D.hv').mp ?_
  rw [← D.adjusted_all hX.1 D.hv]
  refine sum_eq_zero fun o ho => ?_
  obtain ⟨r,hr⟩ := D.move (D.ridge_all (Set.mem_toFinset.mp ho))
  rw [hr _ hX,hp,smul_zero,mulVec_zero,smul_zero]

theorem shade (ho : o ∈ D.band) (hy : y ∈ D.left) : D.ink o *ᵥ y ∈ F₃ ∙ v := by
  obtain ⟨X,hX,rfl⟩ := hy
  obtain ⟨r,t,he⟩ := D.key D.hi.1.1 D.hk.1.1 D.pair ho.1.1
  obtain ⟨T,hT⟩ := D.pulse_surprise D.fabric_dim D.hi.1.1 D.hk.1.1 ho.1.1 he
  obtain ⟨d,hd⟩ := D.move ho.1
  have hh (A) (hA : A ∈ D.space) :
      d • D.ink o *ᵥ A *ᵥ D.lead m = trace (A * T) • v := by
    have hu := D.adjusted_all hA.1 D.hv T
    rw [D.three_vanish D.hi.1.1 D.hk.1.1 ho.1.1 hT,show A *ᵥ a i *ᵥ v = 0 from hA.2,
      D.mast_kill D.hi D.hk hA.2,mulVec_zero,mulVec_zero,smul_zero,smul_zero,sub_zero,
      sub_zero,hd _ hA,mulVec_smul] at hu
    exact hu
  have hd' : d ≠ 0 := by
    intro ht
    have hu := hh _ (D.space_of_band ho)
    have hoi : o ≠ i := fun h => D.hi.2 (h ▸ ho.2)
    have hok : o ≠ k := fun h => D.hk.2 (h ▸ ho.2)
    rw [ht,zero_smul,hT _ ho.1.1,ite_eq_left rfl,ite_eq_right hoi,
      ite_eq_right hok,sub_zero,sub_zero,one_smul] at hu
    exact D.hv' hu.symm
  apply ((F₃ ∙ v).smul_mem_iff hd').mp
  change d • D.ink o *ᵥ X *ᵥ D.lead m ∈ _
  rw [hh _ hX]
  exact smul_mem _ _ (mem_span_singleton_self _)

theorem left_of_step {o : I} (h : D.lead m ∉ D.source o) (ho : o ∈ D.regular)
    (hX : X ∈ D.space) (hh : ∀ z ∈ D.source o, X *ᵥ z ∈ D.left) (y : V F₃) :
    X *ᵥ y ∈ D.left := by
  obtain ⟨r,hr⟩ := Sextet.spread_line (D.source_dim ho).ge h y
  have he := hh _ hr
  rw [mulVec_sub,mulVec_smul] at he
  exact (Submodule.sub_mem_iff_left _ (D.left.smul_mem r ⟨_,hX,rfl⟩)).mp he

theorem block : ∃ T ∈ D.space, T ≠ 0 ∧ D.source k ≤ T.mulVecLin.ker := by
  obtain ⟨w,hw,hvw⟩ := D.second D.hv'
  have he : D.space ≤ D.e'.hushRoom := by
    intro X hX
    refine ⟨hX.1,?_⟩
    change trace (Z * X) = 0
    rw [trace_mul_comm]
    exact ((D.dual_signal hX.1).mp hX.2).2
  have hh := D.e'.beam_step he (show a k *ᵥ w ∈ D.source k from ⟨_,hw,rfl⟩)
  have := D.space_dim
  obtain ⟨T,hT,ht⟩ := nonzero_of_dim (A := D.space ⊓ (BasisCase.pick (a k *ᵥ w)).ker) (by omega)
  refine ⟨T,hT.1,ht,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨r,t,rfl⟩ := hvw.expand D.plane D.hv hw hz
  change T *ᵥ a k *ᵥ (r • v + t • w) = 0
  rw [mulVec_add,mulVec_smul,mulVec_smul,mulVec_add,mulVec_smul,mulVec_smul,
    D.mast_kill D.hi D.hk hT.1.2,show T *ᵥ a k *ᵥ w = 0 from hT.2,smul_zero,smul_zero,add_zero]

theorem outside (hy : y ∈ B.mulVecLin.ker) (hy' : y ≠ 0) : y ∉ C.mulVecLin.ker := by
  intro hh
  have hu : b k *ᵥ a k *ᵥ v ∈ C.mulVecLin.ker :=
    (span_singleton_le_iff_mem _ _).mpr hh (Twin.line_of_mem D.e.kernel.le hy hy'
      (D.e.neutral (mem_hull b D.hk.1.1) D.cross
      ((span_singleton_le_iff_mem _ _).mpr (show a i *ᵥ v ∈ D.source i from ⟨_,D.hv,rfl⟩)
        (D.mast D.hi D.hk))))
  change C *ᵥ b k *ᵥ a k *ᵥ v = 0 at hu
  rw [D.e'.sound (mem_hull b D.hk.1.1) D.hv,D.e'.one,one_smul] at hu
  exact D.hv' hu

theorem left_all (hX : X ∈ D.space) (y : V F₃) : X *ᵥ y ∈ D.left := by
  refine D.left_of_step (D.beam_off D.e) D.hi.1.1 hX (fun z hz => ?_) y
  by_contra ht
  have hy : X *ᵥ z ∈ B.mulVecLin.ker :=
    D.e.neutral hX.1 ((D.dual_signal hX.1).mp hX.2).1 hz
  have hy' : X *ᵥ z ≠ 0 := fun h => ht (by rw [h];exact zero_mem _)
  have hk : z ∉ D.source k := fun h =>
    D.outside hy hy' (D.e'.neutral hX.1 ((D.dual_signal hX.1).mp hX.2).2 h)
  obtain ⟨T,hT,ht',he⟩ := D.block
  have hh : T *ᵥ z ∈ D.left :=
    D.left_of_step (D.beam_off D.e') D.hk.1.1 hT
      (fun r hr => by rw [show T *ᵥ r = 0 from he hr];exact zero_mem _) z
  have hu : T *ᵥ z ≠ 0 := by
    intro h
    obtain ⟨r,hr⟩ := Sextet.spread_line (D.source_dim D.hk.1.1).ge hk (D.lead m)
    have h₀ : T *ᵥ (D.lead m - r • z) = 0 := he hr
    rw [mulVec_sub,mulVec_smul,h,smul_zero,sub_zero] at h₀
    exact ht' (D.pin hT h₀)
  exact ht ((span_singleton_le_iff_mem _ _).mpr hh (Twin.line_of_mem D.e.kernel.le
    (D.e.neutral hT.1 ((D.dual_signal hT.1).mp hT.2).1 hz) hu hy))

theorem span_band : D.space ≤ hull b D.band := by
  intro X hX
  rw [← perp_perp (hull _ _),mem_perp]
  refine fun T hT => (smul_eq_zero_iff_left D.hv').mp ?_
  rw [← D.adjusted_all hX.1 D.hv]
  refine sum_eq_zero fun o ho => ?_
  rcases D.crest (Set.mem_toFinset.mp ho) with ht|ht
  · rw [mem_perp_hull.mp hT _ ht,zero_smul]
  rw [D.mast_kill D.hi ht hX.2,mulVec_zero,smul_zero]

theorem impossible : False := by
  have hh : 2 ≤ D.band.ncard := D.space_dim.trans
    ((finrank_mono D.span_band).trans (width_le b D.band))
  obtain ⟨o,o',ho,ho',hne⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp hh
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.straight ho' ho)
  obtain ⟨T,hT⟩ := D.pulse_pair D.fabric_dim ho.1.1 ho'.1.1 hr.symm
  obtain ⟨w,hw,hvw⟩ := D.second D.hv'
  have ht := D.adjusted_all (mem_hull b ho.1.1) hw T
  rw [hT _ ho.1.1,ite_eq_left rfl,ite_eq_right hne,sub_zero,one_smul] at ht
  apply hvw.2
  rw [← ht]
  refine sum_mem fun p hp => ?_
  by_cases hu : p ∈ D.band
  · exact smul_mem _ _ (D.shade hu (D.left_all (D.space_of_band ho) _))
  have h₀ : p ≠ o := fun h => hu (h ▸ ho)
  have h₁ : p ≠ o' := fun h => hu (h ▸ ho')
  rw [hT _ (Set.mem_toFinset.mp hp),ite_eq_right h₀,ite_eq_right h₁,sub_zero,zero_smul]
  exact zero_mem _

end Clip

end

namespace SoloSix

variable (D : SoloSix a b c P s f m n g h v)
include D

theorem dry_copy (hi : i ∈ D.other) (hj : j ∈ D.other) (hij : i ≠ j)
    (hh : D.copies i j) : D.lead m ∉ D.source i := by
  obtain ⟨_,_,E,_⟩ := D.echo hi.1 hj.1 hij hh
  obtain ⟨x,hx,hx',y,hy,hX⟩ := E.beam
  exact D.invisible hi.1 D.no_back hx hx' hy hX

theorem wide_copy (hi : i ∈ D.other) (hj : j ∈ D.other) (hij : i ≠ j)
    (hh : D.copies i j) (hk : k ∈ D.other) (hw : w ∈ P)
    (hz : z ⬝ᵥ a i *ᵥ w = 0) (hk' : z ⬝ᵥ a k *ᵥ w ≠ 0) :
    Apart F₃ (D.pulse i) (D.pulse k) := by
  refine ⟨D.live hi.1,fun hp => ?_⟩
  have he : D.label k ∈ F₃ ∙ D.label i := by
    by_contra ht
    have hu := D.twin.carry hi.1 hk.1 (Twin.other_eq (D.live hk.1) hp)
      (fun h => ht (Twin.other_eq (D.tag hi.1) h))
    exact D.dry_copy hi hj hij hh (hu.1 (D.point D.hm.1.1).1)
  obtain ⟨r,hr⟩ := (D.equal_pulse (D.turn hk) hi.1 hp he).2
  exact hk' (by rw [hr _ hw,dotProduct_smul,hz,smul_zero])

theorem extra (hi : i ∈ D.other) (hj : j ∈ D.other) (hij : i ≠ j)
    (hh : D.copies i j) :
    ∃ k ∈ D.other, ∃ l ∈ D.other, Apart F₃ (D.pulse i) (D.pulse k) ∧
      Apart F₃ (D.pulse i) (D.pulse l) ∧ k ≠ l ∧ k ≠ j ∧ ¬ D.copies k l := by
  obtain ⟨w,hw,z,hz,hz'⟩ := D.miss_tip hi
  obtain ⟨k,hk,l,hl,hkl,hk',hl',hk'',hl''⟩ := D.picked_two hw hz
  have hk₀ := (D.flip.fronted (D.ridge_all hk)).mpr hk''
  have hl₀ := (D.flip.fronted (D.ridge_all hl)).mpr hl''
  have hki : k ≠ i := fun h => hk' (by rw [h,hz'])
  have hkj : k ≠ j := by
    intro ht
    obtain ⟨r,hr⟩ := hh.2
    have hr' : r ≠ 0 := fun h => D.point_nonzero hi.1.1 D.hv D.hv' (by rw [hr _ D.hv,h,zero_smul])
    rw [hr _ hw,dotProduct_smul] at hz'
    exact hk' (by rw [ht];exact (smul_eq_zero_iff_right hr').mp hz')
  have hp := D.wide_copy hi hj hij hh hk₀ hw hz' hk'
  refine ⟨k,hk₀,l,hl₀,hp,D.wide_copy hi hj hij hh hl₀ hw hz' hl',hkl,hkj,fun hc => ?_⟩
  obtain ⟨B,Y,E,hY⟩ := D.echo hi.1 hj.1 hij hh
  obtain ⟨C,Z,F,hZ⟩ := D.echo hk₀.1 hl₀.1 hkl hc
  refine Clip.impossible (show Clip a b c P s f m n g h v i j k l B C Y Z from
    ⟨D,hi,hk₀,E,F,hY _ hk hki hkj,fun o ho => ?_,hp⟩)
  have he (r) (hr : r ∈ D.other) : o ≠ r := fun h => hr.2 (h ▸ ho.2)
  exact ⟨hY _ ho.1.1 (he _ hi) (he _ hj),hZ _ ho.1.1 (he _ hk₀) (he _ hl₀)⟩

theorem matching : ∃ i ∈ D.other, ∃ j ∈ D.other, D.label i ∈ F₃ ∙ D.label j ∧
    Apart F₃ (D.pulse i) (D.pulse j) := by
  by_contra! h
  have he (i j) (hi : i ∈ D.other) (hj : j ∈ D.other)
      (hh : D.label i ∈ F₃ ∙ D.label j) : D.copies i j :=
    D.equal_pulse (D.turn hi) hj.1 (by_contra fun hp => h _ hj _ hi
      (Twin.other_eq (D.tag hi.1) hh) ⟨D.live hj.1,hp⟩) hh
  obtain ⟨i,hi,j,hj,hij,hh⟩ := D.hue_pair (fun _ hi => D.turn hi)
    (D.toPalette.flip.front_many D.have_band)
  obtain ⟨k,hk,l,hl,hk',hl',_,_,hh'⟩ := D.extra hi hj hij (he _ _ hi hj hh)
  have ht (r) (hr : r ∈ D.other) (hp : Apart F₃ (D.pulse i) (D.pulse r)) :
      D.ratio r = -D.ratio i := Scalar.opposite (D.ratio_ne (D.turn hr)) (D.ratio_ne (D.turn hi))
    (fun e => h _ hi _ hr (D.same_ratio (D.turn hi).1 (D.turn hr).1 e.symm) hp)
  exact hh' (he _ _ hk hl (D.same_ratio (D.turn hk).1 (D.turn hl).1
    ((ht k hk hk').trans (ht l hl hl').symm)))

theorem band_flat (ho : o ∈ D.band) : D.source o = D.twin.deck ∧ a o *ᵥ v ∈ D.source m := by
  obtain ⟨i,hi,j,hj,he,hp⟩ := D.matching
  have hh : D.label o ∉ F₃ ∙ D.label j :=
    fun h => hj.2 ((span_singleton_le_iff_mem _ _).mpr ho.2 (Twin.other_eq (D.tag ho.1) h))
  exact ⟨Submodule.eq_of_le_of_finrank_le (D.twin.label_deck hi.1 hj.1 hp he ho.1 hh)
    (by rw [D.twin.deck_dim,D.source_dim ho.1.1]),D.color_chord (D.turn hi).1 (D.turn hj).1 hp he ho.1 hh⟩

theorem many : 4 ≤ D.other.ncard := by
  obtain ⟨σ,τ,U⟩ := D.unison D.have_band
  have := D.clasp_small U (fun _ hi => D.band_flat hi)
  have hh : D.band.ncard + D.other.ncard = 6 := D.band_count.trans D.ridge_six
  omega

theorem clear_tip (hi : i ∈ D.other) : a i *ᵥ v ∉ D.source m := by
  intro hh
  obtain ⟨k,hk,hk'⟩ := D.sight D.marked_m D.hv D.hv'
  rcases D.crest hk.1 with h|h
  · exact hk' (D.band_flat h).2
  exact hk' ((span_singleton_le_iff_mem _ _).mpr hh (D.mast hi h))

theorem shared (hi : i ∈ D.other) (hj : j ∈ D.other) : D.label i ∈ F₃ ∙ D.label j := by
  obtain ⟨k,hk,l,hl,he,hp⟩ := D.matching
  have ht (r) (hr : r ∈ D.other) : D.label r ∈ F₃ ∙ D.label l := by_contra (fun hn =>
    D.clear_tip hr (D.color_chord (D.turn hk).1 (D.turn hl).1 hp he hr.1 hn))
  exact (span_singleton_le_iff_mem _ _).mpr (Twin.other_eq (D.tag hj.1) (ht _ hj)) (ht _ hi)

theorem copied_other : ∃ i ∈ D.other, ∃ j ∈ D.other, i ≠ j ∧ D.copies i j := by
  by_contra! h
  obtain ⟨k,hk⟩ := D.have_band
  have hs : insert k D.other ⊆ D.ridge := Set.insert_subset hk.1 (Set.sep_subset _ _)
  have he := D.pulse_count hs (fun i hi j hj hij => by
    rcases hi with h|hi
    · rcases hj with h'|hj
      · exact (hij ((show i = k from h).trans (show j = k from h').symm)).elim
      rw [show i = k from h]
      exact (D.free_pair hk hj).symm.2
    rcases hj with h'|hj
    · rw [show j = k from h']
      exact (D.free_pair hk hi).2
    exact fun hp => h _ hi _ hj hij (D.equal_pulse (D.turn hi) hj.1 hp (D.shared hi hj)))
  rw [Set.ncard_insert_of_notMem (show k ∉ D.other from fun h => h.2 hk.2)] at he
  exact Nat.not_succ_le_self _ ((Nat.succ_le_succ D.many).trans he)

theorem bring : ∃ i ∈ D.other, ∃ x ≠ 0, ∃ y ≠ 0, dy y x ∈ D.host ∧ x ⬝ᵥ D.lead m = 0 ∧
    ∃ k ∈ D.other, ∃ l ∈ D.other, Apart F₃ (D.pulse i) (D.pulse k) ∧
      Apart F₃ (D.pulse i) (D.pulse l) ∧ ¬ D.copies k l := by
  obtain ⟨i,hi,j,hj,hij,hh⟩ := D.copied_other
  obtain ⟨k,hk,l,hl,hk',hl',_,_,hh'⟩ := D.extra hi hj hij hh
  obtain ⟨B,_,E,_⟩ := D.echo hi.1 hj.1 hij hh
  obtain ⟨y,hy,hy'⟩ := nonzero_of_dim (A := B.mulVecLin.ker) (by rw [E.kernel];decide)
  obtain ⟨x,hx,hX,hp⟩ := E.off D.marked_m (D.dry_copy hi hj hij hh) hy hy'
  exact ⟨i,hi,x,hx,y,hy',hX,hp,k,hk,l,hl,hk',hl',hh'⟩

end SoloSix

structure Shine (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m n : I) (g h v : V F₃) (i o : I) (x y : V F₃) : Prop
    extends SoloSix a b c P s f m n g h v where
  hi : i ∈ toSoloSix.other
  ho : o ∈ toSoloSix.toHinge.toPalette.band
  hx' : x ≠ 0
  hy : y ≠ 0
  beam : dy y x ∈ toSoloSix.toHinge.toPalette.toSextet.host
  hp : x ⬝ᵥ toSoloSix.toHinge.toPalette.toSextet.toFiveLeaves.lead m = 0

namespace Shine

variable (D : Shine a b c P s f m n g h v i o x y)
include D

abbrev paint (D : Shine a b c P s f m n g h v i o x y) (l : I) :=
  D.ink l *ᵥ y - D.first l • (D.first o)⁻¹ • D.ink o *ᵥ y

abbrev shot (_D : Shine a b c P s f m n g h v i o x y) (l : I) (w : V F₃) :=
  x ⬝ᵥ a l *ᵥ w

theorem on_p (hz : z ∈ D.source m) : x ⬝ᵥ z = 0 := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp ((D.generated D.hm.1).le hz)
  rw [← hr,dotProduct_smul,D.hp,smul_zero]

theorem off_n : x ⬝ᵥ D.lead n ≠ 0 := by
  intro hq
  exact dy_ne D.hy D.hx' (D.twin.joint_zero D.beam
    (by rw [dy_project,show x ⬝ᵥ D.twin.peg = 0 from D.hp,zero_smul])
    (by rw [dy_project,show x ⬝ᵥ D.twin.tip = 0 from hq,zero_smul]))

theorem test (hl : l ∈ D.regular) :
    ∃ (Y : M F₃) (r t : F₃), (∀ j ∈ D.regular, trace (b j * Y) =
      (if j = l then (1 : F₃) else 0) - (if j = i then r else 0) -
        (if j = o then t else 0)) ∧ D.pulse l = r • D.pulse i + t • D.pulse o ∧
      ∀ w ∈ P, D.shot l w • D.paint l - r • D.shot i w • D.paint i =
        trace (dy y x * Y) • w := by
  obtain ⟨r,t,he⟩ := D.key D.hi.1.1 D.ho.1.1 (D.free_pair D.ho D.hi).symm hl
  obtain ⟨Y,hY⟩ := D.pulse_surprise D.fabric_dim D.hi.1.1 D.ho.1.1 hl he
  refine ⟨Y,r,t,hY,he,fun w hw => ?_⟩
  have hh := D.adjusted_all D.beam hw Y
  rw [D.three_vanish D.hi.1.1 D.ho.1.1 hl hY,dy_project,dy_project,dy_project,mulVec_smul,
    mulVec_smul,mulVec_smul] at hh
  have hu := D.on_p (D.piece he D.hg' hw)
  simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul] at hu
  rw [sub_eq_zero] at hu
  rw [← hh]
  let z := (D.first o)⁻¹ • D.ink o *ᵥ y
  have hs : D.ink o *ᵥ y = D.first o • z :=
    (smul_inv_smul₀ (D.first_ne (D.sub D.ho)) _).symm
  have ht : D.shot l w • D.first l • z - r • D.shot i w • D.first i • z =
      t • D.shot o w • D.ink o *ᵥ y := by
    rw [hs,smul_comm (D.shot l w),smul_comm (D.shot i w),smul_comm (D.shot o w),
      ← mul_smul,← mul_smul (D.first i),← mul_smul (D.first o),← mul_smul r,
      ← mul_smul t,← sub_smul]
    exact congrArg (· • z) hu
  change _ = _ - t • D.shot o w • D.ink o *ᵥ y
  rw [← ht]
  unfold paint
  dsimp only [z,shot]
  rw [smul_sub,smul_sub,smul_sub]
  abel

theorem bright : D.paint i ≠ 0 := by
  intro hh
  apply dy_ne D.hy D.hx'
  refine D.recover D.hi.1.1 D.ho.1.1 (D.free_pair D.ho D.hi).symm D.beam fun l hl => ?_
  obtain ⟨Y,r,t,hY,_,he⟩ := D.test hl.1
  refine ⟨Y,?_,fun j hj => ?_⟩
  · by_contra ht
    have hu : P ≤ F₃ ∙ D.paint l := by
      intro w hw
      apply ((F₃ ∙ _).smul_mem_iff ht).mp
      rw [← he _ hw,hh,smul_zero,smul_zero,sub_zero]
      exact smul_mem _ _ (mem_span_singleton_self _)
    exact Nat.not_succ_le_self _ (D.plane.ge.trans ((finrank_mono hu).trans (Twin.one _ _)))
  have hji : j ≠ i := fun h => hj.2 (Or.inl h)
  have hjo : j ≠ o := fun h => hj.2 (Or.inr h)
  rw [hY _ hj.1,ite_eq_right hji,ite_eq_right hjo,sub_zero,sub_zero]

theorem on_v (hl : l ∈ D.other) : D.shot l v ≠ 0 := by
  obtain ⟨j,hj,hj'⟩ := D.dyad_seen D.beam D.hy D.hx' D.hv D.hv'
  rcases D.crest hj.1 with h|h
  · exact (hj' (D.on_p (D.band_flat h).2)).elim
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.mast hl h)
  exact fun hh => hj' (by rw [← hr,dotProduct_smul,
    show x ⬝ᵥ a l *ᵥ v = 0 from hh,smul_zero])

theorem common_zero (hl : l ∈ D.other) (hj : j ∈ D.other)
    (hw : w ∈ P) (hw' : w ≠ 0) (hl' : D.shot l w = 0) (hj' : D.shot j w = 0) :
    D.copies l j := by
  obtain ⟨d,t,he⟩ := D.key hj.1.1 D.ho.1.1 (D.free_pair D.ho hj).symm hl.1.1
  let r := (D.last l)⁻¹ * (d * D.last j)
  have he' : D.last o = 0 := D.flip.mute D.ho D.hh'
  have hv : a l *ᵥ v = r • a j *ᵥ v := by
    have hh := D.carry_v hj.1.1 D.ho.1.1 hl.1.1 he
    rw [he',zero_smul,smul_zero,sub_zero,sub_eq_zero] at hh
    rw [show r = _ from rfl,mul_smul,mul_smul,← hh,inv_smul_smul₀ (D.last_ne hl)]
  have hs : a l *ᵥ w - r • a j *ᵥ w ∈ D.source n := by
    have hh := D.toPalette.flip.piece he D.hh' hw
    rw [show D.label o ⬝ᵥ h = 0 from he',zero_smul,smul_zero,sub_zero] at hh
    apply ((D.source n).smul_mem_iff (D.last_ne hl)).mp
    rw [smul_sub,← mul_smul (D.last l),show r = _ from rfl,
      mul_inv_cancel_left₀ (D.last_ne hl),mul_smul]
    exact hh
  have ha : Apart F₃ v w := by
    refine ⟨D.hv',fun h => ?_⟩
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp h
    have ht : t ≠ 0 := fun h => hw' (by rw [h,zero_smul])
    rw [shot,mulVec_smul,dotProduct_smul] at hl'
    exact smul_ne_zero ht (D.on_v hl) hl'
  have hu : a l *ᵥ w = r • a j *ᵥ w := by
    obtain ⟨d,hd⟩ := mem_span_singleton.mp ((D.generated D.hn.1).le hs)
    have hh := congrArg (x ⬝ᵥ ·) hd
    rw [dotProduct_smul,dotProduct_sub,dotProduct_smul,show x ⬝ᵥ a l *ᵥ w = 0 from hl',
      show x ⬝ᵥ a j *ᵥ w = 0 from hj',smul_zero,sub_zero] at hh
    rw [← sub_eq_zero,← hd,(smul_eq_zero_iff_left D.off_n).mp hh,zero_smul]
  refine ⟨D.shared hl hj,r,fun u hu' => ?_⟩
  obtain ⟨r',t,rfl⟩ := ha.expand D.plane D.hv hw hu'
  rw [mulVec_add,mulVec_add,mulVec_smul,mulVec_smul,mulVec_smul,mulVec_smul,hv,hu,
    smul_add,smul_comm r r',smul_comm r t]

theorem copied_pulse (hc : D.copies l j) :
    D.pulse l ∈ F₃ ∙ D.pulse j := by
  obtain ⟨hl',r,hr⟩ := hc
  obtain ⟨t,ht⟩ := mem_span_singleton.mp hl'
  refine mem_span_singleton.mpr ⟨r*t,?_⟩
  apply LinearMap.ext
  intro u
  rw [LinearMap.smul_apply,D.pulse_eval,D.pulse_eval,← map_smul,hr _ u.property,← ht]
  rw [dy,dy,smul_vecMulVec,vecMulVec_smul,mul_smul]

theorem nil (hl : l ∈ D.other) (hp : Apart F₃ (D.pulse i) (D.pulse l)) :
    D.paint i ∈ P ∧ D.shot l (D.paint i) = 0 := by
  let F := (High.dotDual x).comp (a l).mulVecLin
  have hh := dim_map F P
  have hu := (P.map F).finrank_le
  rw [finrank_self] at hu
  rw [D.plane] at hh
  obtain ⟨w,hw,hw'⟩ := nonzero_of_dim (A := P ⊓ F.ker) (by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,add_zero] at hh
    omega)
  have he : D.shot i w ≠ 0 := fun h =>
    hp.2 (D.copied_pulse (D.common_zero hl D.hi hw.1 hw' hw.2 h))
  obtain ⟨Y,r,t,_,hh,hs⟩ := D.test hl.1.1
  have hr : r ≠ 0 := by
    intro ht
    rw [ht,zero_smul,zero_add] at hh
    exact (D.free_pair D.ho hl).2 (mem_span_singleton.mpr ⟨_,hh.symm⟩)
  have ha := hs _ hw.1
  rw [show D.shot l w = 0 from hw.2,zero_smul,zero_sub] at ha
  have ht : D.paint i ∈ F₃ ∙ w := by
    apply ((F₃ ∙ _).smul_mem_iff he).mp
    apply ((F₃ ∙ _).smul_mem_iff hr).mp
    rw [neg_eq_iff_eq_neg.mp ha]
    exact neg_mem (smul_mem _ _ (mem_span_singleton_self _))
  obtain ⟨d,hd⟩ := mem_span_singleton.mp ht
  rw [← hd]
  exact ⟨smul_mem _ _ hw.1,F.ker.smul_mem d hw.2⟩

theorem impossible (hk : k ∈ D.other) (hl : l ∈ D.other)
    (hk' : Apart F₃ (D.pulse i) (D.pulse k)) (hl' : Apart F₃ (D.pulse i) (D.pulse l))
    (hne : ¬ D.copies k l) : False :=
  hne (D.common_zero hk hl (D.nil hk hk').1 D.bright (D.nil hk hk').2 (D.nil hl hl').2)

end Shine

namespace SplitSix

variable (D : SplitSix a b c P s f m n)
include D

theorem impossible : False := by
  by_cases hn : D.mark n
  · exact DoubleSix.impossible ⟨D,hn⟩
  obtain ⟨v,hv,hv',hz⟩ := D.zero_on D.hn.1
  obtain ⟨g,h,H⟩ := D.palette.hinge
  have E : SoloSix a b c P s f m n g h v := ⟨H,D.hm,hn,hv,hv',hz⟩
  obtain ⟨o,ho⟩ := E.have_band
  obtain ⟨i,hi,x,hx,y,hy,hX,hp,k,hk,l,hl,hk',hl',hne⟩ := E.bring
  have F : Shine a b c P s f m n g h v i o x y := ⟨E,hi,ho,hx,hy,hX,hp⟩
  exact F.impossible hk hl hk' hl' hne

end SplitSix

end

end Lemmata.MatmulRank23.Ternary.Splice
