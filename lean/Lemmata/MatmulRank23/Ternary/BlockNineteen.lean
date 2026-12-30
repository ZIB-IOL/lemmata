module

public import Lemmata.MatmulRank23.Ternary.FivePositions4
public import Lemmata.MatmulRank23.Ternary.SevenPositions2
public import Lemmata.MatmulRank23.Ternary.SixPositions4

/-!
# The last cases on eighteen positions
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Splice

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

open Side

variable {I : Type} [Fintype I] {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {s t u : Set I} {f x y z v w p q r g h d e : V F₃} {i j k l m n o : I}

structure Stage (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f y : V F₃)
    (m n : I) : Prop extends Chorus a b c P s f y where
  hm : toChorus.toSextet.toFiveLeaves.mark m
  hn : n ∈ toChorus.toSextet.toFiveLeaves.painted
  cover : ∀ i ∈ toChorus.toSextet.toFiveLeaves.painted,
    toChorus.toSextet.toFiveLeaves.source i = toChorus.toSextet.toFiveLeaves.source m ∨
    toChorus.toSextet.toFiveLeaves.source i = toChorus.toSextet.toFiveLeaves.source n
  second : toChorus.toSextet.toFiveLeaves.spare.Nonempty → toChorus.toSextet.toFiveLeaves.mark n

theorem Chorus.stage (D : Chorus a b c P s f y) :
    ∃ m n, Stage a b c P s f y m n := by
  by_cases h : D.spare.Nonempty
  · obtain ⟨i,hi⟩ := h
    obtain ⟨m,n,hm,hn,hh⟩ := D.two_marks D.hf hi
    exact ⟨m,n,D,hm,hn.1,fun _ hl => D.two_only hm.1 hn.1 hh.symm hl,fun _ => hn⟩
  obtain ⟨m,hm,he,hu⟩ := D.marked
  have ht : D.mark m := ⟨⟨hm,he⟩,hu⟩
  by_cases hh : ∃ n ∈ D.painted, D.source n ≠ D.source m
  · obtain ⟨n,hn,hn'⟩ := hh
    exact ⟨m,n,D,ht,hn,fun _ hl => D.two_only ht.1 hn hn' hl,fun hh => (h hh).elim⟩
  push Not at hh
  exact ⟨m,m,D,ht,ht.1,fun _ hl => Or.inl (hh _ hl),fun _ => ht⟩

namespace Stage

variable (D : Stage a b c P s f y m n)
include D

abbrev peg (D : Stage a b c P s f y m n) := D.lead m
abbrev tip (D : Stage a b c P s f y m n) := D.lead n
abbrev deck (D : Stage a b c P s f y m n) := D.source m ⊔ D.source n
abbrev effective (D : Stage a b c P s f y m n) (X : M F₃) :=
  X ∈ D.host ∧ (X *ᵥ D.peg = 0 ∨ X *ᵥ D.tip = 0)

abbrev sound (D : Stage a b c P s f y m n) (X : M F₃) (W : I → M F₃) :=
  ∀ ⦃v⦄, v ∈ P → ∀ Y : M F₃, (∑ i ∈ D.regular.toFinset, trace (b i*Y) •
    W i *ᵥ X *ᵥ a i *ᵥ v) = trace (X * Y) • v

theorem deck_small : finrank F₃ D.deck ≤ 2 :=
  (dim_join _ _).trans (Nat.add_le_add (D.one_source D.hm.1.1).le (D.one_source D.hn.1).le)

theorem deck_mem (hi : i ∈ D.painted) : D.source i ≤ D.deck := by
  rcases D.cover i hi with hh|hh
  · exact hh.le.trans le_sup_left
  exact hh.le.trans le_sup_right

theorem deck_project (z : V F₃) : D.network.map (BasisCase.pick z) ≤ D.deck := by
  rw [map_le_iff_le_comap]
  refine hull_le.mpr fun i hi => ?_
  change dy (D.lead i) (D.label i) *ᵥ z ∈ D.deck
  rw [dy_project]
  by_cases hh : i ∈ D.painted
  · exact smul_mem _ _ (D.deck_mem hh (D.point hi.1).1)
  rw [Sextet.label,D.flag_dead hi hh,zero_dotProduct,zero_smul]
  exact zero_mem _

theorem off_label (hi : i ∈ D.focus) (hj : j ∈ D.focus)
    (hp : D.pulse i ∈ F₃ ∙ D.pulse j) (he : D.label i ∉ F₃ ∙ D.label j) :
    D.source i ≤ D.deck := by
  obtain ⟨z,hz,hz'⟩ := Sextet.dual he
  rw [D.project_full (D.inside hi) (D.inside hj) hp hz' hz]
  exact D.deck_project z

theorem response (hX : X ∈ D.host) (hi : i ∈ D.painted)
    (hj : j ∈ D.painted) (hh : D.source j = D.source i)
    (hz : D.label i ⬝ᵥ z = 1) :
    c i *ᵥ X *ᵥ D.joint f j *ᵥ z = D.response X j := by
  obtain ⟨F,hF⟩ := D.interpolate D.hf hX
  have he : D.joint f j ∈ F₃ ∙ D.joint f i := by
    obtain ⟨r,hr⟩ := mem_span_singleton.mp ((D.generated hi.1).le (hh.le (D.point hj.1.1).1))
    obtain ⟨t,ht⟩ := mem_span_singleton.mp (D.uniform_axis hi hj hh)
    change dy (D.lead j) (D.label j) ∈ _
    rw [← hr,← ht,dy,smul_vecMulVec,vecMulVec_smul]
    exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _))
  obtain ⟨r,hr⟩ := mem_span_singleton.mp he
  rw [← hF j hj.1,← hr,map_smul,hF i hi.1,smul_mulVec,FiveLeaves.joint,dy_project,
    show D.flag f i ⬝ᵥ z = 1 from hz,one_smul,mulVec_smul,mulVec_smul]

theorem adjust (hX : X ∈ D.host) (hi : i ∈ D.painted)
    (hx : ∀ l ∈ D.painted, D.source l ≠ D.source i → X *ᵥ D.lead l = 0)
    (hz : D.label i ⬝ᵥ z = 1) :
    D.sound X (fun j => c j - (D.label j ⬝ᵥ z) • c i) := by
  let F := (c i).mulVecLin.comp (X.mulVecLin.comp (BasisCase.pick z))
  have hF : D.Aligned f X F := by
    intro j hj
    change c i *ᵥ X *ᵥ D.joint f j *ᵥ z = _
    by_cases h : j ∈ D.painted
    · by_cases hh : D.source j = D.source i
      · exact D.response hX hi h hh hz
      rw [FiveLeaves.joint,dy_project,mulVec_smul,hx _ h hh,smul_zero,mulVec_zero,
        FiveLeaves.response,hx _ h hh,mulVec_zero]
    rw [D.bare D.hf hj h,zero_mulVec,mulVec_zero,mulVec_zero,FiveLeaves.response,
      D.bare_silent D.hf hj h (show X *ᵥ D.lead j ∈ D.level (D.lead j) from ⟨_,hX,rfl⟩)]
  intro v hv Y
  rw [← D.aligned_sum D.hf hv hF Y]
  exact sum_congr rfl fun j _ => by
    change _ = _ • (_ - c i *ᵥ X *ᵥ dy (a j *ᵥ v) (D.label j) *ᵥ z)
    rw [sub_mulVec,smul_mulVec,dy_project,mulVec_smul,mulVec_smul]

theorem off (hi : i ∈ D.painted) (hj : j ∈ D.painted)
    (hx : X *ᵥ D.lead i = 0) (hh : D.source j = D.source i) :
    X *ᵥ D.lead j = 0 := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp ((D.generated hi.1).le (hh.le (D.point hj.1.1).1))
  rw [← hr,mulVec_smul,hx,smul_zero]

theorem effective_sound (hX : D.effective X) : ∃ W, D.sound X W := by
  obtain ⟨hX,h|h⟩ := hX
  · obtain ⟨z,hz⟩ := dual_vector ((D.flag_live D.hf D.hn.1.1).mpr D.hn.2)
    exact ⟨_,D.adjust hX D.hn (fun i hi he => D.off D.hm.1 hi h
      ((D.cover _ hi).resolve_right he)) hz⟩
  obtain ⟨z,hz⟩ := dual_vector ((D.flag_live D.hf D.hm.1.1.1).mpr D.hm.1.2)
  exact ⟨_,D.adjust hX D.hm.1 (fun i hi he => D.off D.hn hi h
    ((D.cover _ hi).resolve_left he)) hz⟩

theorem on_deck (hX : D.effective X) (hi : i ∈ D.regular)
    (he : D.source i ≤ D.deck) : ∃ v ∈ P, v ≠ 0 ∧ X *ᵥ a i *ᵥ v = 0 := by
  have hh := Submodule.eq_of_le_of_finrank_le he (D.deck_small.trans (D.source_dim hi).ge)
  have hc (z) (hz : z ∈ D.deck) (hz' : z ≠ 0) (hx : X *ᵥ z = 0) :
      ∃ v ∈ P, v ≠ 0 ∧ X *ᵥ a i *ᵥ v = 0 := by
    obtain ⟨v,hv,he⟩ := hh.ge hz
    rw [mulVecLin_apply] at he
    exact ⟨v,hv,fun h => hz' (by rw [← he,h,mulVec_zero]),by rw [he,hx]⟩
  rcases hX.2 with h|h
  · exact hc _ (mem_sup_left (D.point D.hm.1.1.1).1) (D.point D.hm.1.1.1).2 h
  exact hc _ (mem_sup_right (D.point D.hn.1.1).1) (D.point D.hn.1.1).2 h

end Stage

namespace Chorus

variable (D : Chorus a b c P s f y)
include D

abbrev scale (D : Chorus a b c P s f y) (i : I) := D.label i ⬝ᵥ y

abbrev shot (_D : Chorus a b c P s f y) (x : V F₃) (i : I) (v : V F₃) :=
  x ⬝ᵥ a i *ᵥ v

theorem fraction {r q : F₃}
    (h : D.pulse l = r • D.pulse i + q • D.pulse k) (hv : v ∈ P) :
    D.transit f l v - r • D.transit f i v - q • D.transit f k v ∈ D.network := by
  have hh := DFunLike.congr_fun h (⟨v,hv⟩ : P)
  rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,D.pulse_eval,
    D.pulse_eval,D.pulse_eval] at hh
  apply (Submodule.Quotient.mk_eq_zero D.network).mp
  rw [← Submodule.mkQ_apply,map_sub,map_sub,map_smul,map_smul,FiveLeaves.transit,
    FiveLeaves.transit,FiveLeaves.transit]
  rw [show D.network.mkQ (dy (a l *ᵥ v) (D.label l)) = _ from hh]
  abel

theorem scaled {r t : F₃} (he : D.pulse l = r • D.pulse i + t • D.pulse k) (hv : v ∈ P) :
    D.scale l • a l *ᵥ v - r • D.scale i • a i *ᵥ v - t • D.scale k • a k *ᵥ v = 0 := by
  have hh := D.concealed (D.fraction he hv)
  rw [sub_mulVec,sub_mulVec,smul_mulVec,smul_mulVec,FiveLeaves.transit,
    FiveLeaves.transit,FiveLeaves.transit,dy_project,dy_project,dy_project] at hh
  exact hh

theorem shots {r t : F₃} (he : D.pulse l = r • D.pulse i + t • D.pulse k)
    (x : V F₃) (hv : v ∈ P) : D.scale l * D.shot x l v -
      r * (D.scale i * D.shot x i v) - t * (D.scale k * D.shot x k v) = 0 := by
  have hh := congrArg (x ⬝ᵥ ·) (D.scaled he hv)
  simp only [dotProduct_sub,dotProduct_smul,dotProduct_zero,smul_eq_mul] at hh
  exact hh

theorem hollow (i : I) (x : V F₃) : ∃ v ∈ P, v ≠ 0 ∧ D.shot x i v = 0 := by
  let F := (High.dotDual x).comp (a i).mulVecLin
  have hh := dim_map F P
  have hu := (P.map F).finrank_le
  rw [finrank_self] at hu
  rw [D.plane] at hh
  obtain ⟨v,hv,hv'⟩ := nonzero_of_dim (A := P ⊓ F.ker) (by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,add_zero] at hh
    omega)
  exact ⟨v,hv.1,hv',hv.2⟩

theorem mate (hi : i ∈ D.focus) : ∃ j ∈ D.focus, Apart F₃ (D.pulse i) (D.pulse j) := by
  by_contra! h
  have he : D.fabric ≤ F₃ ∙ D.pulse i := by
    rintro _ ⟨r,rfl⟩
    rw [Sextet.weave,Fintype.linearCombination_apply]
    apply sum_mem
    intro k _
    apply smul_mem
    by_cases ht : k.val ∈ D.focus
    · exact by_contra fun hh => h k ht ⟨D.pulse_live hi,hh⟩
    rw [D.inactive k.property ht]
    exact zero_mem _
  exact Nat.not_succ_le_self _ (D.fabric_dim.ge.trans ((finrank_mono he).trans (Twin.one _ _)))

end Chorus

structure Wheel (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f y : V F₃)
    (m n : I) (t : Set I) : Prop extends Stage a b c P s f y m n where
  inside_t : t ⊆ toStage.toChorus.focus
  separate : ∀ i ∈ t, ∀ j ∈ t, i ≠ j →
    toStage.toChorus.toSextet.pulse i ∉ F₃ ∙ toStage.toChorus.toSextet.pulse j
  full : ∀ i ∈ toStage.toChorus.focus, ∃ j ∈ t,
    toStage.toChorus.toSextet.pulse i ∈ F₃ ∙ toStage.toChorus.toSextet.pulse j

theorem Stage.wheel (D : Stage a b c P s f y m n) : ∃ t, Wheel a b c P s f y m n t := by
  let Ω := {u : Set I | u ⊆ D.focus ∧ ∀ i ∈ u, ∀ j ∈ u, i ≠ j →
    D.pulse i ∉ F₃ ∙ D.pulse j}
  obtain ⟨t,⟨ht,hh⟩,he⟩ := (Set.toFinite Ω).exists_maximal ⟨∅,Set.empty_subset _,by simp⟩
  refine ⟨t,D,ht,hh,fun i hi => ?_⟩
  by_contra! h
  have hu : insert i t ∈ Ω := by
    refine ⟨Set.insert_subset hi ht,fun j hj k hk hjk => ?_⟩
    rcases hj with h'|hj
    · rcases hk with h''|hk
      · exact (hjk ((show j = i from h').trans (show k = i from h'').symm)).elim
      rw [show j = i from h']
      exact h k hk
    rcases hk with h'|hk
    · rw [show k = i from h']
      exact fun he => h j hj (Twin.other_eq (D.pulse_live (ht hj)) he)
    exact hh j hj k hk hjk
  exact h _ (he hu (Set.subset_insert _ _) (Set.mem_insert _ _)) (mem_span_singleton_self _)

namespace Wheel

variable (D : Wheel a b c P s f y m n t)
include D

abbrev extras (D : Wheel a b c P s f y m n t) := D.regular \ t

abbrev echoSet (D : Wheel a b c P s f y m n t) :=
  {i ∈ D.extras | i ∈ D.focus ∧ ∃ j ∈ t, D.pulse i ∈ F₃ ∙ D.pulse j ∧
    D.label i ∈ F₃ ∙ D.label j}

abbrev weak (D : Wheel a b c P s f y m n t) := D.extras \ (D.echoSet ∪ D.spare)

theorem sub_t : t ⊆ D.regular := D.inside_t.trans D.sub

theorem pulse_count : t.ncard ≤ 4 := by
  let L : t × F₃ˣ → D.fabric := fun r => ⟨(r.2 : F₃) • D.pulse r.1,
    smul_mem _ _ (D.pulse_in (D.sub (D.inside_t r.1.property)))⟩
  have he : Function.Injective L := by
    rintro ⟨⟨i,hi⟩,r⟩ ⟨⟨j,hj⟩,u⟩ hh
    have hh : (r : F₃) • D.pulse i = (u : F₃) • D.pulse j := congrArg Subtype.val hh
    have hij : i = j := by
      by_contra hn
      apply D.separate i hi j hj hn
      apply ((F₃ ∙ D.pulse j).smul_mem_iff r.ne_zero).mp
      rw [hh]
      exact smul_mem _ _ (mem_span_singleton_self _)
    subst j
    rw [show r = u from Units.ext (smul_left_injective F₃ (D.pulse_live (D.inside_t hi)) hh)]
  have hh := Fintype.card_le_of_injective L he
  rw [Fintype.card_prod,Set.fintypeCard_eq_ncard,Fintype.card_units,
    Module.card_eq_pow_finrank (K := F₃) (V := D.fabric),D.fabric_dim,ZMod.card] at hh
  omega

theorem extras_count : D.extras.ncard + t.ncard = 6 :=
  (Set.ncard_sdiff_add_ncard_of_subset D.sub_t).trans D.six

theorem rep (hi : i ∈ D.extras) : ∃ j ∈ t, D.pulse i ∈ F₃ ∙ D.pulse j := by
  by_cases hh : i ∈ D.focus
  · exact D.full i hh
  obtain ⟨k,hk⟩ := D.present
  obtain ⟨j,hj,_⟩ := D.full _ hk
  exact ⟨j,hj,by rw [D.inactive hi.1 hh];exact zero_mem _⟩

abbrev single (D : Wheel a b c P s f y m n t) (i : I) (Y : M F₃) :=
  trace (b i * Y) = 1 ∧ ∀ j ∈ D.extras, j ≠ i → trace (b j * Y) = 0

theorem test (hi : i ∈ D.extras) :
    ∃ Y, D.single i Y ∧ ∀ ⦃X⦄, D.effective X →
      ∀ ⦃v⦄, v ∈ P → v ≠ 0 → X *ᵥ a i *ᵥ v = 0 → trace (X * Y) = 0 := by
  obtain ⟨j,hj,hp⟩ := D.rep hi
  obtain ⟨r,hr⟩ := mem_span_singleton.mp hp
  obtain ⟨Y,hY⟩ := D.pulse_pair D.fabric_dim hi.1 (D.sub_t hj) hr.symm
  have hij : i ≠ j := fun h => hi.2 (h ▸ hj)
  have he (k) (hk : k ∈ D.extras) (hki : k ≠ i) : trace (b k * Y) = 0 := by
    have hkj : k ≠ j := fun h => hk.2 (h ▸ hj)
    rw [hY _ hk.1,ite_eq_right hki,ite_eq_right hkj,sub_zero]
  refine ⟨Y,⟨by rw [hY _ hi.1,ite_eq_left rfl,ite_eq_right hij,sub_zero],he⟩,?_⟩
  intro X hX v hv hv' h
  obtain ⟨W,hW⟩ := D.effective_sound hX
  apply (smul_eq_zero_iff_left hv').mp
  rw [← hW hv]
  refine sum_eq_zero fun k hk => ?_
  have hu := Set.mem_toFinset.mp hk
  by_cases hh : k = i
  · rw [hh,h,mulVec_zero,smul_zero]
  rw [hY _ hu,ite_eq_right hh]
  by_cases ht : k = j
  · by_cases hi' : i ∈ D.focus
    · obtain ⟨d,hd⟩ := D.read (D.inside_t hj) hi'
        (Twin.other_eq (D.pulse_live hi') hp)
      rw [ht,← hd v hv,mulVec_smul,h,smul_zero,mulVec_zero,smul_zero]
    have hr' : r = 0 := (smul_eq_zero_iff_left (D.pulse_live (D.inside_t hj))).mp
      (hr.trans (D.inactive hi.1 hi'))
    rw [hr',ite_self,sub_zero,zero_smul]
  rw [ite_eq_right ht,sub_zero,zero_smul]

theorem echo_test (hi : i ∈ D.echoSet) :
    ∃ j B Y, Echo a b c P s f i j B Y ∧ D.single i Y := by
  obtain ⟨ht,hi,j,hj,hp,he⟩ := hi
  have hij : i ≠ j := fun h => ht.2 (h ▸ hj)
  obtain ⟨d,hd⟩ := D.read hi (D.inside_t hj) hp
  obtain ⟨B,Y,E,hY⟩ := D.echo (D.inside hi) (D.inside (D.inside_t hj)) hij
    ⟨he,d,fun v hv => (hd v hv).symm⟩
  exact ⟨j,B,Y,E,E.one,fun _ hk hki => hY _ hk.1 hki (fun h => hk.2 (h ▸ hj))⟩

theorem weak_under (hi : i ∈ D.weak) : D.source i ≤ D.deck := by
  by_cases hh : i ∈ D.focus
  · obtain ⟨j,hj,hp⟩ := D.rep hi.1
    exact D.off_label hh (D.inside_t hj) hp (fun h => hi.2 (Or.inl ⟨hi.1,hh,j,hj,hp,h⟩))
  exact D.under ⟨hi.1.1,by_contra (fun he => hi.2 (Or.inr ⟨hi.1.1,he⟩))⟩ hh
    (fun _ hl => D.deck_mem hl)

theorem weak_test (hi : i ∈ D.weak) :
    ∃ Y, D.single i Y ∧ ∀ ⦃X⦄, D.effective X → trace (X * Y) = 0 := by
  obtain ⟨Y,hY,he⟩ := D.test hi.1
  refine ⟨Y,hY,fun X hX => ?_⟩
  obtain ⟨v,hv,hv',hz⟩ := D.on_deck hX hi.1.1 (D.weak_under hi)
  exact he hX hv hv' hz

theorem cost {A H : Family F₃} (hu : u ⊆ D.extras)
    (ht : ∀ i ∈ u, ∃ Y, D.single i Y ∧ ∀ X ∈ A, trace (X * Y) = 0)
    (hH : hull b u ≤ H) (hA : A ≤ H) :
    finrank F₃ A + u.ncard ≤ finrank F₃ H := by
  induction u using WellFounded.induction (measure (fun u : Set I => u.ncard)).wf generalizing H with
  | h u ih =>
    rcases u.eq_empty_or_nonempty with h|⟨i,hi⟩
    · rw [h,Set.ncard_empty,add_zero]
      exact finrank_mono hA
    obtain ⟨Y,hY,he⟩ := ht _ hi
    let J := H ⊓ (pairing Y).ker
    have hh : J < H := by
      refine lt_of_le_not_ge inf_le_left fun h => ?_
      have hs : trace (Y * b i) = 0 := (h (hH (mem_hull b hi))).2
      rw [trace_mul_comm,hY.1] at hs
      exact one_ne_zero hs
    have hn := delete_size hi
    have he' : hull b (u \ {i}) ≤ J := by
      refine le_inf ((hull_mono b Set.sdiff_subset).trans hH) (hull_le.mpr fun k hk => ?_)
      change trace (Y * b k) = 0
      rw [trace_mul_comm,hY.2 _ (hu hk.1) hk.2]
    have ha : A ≤ J := by
      refine le_inf hA fun X hX => ?_
      change trace (Y * X) = 0
      rw [trace_mul_comm,he _ hX]
    have hs := ih (u \ {i}) (show (u \ {i}).ncard < u.ncard by omega)
      (Set.sdiff_subset.trans hu) (fun _ hl => ht _ hl.1) he' ha
    have := finrank_lt_finrank_of_lt hh
    omega

theorem limit {A : Family F₃} (hu : u ⊆ D.extras) (hA : A ≤ D.host)
    (ht : ∀ i ∈ u, ∃ Y, D.single i Y ∧ ∀ X ∈ A, trace (X * Y) = 0) :
    finrank F₃ A + u.ncard ≤ 4 :=
  (D.cost hu ht (hull_mono b (hu.trans Set.sdiff_subset)) hA).trans D.host_dim.le

theorem dyad_test (hi : i ∈ D.extras) :
    ∃ Y, D.single i Y ∧ ∀ ⦃z x⦄, D.effective (dy z x) → trace (dy z x * Y) = 0 := by
  obtain ⟨Y,hY,he⟩ := D.test hi
  refine ⟨Y,hY,fun z x hX => ?_⟩
  obtain ⟨v,hv,hv',hz⟩ := D.hollow i x
  exact he hX hv hv' (by rw [dy_project,show x ⬝ᵥ a i *ᵥ v = 0 from hz,zero_smul])

theorem dyad_bound (hX : D.effective (dy z x)) (hY : D.effective (dy p q)) :
    finrank F₃ (F₃ ∙ dy z x ⊔ F₃ ∙ dy p q : Family F₃) + D.extras.ncard ≤ 4 := by
  refine D.limit (Set.Subset.refl _) (sup_le ((span_singleton_le_iff_mem _ _).mpr hX.1)
    ((span_singleton_le_iff_mem _ _).mpr hY.1)) ?_
  intro i hi
  obtain ⟨Y,hY',he⟩ := D.dyad_test hi
  have hh : F₃ ∙ dy z x ⊔ F₃ ∙ dy p q ≤ (pairing Y).ker := by
    refine sup_le ((span_singleton_le_iff_mem _ _).mpr ?_) ((span_singleton_le_iff_mem _ _).mpr ?_)
    · change trace (Y * dy z x) = 0
      rw [trace_mul_comm,he hX]
    change trace (Y * dy p q) = 0
    rw [trace_mul_comm,he hY]
  exact ⟨Y,hY',fun X h => by rw [trace_mul_comm];exact hh h⟩

theorem min_t (hX : D.effective (dy z x)) (hz : z ≠ 0) (hx : x ≠ 0) : 3 ≤ t.ncard := by
  have hh := D.dyad_bound hX hX
  rw [sup_idem,finrank_span_singleton (dy_ne hz hx)] at hh
  have := D.extras_count
  omega

theorem parallel (ht : t.ncard ≤ 3) (hX : D.effective (dy z x)) (hz : z ≠ 0)
    (hx : x ≠ 0) (hY : D.effective (dy p q)) : dy p q ∈ F₃ ∙ dy z x := by
  by_contra hn
  have he : Apart F₃ (dy z x) (dy p q) := ⟨dy_ne hz hx,hn⟩
  have hh := D.dyad_bound hX hY
  rw [he.dim] at hh
  have := D.extras_count
  omega

end Wheel

structure Voice (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f y : V F₃)
    (m n : I) (t : Set I) (z x : V F₃) : Prop extends Wheel a b c P s f y m n t where
  hz : z ≠ 0
  hx : x ≠ 0
  activeX : toWheel.toStage.effective (dy z x)

namespace Voice

variable (D : Voice a b c P s f y m n t z x)
include D

section

variable {W : I → M F₃}

abbrev chord (D : Voice a b c P s f y m n t z x) (l : I) := D.shot x l

theorem listens (hW : D.sound (dy z x) W) (hi : i ∈ D.focus) (hj : j ∈ D.focus)
    (hp : Apart F₃ (D.pulse i) (D.pulse j)) :
    ∃ l ∈ D.focus, ∃ (r d : F₃), D.pulse l = r • D.pulse i + d • D.pulse j ∧
      ∃ e : F₃, e ≠ 0 ∧ ∀ w ∈ P, D.chord l w • W l *ᵥ z -
        r • D.chord i w • W i *ᵥ z - d • D.chord j w • W j *ᵥ z = e • w := by
  by_contra! h
  apply dy_ne D.hz D.hx
  refine D.recover (D.sub hi) (D.sub hj) hp D.activeX.1 ?_
  intro l hl
  by_cases hh : l ∈ D.focus
  · obtain ⟨r,d,he⟩ := D.key (D.sub hi) (D.sub hj) hp hl.1
    obtain ⟨Y,hY⟩ := D.pulse_surprise D.fabric_dim (D.sub hi) (D.sub hj) hl.1 he
    refine ⟨Y,?_,fun o ho => ?_⟩
    · by_contra ht
      obtain ⟨w,hw,hw'⟩ := h l hh r d he _ ht
      have ha := hW hw Y
      rw [D.three_vanish (D.sub hi) (D.sub hj) hl.1 hY,dy_project,dy_project,dy_project,
        mulVec_smul,mulVec_smul,mulVec_smul] at ha
      exact hw' ha
    have hoi : o ≠ i := fun h => ho.2 (Or.inl h)
    have hoj : o ≠ j := fun h => ho.2 (Or.inr h)
    rw [hY _ ho.1,ite_eq_right hoi,ite_eq_right hoj,sub_zero,sub_zero]
  obtain ⟨Y,hY⟩ := D.pulse_pair D.fabric_dim hl.1 (D.sub hi) (r := 0)
    (by rw [D.inactive hl.1 hh,zero_smul])
  obtain ⟨w,hw,hw',hz⟩ := D.hollow l x
  refine ⟨Y,(smul_eq_zero_iff_left hw').mp ?_,fun o ho => ?_⟩
  · rw [← hW hw Y]
    refine sum_eq_zero fun o ho => ?_
    by_cases h : o = l
    · rw [h,dy_project,show x ⬝ᵥ a l *ᵥ w = 0 from hz,zero_smul,mulVec_zero,smul_zero]
    rw [hY _ (Set.mem_toFinset.mp ho),ite_eq_right h,ite_self,sub_zero,zero_smul]
  rw [hY _ ho.1,ite_self,sub_zero]

end

theorem apart (hi : i ∈ D.focus) (hj : j ∈ D.focus)
    (hp : Apart F₃ (D.pulse i) (D.pulse j)) (hv : v ∈ P) (hv' : v ≠ 0)
    (hi' : D.chord i v = 0) : D.chord j v ≠ 0 := by
  intro hj'
  obtain ⟨W,hW⟩ := D.effective_sound D.activeX
  obtain ⟨l,hl,r,d,he,e,he',hh⟩ := D.listens hW hi hj hp
  have hs : D.scale l * D.chord l v - r * (D.scale i * D.chord i v) -
      d * (D.scale j * D.chord j v) = 0 := D.shots he x hv
  rw [hi',hj',mul_zero,mul_zero,mul_zero,mul_zero,sub_zero,sub_zero] at hs
  have ht := hh v hv
  rw [hi',hj',(mul_eq_zero.mp hs).resolve_left (D.loud hl),zero_smul,zero_smul,
    zero_smul,smul_zero,smul_zero,sub_zero,sub_zero] at ht
  exact smul_ne_zero he' hv' ht.symm

theorem clear (hi : i ∈ D.focus) : x ∉ normal (D.source i) := by
  intro h
  obtain ⟨j,hj,hp⟩ := D.mate hi
  obtain ⟨v,hv,hv',hz⟩ := D.hollow j x
  exact D.apart hj hi hp.symm hv hv' hz (normal_mem.mp h _ ⟨_,hv,rfl⟩)

theorem hears (hi : i ∈ D.focus) : ∃ v ∈ P, D.chord i v ≠ 0 := by
  by_contra! h
  apply D.clear hi
  exact normal_mem.mpr fun _ ⟨v,hv,he⟩ => he ▸ h v hv

section

variable {W : I → M F₃}

abbrev pitch (D : Voice a b c P s f y m n t z x) (W : I → M F₃) (i : I) :=
  (D.scale i)⁻¹ • W i *ᵥ z

theorem pitch_sum (hi : i ∈ D.focus) (hj : j ∈ D.focus) {r d : F₃}
    (he : D.pulse l = r • D.pulse i + d • D.pulse j) (hv : v ∈ P) (h0 : D.chord l v = 0)
    (W : I → M F₃) :
    D.chord l v • W l *ᵥ z - r • D.chord i v • W i *ᵥ z - d • D.chord j v • W j *ᵥ z =
      (r * (D.scale i * D.chord i v)) • (D.pitch W j - D.pitch W i) := by
  have hh : D.scale l * D.chord l v - r * (D.scale i * D.chord i v) -
      d * (D.scale j * D.chord j v) = 0 := D.shots he x hv
  rw [h0,mul_zero,zero_sub,sub_eq_zero] at hh
  have hu (k) (hk : k ∈ D.focus) :
      (D.scale k * D.chord k v) • D.pitch W k = D.chord k v • W k *ᵥ z := by
    rw [pitch,mul_comm,mul_smul,smul_inv_smul₀ (D.loud hk)]
  rw [h0,zero_smul,zero_sub,← hu _ hi,← hu _ hj,← mul_smul r,← mul_smul d,
    ← hh,neg_smul,smul_sub]
  abel

theorem unique_pitch (hW : D.sound (dy z x) W) (hi : i ∈ D.focus) (hj : j ∈ D.focus)
    (hp : Apart F₃ (D.pulse i) (D.pulse j)) : D.pitch W j - D.pitch W i ≠ 0 := by
  intro h
  obtain ⟨l,_,r,d,he,e,he',hh⟩ := D.listens hW hi hj hp
  obtain ⟨v,hv,hv',hz⟩ := D.hollow l x
  have hu := hh v hv
  rw [D.pitch_sum hi hj he hv hz,h,smul_zero] at hu
  exact smul_ne_zero he' hv' hu.symm

theorem silent_pitch (hW : D.sound (dy z x) W) (hi : i ∈ t) (hj : j ∈ t)
    (hl : l ∈ t) (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j) :
    D.pitch W j - D.pitch W i ∈ P ∧ D.chord l (D.pitch W j - D.pitch W i) = 0 := by
  have ha : Apart F₃ (D.pulse i) (D.pulse j) :=
    ⟨D.pulse_live (D.inside_t hi),D.separate _ hj _ hi hij.symm⟩
  obtain ⟨r,d,he⟩ := D.key (D.sub_t hi) (D.sub_t hj) ha (D.sub_t hl)
  have hr : r ≠ 0 := by
    intro ht
    rw [ht,zero_smul,zero_add] at he
    exact D.separate _ hl _ hj hlj (mem_span_singleton.mpr ⟨_,he.symm⟩)
  obtain ⟨Y,hY⟩ := D.pulse_surprise D.fabric_dim (D.sub_t hi) (D.sub_t hj) (D.sub_t hl) he
  obtain ⟨v,hv,hv',hz⟩ := D.hollow l x
  have hh := hW hv Y
  rw [D.three_vanish (D.sub_t hi) (D.sub_t hj) (D.sub_t hl) hY,
    dy_project,dy_project,dy_project,mulVec_smul,mulVec_smul,mulVec_smul] at hh
  have hm := (D.pitch_sum (D.inside_t hi) (D.inside_t hj) he hv hz W).symm.trans hh
  have ht := D.apart (D.inside_t hl) (D.inside_t hi)
    ⟨D.pulse_live (D.inside_t hl),D.separate _ hi _ hl hli.symm⟩ hv hv' hz
  have hs : D.pitch W j - D.pitch W i ∈ F₃ ∙ v := by
    apply ((F₃ ∙ _).smul_mem_iff (mul_ne_zero hr (mul_ne_zero (D.loud (D.inside_t hi)) ht))).mp
    rw [hm]
    exact smul_mem _ _ (mem_span_singleton_self _)
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hs
  rw [← hd]
  refine ⟨smul_mem _ _ hv,?_⟩
  rw [chord,Chorus.shot,mulVec_smul,dotProduct_smul,
    show x ⬝ᵥ a l *ᵥ v = 0 from hz,smul_zero]

end

theorem three : t.ncard = 3 := by
  refine Nat.le_antisymm ?_ (D.min_t D.activeX D.hz D.hx)
  by_contra! h
  obtain ⟨i,j,k,l,hi,hj,hk,hl,hij,hik,hil,hjk,hjl,hkl⟩ :=
    (Set.three_lt_ncard_iff (Set.toFinite _)).mp h
  obtain ⟨W,hW⟩ := D.effective_sound D.activeX
  have hh := D.silent_pitch hW hi hj hk hij hik.symm hjk.symm
  have hu := D.silent_pitch hW hi hj hl hij hil.symm hjl.symm
  have ht := D.unique_pitch hW (D.inside_t hi) (D.inside_t hj)
    ⟨D.pulse_live (D.inside_t hi),D.separate _ hj _ hi hij.symm⟩
  exact D.apart (D.inside_t hk) (D.inside_t hl)
    ⟨D.pulse_live (D.inside_t hk),D.separate _ hl _ hk hkl.symm⟩ hh.1 ht hh.2 hu.2

theorem tied (hi : i ∈ t) (hj : j ∈ t)
    (hij : i ≠ j) (ht : ∀ l ∈ D.focus, l ≠ j → l ≠ k → D.pulse l ∈ F₃ ∙ D.pulse i) :
    b j ∈ F₃ ∙ b k := by
  rw [← perp_perp (F₃ ∙ _),mem_perp]
  intro Y hY
  have hh := D.pulse_sum Y
  rw [← add_sum_erase _ _ (Set.mem_toFinset.mpr (D.sub_t hj))] at hh
  have he : ∑ l ∈ D.regular.toFinset.erase j, trace (b l*Y) • D.pulse l ∈ F₃ ∙ D.pulse i := by
    refine sum_mem fun l hl => ?_
    obtain ⟨hlj,hl⟩ := mem_erase.mp hl
    by_cases h : l = k
    · rw [h,mem_perp'.mp hY _ (mem_span_singleton_self _),zero_smul]
      exact zero_mem _
    apply smul_mem
    by_cases he : l ∈ D.focus
    · exact ht _ he hlj h
    rw [D.inactive (Set.mem_toFinset.mp hl) he]
    exact zero_mem _
  by_contra hz
  apply D.separate _ hj _ hi hij.symm
  apply ((F₃ ∙ _).smul_mem_iff hz).mp
  rw [eq_neg_of_add_eq_zero_left hh]
  exact neg_mem he

theorem many : 5 ≤ D.focus.ncard := by
  by_contra! h
  have ht := Set.ncard_sdiff_add_ncard_of_subset D.inside_t
  have he : (D.focus \ t).ncard = 1 := by rw [D.three] at ht;have := D.enough;omega
  obtain ⟨l,hl⟩ := Set.ncard_eq_one.mp he
  have hl' : l ∈ D.focus := (hl.ge (Set.mem_singleton _)).1
  obtain ⟨i,hi,hp⟩ := D.full _ hl'
  obtain ⟨j,k,hjk,hjk'⟩ := Set.ncard_eq_two.mp (show (t \ {i}).ncard = 2 from by
    have := delete_size hi
    rw [D.three] at this
    omega)
  have hj : j ∈ t \ {i} := hjk'.ge (Set.mem_insert _ _)
  have hk : k ∈ t \ {i} := hjk'.ge (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hb : b j ∈ F₃ ∙ b k := by
    refine D.tied hi hj.1 (Ne.symm (show j ≠ i from hj.2)) fun u hu huj huk => ?_
    by_cases h : u ∈ t
    · by_cases hh : u = i
      · rw [hh];exact mem_span_singleton_self _
      exact ((hjk'.le ⟨h,hh⟩).elim huj huk).elim
    rw [show u = l from hl.le ⟨hu,h⟩]
    exact hp
  obtain ⟨a',c',H,hH⟩ := trim_one D.toFrame
    (show s ∩ seen c (dy y f) = D.focus from rfl) (D.inside_t hj.1) hjk hb
  have hh := H.label_min H.eight (D.picked_label y) hH ⟨j,D.inside_t hj.1,hjk⟩
  have := delete_size (D.inside_t hk.1)
  omega

section

variable (hx : x ∈ normal D.deck)
include hx

theorem scan_zero (hZ : Z ∈ D.network) : scan x Z = 0 := by
  ext j
  have he : Z *ᵥ Pi.single j (1 : F₃) ∈ D.deck :=
    D.deck_project _ ⟨_,hZ,rfl⟩
  have hs := normal_mem.mp hx _ he
  rw [dotProduct_mulVec,dotProduct_single,mul_one] at hs
  exact hs

theorem flag_scaled (hv : v ∈ P) {r d : F₃}
    (he : D.pulse l = r • D.pulse i + d • D.pulse j) :
    D.chord l v • D.label l - r • D.chord i v • D.label i -
      d • D.chord j v • D.label j = 0 := by
  have hh := D.scan_zero hx (D.fraction he hv)
  rw [map_sub,map_sub,map_smul,map_smul,FiveLeaves.transit,FiveLeaves.transit,
    FiveLeaves.transit,scan_value,scan_value,scan_value] at hh
  exact hh

theorem match_label (hi : i ∈ D.focus)
    (hp : D.pulse i ∈ F₃ ∙ D.pulse j) : D.label i ∈ F₃ ∙ D.label j := by
  obtain ⟨v,hv,hv'⟩ := D.hears hi
  obtain ⟨r,hr⟩ := mem_span_singleton.mp hp
  have he := D.flag_scaled hx hv (show D.pulse i = r • D.pulse j + (0 : F₃) • D.pulse j
    by rw [hr,zero_smul,add_zero])
  rw [zero_smul,sub_zero,sub_eq_zero] at he
  apply ((F₃ ∙ _).smul_mem_iff hv').mp
  rw [he]
  exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _))

theorem same (hi : i ∈ t) (hj : j ∈ t) (hl : l ∈ t)
    (hij : i ≠ j) (hlj : l ≠ j) : D.label l ∈ F₃ ∙ D.label i := by
  have hp : Apart F₃ (D.pulse i) (D.pulse j) :=
    ⟨D.pulse_live (D.inside_t hi),D.separate _ hj _ hi hij.symm⟩
  obtain ⟨r,d,he⟩ := D.key (D.sub_t hi) (D.sub_t hj) hp (D.sub_t hl)
  obtain ⟨v,hv,hv',hz⟩ := D.hollow j x
  have hh := D.flag_scaled hx hv he
  rw [show D.chord j v = 0 from hz,zero_smul,smul_zero,sub_zero,sub_eq_zero] at hh
  have ht := D.apart (D.inside_t hj) (D.inside_t hl)
    ⟨D.pulse_live (D.inside_t hj),D.separate _ hl _ hj hlj⟩ hv hv' hz
  apply ((F₃ ∙ _).smul_mem_iff ht).mp
  rw [hh]
  exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _))

theorem same_t (hi : i ∈ t) (hj : j ∈ t) : D.label i ∈ F₃ ∙ D.label j := by
  by_cases hh : i = j
  · rw [hh];exact mem_span_singleton_self _
  have hs : ¬ t ⊆ {i,j} := by
    intro ht
    have hu := Set.ncard_mono ht
    rw [Set.ncard_pair hh,D.three] at hu
    omega
  obtain ⟨l,hl,hl'⟩ := Set.not_subset.mp hs
  exact D.same hx hj hl hi (fun h => hl' (Or.inr h.symm)) (fun h => hl' (Or.inl h.symm))

theorem same_all (hi : i ∈ D.focus) (hj : j ∈ D.focus) : D.label i ∈ F₃ ∙ D.label j := by
  obtain ⟨a,ha,ha'⟩ := D.full _ hi
  obtain ⟨b,hb,hb'⟩ := D.full _ hj
  apply (span_singleton_le_iff_mem _ _).mpr (Twin.other_eq
    (D.tag (D.inside hj)) (D.match_label hx hj hb'))
  exact (span_singleton_le_iff_mem _ _).mpr (D.same_t hx ha hb) (D.match_label hx hi ha')

theorem stack_zero (hv : v ∈ P) (hY : Y ∈ perp (hull b (D.regular \ D.focus))) :
    D.stack v Y = 0 := by
  obtain ⟨j,hj⟩ := D.present
  have he : D.scale j • D.stack v Y = dy (D.stack v Y *ᵥ y) (D.label j) := by
    rw [Sextet.stack_eq,sum_mulVec,smul_sum,← rowFan_apply,map_sum]
    simp only [rowFan_apply,dy]
    refine sum_congr rfl fun i hi => ?_
    have ht := Set.mem_toFinset.mp hi
    by_cases hh : i ∈ D.focus
    · obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.same_all hx hh hj)
      change D.scale j • trace (b i*Y) • dy (a i *ᵥ v) (D.label i) =
        dy ((trace (b i*Y) • dy (a i *ᵥ v) (D.label i)) *ᵥ y) (D.label j)
      rw [← hr,smul_mulVec,dy_project,smul_dotProduct,dy,dy,vecMulVec_smul,
        smul_vecMulVec,smul_vecMulVec,smul_eq_mul,mul_smul,smul_comm (D.scale j),
        smul_comm (D.scale j)]
    rw [mem_perp_hull.mp hY _ ⟨ht,hh⟩,zero_smul,zero_mulVec,zero_vecMulVec,smul_zero]
  rw [D.concealed (D.closed hv Y),dy,zero_vecMulVec] at he
  exact (smul_eq_zero_iff_right (D.loud hj)).mp he

theorem supported (hX : X ∈ D.host) (hv : v ∈ P)
    (hY : Y ∈ perp (hull b (D.regular \ D.focus))) :
    (∑ i ∈ D.regular.toFinset, trace (b i*Y) • c i *ᵥ X *ᵥ a i *ᵥ v) =
      trace (X * Y) • v := by
  obtain ⟨F,hF⟩ := D.interpolate D.hf hX
  have hh := D.aligned_sum D.hf hv hF Y
  simp only [smul_sub,sum_sub_distrib,← map_smul F,← map_sum F] at hh
  have ht := D.stack_zero hx hv hY
  rw [Sextet.stack_eq] at ht
  rw [ht,map_zero,sub_zero] at hh
  exact hh

theorem force (hi : i ∈ D.focus) (hp : p ∈ normal (D.source i)) (hX : dy q p ∈ D.host) :
    dy q p ∈ hull b (D.regular \ D.focus) := by
  obtain ⟨j,hj,hij⟩ := D.mate hi
  obtain ⟨v,hv,hv',hz⟩ := D.hollow j p
  rw [← perp_perp (hull _ _),mem_perp]
  refine fun Y hY => (smul_eq_zero_iff_left hv').mp ?_
  rw [← D.supported hx hX hv hY]
  refine sum_eq_zero fun l hl => ?_
  by_cases hh : l ∈ D.focus
  · obtain ⟨r,d,he⟩ := D.key (D.sub hi) (D.sub hj) hij (D.sub hh)
    have ht := D.shots he p hv
    have hu : D.shot p i v = 0 := normal_mem.mp hp _ ⟨_,hv,rfl⟩
    rw [hu,hz,mul_zero,mul_zero,mul_zero,mul_zero,sub_zero,sub_zero] at ht
    have h₀ : p ⬝ᵥ a l *ᵥ v = 0 := (mul_eq_zero.mp ht).resolve_left (D.loud hh)
    rw [dy_project,h₀,zero_smul,mulVec_zero,smul_zero]
  rw [mem_perp_hull.mp hY _ ⟨Set.mem_toFinset.mp hl,hh⟩,zero_smul]

theorem several : 2 ≤ D.echoSet.ncard := by
  have he : D.focus \ t ⊆ D.echoSet := by
    intro i hi
    obtain ⟨j,hj,hp⟩ := D.full _ hi.1
    exact ⟨⟨D.sub hi.1,hi.2⟩,hi.1,j,hj,hp,D.same_all hx hi.1 (D.inside_t hj)⟩
  have := Set.ncard_sdiff_add_ncard_of_subset D.inside_t
  have := D.three
  have := D.many
  exact le_trans (by omega) (Set.ncard_mono he)

end

theorem reaches {B : M F₃} (E : Echo a b c P s f i j B Y)
    (hi : i ∈ D.focus) : z ∈ B.mulVecLin.ker := by
  obtain ⟨v,hv,hv'⟩ := D.hears hi
  have hh := E.neutral D.activeX.1 (E.beam_zero D.activeX.1)
    (show a i *ᵥ v ∈ D.source i from ⟨_,hv,rfl⟩)
  rw [dy_project] at hh
  exact (B.mulVecLin.ker.smul_mem_iff hv').mp hh

theorem distinct {B C : M F₃} (E : Echo a b c P s f i j B Y)
    (F : Echo a b c P s f k l C Z) (hi : i ∈ D.focus) (hk : k ∈ D.focus)
    (hc : trace (b k * Y) = 0) : D.source k ≠ D.source i := by
  intro he
  obtain ⟨v,hv,hv'⟩ := nonzero_of_dim (A := P) (by rw [D.plane];decide)
  have hh : b k *ᵥ a k *ᵥ v ∈ C.mulVecLin.ker :=
    (span_singleton_le_iff_mem _ _).mpr (D.reaches F hk)
      (Twin.line_of_mem E.kernel.le (D.reaches E hi) D.hz
        (E.neutral (mem_hull b F.hi.1) hc (he.le (show a k *ᵥ v ∈ D.source k from ⟨_,hv,rfl⟩))))
  change C *ᵥ b k *ᵥ a k *ᵥ v = 0 at hh
  rw [F.sound (mem_hull b F.hi.1) hv,F.one,one_smul] at hh
  exact hv' hh

theorem apart_source (hi : i ∈ D.focus) (hk : k ∈ D.focus)
    (he : D.source k ≠ D.source i) (hp : p ∈ normal (D.source i)) (hp' : p ≠ 0) :
    ∃ r ∈ D.source k, p ⬝ᵥ r ≠ 0 := by
  by_contra! h
  apply he
  refine Submodule.eq_of_le_of_finrank_le ?_ (by rw [D.source_dim (D.sub hi),D.source_dim (D.sub hk)])
  rw [← normal_normal (D.source i)]
  refine fun r hr => normal_mem.mpr fun w hw => ?_
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp
    (Twin.line_of_mem (normal_line (D.source_dim (D.sub hi))).le hp hp' hw)
  rw [dotProduct_smul,dotProduct_comm,h _ hr,smul_zero]

theorem unique_deck : x ∉ normal D.deck := by
  intro hx
  obtain ⟨i,k,hi,hk,hik⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp (D.several hx)
  obtain ⟨j,B,Y,E,hY⟩ := D.echo_test hi
  obtain ⟨l,C,Z,F,_⟩ := D.echo_test hk
  have he := D.distinct E F hi.2.1 hk.2.1 (hY.2 _ hk.1 hik.symm)
  obtain ⟨p,hp,hp',q,hq,hX⟩ := E.beam
  obtain ⟨r,hr,hr',w,hw,hW⟩ := F.beam
  obtain ⟨u,hu,hu'⟩ := D.apart_source hi.2.1 hk.2.1 he hp hp'
  have hb : width b (D.regular \ D.focus) ≤ 1 := by
    refine le_trans (width_le _ _) ?_
    have := Set.ncard_sdiff_add_ncard_of_subset D.sub
    have := D.six
    have := D.many
    omega
  obtain ⟨d,hd⟩ := mem_span_singleton.mp (Twin.line_of_mem hb
    (D.force hx hk.2.1 hr hW) (dy_ne hw hr') (D.force hx hi.2.1 hp hX))
  apply smul_ne_zero hu' hq
  rw [← dy_project,← hd,smul_mulVec,dy_project,normal_mem.mp hr _ hu,zero_smul,smul_zero]

end Voice

namespace Wheel

variable (D : Wheel a b c P s f y m n t)
include D

theorem unique (hx : x ∈ normal D.deck) (hX : dy z x ∈ D.host) :
    dy z x = 0 := by
  by_contra ht
  have hx' : x ≠ 0 := fun h => ht (by rw [h,dy,vecMulVec_zero])
  have hz : z ≠ 0 := fun h => ht (by rw [h,dy,zero_vecMulVec])
  have hp : dy z x *ᵥ D.peg = 0 := by
    rw [dy_project,normal_mem.mp hx _ (mem_sup_left (D.point D.hm.1.1.1).1),zero_smul]
  exact Voice.unique_deck (show Voice a b c P s f y m n t z x from ⟨D,hz,hx',hX,Or.inl hp⟩) hx

theorem plane_of_weak (hi : i ∈ D.weak) : finrank F₃ D.deck = 2 := by
  exact Nat.le_antisymm D.deck_small
    ((D.source_dim hi.1.1).ge.trans (finrank_mono (D.weak_under hi)))

theorem no_joint (ht : finrank F₃ D.deck = 2) :
    D.atPoint D.peg ⊓ D.atPoint D.tip = ⊥ := by
  refine eq_bot_iff.mpr fun X hX => (Submodule.mem_bot _).mpr ?_
  have he : D.deck ≤ X.mulVecLin.ker := by
    rw [Stage.deck,sup_le_iff,D.generated D.hm.1.1,D.generated D.hn.1,
      span_singleton_le_iff_mem,span_singleton_le_iff_mem]
    exact ⟨hX.1.2,hX.2.2⟩
  have hh : X ∈ byRows (normal D.deck) :=
    mem_rows.mpr fun k => normal_mem.mpr fun x hx => congrFun (show X *ᵥ x = 0 from he hx) k
  by_contra hn
  obtain ⟨z,x,hz,_,rfl⟩ := as_dy (pure_rows (normal_line ht) le_rfl _ hh hn)
  exact hn (D.unique ((dy_rows_iff hz).mp hh) hX.1.1)

theorem axes_bound (ht : finrank F₃ D.deck = 2) :
    finrank F₃ (D.atPoint D.peg) + finrank F₃ (D.atPoint D.tip) + D.weak.ncard ≤ 4 := by
  have hh := finrank_sup_add_finrank_inf_eq (D.atPoint D.peg) (D.atPoint D.tip)
  rw [D.no_joint ht,finrank_bot,add_zero] at hh
  rw [← hh]
  refine D.limit Set.sdiff_subset (sup_le inf_le_left inf_le_left) ?_
  intro i hi
  obtain ⟨Y,hY,he⟩ := D.weak_test hi
  refine ⟨Y,hY,fun X hX => ?_⟩
  obtain ⟨A,hA,B,hB,rfl⟩ := Submodule.mem_sup.mp hX
  rw [add_mul,trace_add,he ⟨hA.1,Or.inl hA.2⟩,he ⟨hB.1,Or.inr hB.2⟩,zero_add]

theorem weak_bound : D.weak.ncard + D.spare.ncard ≤ 1 := by
  rcases D.weak.eq_empty_or_nonempty with h|⟨i,hi⟩
  · rw [h,Set.ncard_empty,zero_add]
    exact D.one_spare
  have hh := D.axes_bound (D.plane_of_weak hi)
  have he : 2 ≤ finrank F₃ (D.atPoint D.peg) := D.two_hidden D.hm
  rcases D.spare.eq_empty_or_nonempty with h|h
  · rw [h,Set.ncard_empty,add_zero]
    have hu := dim_map (BasisCase.pick D.tip) D.host
    rw [D.host_dim] at hu
    have ht := (D.host.map (BasisCase.pick D.tip)).finrank_le
    rw [dimV] at ht
    have h₀ : 1 ≤ finrank F₃ (D.atPoint D.tip) := by
      change 1 ≤ finrank F₃ (D.host ⊓ (BasisCase.pick D.tip).ker : Family F₃)
      omega
    omega
  have ht : 2 ≤ finrank F₃ (D.atPoint D.tip) := D.two_hidden (D.second h)
  have := D.one_spare
  omega

theorem echo_floor : D.extras.ncard ≤ 1 + D.echoSet.ncard := by
  have hs : D.extras ⊆ D.weak ∪ D.spare ∪ D.echoSet := by
    intro i hi
    by_cases h : i ∈ D.echoSet
    · exact Or.inr h
    by_cases hh : i ∈ D.spare
    · exact Or.inl (Or.inr hh)
    exact Or.inl (Or.inl ⟨hi,fun hu => hh (hu.resolve_left h)⟩)
  exact (Set.ncard_mono hs).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add_right ((Set.ncard_union_le _ _).trans D.weak_bound) _))

theorem echo_some : D.echoSet.Nonempty := by
  rw [← Set.ncard_pos (Set.toFinite _)]
  have := D.echo_floor
  have := D.extras_count
  have := D.pulse_count
  omega

theorem voice : ∃ z x, Voice a b c P s f y m n t z x ∧ x ⬝ᵥ D.peg = 0 := by
  obtain ⟨i,hi⟩ := D.echo_some
  obtain ⟨j,B,Y,E,_⟩ := D.echo_test hi
  by_cases hp : D.peg ∈ D.source i
  · obtain ⟨x,hx,hx',z,hz,hX⟩ := E.beam
    have hh := normal_mem.mp hx _ hp
    exact ⟨z,x,⟨D,hz,hx',hX,Or.inl (by rw [dy_project,hh,zero_smul])⟩,hh⟩
  obtain ⟨z,hz,hz'⟩ := nonzero_of_dim (A := B.mulVecLin.ker) (by rw [E.kernel];decide)
  obtain ⟨x,hx,hX,hx'⟩ := E.off D.hm hp hz hz'
  exact ⟨z,x,⟨D,hz',hx,hX,Or.inl (by rw [dy_project,hx',zero_smul])⟩,hx'⟩

end Wheel

namespace Voice

variable (D : Voice a b c P s f y m n t z x)
include D

theorem two_echo : 2 ≤ D.echoSet.ncard := by
  have hh := D.extras_count
  rw [D.three] at hh
  have := D.echo_floor
  omega

theorem another_row : ∃ r ∉ F₃ ∙ x, dy z r ∈ D.host := by
  obtain ⟨i,k,hi,hk,hik⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp D.two_echo
  obtain ⟨j,B,Y,E,hY⟩ := D.echo_test hi
  obtain ⟨l,C,Z,F,_⟩ := D.echo_test hk
  have he := D.distinct E F hi.2.1 hk.2.1 (hY.2 _ hk.1 hik.symm)
  obtain ⟨p,hp',hp'',q,hq,hX⟩ := E.beam
  obtain ⟨u,hu,hu'⟩ := D.apart_source hi.2.1 hk.2.1 he hp' hp''
  have hy : q ∈ C.mulVecLin.ker := by
    have hh := F.neutral hX (F.beam_zero hX) hu
    rw [dy_project] at hh
    exact (C.mulVecLin.ker.smul_mem_iff hu').mp hh
  obtain ⟨d,hd⟩ := mem_span_singleton.mp
    (Twin.line_of_mem F.kernel.le hy hq (D.reaches F hk.2.1))
  refine ⟨p,fun h => ?_,by rw [show dy z p = d • dy q p by rw [← hd,dy,smul_vecMulVec]];exact smul_mem _ _ hX⟩
  have ht := Twin.other_eq hp'' h
  exact D.clear hi.2.1 ((span_singleton_le_iff_mem _ _).mpr hp' ht)

theorem impossible (hp : x ⬝ᵥ D.peg = 0) : False := by
  have ht : x ⬝ᵥ D.tip ≠ 0 := by
    intro ht
    apply D.unique_deck
    refine normal_mem.mpr fun w hw => ?_
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp ((D.generated D.hm.1.1).le hu)
    obtain ⟨s,rfl⟩ := mem_span_singleton.mp ((D.generated D.hn.1).le hv)
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,hp,ht,smul_zero,smul_zero,add_zero]
  obtain ⟨r,hr,hR⟩ := D.another_row
  let d := (r ⬝ᵥ D.tip) / (x ⬝ᵥ D.tip)
  have he : D.effective (dy z (r - d • x)) := by
    constructor
    · rw [dy,vecMulVec_sub,vecMulVec_smul]
      exact sub_mem hR (smul_mem _ _ D.activeX.1)
    right
    rw [dy_project,sub_dotProduct,smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ ht,sub_self,zero_smul]
  obtain ⟨e,he⟩ := mem_span_singleton.mp (D.parallel D.three.le D.activeX D.hz D.hx he)
  obtain ⟨p,hp⟩ := dual_vector D.hz
  have hw := congrArg (scan p) he
  rw [map_smul,scan_value,scan_value,dotProduct_comm p z,hp,one_smul,one_smul] at hw
  exact hr (mem_span_singleton.mpr ⟨e+d,by rw [add_smul,hw,sub_add_cancel]⟩)

end Voice

theorem Sextet.impossible (D : Sextet a b c P s f) : False := by
  rcases D.part with ⟨m,n,H⟩ | ⟨y,H⟩
  · exact H.impossible
  obtain ⟨m,n,S⟩ := H.stage
  obtain ⟨t,W⟩ := S.wheel
  obtain ⟨z,x,E,hp⟩ := W.voice
  exact E.impossible hp

theorem FiveLeaves.impossible (D : FiveLeaves a b c P s) : False := by
  obtain ⟨f,hf,hf'⟩ := nonzero_of_dim (A := normal P) (by rw [normal_line D.plane];decide)
  exact Sextet.impossible (f := f) (a := a) (b := b) (c := c) (P := P) (s := s)
    ⟨D,le_antisymm (Twin.line_of_mem (normal_line D.plane).le hf hf')
      ((span_singleton_le_iff_mem _ _).mpr hf),
      fun E => (E.remaining.resolve_left E.no_five).resolve_right E.no_seven⟩

end

end Lemmata.MatmulRank23.Ternary.Splice
