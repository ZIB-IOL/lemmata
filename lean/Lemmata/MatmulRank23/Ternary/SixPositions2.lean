module

public import Lemmata.MatmulRank23.Ternary.SixPositions1

/-!
# Six remaining positions (2 of 4)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Splice

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

open Side

variable {I : Type} [Fintype I] {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {s t u : Set I} {f x y z v w p q r g h d e : V F₃} {i j k l m n o : I}

structure Palette (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m n : I) : Prop extends Sextet a b c P s f where
  hm : m ∈ toSextet.toFiveLeaves.painted
  hn : n ∈ toSextet.toFiveLeaves.painted
  apart : Apart F₃ (toSextet.label m) (toSextet.label n)
  live : ∀ ⦃i⦄, i ∈ toSextet.toFiveLeaves.ridge → toSextet.pulse i ≠ 0

theorem SplitSix.palette (D : SplitSix a b c P s f m n) : Palette a b c P s f m n :=
  ⟨D.toSextet,D.hm.1,D.hn,⟨(D.flag_live D.hf D.hm.1.1.1).mpr D.hm.1.2,D.cross⟩,
    fun _ hi => D.pulse_live hi⟩

namespace Palette

variable (D : Palette a b c P s f m n)
include D

theorem axes : D.source n ≠ D.source m := fun h =>
  D.apart.2 (D.uniform_axis D.hm D.hn h)

theorem no_tip (hy : D.label m ⬝ᵥ y = 0)
    (hi : i ∈ D.planePart) (hi' : i ∉ D.classAt n) : D.label i ⬝ᵥ y = 0 := by
  by_cases hh : i ∈ D.painted
  · have he := (D.two_only D.hm D.hn D.axes hh).resolve_right (fun h => hi' (D.on_source hi.1 h.le))
    obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.uniform_axis D.hm hh he)
    rw [← hr,smul_dotProduct,hy,smul_zero]
  rw [Sextet.label,D.flag_dead hi hh,zero_dotProduct]

theorem strong_tip (hy : D.label n ⬝ᵥ y ≠ 0) (hi : i ∈ D.classAt n) (hi' : i ∈ D.painted) :
    D.label i ⬝ᵥ y ≠ 0 := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.uniform_axis hi' D.hn
    (D.same_face (D.one_source D.hn.1) hi).symm)
  exact fun h => hy (by rw [← hr,smul_dotProduct,h,smul_zero])

abbrev blank (D : Palette a b c P s f m n) (Y : M F₃) (y : V F₃) :=
  ∀ v ∈ P, (∑ i ∈ D.regular.toFinset, trace (b i*Y) • (D.label i ⬝ᵥ y) • a i *ᵥ v) = 0

theorem blank_of (hy : D.label m ⬝ᵥ y = 0)
    (hY : ∀ i ∈ D.regular, trace (b i*Y) ≠ 0 → D.label i ∈ F₃ ∙ D.label m) : D.blank Y y := by
  intro v hv
  apply sum_eq_zero
  intro l hl
  by_cases ht : trace (b l*Y) = 0
  · rw [ht,zero_smul]
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (hY _ (Set.mem_toFinset.mp hl) ht)
  rw [← hr,smul_dotProduct,hy,smul_zero,zero_smul,smul_zero]

theorem sole_tip (hg : D.label m ⬝ᵥ y = 0) (hg' : D.label n ⬝ᵥ y ≠ 0) (hY : D.blank Y y)
    (hi : i ∈ D.classAt n) (hi' : i ∈ D.painted) (hy : trace (b i*Y) ≠ 0)
    (hv : v ∈ P) (hh : ∀ l ∈ D.classAt n, l ≠ i → trace (b l*Y) = 0 ∨ a l *ᵥ v = 0) :
    a i *ᵥ v = 0 := by
  have he := D.project_label hv Y y
  have hs : D.regular.toFinset ⊆ s.toFinset :=
    fun m hm => Set.mem_toFinset.mpr (Set.mem_toFinset.mp hm).1
  rw [← sum_sdiff hs,hY _ hv,add_zero] at he
  rw [sum_eq_single_of_mem i (mem_sdiff.mpr ⟨Set.mem_toFinset.mpr hi.1,
    fun h => (Set.mem_toFinset.mp h).2 hi'.1⟩)] at he
  · exact (smul_eq_zero_iff_right (D.strong_tip hg' hi hi')).mp
      ((smul_eq_zero_iff_right hy).mp he)
  intro l hl hli
  by_cases ht : trace (b l*Y) = 0
  · rw [ht,zero_smul]
  have hu : l ∈ D.planePart := by_contra fun h => (mem_sdiff.mp hl).2
    (Set.mem_toFinset.mpr ⟨Set.mem_toFinset.mp (mem_sdiff.mp hl).1,h⟩)
  by_cases ht' : l ∈ D.classAt n
  · rw [(hh _ ht' hli).resolve_left ht,smul_zero,smul_zero]
  rw [D.no_tip hg hu ht',zero_smul,smul_zero]

theorem blank_tip (hmark : D.mark n) (hg : D.label m ⬝ᵥ y = 0) (hg' : D.label n ⬝ᵥ y ≠ 0) (hY : D.blank Y y)
    (hy : trace (b n*Y) = 0) (hi : i ∈ D.classAt n) (hi' : i ∈ D.painted) :
    trace (b i * Y) = 0 := by
  by_contra ht
  obtain ⟨k,hk,hki,hkn,he⟩ := D.one_more hmark hi (fun h => ht (by rw [h,hy]))
  obtain ⟨v,hv,hv',hu⟩ := D.zero_on (covers_linear (D.one_source D.hn.1) hk)
  have hh : a i *ᵥ v = 0 := by
    refine D.sole_tip hg hg' hY hi hi' ht hv fun l hl hli => ?_
    rcases he.le hl with h|h|h
    · exact Or.inl (by rw [show l = n from h,hy])
    · exact (hli h).elim
    exact Or.inr (by rw [show l = k from h,hu])
  obtain ⟨Z,hZ,hz⟩ := D.mark_test hmark
  have hn : a n *ᵥ v = 0 := by
    refine D.sole_tip (Y := Z) hg hg' (D.blank_of hg (fun l hl hl' =>
      (hl.2 (covers_linear (D.one_source D.hn.1) (leaf_mem.mp hZ ⟨hl.1,hl'⟩))).elim))
      (D.on_source D.hn.1.1 le_rfl) D.hn hz hv fun l hl hln => ?_
    rcases he.le hl with h|h|h
    · exact (hln h).elim
    · exact Or.inr (by rw [show l = i from h,hh])
    exact Or.inr (by rw [show l = k from h,hu])
  obtain ⟨l,hl,_,hl'⟩ := D.test_power hmark hZ hz hv hv'
  rcases he.le hl with h|h|h
  · exact hl' (by rw [show l = n from h,hn])
  · exact hl' (by rw [show l = i from h,hh])
  exact hl' (by rw [show l = k from h,hu])

theorem blank_purge (hmark : D.mark n) (hg : D.label m ⬝ᵥ y = 0) (hg' : D.label n ⬝ᵥ y ≠ 0) (hY : D.blank Y y) :
    ∃ Z, (∀ i ∈ D.regular, trace (b i * Z) = trace (b i*Y)) ∧
      ∀ i ∈ D.classAt n, i ∈ D.painted → trace (b i * Z) = 0 := by
  obtain ⟨X,hX,hx⟩ := D.mark_test hmark
  let Z := Y - (trace (b n*Y) / trace (b n*X)) • X
  have he (i) (hi : i ∈ D.regular) : trace (b i * Z) = trace (b i * Y) := by
    have hu : trace (b i * X) = 0 := by_contra fun h =>
      hi.2 (covers_linear (D.one_source D.hn.1) (leaf_mem.mp hX ⟨hi.1,h⟩))
    rw [show Z = _ from rfl,Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,hu,smul_zero,sub_zero]
  have hz : trace (b n * Z) = 0 := by
    rw [show Z = _ from rfl,Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul,
      div_mul_cancel₀ _ hx,sub_self]
  refine ⟨Z,he,fun _ hi hi' => D.blank_tip hmark hg hg' (fun v hv => ?_) hz hi hi'⟩
  rw [← hY _ hv]
  exact sum_congr rfl fun j hj => by rw [he _ (Set.mem_toFinset.mp hj)]

theorem purge (hmark : D.mark n) (hY : ∀ i ∈ D.regular, trace (b i*Y) ≠ 0 → D.label i ∈ F₃ ∙ D.label m) :
    ∃ Z, (∀ i ∈ D.regular, trace (b i * Z) = trace (b i*Y)) ∧
      ∀ i ∈ D.classAt n, i ∈ D.painted → trace (b i * Z) = 0 := by
  obtain ⟨y,hg,hg'⟩ := Sextet.dual D.apart.2
  exact D.blank_purge hmark hg hg' (D.blank_of hg hY)

end Palette

namespace DoubleSix

variable (D : DoubleSix a b c P s f m n)
include D

theorem leave (hY : ∀ i ∈ D.classAt n, trace (b i*Y) = 0)
    (hw : w ⬝ᵥ D.peg = 0) (hv : v ∈ P) (y : V F₃) :
    (∑ l ∈ D.regular.toFinset, trace (b l*Y) • c l *ᵥ dy y w *ᵥ a l *ᵥ v) +
      (∑ l ∈ D.awayPart.toFinset, trace (b l*Y) • c l *ᵥ dy y w *ᵥ a l *ᵥ v) =
    trace (dy y w * Y) • v := by
  rw [← D.sum_value hv]
  have hs : D.regular.toFinset ⊆ s.toFinset :=
    fun m hm => Set.mem_toFinset.mpr (Set.mem_toFinset.mp hm).1
  rw [← sum_sdiff hs,add_comm]
  congr 1
  refine sum_subset ?_ ?_
  · intro l hl
    have hu := Set.mem_toFinset.mp hl
    exact mem_sdiff.mpr ⟨Set.mem_toFinset.mpr hu.1.1,fun h => (Set.mem_toFinset.mp h).2 hu.1⟩
  intro l hl hh
  obtain ⟨hl,hh'⟩ := mem_sdiff.mp hl
  have ht : l ∈ D.planePart := by_contra fun h =>
    hh' (Set.mem_toFinset.mpr ⟨Set.mem_toFinset.mp hl,h⟩)
  have hc : l ∈ D.crown := by_contra fun h => hh (Set.mem_toFinset.mpr (D.crown_compl.ge ⟨ht,h⟩))
  rcases hc with h|h
  · obtain ⟨r,hr⟩ := mem_span_singleton.mp ((D.generated D.hm.1.1).le (h.2 _ hv))
    rw [← hr,mulVec_smul,dy_project,show w ⬝ᵥ D.lead m = 0 from hw,zero_smul,smul_zero,mulVec_zero,smul_zero]
  rw [hY _ h,zero_smul]

end DoubleSix

section

variable {σ τ : I → F₃}

namespace Unison

variable (D : Unison a b c P s f m t σ τ)
include D

theorem curtain (hi : i ∈ t) (hk : k ∈ t) (hl : l ∈ D.regular)
    (hu : D.delta i k (b l) ≠ 0) : D.label l ∈ F₃ ∙ D.note := by
  have hh : l ∈ t := by
    by_contra hn
    have hli : l ≠ i := fun h => hn (h ▸ hi)
    have hlk : l ≠ k := fun h => hn (h ▸ hk)
    exact hu (by rw [D.value hi hk hl,ite_eq_right hli,ite_eq_right hlk,sub_zero])
  apply ((F₃ ∙ D.note).smul_mem_iff (D.right hh)).mp
  rw [D.tone hh]
  exact mem_span_singleton_self _

theorem spoke (G : DoubleSix a b c P s f m n) (hf : G.classAt n ⊆ G.painted)
    (hi : i ∈ t) (hk : k ∈ t) :
    ∃ Y, Spoke a b c P s f m n k (σ k • D.gap i k) Y := by
  obtain ⟨Y,hY,hy⟩ := G.palette.purge G.hn' (Y := D.test i k)
    (fun _ hl hu => D.curtain hi hk hl hu)
  refine ⟨Y,G,D.regulars hk,smul_mem _ _ (sub_mem (D.output_cols hi) (D.output_cols hk)),
    fun y w hw v hv => ?_⟩
  have hh := G.leave (Y := Y) (fun i hl => hy i hl (hf hl)) hw hv y
  rw [D.select hi hk hY,D.output_eq,D.output_eq] at hh
  rw [← hh]
  congr 1
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.shift hi hk hv)
  have he : dy y w *ᵥ D.input i *ᵥ v = dy y w *ᵥ D.input k *ᵥ v := by
    rw [← sub_eq_zero,← mulVec_sub,← hr,mulVec_smul,dy_project,
      show w ⬝ᵥ D.pos = 0 from hw,zero_smul,smul_zero]
  rw [he,← sub_mulVec,add_sub_add_right_eq_sub,input,smul_mulVec,smul_mulVec,
    mulVec_smul,dy_project,mulVec_smul,mulVec_smul,gap,smul_comm]

theorem same_input (hi : i ∈ t) (hk : k ∈ t) :
    ∃ v ∈ P, v ≠ 0 ∧ D.input i *ᵥ v = D.input k *ᵥ v := by
  let F := (D.input i - D.input k).mulVecLin
  have hh : P.map F ≤ F₃ ∙ D.pos := by
    rintro _ ⟨v,hv,rfl⟩
    change (D.input i - D.input k) *ᵥ v ∈ F₃ ∙ D.pos
    rw [sub_mulVec]
    exact D.shift hi hk hv
  have hd := dim_map F P
  rw [D.plane] at hd
  have := (finrank_mono hh).trans (Twin.one _ D.pos)
  obtain ⟨v,hv,hv'⟩ := nonzero_of_dim (A := P ⊓ F.ker) (by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,add_zero] at hd
    omega)
  have he : (D.input i - D.input k) *ᵥ v = 0 := hv.2
  rw [sub_mulVec,sub_eq_zero] at he
  exact ⟨v,hv.1,hv',he⟩

theorem gap_ne (hi : i ∈ t) (hk : k ∈ t) (hik : i ≠ k) : D.gap i k ≠ 0 := by
  obtain ⟨v,hv,hv',he⟩ := D.same_input hi hk
  intro hn
  have hy : D.output i = D.output k := sub_eq_zero.mp hn
  apply smul_ne_zero (D.loud hi hk hik) hv'
  rw [← D.sound hi hk hv (mem_hull _ (D.regulars hi)),he,hy,sub_self]

theorem include_axis (G : DoubleSix a b c P s f m n) (hf : G.classAt n ⊆ G.painted)
    (hi : i ∈ t) (hk : k ∈ t) (hik : i ≠ k) : D.source m ≤ D.source k := by
  obtain ⟨Y,H⟩ := D.spoke G hf hi hk
  exact (H.close (smul_ne_zero (D.left hk) (D.gap_ne hi hk hik))).1

theorem same_plane (hk : k ∈ t) (hp : D.source m ≤ D.source k) (hi : i ∈ t) :
    D.source i = D.source k := by
  refine Submodule.eq_of_le_of_finrank_le ?_ (by rw [D.source_dim (D.regulars hi),
    D.source_dim (D.regulars hk)])
  rw [← D.image hi]
  rintro _ ⟨v,hv,rfl⟩
  have hh : D.input k *ᵥ v ∈ D.source k := by rw [← D.image hk];exact ⟨_,hv,rfl⟩
  exact (Submodule.sub_mem_iff_left _ hh).mp
    (hp ((D.generated D.hm.1).ge (D.shift hi hk hv)))

theorem no_echo (G : DoubleSix a b c P s f m n) (hf : G.classAt n ⊆ G.painted)
    (hi : i ∈ t) (hk : k ∈ t) (hl : l ∈ t)
    (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l) (hv : v ∈ P) (hv' : v ≠ 0)
    (hu : D.input k *ᵥ v ∈ D.source m) : D.input i *ᵥ v ≠ D.input k *ᵥ v := by
  intro he
  obtain ⟨Y,H⟩ := D.spoke G hf hi hk
  have hp := D.include_axis G hf hi hk hik
  have hh : (σ k • D.gap i k) *ᵥ b i *ᵥ D.input k *ᵥ v =
      σ k • D.delta i k (b i) • v := by
    rw [smul_mulVec,← D.sound hi hk hv (mem_hull b (D.regulars hi)),he,gap,sub_mulVec]
  have hn := smul_ne_zero (D.left hk) (smul_ne_zero (D.loud hi hk hik) hv')
  refine H.no_nilpotent (D.regulars hi) (D.regulars hl) hik hkl.symm hil
    (D.same_plane hk hp hi) (D.same_plane hk hp hl) (z := b i *ᵥ D.input k *ᵥ v)
    (hh.symm ▸ hn) ?_
  rw [hh,mulVec_smul,mulVec_smul,smul_comm (σ k)]
  rw [input,smul_mulVec] at hu
  exact smul_mem _ _ hu

theorem axis_coeff (hi : i ∈ t) (hk : k ∈ t) (hv : v ∈ P) (hv' : v ≠ 0)
    (hu : D.input k *ᵥ v ∈ D.source m) :
    ∃ r : F₃, r ≠ 0 ∧ r • D.pos = D.input i *ᵥ v := by
  have he := (Submodule.sub_mem_iff_left (D.source m) hu).mp
    ((D.generated D.hm.1).ge (D.shift hi hk hv))
  obtain ⟨r,hr⟩ := mem_span_singleton.mp ((D.generated D.hm.1).le he)
  exact ⟨r,fun h => D.inject hi hv hv' (by rw [← hr,h,zero_smul]),hr⟩

theorem small (G : DoubleSix a b c P s f m n) (hf : G.classAt n ⊆ G.painted) :
    t.ncard ≤ 2 := by
  by_contra! h
  obtain ⟨i,k,l,hi,hk,hl,hik,hil,hkl⟩ := (Set.two_lt_ncard_iff (Set.toFinite _)).mp h
  have hp := D.include_axis G hf hi hk hik
  have hh : D.pos ∈ D.source m := (D.point D.hm.1.1).1
  obtain ⟨v,hv,he⟩ := (D.image hk).ge (hp hh)
  rw [mulVecLin_apply] at he
  have hv' : v ≠ 0 := fun h => D.pos_ne (by rw [← he,h,mulVec_zero])
  have hu : D.input k *ᵥ v ∈ D.source m := he.symm ▸ hh
  obtain ⟨r,hr,hr'⟩ := D.axis_coeff hi hk hv hv' hu
  obtain ⟨s',hs,hs'⟩ := D.axis_coeff hl hk hv hv' hu
  have h3 : ∀ a b : F₃, a ≠ 0 → b ≠ 0 → a = 1 ∨ b = 1 ∨ a = b := by decide
  rcases h3 r s' hr hs with h|h|h
  · exact D.no_echo G hf hi hk hl hik hil hkl hv hv' hu (by rw [← hr',he,h,one_smul])
  · exact D.no_echo G hf hl hk hi hkl.symm hil.symm hik.symm hv hv' hu (by rw [← hs',he,h,one_smul])
  exact D.no_echo G hf hi hl hk hil hik hkl.symm hv hv'
    (by rw [← hs'];exact smul_mem _ _ hh) (by rw [← hr',←hs',h])

end Unison

end

namespace Palette

variable (D : Palette a b c P s f m n)
include D

abbrev band (D : Palette a b c P s f m n) :=
  {i ∈ D.ridge | D.label i ∈ F₃ ∙ D.label m}

abbrev front (D : Palette a b c P s f m n) :=
  {i ∈ D.ridge | D.label i ∉ F₃ ∙ D.label n}

abbrev pure (D : Palette a b c P s f m n) :=
  ∀ i ∈ D.ridge, D.label i ∈ F₃ ∙ D.label m ∨ D.label i ∈ F₃ ∙ D.label n

theorem flip : Palette a b c P s f n m := ⟨D.toSextet,D.hn,D.hm,D.apart.symm,D.live⟩

theorem switch (h : D.pure) : D.flip.pure := fun _ hi => (h _ hi).symm

theorem sub : D.band ⊆ D.front := fun _ hi => ⟨hi.1,fun h => D.tag hi.1 (D.apart.both hi.2 h)⟩

theorem front_exists : D.front.Nonempty := by
  obtain ⟨i,hi,hu⟩ := D.split (Twin.one _ (D.label n))
  exact ⟨_,hi,hu⟩

theorem all_pure (h : D.pure) : D.front ⊆ D.band :=
  fun _ hi => ⟨hi.1,(h _ hi.1).resolve_right hi.2⟩

theorem band_exists (h : D.pure) : D.band.Nonempty := D.front_exists.mono (D.all_pure h)

theorem clear (hy : D.label n ⬝ᵥ y = 0) : D.network.map (BasisCase.pick y) ≤ D.source m := by
  rw [map_le_iff_le_comap,D.net_span D.hm D.hn D.axes,sup_le_iff,span_singleton_le_iff_mem,
    span_singleton_le_iff_mem,Submodule.mem_comap,Submodule.mem_comap]
  change dy _ _ *ᵥ y ∈ _ ∧ dy _ _ *ᵥ y ∈ _
  rw [dy_project,dy_project,hy,zero_smul]
  exact ⟨smul_mem _ _ (D.point D.hm.1.1).1,zero_mem _⟩

theorem mute (hi : i ∈ D.flip.band) (hy : D.label n ⬝ᵥ y = 0) :
    D.label i ⬝ᵥ y = 0 := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp hi.2
  rw [← hr,smul_dotProduct,hy,smul_zero]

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

theorem piece {r q : F₃} (h : D.pulse l = r • D.pulse i + q • D.pulse k)
    (hy : D.label n ⬝ᵥ y = 0) (hv : v ∈ P) :
    (D.label l ⬝ᵥ y) • a l *ᵥ v - r • (D.label i ⬝ᵥ y) • a i *ᵥ v -
      q • (D.label k ⬝ᵥ y) • a k *ᵥ v ∈ D.source m := by
  apply D.clear hy
  refine ⟨_,D.fraction h hv,?_⟩
  rw [map_sub,map_sub,map_smul,map_smul]
  simp only [FiveLeaves.transit]
  change dy _ _ *ᵥ y - r • dy _ _ *ᵥ y - q • dy _ _ *ᵥ y = _
  rw [dy_project,dy_project,dy_project]

theorem off (hi : i ∈ D.regular) : ¬ D.source i ≤ D.source m :=
  fun h => Nat.not_succ_le_self _ ((D.source_dim hi).ge.trans
    ((finrank_mono h).trans (D.one_source D.hm.1).le))

theorem absent (hi : i ∈ D.band) (hl : l ∈ D.band) (hk : k ∈ D.flip.front)
    {r q : F₃} (h : D.pulse l = r • D.pulse i + q • D.pulse k) : q = 0 := by
  obtain ⟨y,hy,hy'⟩ := Sextet.dual hk.2
  by_contra hn
  apply D.flip.off hk.1.1
  rintro _ ⟨v,hv,rfl⟩
  have hh := D.flip.piece h hy hv
  rw [D.flip.mute hl hy,D.flip.mute hi hy,zero_smul,zero_smul,smul_zero,
    sub_zero,zero_sub,neg_mem_iff] at hh
  exact ((D.source n).smul_mem_iff hy').mp (((D.source n).smul_mem_iff hn).mp hh)

theorem free_pair (hi : i ∈ D.band) (hk : k ∈ D.flip.front) :
    Apart F₃ (D.pulse i) (D.pulse k) := by
  refine ⟨D.live hi.1,fun h => ?_⟩
  obtain ⟨r,hr⟩ := mem_span_singleton.mp h
  have he := D.absent hi hi hk (r := 1-r) (q := 1) (by rw [← hr,one_smul,← add_smul,sub_add_cancel,one_smul])
  exact one_ne_zero he

theorem straight (hi : i ∈ D.band) (hl : l ∈ D.band) : D.pulse l ∈ F₃ ∙ D.pulse i := by
  obtain ⟨k,hk⟩ := D.flip.front_exists
  obtain ⟨r,q,h⟩ := D.key hi.1.1 hk.1.1 (D.free_pair hi hk) hl.1.1
  rw [D.absent hi hl hk h,zero_smul,add_zero] at h
  exact mem_span_singleton.mpr ⟨r,h.symm⟩

theorem rescale (hi : i ∈ D.band) (hk : k ∈ D.band) :
    ∃ r t : F₃, r ≠ 0 ∧ t ≠ 0 ∧ t • D.label i = D.label m ∧
      (r*t) • D.pulse i = D.pulse k := by
  obtain ⟨t,ht⟩ := mem_span_singleton.mp (Twin.other_eq (D.tag hi.1) hi.2)
  obtain ⟨s',hs⟩ := mem_span_singleton.mp (D.straight hi hk)
  have ht' : t ≠ 0 := fun h => D.apart.1 (by rw [← ht,h,zero_smul])
  have hs' : s' ≠ 0 := fun h => D.live hk.1 (by rw [← hs,h,zero_smul])
  exact ⟨s'/t,t,div_ne_zero hs' ht',ht',ht,by rw [div_mul_cancel₀ _ ht',hs]⟩

theorem pair_input {r u t s' : F₃} (ht : t • D.label i = D.label m)
    (hs : s' • D.label j = D.label m)
    (he : (r*t) • D.pulse i = (u*s') • D.pulse j) (hv : v ∈ P) :
    (r • a i) *ᵥ v - (u • a j) *ᵥ v ∈ F₃ ∙ D.lead m := by
  have hh := DFunLike.congr_fun he (⟨v,hv⟩ : P)
  rw [LinearMap.smul_apply,LinearMap.smul_apply,D.pulse_eval,D.pulse_eval,← map_smul D.network.mkQ,
    ← map_smul D.network.mkQ,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at hh
  obtain ⟨y,hy,hy'⟩ := Sextet.dual D.apart.symm.2
  rw [← D.generated D.hm.1]
  apply ((D.source m).smul_mem_iff hy').mp
  apply D.clear hy
  refine ⟨_,hh,?_⟩
  change (_ - _ : M F₃) *ᵥ y = _
  rw [sub_mulVec,smul_mulVec,smul_mulVec,dy_project,dy_project,mul_smul,mul_smul,smul_sub,
    ← mul_smul t,← mul_smul s',← smul_eq_mul,← smul_dotProduct,ht,
    ← smul_eq_mul s',← smul_dotProduct,hs,smul_mulVec,smul_mulVec,smul_comm r,smul_comm u]

theorem unison (ht : D.band.Nonempty) :
    ∃ σ τ, Unison a b c P s f m D.band σ τ := by
  obtain ⟨k,hk⟩ := ht
  have he (i) (hi : i ∈ D.band) := D.rescale hi hk
  choose! σ τ hs ht hu hv using he
  refine ⟨σ,τ,D.toSextet,D.hm,fun _ hi => hi.1,fun i hi => hs i hi,
    fun i hi => ht i hi,fun i hi => hu i hi,fun i hi j hj v hw => ?_⟩
  exact D.pair_input (hu i hi) (hu j hj) ((hv i hi).trans (hv j hj).symm) hw

theorem pure_shift (h : D.pure) (hi : i ∈ D.band) (hy : Y ∈ perp (hull b (D.band \ {i}))) :
    trace (b i*Y) = 0 := by
  by_contra hn
  obtain ⟨y,hg,hg'⟩ := Sextet.dual (D.sub hi).2
  apply D.off hi.1.1
  rintro _ ⟨v,hv,rfl⟩
  have hh : D.stack v Y *ᵥ y ∈ D.source m := D.clear hg ⟨_,D.closed hv Y,rfl⟩
  rw [Sextet.stack_eq,sum_mulVec,sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi.1.1)] at hh
  · rw [smul_mulVec,FiveLeaves.transit,dy_project] at hh
    exact ((D.source m).smul_mem_iff hg').mp (((D.source m).smul_mem_iff hn).mp hh)
  intro l hl hli
  have hu := Set.mem_toFinset.mp hl
  by_cases hh : l ∈ labels c P s
  · rcases h l ⟨hu,hh⟩ with hi'|hi'
    · rw [mem_perp_hull.mp hy _ ⟨⟨⟨hu,hh⟩,hi'⟩,hli⟩,zero_smul,zero_mulVec]
    rw [smul_mulVec,FiveLeaves.transit,dy_project,
      show D.flag f l ⬝ᵥ y = 0 from D.mute ⟨⟨hu,hh⟩,hi'⟩ hg,zero_smul,smul_zero]
  have he : D.flag f l = 0 := by_contra (fun he => hh ((D.flag_live D.hf hu.1).mp he))
  rw [FiveLeaves.transit,he,dy,vecMulVec_zero,smul_zero,zero_mulVec]

theorem term_live (hi : i ∈ s) : b i ≠ 0 := by
  have he : LeastSupport a (byCols P) := by
    intro a' b' c' h'
    rw [D.active_eq,D.size]
    exact h'.block_support D.length D.plane (.refl _)
  exact he.nonzero D.formula (D.active_eq.ge hi)

theorem duplicate (h : D.pure) (ht : D.band.ncard ≤ 2) (hi : i ∈ D.band) :
    ∃ k ∈ D.band, k ≠ i ∧ b i ∈ F₃ ∙ b k := by
  have hb : b i ∈ hull b (D.band \ {i}) := by
    rw [← perp_perp (hull _ _),mem_perp]
    exact fun _ hh => D.pure_shift h hi hh
  have he : 0 < width b (D.band \ {i}) := Nat.pos_of_ne_zero
    (fun h => D.term_live hi.1.1.1 ((Submodule.mem_bot _).mp ((Submodule.finrank_eq_zero.mp h).le hb)))
  have hh := width_le b (D.band \ {i})
  have := delete_size hi
  obtain ⟨k,hk⟩ := (Set.ncard_pos (Set.toFinite _)).mp (he.trans_le hh)
  exact ⟨k,hk.1,hk.2,Twin.line_of_mem (show width b (D.band \ {i}) ≤ 1 by omega)
    (mem_hull b hk) (D.term_live hk.1.1.1.1) hb⟩

end Palette

section

variable {σ τ : I → F₃}

namespace Unison

variable (D : Unison a b c P s f m t σ τ)
include D

theorem separate (hi : i ∈ t) (hk : k ∈ t) (hik : i ≠ k) : b i ∉ F₃ ∙ b k := by
  obtain ⟨v,hv,hv',he⟩ := D.same_input hi hk
  rw [input,input,smul_mulVec,smul_mulVec] at he
  intro hb
  refine D.combined (D.regulars hi) hik hb ((σ i)⁻¹ * σ k) hv hv' ?_
  rw [mul_smul,← he,inv_smul_smul₀ (D.left hi)]

end Unison

namespace Palette

variable (D : Palette a b c P s f m n)
include D

theorem band_many (h : D.pure) : 3 ≤ D.band.ncard := by
  by_contra! hn
  obtain ⟨i,hi⟩ := D.band_exists h
  obtain ⟨k,hk,hki,hb⟩ := D.duplicate h (Nat.le_of_lt_succ hn) hi
  obtain ⟨σ,τ,H⟩ := D.unison ⟨i,hi⟩
  exact H.separate hi hk hki.symm hb

theorem unmarked (G : DoubleSix a b c P s f m n) : ¬ D.pure := by
  intro h
  obtain ⟨σ,τ,H⟩ := D.unison (D.band_exists h)
  obtain ⟨σ',τ',K⟩ := D.flip.unison (D.flip.band_exists (D.switch h))
  have hs := H.small G (K.fully G.hn' D.hm D.apart.symm.2 (D.flip.band_many (D.switch h)))
  exact Nat.not_succ_le_self _ ((D.band_many h).trans hs)

end Palette

end

namespace Sextet

variable (D : Sextet a b c P s f)
include D

theorem face_cost (hL : finrank F₃ L = 1) (ht : t ⊆ Side.face a P s L) :
    2 * finrank F₃ (missing b s t) ≤ t.ncard := by
  have hh := D.computes.supported_rect D.plane t
  have he := (finrank_mono hh).trans (width_le _ _)
  rw [rect_dim D.plane] at he
  exact (Nat.mul_le_mul_left 2 (column_ruling_dim hL
    ((leaf_mono ht).trans (D.long_block hL rfl)))).trans he

theorem charge (ht : t ⊆ D.planePart) :
    ∃ E : Family F₃, 2 * finrank F₃ E ≤ t.ncard ∧
      ∀ L : Lines F₃, finrank F₃ L = 1 → missing b s (Side.face a P s L ∩ t) ≤ E := by
  induction t using WellFounded.induction (measure (fun t : Set I => t.ncard)).wf with
  | h t ih =>
    rcases t.eq_empty_or_nonempty with h|⟨i,hi⟩
    · refine ⟨missing b s ∅,(D.face_cost (normal_line D.plane)
        (Set.empty_subset _)).trans (by rw [h]),fun _ _ => leaf_mono (by simp [h])⟩
    let u := D.classAt i ∩ t
    have hu : u ⊆ t := Set.inter_subset_right
    have hp : 0 < u.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨i,D.on_source (ht hi).1 le_rfl,hi⟩
    have hn := Set.ncard_sdiff_add_ncard_of_subset hu
    obtain ⟨E,hE,he⟩ := ih (t \ u) (show (t \ u).ncard < t.ncard by omega) (Set.sdiff_subset.trans ht)
    refine ⟨missing b s u ⊔ E,?_,fun L hL => ?_⟩
    · have := D.face_cost (D.one_source (ht hi)) (show u ⊆ D.classAt i from Set.inter_subset_left)
      have := dim_join (missing b s u) E
      omega
    by_cases h : D.source i = L
    · subst L
      exact le_sup_left
    refine le_trans (leaf_mono ?_) ((he L hL).trans le_sup_right)
    exact fun _ hl => ⟨hl.1,hl.2,fun hh => h ((D.same_face (D.one_source (ht hi)) hh.1).symm.trans
      (D.same_face hL hl.1))⟩

end Sextet

namespace SplitSix

variable (D : SplitSix a b c P s f m n)
include D

abbrev remains (D : SplitSix a b c P s f m n) (i : I) :=
  D.planePart \ (D.classAt m ∪ D.classAt i ∪ {n})

theorem remains_size (hi : i ∈ D.planePart) (him : D.source i ≠ D.source m)
    (hin : D.source i ≠ D.source n) :
    (D.remains i).ncard + (D.classAt i).ncard = 8 := by
  have hn : n ∉ D.classAt m ∪ D.classAt i := by
    rintro (h|h)
    · exact D.apart (D.same_face (D.one_source D.hm.1.1) h)
    exact hin (D.same_face (D.one_source hi) h).symm
  have he := Set.ncard_sdiff_add_ncard_of_subset (show D.classAt m ∪ D.classAt i ∪ {n} ⊆
      D.planePart from Set.union_subset (Set.union_subset
    (fun _ h => covers_linear (D.one_source D.hm.1.1) h)
    (fun _ h => covers_linear (D.one_source hi) h)) (Set.singleton_subset_iff.mpr D.hn.1))
  rw [Set.ncard_union_eq (Set.disjoint_singleton_right.mpr hn),
    Set.ncard_union_eq (D.disjoint_faces D.hm.1.1 hi him.symm),Set.ncard_singleton,
    D.plane_size] at he
  have hh : (D.classAt m).ncard = 3 :=
    (D.face_max D.hm.1).antisymm (D.hit_count D.hm.1 D.hm.2)
  unfold remains
  omega

theorem measure (hn : ¬ D.mark n) (hi : i ∈ D.planePart)
    (him : D.source i ≠ D.source m) (hin : D.source i ≠ D.source n) :
    (D.classAt i).ncard ≤ 2 * finrank F₃ (missing b s (D.classAt i)) := by
  obtain ⟨E,hE,he⟩ := D.charge (show D.remains i ⊆ D.planePart from Set.sdiff_subset)
  have hc : leaves a b P s ≤ missing b s (D.classAt m) ⊔ missing b s (D.classAt i) ⊔ E := by
    refine leaves_le.mpr fun L hL => ?_
    by_cases hm : L = D.source m
    · subst L;exact le_sup_left.trans le_sup_left
    by_cases hh : L = D.source i
    · subst L;exact le_sup_right.trans le_sup_left
    refine le_trans ?_ ((he L hL).trans le_sup_right)
    intro Y hY
    refine leaf_mem.mpr fun l hl => ?_
    have ht := leaf_mem.mp hY hl
    refine ⟨ht,covers_linear hL ht,?_⟩
    rintro ((hu|hu)|hu)
    · exact hm ((D.same_face hL ht).symm.trans (D.same_face (D.one_source D.hm.1.1) hu))
    · exact hh ((D.same_face hL ht).symm.trans (D.same_face (D.one_source hi) hu))
    exact hn ⟨D.hn,Y,leaf hL hY,(show l = n from hu) ▸ hl.2⟩
  have hd := (finrank_mono hc).trans (dim_join _ _)
  have hu := dim_join (missing b s (D.classAt m)) (missing b s (D.classAt i))
  have hm := (D.face_cost (D.one_source D.hm.1.1) (Set.Subset.refl _)).trans (D.face_max D.hm.1)
  have := D.remains_size hi him hin
  rw [D.dim] at hd
  change 2 * finrank F₃ (missing b s (D.classAt m)) ≤ 3 at hm
  omega

theorem trim (hn : ¬ D.mark n) (hi : i ∈ D.planePart)
    (him : D.source i ≠ D.source m) (hin : D.source i ≠ D.source n) :
    hull c (D.classAt i) ≤ byRows (D.rowsAt (D.classAt i)) := by
  have hh := D.measure hn hi him hin
  have hu := hh.trans (Nat.mul_le_mul_left 2 (column_ruling_dim
    (D.one_source hi) (D.long_block (D.one_source hi) rfl)))
  exact (Submodule.eq_of_le_of_finrank_le (D.computes.supported_rect D.plane (D.classAt i))
    (by rw [rect_dim D.plane];exact (width_le _ _).trans hu)).ge.trans inf_le_right

theorem visible (hi : i ∈ D.planePart)
    (hX : X ∈ perp (missing b s (D.classAt i))) :
    D.rowsAt (D.classAt i) ≤ normal (F₃ ∙ X *ᵥ D.lead i) := by
  refine right_min.mpr ?_
  intro Y hY
  by_cases hh : Y = 0
  · rw [hh];exact zero_mem _
  obtain ⟨p,q,hp,hq,rfl⟩ := as_dy (pure_cols (D.one_source hi) (D.long_block
    (D.one_source hi) rfl) _ hY hh)
  obtain ⟨r,hr⟩ := mem_span_singleton.mp ((D.generated hi).le ((dy_cols_iff hq).mp
    (D.long_block (D.one_source hi) rfl hY)))
  have hr' : r ≠ 0 := fun h => hp (by rw [← hr,h,zero_smul])
  have he := mem_perp.mp hX _ hY
  rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,← hr,mulVec_smul,dotProduct_smul] at he
  refine dy_rows (normal_mem.mpr fun z hz => ?_) _
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hz
  rw [dotProduct_smul,(smul_eq_zero_iff_right hr').mp he,smul_zero]

theorem beyond (hn : ¬ D.mark n) (hi : i ∈ D.planePart)
    (him : D.source i ≠ D.source m) (hin : D.source i ≠ D.source n)
    (hX : X ∈ perp (missing b s (D.classAt i))) : c i *ᵥ X *ᵥ D.lead i = 0 := by
  have hh := D.trim hn hi him hin (mem_hull c (D.on_source hi.1 le_rfl))
  funext k
  exact normal_mem.mp (D.visible hi hX (mem_rows.mp hh k)) _ (mem_span_singleton_self _)

end SplitSix

namespace SplitSix

variable (D : SplitSix a b c P s f m n)
include D

abbrev larger (D : SplitSix a b c P s f m n) := D.host ⊔ F₃ ∙ b m
abbrev shadeZone (D : SplitSix a b c P s f m n) := D.larger ⊓ (BasisCase.pick D.tip).ker

theorem large_dim : 5 ≤ finrank F₃ D.larger := by
  have hh : b m ∉ D.host := by
    obtain ⟨Y,hY,hy⟩ := D.hm.2
    rw [D.linear_eq] at hY
    exact fun h => hy (mem_perp'.mp hY _ h)
  have he := finrank_lt_finrank_of_lt (show D.host < D.larger from
    lt_of_le_not_ge le_sup_left (fun h => hh (h (mem_sup_right (mem_span_singleton_self _)))))
  rwa [D.host_dim] at he

theorem shadeZone_dim : 2 ≤ finrank F₃ D.shadeZone := by
  have hh := dim_map (BasisCase.pick D.tip) D.larger
  have hu := (D.larger.map (BasisCase.pick D.tip)).finrank_le
  rw [dimV] at hu
  have := D.large_dim
  unfold shadeZone
  omega

theorem large_full (hi : i ∈ D.planePart) (him : D.source i ≠ D.source m) :
    D.larger ≤ perp (missing b s (D.classAt i)) := by
  rw [larger,sup_le_iff,span_singleton_le_iff_mem]
  constructor
  · intro X hX
    refine mem_perp.mpr fun Y hY => ?_
    have he := leaf (D.one_source hi) hY
    rw [D.linear_eq] at he
    exact mem_perp'.mp he _ hX
  refine mem_perp.mpr fun Y hY => ?_
  by_contra hn
  exact him (D.same_face (D.one_source hi) (leaf_mem.mp hY ⟨D.hm.1.1.1,hn⟩)).symm

theorem hidden_value (hn : ¬ D.mark n) (hX : X ∈ D.shadeZone)
    (hi : i ∈ D.planePart) (hi' : i ∉ D.classAt m) (hv : v ∈ P) :
    c i *ᵥ X *ᵥ a i *ᵥ v = 0 := by
  by_cases hu : D.source i = D.source n
  · obtain ⟨r,hr⟩ := mem_span_singleton.mp ((D.generated D.hn.1).le (hu.le
      (show a i *ᵥ v ∈ D.source i from ⟨_,hv,rfl⟩)))
    rw [← hr,mulVec_smul,show X *ᵥ D.lead n = 0 from hX.2,smul_zero,mulVec_zero]
  have him : D.source i ≠ D.source m := fun e => hi' (D.on_source hi.1 e.le)
  obtain ⟨r,hr⟩ := D.read_lead hi hv
  rw [← hr,mulVec_smul,mulVec_smul,
    D.beyond hn hi him hu (D.large_full hi him hX.1),smul_zero]

end SplitSix

section

variable {σ τ : I → F₃}

namespace Concert

variable (D : Concert a b c P s f m t σ τ k v z)
include D

theorem hidden_min (hp : D.source m ≤ D.source k) : 2 ≤ finrank F₃ (D.atPoint D.pos) := by
  by_contra! h
  have he : D.level D.pos = ⊤ := by
    have hh := dim_map (BasisCase.pick D.pos) D.host
    rw [D.host_dim] at hh
    have hn := (D.host.map (BasisCase.pick D.pos)).finrank_le
    rw [dimV] at hn
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [dimV]
    change finrank F₃ (D.host.map (BasisCase.pick D.pos)) = 3
    change finrank F₃ (D.host ⊓ (BasisCase.pick D.pos).ker : Family F₃) < 2 at h
    omega
  obtain ⟨w,hw,hw'⟩ := (D.image D.hk).ge (hp (D.point D.hm.1.1).1)
  change D.input k *ᵥ w = D.pos at hw'
  have hw0 : w ≠ 0 := fun h => D.pos_ne (by rw [← hw',h,mulVec_zero])
  have hs : D.input k *ᵥ w ∈ D.source m := hw'.symm ▸ (D.point D.hm.1.1).1
  have hall (i : I) (hi : i ∈ t) (j : I) (hj : j ∈ t) (hij : i ≠ j) :
      D.input i *ᵥ w ≠ D.input j *ᵥ w := by
    intro ht
    obtain ⟨r,hr,hr'⟩ := D.axis_coeff hi D.hk hw hw0 hs
    have hu : ∀ X ∈ D.host, D.gap i j *ᵥ X *ᵥ D.input i *ᵥ w ∈ F₃ ∙ w := by
      intro X hX
      rw [Unison.gap,sub_mulVec]
      have hh := D.sound hi hj hw hX
      rw [← ht] at hh
      rw [hh]
      exact smul_mem _ _ (mem_span_singleton_self _)
    obtain ⟨X,hX,hx⟩ := he.ge (show b i *ᵥ z ∈ ⊤ from mem_top)
    have hh := hu X hX
    rw [← hr',mulVec_smul,mulVec_smul,Submodule.smul_mem_iff _ hr,
      show X *ᵥ D.pos = b i *ᵥ z from hx] at hh
    have hg := D.sound hi hj D.hv (mem_hull b (D.regulars hi))
    rw [D.fixed hi,D.fixed hj,← sub_mulVec] at hg
    have hq : v ∈ F₃ ∙ w := ((F₃ ∙ w).smul_mem_iff (D.loud hi hj hij)).mp (hg ▸ hh)
    obtain ⟨d,hd⟩ := mem_span_singleton.mp hq
    have hz : z ∈ F₃ ∙ D.pos := by
      refine mem_span_singleton.mpr ⟨d,?_⟩
      exact ((congrArg (d • ·) hw').symm.trans (mulVec_smul _ _ _).symm).trans
        ((congrArg ((D.input k) *ᵥ ·) hd).trans (D.fixed D.hk))
    obtain ⟨q,hq⟩ := mem_span_singleton.mp hz
    have hu : D.level D.pos ≤ D.hall := by
      rintro _ ⟨Y,hY,rfl⟩
      have hq' : q ≠ 0 := fun h => D.inject D.hk D.hv D.hv' (by rw [D.fixed D.hk,← hq,h,zero_smul])
      exact (D.hall.smul_mem_iff hq').mp ⟨_,hY,by
        change Y *ᵥ z = q • Y *ᵥ D.pos
        exact (congrArg (Y *ᵥ ·) hq.symm).trans (mulVec_smul _ _ _)⟩
    have hx := finrank_mono hu
    rw [he,finrank_top,dimV,D.hall_dim] at hx
    omega
  obtain ⟨i,hi,j,hj,hik,hjk,hij⟩ := D.two
  obtain ⟨r,hr,hr'⟩ := D.axis_coeff hi D.hk hw hw0 hs
  obtain ⟨q,hq,hq'⟩ := D.axis_coeff hj D.hk hw hw0 hs
  have h3 : ∀ a b : F₃, a ≠ 0 → b ≠ 0 → a = 1 ∨ b = 1 ∨ a = b := by decide
  rcases h3 r q hr hq with h|h|h
  · exact hall i hi k D.hk hik (by rw [← hr',hw',h,one_smul])
  · exact hall j hj k D.hk hjk (by rw [← hq',hw',h,one_smul])
  exact hall i hi j hj hij (by rw [← hr',← hq',h])

theorem off : ¬ D.source m ≤ D.source k := by
  intro hp
  obtain ⟨w,hw,hw'⟩ := (D.image D.hk).ge (hp (D.point D.hm.1.1).1)
  change D.input k *ᵥ w = D.pos at hw'
  have hw0 : w ≠ 0 := fun h => D.pos_ne (by rw [← hw',h,mulVec_zero])
  refine D.no_hidden D.hm hp (D.source_dim (D.regulars D.hk)) (fun _ hi => D.regulars hi)
    D.many (fun _ hi => (D.same_plane D.hk hp hi).le) inf_le_left (D.hidden_min hp) ?_
  intro X hX
  rw [← D.image D.hk]
  rintro _ ⟨u,hu,rfl⟩
  change X *ᵥ D.input k *ᵥ u = 0
  refine D.resolve fun i hi => ?_
  have hh := D.hush hi hX hw
  rw [hw',show X *ᵥ D.pos = 0 from hX.2,mulVec_zero] at hh
  rw [D.hush hi hX hu,(smul_eq_zero_iff_left hw0).mp hh.symm,zero_smul]

theorem detect (hx : X *ᵥ D.pos = 0) (hh : ∀ i ∈ t, ∀ w ∈ P,
    D.gap i k *ᵥ X *ᵥ D.input k *ᵥ w = 0) : X = 0 := by
  have he : D.source k ≤ X.mulVecLin.ker := by
    rw [← D.image D.hk]
    rintro _ ⟨w,hw,rfl⟩
    exact D.resolve (fun _ hi => hh _ hi _ hw)
  have ht := finrank_lt_finrank_of_lt (show D.source k < X.mulVecLin.ker from
    lt_of_le_not_ge he fun h => D.off (by
      rw [D.generated D.hm.1,span_singleton_le_iff_mem]
      exact h hx))
  rw [D.source_dim (D.regulars D.hk)] at ht
  have he' : X.mulVecLin.ker = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have := X.mulVecLin.ker.finrank_le
    rw [dimV] at this ⊢
    omega
  apply Matrix.mulVec_injective
  funext x
  rw [zero_mulVec]
  exact he'.ge mem_top

theorem signal : ∃ i ∈ t, ∃ X ∈ D.atPoint D.pos, D.delta i k X ≠ 0 := by
  by_contra! h
  have he := dim_map (BasisCase.pick D.pos) D.host
  have hh := (D.host.map (BasisCase.pick D.pos)).finrank_le
  rw [dimV] at hh
  rw [D.host_dim] at he
  obtain ⟨X,hX,hx⟩ := nonzero_of_dim (A := D.atPoint D.pos)
    (by
      change 0 < finrank F₃ (D.host ⊓ (BasisCase.pick D.pos).ker : Family F₃)
      omega)
  exact hx (D.detect hX.2 (fun _ hi _ hw => by rw [D.hush hi hX hw,h _ hi _ hX,zero_smul]))

theorem narrow {H : Family F₃} (hd : 2 ≤ finrank F₃ H)
    (hh : ∀ X ∈ H, X *ᵥ D.pos = 0)
    (he : ∀ i ∈ t, ∃ Y, ∀ X ∈ H, ∀ w ∈ P, D.gap i k *ᵥ X *ᵥ D.input k *ᵥ w =
      trace (X * Y) • w) : False := by
  obtain ⟨i,hi,X,hX,hl⟩ := D.signal
  obtain ⟨Y,hY⟩ := he i hi
  let F := pairing Y
  have hm := dim_map F H
  have hu := (H.map F).finrank_le
  rw [finrank_self] at hu
  obtain ⟨Z,hZ,hz⟩ := nonzero_of_dim (A := H ⊓ F.ker) (by omega)
  have ht : trace (Z * Y) = 0 := by rw [trace_mul_comm];exact hZ.2
  apply hz
  refine D.detect (hh Z hZ.1) fun j hj w hw => ?_
  obtain ⟨B,hB⟩ := he j hj
  rw [hB _ hZ.1 w hw]
  by_cases hn : trace (Z * B) = 0
  · rw [hn,zero_smul]
  let L := (D.gap i k).mulVecLin.ker
  have hp : P ≤ L.map (D.gap j k).mulVecLin := by
    intro u hU
    have hu : Z *ᵥ D.input k *ᵥ u ∈ L := by
      change D.gap i k *ᵥ Z *ᵥ D.input k *ᵥ u = 0
      rw [hY _ hZ.1 u hU,ht,zero_smul]
    exact ⟨_,L.smul_mem (trace (Z * B))⁻¹ hu,by
      rw [mulVecLin_apply,mulVec_smul,hB _ hZ.1 u hU,inv_smul_smul₀ hn]⟩
  exact (Nat.not_succ_le_self _ (D.plane.ge.trans ((finrank_mono hp).trans
    ((Submodule.finrank_map_le _ _).trans (D.loud_dim hi hX hl))))).elim

theorem extended (G : SplitSix a b c P s f n m) (hm : ¬ D.mark m)
    (hf : D.classAt n ⊆ D.painted) : False := by
  refine D.narrow G.shadeZone_dim (fun _ hx => hx.2) fun i hi => ?_
  obtain ⟨Y,hY,hy⟩ := G.palette.flip.purge G.hm (Y := D.test i k)
    (fun _ hl hu => D.curtain hi D.hk hl hu)
  refine ⟨Y,fun X hX w hw => ?_⟩
  have he := D.sum_value hw X Y
  have hs : D.regular.toFinset ⊆ s.toFinset :=
    fun m hm => Set.mem_toFinset.mpr (Set.mem_toFinset.mp hm).1
  rw [← sum_subset hs (by
    intro l hl hh
    by_cases hn : l ∈ D.classAt n
    · rw [hy l hn (hf hn),zero_smul]
    have hm' : l ∈ D.planePart := by_contra fun h => hh (Set.mem_toFinset.mpr ⟨Set.mem_toFinset.mp hl,h⟩)
    rw [G.hidden_value hm hX hm' hn hw,smul_zero]),
    D.select hi D.hk hY,D.output_eq,D.output_eq] at he
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.shift hi D.hk hw)
  have hh : X *ᵥ D.input i *ᵥ w = X *ᵥ D.input k *ᵥ w := by
    rw [← sub_eq_zero,← mulVec_sub,← hr,mulVec_smul,show X *ᵥ D.pos = 0 from hX.2,smul_zero]
  rw [hh,← sub_mulVec,add_sub_add_right_eq_sub] at he
  exact he

end Concert

end

namespace SplitSix

variable (D : SplitSix a b c P s f m n)
include D

theorem unique_n (hn : ¬ D.mark n) (hi : i ∈ D.painted)
    (he : D.source i = D.source n) : i = n := by
  by_contra h
  apply hn
  refine ⟨D.hn,D.duplicate D.hf D.hn hi (Ne.symm h) ?_⟩
  obtain ⟨r,hr⟩ := mem_span_singleton.mp ((D.generated hi.1).le (he.ge (D.point D.hn.1.1).1))
  obtain ⟨t,ht⟩ := mem_span_singleton.mp (D.uniform_axis hi D.hn he.symm)
  change dy (D.lead n) (D.label n) ∈ F₃ ∙ D.joint f i
  rw [← hr,← ht,dy,smul_vecMulVec,vecMulVec_smul]
  exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _))

theorem mixed : ¬ D.palette.pure := by
  intro hp
  by_cases hn : D.mark n
  · exact D.palette.unmarked ⟨D,hn⟩ hp
  obtain ⟨σ,τ,H⟩ := D.palette.unison (D.palette.band_exists hp)
  obtain ⟨σ',τ',K⟩ := D.palette.flip.unison (D.palette.flip.band_exists (D.palette.switch hp))
  have hf := H.fully D.hm D.hn D.cross (D.palette.band_many hp)
  obtain ⟨k,hk⟩ := D.palette.flip.band_exists (D.palette.switch hp)
  obtain ⟨v,hv,hv',he⟩ := D.zero_on D.hn.1
  have hh : Concert a b c P s f n D.palette.flip.band σ' τ' k v (K.input k *ᵥ v) :=
    ⟨K,D.palette.flip.band_many (D.palette.switch hp),hk,hv,hv',fun _ hi =>
      K.fixed_input D.hm.1 D.palette.apart.symm.2 hv
        (fun _ hl hl' => by rw [D.unique_n hn hl hl',he]) hi hk⟩
  exact hh.extended D hn hf

end SplitSix

namespace Palette

variable (D : Palette a b c P s f m n)
include D

theorem line_shift (hb : D.flip.band.Nonempty) (hi : i ∈ D.front) (hk : k ∈ D.front) :
    ∃ r : F₃, r ≠ 0 ∧ ∀ v ∈ P, a i *ᵥ v - r • a k *ᵥ v ∈ D.source m := by
  obtain ⟨j,hj⟩ := hb
  obtain ⟨y,hy,hy'⟩ := Sextet.dual hi.2
  obtain ⟨r,q,h⟩ := D.key hk.1.1 hj.1.1 (D.flip.free_pair hj hk).symm hi.1.1
  let d := (D.label i ⬝ᵥ y)⁻¹ * (r * (D.label k ⬝ᵥ y))
  have he (v) (hv : v ∈ P) : a i *ᵥ v - d • a k *ᵥ v ∈ D.source m := by
    have hh := D.piece h hy hv
    rw [D.mute hj hy,zero_smul,smul_zero,sub_zero] at hh
    have hu := (D.source m).smul_mem (D.label i ⬝ᵥ y)⁻¹ hh
    rw [smul_sub,inv_smul_smul₀ hy',← mul_smul r,← mul_smul] at hu
    exact hu
  refine ⟨d,fun h => D.off hi.1.1 ?_,he⟩
  rintro _ ⟨v,hv,rfl⟩
  have hh := he _ hv
  rw [h,zero_smul,sub_zero] at hh
  exact hh

theorem same_input (hb : D.flip.band.Nonempty) (hi : i ∈ D.front) (hk : k ∈ D.front)
    (hik : i ≠ k) : b i ∉ F₃ ∙ b k := by
  obtain ⟨r,_,hr⟩ := D.line_shift hb hi hk
  let F := (a i - r • a k).mulVecLin
  have hh : P.map F ≤ D.source m := by
    rintro _ ⟨v,hv,rfl⟩
    change (a i - r • a k) *ᵥ v ∈ D.source m
    rw [sub_mulVec,smul_mulVec]
    exact hr _ hv
  have hd := dim_map F P
  rw [D.plane] at hd
  have := (finrank_mono hh).trans (D.one_source D.hm.1).le
  obtain ⟨v,hv,hv'⟩ := nonzero_of_dim (A := P ⊓ F.ker) (by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,add_zero] at hd
    omega)
  have he : (a i - r • a k) *ᵥ v = 0 := hv.2
  rw [sub_mulVec,smul_mulVec,sub_eq_zero] at he
  exact fun h => D.combined hi.1.1 hik h r hv.1 hv' he

theorem common_axis (hb : D.flip.band.Nonempty) (hi : i ∈ D.front) (hk : k ∈ D.front)
    (hp : D.source m ≤ D.source k) : D.source i = D.source k := by
  obtain ⟨r,_,hr⟩ := D.line_shift hb hi hk
  refine Submodule.eq_of_le_of_finrank_le ?_ (by rw [D.source_dim hi.1.1,D.source_dim hk.1.1])
  rintro _ ⟨v,hv,rfl⟩
  exact (Submodule.sub_mem_iff_left _ ((D.source k).smul_mem r
    (show a k *ᵥ v ∈ D.source k from ⟨_,hv,rfl⟩))).mp (hp (hr _ hv))

theorem shift_def (hi : i ∈ D.front) (hy : Y ∈ perp (hull b (D.front \ {i}))) :
    trace (b i*Y) = 0 := by
  by_contra hn
  obtain ⟨y,hg,hg'⟩ := Sextet.dual hi.2
  apply D.off hi.1.1
  rintro _ ⟨v,hv,rfl⟩
  have hh : D.stack v Y *ᵥ y ∈ D.source m := D.clear hg ⟨_,D.closed hv Y,rfl⟩
  rw [Sextet.stack_eq,sum_mulVec,sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi.1.1)] at hh
  · rw [smul_mulVec,FiveLeaves.transit,dy_project] at hh
    exact ((D.source m).smul_mem_iff hg').mp (((D.source m).smul_mem_iff hn).mp hh)
  intro l hl hli
  have hu := Set.mem_toFinset.mp hl
  by_cases hh : l ∈ labels c P s
  · by_cases hi' : D.label l ∉ F₃ ∙ D.label n
    · rw [mem_perp_hull.mp hy _ ⟨⟨⟨hu,hh⟩,hi'⟩,hli⟩,zero_smul,zero_mulVec]
    rw [smul_mulVec,FiveLeaves.transit,dy_project,
      show D.flag f l ⬝ᵥ y = 0 from D.mute ⟨⟨hu,hh⟩,not_not.mp hi'⟩ hg,zero_smul,smul_zero]
  have he : D.flag f l = 0 := by_contra (fun he => hh ((D.flag_live D.hf hu.1).mp he))
  rw [FiveLeaves.transit,he,dy,vecMulVec_zero,smul_zero,zero_mulVec]

theorem duplicate_front (ht : D.front.ncard ≤ 2) (hi : i ∈ D.front) :
    ∃ k ∈ D.front, k ≠ i ∧ b i ∈ F₃ ∙ b k := by
  have hb : b i ∈ hull b (D.front \ {i}) := by
    rw [← perp_perp (hull _ _),mem_perp]
    exact fun _ hh => D.shift_def hi hh
  have he : 0 < width b (D.front \ {i}) := Nat.pos_of_ne_zero
    (fun h => D.term_live hi.1.1.1 ((Submodule.mem_bot _).mp ((Submodule.finrank_eq_zero.mp h).le hb)))
  have hh := width_le b (D.front \ {i})
  have := delete_size hi
  obtain ⟨k,hk⟩ := (Set.ncard_pos (Set.toFinite _)).mp (he.trans_le hh)
  exact ⟨k,hk.1,hk.2,Twin.line_of_mem (show width b (D.front \ {i}) ≤ 1 by omega)
    (mem_hull b hk) (D.term_live hk.1.1.1.1) hb⟩

theorem front_many (hb : D.flip.band.Nonempty) : 3 ≤ D.front.ncard := by
  by_contra! h
  obtain ⟨i,hi⟩ := D.front_exists
  obtain ⟨k,hk,hki,hb'⟩ := D.duplicate_front (Nat.le_of_lt_succ h) hi
  exact D.same_input hb hi hk hki.symm hb'

theorem band_thin (hb : D.band.Nonempty) : D.band.ncard + 3 ≤ D.ridge.ncard := by
  have he : D.ridge \ D.band = D.flip.front := by
    ext i
    constructor
    · exact fun h => ⟨h.1,fun hh => h.2 ⟨h.1,hh⟩⟩
    exact fun h => ⟨h.1,fun hh => h.2 hh.2⟩
  have hh := Set.ncard_sdiff_add_ncard_of_subset (show D.band ⊆ D.ridge from Set.sep_subset _ _)
  rw [he] at hh
  have hu := D.flip.front_many hb
  omega

theorem adjusted (hy : D.label n ⬝ᵥ y = 1) (_hX : X ∈ D.host)
    (hx : X *ᵥ D.lead m = 0) {F : M F₃ →ₗ[F₃] V F₃} (hF : D.Aligned f X F)
    (hZ : Z ∈ D.network) : F Z = c n *ᵥ X *ᵥ Z *ᵥ y := by
  rw [D.net_span D.hm D.hn D.axes] at hZ
  obtain ⟨A,hA,B,hB,rfl⟩ := Submodule.mem_sup.mp hZ
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hA
  obtain ⟨q,rfl⟩ := mem_span_singleton.mp hB
  have hn : D.flag f n ⬝ᵥ y = 1 := hy
  rw [map_add,map_smul,map_smul,hF m D.hm.1,hF n D.hn.1,
    FiveLeaves.response,FiveLeaves.response,hx,mulVec_zero,smul_zero,zero_add,
    add_mulVec,smul_mulVec,smul_mulVec,FiveLeaves.joint,FiveLeaves.joint,dy_project,dy_project,
    hn,one_smul,mulVec_add,mulVec_smul,mulVec_smul,mulVec_smul,hx,smul_zero,smul_zero,
    zero_add,mulVec_smul]

theorem filter (hy : D.label n ⬝ᵥ y = 1) (hX : X ∈ D.host)
    (hx : X *ᵥ D.lead m = 0) (hv : v ∈ P) (Y : M F₃) :
    (∑ i ∈ D.regular.toFinset, trace (b i*Y) •
      (c i - (D.label i ⬝ᵥ y) • c n) *ᵥ X *ᵥ a i *ᵥ v) = trace (X * Y) • v := by
  obtain ⟨F,hF⟩ := D.interpolate D.hf hX
  have hh := D.aligned_sum D.hf hv hF Y
  simp only [smul_sub,sum_sub_distrib,← map_smul F,← map_sum F] at hh
  have hu := D.adjusted hy hX hx hF (D.closed hv Y)
  rw [Sextet.stack_eq] at hu
  rw [hu] at hh
  simp only [sum_mulVec,smul_mulVec,FiveLeaves.transit,dy_project,mulVec_sum,mulVec_smul] at hh
  simpa only [sub_mulVec,smul_mulVec,smul_sub,sum_sub_distrib] using hh

end Palette

structure Slate (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m n : I) (t : Set I) (σ τ : I → F₃) (v : V F₃) : Prop
    extends Unison a b c P s f n t σ τ where
  G : Palette a b c P s f m n
  marked_m : toUnison.toSextet.toFiveLeaves.mark m
  hv : v ∈ P
  hv0 : v ≠ 0
  hidden : ∀ i ∈ toUnison.toSextet.toFiveLeaves.regular, i ∉ t →
    a i *ᵥ v ∈ toUnison.toSextet.toFiveLeaves.source m
  angle : ∀ i ∈ t, toUnison.toSextet.toFiveLeaves.source i ≤
    toUnison.toSextet.toFiveLeaves.source m ⊔ toUnison.toSextet.toFiveLeaves.source n

section

variable {σ τ : I → F₃}

namespace Slate

variable (D : Slate a b c P s f m n t σ τ v)
include D

abbrev zone (D : Slate a b c P s f m n t σ τ v) := D.atPoint (D.lead m)

abbrev block (D : Slate a b c P s f m n t σ τ v) (i : I) (X : M F₃) (u : V F₃) :=
  D.output i *ᵥ X *ᵥ D.input i *ᵥ u

theorem zone_dim : 2 ≤ finrank F₃ D.zone := D.two_hidden D.marked_m

theorem response (hi : i ∈ t) (X : M F₃)
    (hy : D.label n ⬝ᵥ y = 1) :
    (c i - (D.label i ⬝ᵥ y) • c n) *ᵥ X *ᵥ a i *ᵥ v = (D.cost i)⁻¹ • D.block i X v := by
  have ht := congrArg (· ⬝ᵥ y) (D.tone hi)
  rw [smul_dotProduct,hy] at ht
  apply smul_right_injective _ (D.bright hi)
  dsimp only
  rw [smul_inv_smul₀ (D.bright hi),block,Unison.output,Unison.input,sub_mulVec,
    smul_mulVec,smul_sub,smul_mulVec,mulVec_smul,sub_mulVec,smul_mulVec,
    mulVec_smul,mulVec_smul,Unison.cost,mul_smul,mul_smul,← smul_assoc (τ i),ht,
    one_smul,smul_comm (τ i)]

theorem hear (hX : X ∈ D.zone) (Y : M F₃) :
    (∑ i ∈ t.toFinset, trace (b i*Y) • (D.cost i)⁻¹ • D.block i X v) =
      trace (X * Y) • v := by
  obtain ⟨y,hy⟩ := dual_vector D.G.apart.ne
  rw [← D.G.filter hy hX.1 hX.2 D.hv]
  rw [← sum_subset (s₁ := t.toFinset)
    (fun _ hi => Set.mem_toFinset.mpr (D.regulars (Set.mem_toFinset.mp hi))) (by
      intro i hi hu
      obtain ⟨r,hr⟩ := mem_span_singleton.mp ((D.generated D.marked_m.1.1).le
        (D.hidden _ (Set.mem_toFinset.mp hi) (fun h => hu (Set.mem_toFinset.mpr h))))
      rw [← hr,mulVec_smul,show X *ᵥ D.lead m = 0 from hX.2,smul_zero,mulVec_zero,smul_zero])]
  exact sum_congr rfl fun _ hi => congrArg (_ • ·) (D.response (Set.mem_toFinset.mp hi) X hy).symm

theorem detects (hX : X ∈ D.zone) (hx : X ≠ 0) : ∃ i ∈ t, D.block i X v ≠ 0 := by
  by_contra! h
  obtain ⟨Y,_,hy⟩ := separator (show X ∉ (⊥ : Family F₃) from hx)
  apply smul_ne_zero hy D.hv0
  rw [← D.hear hX]
  exact sum_eq_zero fun _ hi => by rw [h _ (Set.mem_toFinset.mp hi),smul_zero,smul_zero]

theorem signal (hk : k ∈ t) : ∃ X ∈ D.zone, ∃ i ∈ t, D.delta i k X ≠ 0 := by
  by_contra! h
  have hh (X) (hX : X ∈ D.zone) (Y : M F₃) :
      (∑ i ∈ t.toFinset, trace (b i*Y) * (D.cost i)⁻¹) • D.block k X v =
        trace (X * Y) • v := by
    rw [← D.hear hX,sum_smul]
    refine sum_congr rfl fun i hi => ?_
    have hi' := Set.mem_toFinset.mp hi
    have hu := D.sound hi' hk D.hv hX.1
    rw [h _ hX _ hi',zero_smul,sub_eq_zero] at hu
    rw [mul_smul,block,block,hu]
  obtain ⟨X,hX,hx⟩ := nonzero_of_dim (A := D.zone) ((show 0 < 2 by decide).trans_le D.zone_dim)
  obtain ⟨Y,_,hy⟩ := separator (show X ∉ (⊥ : Family F₃) from hx)
  have he : (∑ i ∈ t.toFinset, trace (b i*Y) * (D.cost i)⁻¹) ≠ 0 := by
    intro hn
    exact smul_ne_zero hy D.hv0 (by rw [← hh _ hX,hn,zero_smul])
  have hd := dim_map (pairing Y) D.zone
  have ht := (D.zone.map (pairing Y)).finrank_le
  rw [finrank_self] at ht
  have := D.zone_dim
  obtain ⟨Z,hZ,hz⟩ := nonzero_of_dim (A := D.zone ⊓ (pairing Y).ker) (by omega)
  have hu := hh _ hZ.1 Y
  rw [trace_mul_comm Z,show trace (Y * Z) = 0 from hZ.2,zero_smul] at hu
  obtain ⟨i,hi,hu'⟩ := D.detects hZ.1 hz
  have hm := D.sound hi hk D.hv hZ.1.1
  rw [h _ hZ.1 _ hi,zero_smul,sub_eq_zero] at hm
  exact hu' (hm.trans ((smul_eq_zero_iff_right he).mp hu))

theorem dead (hi : i ∈ t) :
    ∃ w ∈ P, w ≠ 0 ∧ D.input i *ᵥ w ∈ D.source m := by
  have hp : D.source m ≤ D.source i := le_sup_left.trans (Submodule.eq_of_le_of_finrank_le
    (D.angle _ hi) (by
      apply le_trans (dim_join _ _)
      rw [D.source_dim (D.regulars hi),D.one_source D.G.hm.1,D.one_source D.G.hn.1])).ge
  obtain ⟨w,hw,he⟩ := (D.image hi).ge (hp (D.point D.G.hm.1.1).1)
  rw [mulVecLin_apply] at he
  exact ⟨_,hw,fun h => (D.point D.G.hm.1.1).2 (by rw [← he,h,mulVec_zero]),he.symm ▸
    (D.point D.G.hm.1.1).1⟩

theorem blank (hX : X ∈ D.zone) (hw : D.input i *ᵥ w ∈ D.source m) : D.block i X w = 0 := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp ((D.generated D.marked_m.1.1).le hw)
  rw [block,← hr,mulVec_smul,show X *ᵥ D.lead m = 0 from hX.2,smul_zero,mulVec_zero]

theorem vanish (hi : i ∈ t) (hk : k ∈ t) (hX : X ∈ D.zone) (hx : D.delta i k X ≠ 0)
    (hZ : Z ∈ D.zone) (hz : D.delta i k Z = 0) : ∀ w ∈ P, D.block k Z w = 0 := by
  obtain ⟨u,hu,hu',hu''⟩ := D.dead hi
  obtain ⟨w,hw,hw',hw''⟩ := D.dead hk
  have ha : Apart F₃ u w := by
    refine ⟨hu',fun h => ?_⟩
    obtain ⟨r,hr⟩ := mem_span_singleton.mp h
    have hh : D.input i *ᵥ w ∈ D.source m := by rw [← hr,mulVec_smul];exact smul_mem _ _ hu''
    apply smul_ne_zero hx hw'
    change D.delta i k X • w = 0
    rw [← D.sound hi hk hw hX.1]
    exact sub_eq_zero.mpr ((D.blank hX hh).trans (D.blank hX hw'').symm)
  have he : D.block i Z u - D.block k Z u = D.delta i k Z • u := D.sound hi hk hu hZ.1
  rw [hz,zero_smul,sub_eq_zero,D.blank hZ hu''] at he
  have hh := D.blank hZ hw''
  intro p hp
  obtain ⟨r,q,hp'⟩ := ha.expand D.plane hu hw hp
  rw [hp',block]
  unfold block at he hh
  simp only [mulVec_add,mulVec_smul,← he,hh,smul_zero,add_zero]

theorem impossible (hk : k ∈ t) : False := by
  obtain ⟨X,hX,i,hi,hx⟩ := D.signal hk
  let F := pairing (D.test i k)
  have he := dim_map F D.zone
  have hh := (D.zone.map F).finrank_le
  rw [finrank_self] at hh
  have := D.zone_dim
  obtain ⟨Z,hZ,hz⟩ := nonzero_of_dim (A := D.zone ⊓ F.ker) (by omega)
  have hd : D.delta i k Z = 0 := by rw [Unison.delta,trace_mul_comm];exact hZ.2
  have hu := D.vanish hi hk hX hx hZ.1 hd
  obtain ⟨j,hj,hj'⟩ := D.detects hZ.1 hz
  obtain ⟨u,hw,hw',hw''⟩ := D.dead hj
  have ht : D.block j Z u - D.block k Z u = D.delta j k Z • u := D.sound hj hk hw hZ.1.1
  rw [D.blank hZ.1 hw'',hu u hw,sub_zero] at ht
  have hr : D.block j Z v - D.block k Z v = D.delta j k Z • v := D.sound hj hk D.hv hZ.1.1
  rw [(smul_eq_zero_iff_left hw').mp ht.symm,zero_smul,hu v D.hv,sub_zero] at hr
  exact hj' hr

end Slate

end

namespace SplitSix

variable (D : SplitSix a b c P s f m n)
include D

theorem mark_n (hi : D.mark i) (hi' : D.source i = D.source n) : D.mark n := by
  obtain ⟨Z,hZ,hz⟩ := D.mark_test hi
  exact ⟨D.hn,Z,leaf (D.one_source hi.1.1) hZ,
    D.test_full hi hZ hz (D.on_source D.hn.1.1 hi'.ge)⟩

theorem spare_mark (hi : i ∈ D.spare) : D.mark n := by
  obtain ⟨j,l,hj,hl,h⟩ := D.two_marks D.hf hi
  rcases D.two_only D.hm.1 D.hn D.apart hj.1 with h₁|h₁
  · exact D.mark_n hl ((D.two_only D.hm.1 D.hn D.apart hl.1).resolve_left
      (fun h₂ => h (h₁.trans h₂.symm)))
  exact D.mark_n hj h₁

theorem near_deck (hn : D.mark n) :
    {i ∈ D.regular | D.source i ≤ D.deck}.ncard ≤ 4 := by
  let G : DoubleSix a b c P s f m n := ⟨D,hn⟩
  let t := {i ∈ D.regular | D.source i ≤ D.deck}
  have hh : G.crown ∪ t ⊆ D.near D.deck := by
    refine Set.union_subset ?_ (fun _ h => ⟨h.1.1,h.2⟩)
    rintro i (hi|hi)
    · exact ⟨hi.1,(D.same_face (D.one_source D.hm.1.1) hi).le.trans le_sup_left⟩
    exact ⟨hi.1,(D.same_face (D.one_source D.hn.1) hi).le.trans le_sup_right⟩
  have he := (Set.ncard_mono hh).trans (D.near_max D.deck_dim)
  rw [Set.ncard_union_eq (Set.disjoint_left.mpr fun _ h h' => h'.1.2 (G.crown_part h)),G.crown_size] at he
  change t.ncard ≤ 4
  omega

theorem from_deck (he : ∀ i ∈ D.ridge, D.source i ≤ D.deck) : D.regular ⊆ D.ridge := by
  intro i hi
  by_contra hn
  have hh : D.mark n := D.spare_mark ⟨hi,fun h => hn ⟨hi,h⟩⟩
  exact Nat.not_succ_le_self _ (D.ridge_size.trans ((Set.ncard_mono
    (show D.ridge ⊆ {i ∈ D.regular | D.source i ≤ D.deck} from fun i h => ⟨h.1,he i h⟩)).trans
    (D.near_deck hh)))

theorem front_shift (hb : D.palette.flip.band.Nonempty)
    (hi : i ∈ D.palette.front) (hk : k ∈ D.palette.front)
    (hv : v ∈ P) (h : a k *ᵥ v ∈ D.source m) : a i *ᵥ v ∈ D.source m := by
  obtain ⟨r,_,hr⟩ := D.palette.line_shift hb hi hk
  exact (Submodule.sub_mem_iff_left _ (smul_mem _ r h)).mp (hr _ hv)

theorem outside (hb : D.palette.flip.band.Nonempty) :
    ∃ i ∈ D.ridge, ¬ D.source i ≤ D.deck := by
  by_contra! h
  obtain ⟨i,hi⟩ := D.palette.front_exists
  have hh : D.deck = D.source i := (Submodule.eq_of_le_of_finrank_le (h i hi.1)
    (by rw [D.deck_dim,D.source_dim hi.1.1])).symm
  obtain ⟨v,hv,he⟩ := hh.le (mem_sup_left (D.point D.hm.1.1.1).1)
  have hv0 : v ≠ 0 := fun h => (D.point D.hm.1.1.1).2 (by rw [← he,h,map_zero])
  obtain ⟨σ,τ,H⟩ := D.palette.flip.unison hb
  have ht : Slate a b c P s f m n D.palette.flip.band σ τ v := by
    refine ⟨H,D.palette,D.hm,hv,hv0,fun j hj hj' => ?_,fun j hj => h _ hj.1⟩
    have hu : j ∈ D.palette.front := ⟨D.from_deck h hj,fun e => hj' ⟨D.from_deck h hj,e⟩⟩
    exact D.front_shift hb hu hi hv (by rw [← mulVecLin_apply,he];exact (D.point D.hm.1.1.1).1)
  obtain ⟨k,hk⟩ := hb
  exact ht.impossible hk

end SplitSix

namespace Palette

variable (D : Palette a b c P s f m n)
include D

abbrev mixed (D : Palette a b c P s f m n) := D.front ∩ D.flip.front

theorem turns (h : ¬ D.pure) : D.mixed.Nonempty := by
  by_contra hn
  apply h
  intro i hi
  by_cases hh : D.label i ∈ F₃ ∙ D.label m
  · exact Or.inl hh
  exact Or.inr (by_contra (fun he => hn ⟨i,⟨hi,he⟩,hi,hh⟩))

theorem side (hi : i ∈ D.ridge) : i ∈ D.front ∨ i ∈ D.flip.front := by
  by_cases h : i ∈ D.front
  · exact Or.inl h
  exact Or.inr (D.flip.sub ⟨hi,by_contra (fun hu => h ⟨hi,hu⟩)⟩)

theorem put (hb : D.flip.band.Nonempty) (hi : i ∈ D.front) (hk : k ∈ D.front)
    (hh : D.source m ≤ Q) (he : D.source k ≤ Q) : D.source i ≤ Q := by
  obtain ⟨r,_,hr⟩ := D.line_shift hb hi hk
  rintro _ ⟨v,hv,rfl⟩
  have hu : a k *ᵥ v ∈ Q := he (show a k *ᵥ v ∈ D.source k from ⟨_,hv,rfl⟩)
  exact (Submodule.sub_mem_iff_left Q (Q.smul_mem r hu)).mp (hh (hr _ hv))

theorem apical (ha : D.band.Nonempty) (hb : D.flip.band.Nonempty)
    (hh : ∃ l ∈ D.ridge, ¬ D.source l ≤ D.source m ⊔ D.source n)
    (hi : i ∈ D.mixed) : ¬ D.source i ≤ D.source m ⊔ D.source n := by
  obtain ⟨l,hl,hl'⟩ := hh
  intro ht
  rcases D.side hl with h|h
  · exact hl' (D.put hb h hi.1 le_sup_left ht)
  exact hl' (D.flip.put ha h hi.2 le_sup_right ht)

theorem separate (ha : x ∈ D.source m) (hb : x ∈ D.source n) : x = 0 := by
  by_contra hn
  apply D.axes
  refine Submodule.eq_of_le_of_finrank_le ?_ (by rw [D.one_source D.hm.1,D.one_source D.hn.1])
  exact (Twin.line_of_mem (D.one_source D.hn.1).le hb hn).trans
    ((span_singleton_le_iff_mem _ _).mpr ha)

end Palette

namespace DoubleSix

variable (D : DoubleSix a b c P s f m n)
include D

theorem missing_deck (hx : x ∈ normal D.deck) (hx' : x ≠ 0) :
    Disjoint D.host (byRows (F₃ ∙ x)) := by
  refine disjoint_iff.mpr (eq_bot_iff.mpr fun X hX => ?_)
  by_contra hn
  obtain ⟨y,z,hy,_,he⟩ := as_dy (pure_rows (finrank_span_singleton hx') le_rfl _ hX.2 hn)
  have hz : z ∈ F₃ ∙ x := (dy_rows_iff hy).mp (he ▸ hX.2)
  exact hn (he.trans (D.clear (((span_singleton_le_iff_mem _ _).mpr hx) hz) (he ▸ hX.1)))

theorem reserve :
    ∃ Y ∈ perp (hull b D.awayPart), ∃ X ∈ D.host, trace (X * Y) ≠ 0 := by
  obtain ⟨x,hx,hx'⟩ := nonzero_of_dim (A := normal D.deck) (by rw [normal_line D.deck_dim];decide)
  have hn : ¬ D.host ≤ hull b D.awayPart := by
    intro hh
    have hu : hull b (D.away D.deck) ≤ hull b D.awayPart := by
      refine hull_le.mpr fun i hi => ?_
      by_cases h : i ∈ D.planePart
      · exact mem_hull b ⟨h,hi.2⟩
      exact hh (mem_hull b ⟨hi.1,h⟩)
    have hl := (D.lens D.deck_dim).on_pencil (normal_line D.deck_dim) inf_le_right
      (by rw [rect_dim D.plane,normal_line D.deck_dim])
    have he : F₃ ∙ x = normal D.deck :=
      Submodule.eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr hx)
        (by rw [finrank_span_singleton hx',normal_line D.deck_dim])
    have ht := (finrank_mono (sup_le hh (show byRows (F₃ ∙ x) ≤ hull b D.awayPart from
      by rw [he];exact hl.1.trans hu))).trans (width_le _ _)
    have hs := Submodule.finrank_sup_add_finrank_inf_eq D.host (byRows (F₃ ∙ x))
    rw [disjoint_iff.mp (D.missing_deck hx hx'),finrank_bot,D.host_dim,rows_dim,
      finrank_span_singleton hx'] at hs
    have := D.away_size
    omega
  obtain ⟨X,hX,hx⟩ := Set.not_subset.mp (show ¬ (D.host : Set (M F₃)) ⊆ hull b D.awayPart from hn)
  obtain ⟨Y,hY,hy⟩ := separator hx
  exact ⟨Y,hY,X,hX,hy⟩

end DoubleSix

structure Hinge (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m n : I) (g h : V F₃) : Prop extends Palette a b c P s f m n where
  hg : toPalette.toSextet.label m ⬝ᵥ g = 1
  hg' : toPalette.toSextet.label n ⬝ᵥ g = 0
  hh : toPalette.toSextet.label n ⬝ᵥ h = 1
  hh' : toPalette.toSextet.label m ⬝ᵥ h = 0

theorem Palette.hinge (D : Palette a b c P s f m n) :
    ∃ g h, Hinge a b c P s f m n g h := by
  obtain ⟨g,hg,hg'⟩ := Sextet.dual D.apart.symm.2
  obtain ⟨h,hh,hh'⟩ := Sextet.dual D.apart.2
  exact ⟨(D.label m ⬝ᵥ g)⁻¹ • g,(D.label n ⬝ᵥ h)⁻¹ • h,D,
    by rw [dotProduct_smul,smul_eq_mul,inv_mul_cancel₀ hg'],
    by rw [dotProduct_smul,hg,smul_zero],
    by rw [dotProduct_smul,smul_eq_mul,inv_mul_cancel₀ hh'],
    by rw [dotProduct_smul,hh,smul_zero]⟩

namespace Hinge

variable (D : Hinge a b c P s f m n g h)
include D

abbrev first (D : Hinge a b c P s f m n g h) (i : I) := D.label i ⬝ᵥ g
abbrev last (D : Hinge a b c P s f m n g h) (i : I) := D.label i ⬝ᵥ h
abbrev shade (D : Hinge a b c P s f m n g h) (i : I) := c i - D.last i • c n
abbrev ink (D : Hinge a b c P s f m n g h) (i : I) := D.shade i - D.first i • c m

theorem flip : Hinge a b c P s f n m h g := ⟨D.toPalette.flip,D.hh,D.hh',D.hg,D.hg'⟩

theorem network_value (hZ : Z ∈ D.network)
    {F : M F₃ →ₗ[F₃] V F₃} (hF : D.Aligned f X F) :
    F Z = c n *ᵥ X *ᵥ Z *ᵥ h + c m *ᵥ X *ᵥ Z *ᵥ g := by
  rw [D.net_span D.hm D.hn D.axes] at hZ
  obtain ⟨A,hA,B,hB,rfl⟩ := Submodule.mem_sup.mp hZ
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hA
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hB
  have hn : D.flag f n ⬝ᵥ h = 1 := D.hh
  have hn' : D.flag f n ⬝ᵥ g = 0 := D.hg'
  have hm : D.flag f m ⬝ᵥ g = 1 := D.hg
  have hm' : D.flag f m ⬝ᵥ h = 0 := D.hh'
  rw [map_add,map_smul,map_smul,hF m D.hm.1,hF n D.hn.1,
    FiveLeaves.response,FiveLeaves.response,add_mulVec,add_mulVec]
  simp only [smul_mulVec,FiveLeaves.joint,dy_project,hn,hn',hm,hm',one_smul,zero_smul,smul_zero,
    add_zero,zero_add,mulVec_smul]
  exact add_comm _ _

theorem adjusted_all (hX : X ∈ D.host) (hy : y ∈ P) (Y : M F₃) :
    (∑ i ∈ D.regular.toFinset, trace (b i*Y) • D.ink i *ᵥ X *ᵥ a i *ᵥ y) =
      trace (X * Y) • y := by
  obtain ⟨F,hF⟩ := D.interpolate D.hf hX
  have hh := D.aligned_sum D.hf hy hF Y
  simp only [smul_sub,sum_sub_distrib,← map_smul F,← map_sum F] at hh
  have hu := D.network_value (D.closed hy Y) hF
  rw [Sextet.stack_eq] at hu
  rw [hu,← sub_sub] at hh
  simp only [sum_mulVec,smul_mulVec,FiveLeaves.transit,dy_project,mulVec_sum,mulVec_smul] at hh
  simpa only [ink,shade,sub_mulVec,smul_mulVec,smul_sub,sum_sub_distrib] using hh

end Hinge

structure Arch (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m n k : I) (x v₀ : V F₃) (Y : M F₃) : Prop extends Palette a b c P s f m n where
  one : toPalette.band.Nonempty
  other : toPalette.flip.band.Nonempty
  hk : k ∈ toPalette.mixed
  hv : v₀ ∈ P
  hit : x ⬝ᵥ a k *ᵥ v₀ = 1
  here : ∀ z ∈ toPalette.toSextet.toFiveLeaves.source m ⊔ toPalette.toSextet.toFiveLeaves.source n,
    x ⬝ᵥ z = 0
  hY : ∀ i ∈ toPalette.toSextet.toFiveLeaves.planePart,
    toPalette.toSextet.toFiveLeaves.source i ≠ toPalette.toSextet.toFiveLeaves.source m →
    toPalette.toSextet.toFiveLeaves.source i ≠ toPalette.toSextet.toFiveLeaves.source n →
    trace (b i * Y) = 0

section

variable {v₀ : V F₃}

namespace Arch

variable (D : Arch a b c P s f m n k x v₀ Y)
include D

theorem flip : Arch a b c P s f n m k x v₀ Y :=
  ⟨D.toPalette.flip,D.other,D.one,⟨D.hk.2,D.hk.1⟩,D.hv,D.hit,
    fun z hz => D.here z (by rw [sup_comm] at hz;exact hz),fun i hi hn hm => D.hY i hi hm hn⟩

theorem no_zero : x ≠ 0 := fun h =>
  one_ne_zero (show (1 : F₃) = 0 by rw [← D.hit,h,zero_dotProduct])

theorem here_p : x ⬝ᵥ D.lead m = 0 :=
  D.here _ (mem_sup_left (D.point D.hm.1.1).1)

theorem close_axis (hi : i ∈ D.front) :
    ∃ r : F₃, ∀ v ∈ P, a i *ᵥ v - r • a k *ᵥ v ∈ D.source m := by
  obtain ⟨r,_,h⟩ := D.line_shift D.other hi D.hk.1
  exact ⟨r,h⟩

theorem off_axis (hi : i ∈ D.front) (hv : v ∈ P)
    (hw : ∀ z ∈ D.source m, w ⬝ᵥ z = 0) :
    w ⬝ᵥ a i *ᵥ v = (w ⬝ᵥ a k *ᵥ v) * (x ⬝ᵥ a i *ᵥ v₀) := by
  obtain ⟨r,hr⟩ := D.close_axis hi
  have he := hw _ (hr _ hv)
  have ht := D.here _ (mem_sup_left (hr _ D.hv))
  rw [dotProduct_sub,dotProduct_smul,sub_eq_zero,smul_eq_mul] at he ht
  rw [he,ht,D.hit,mul_one,mul_comm]

theorem projected (hi : i ∈ D.ridge) (hv : v ∈ P) :
    x ⬝ᵥ a i *ᵥ v = (x ⬝ᵥ a k *ᵥ v) * (x ⬝ᵥ a i *ᵥ v₀) := by
  rcases D.side hi with h|h
  · exact D.off_axis h hv (fun _ hz => D.here _ (mem_sup_left hz))
  exact D.flip.off_axis h hv (fun _ hz => D.here _ (mem_sup_right hz))

theorem smother {d : I → F₃}
    (h : ∀ y, (∑ i ∈ D.spare.toFinset, d i • c i *ᵥ y) ∈ F₃ ∙ v) (y : V F₃) :
    (∑ i ∈ D.spare.toFinset, d i • c i *ᵥ y) = 0 := by
  apply sum_eq_zero
  intro i hi
  by_cases hh : d i = 0
  · rw [hh,zero_smul]
  have hu := Set.mem_toFinset.mp hi
  have hp : P ≤ F₃ ∙ v := by
    intro w hw
    have hl := h (b i *ᵥ a i *ᵥ w)
    rw [sum_eq_single_of_mem i hi (fun j hj hji =>
      (hji ((Set.ncard_le_one (Set.toFinite _)).mp D.one_spare _ (Set.mem_toFinset.mp hj) _ hu)).elim),
      D.diagonal_spare hu _ hw] at hl
    exact ((F₃ ∙ v).smul_mem_iff hh).mp hl
  exact (Nat.not_succ_le_self _ (D.plane.ge.trans ((finrank_mono hp).trans (Twin.one _ _)))).elim

theorem strike (v y w : V F₃) (hv : v ∈ P) :
    (∑ i ∈ s.toFinset, (trace (b i * Y) * (w ⬝ᵥ a i *ᵥ v)) • c i *ᵥ y) =
      trace (dy y w * Y) • v := by
  simpa only [dy_project,mulVec_smul,mul_smul] using D.sum_value hv (dy y w) Y

theorem band_zero (y : V F₃) : trace (dy y x * Y) = 0 := by
  let F := (High.dotDual x).comp (a k).mulVecLin
  have he := dim_map F P
  have hh := (P.map F).finrank_le
  rw [finrank_self] at hh
  rw [D.plane] at he
  obtain ⟨v,hv,hv'⟩ := nonzero_of_dim (A := P ⊓ F.ker) (by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,add_zero] at he
    omega)
  let d (i : I) := trace (b i * Y) * (x ⬝ᵥ a i *ᵥ v)
  have he (z) : (∑ i ∈ D.spare.toFinset, d i • c i *ᵥ z) = trace (dy z x * Y) • v := by
    rw [← D.strike v z x hv.1]
    refine sum_subset (fun _ hi => Set.mem_toFinset.mpr (Set.mem_toFinset.mp hi).1.1) ?_
    intro i hi ht
    dsimp only [d]
    have hi' := Set.mem_toFinset.mp hi
    by_cases hm : i ∈ D.planePart
    · by_cases hp : D.source i ≤ D.source m ⊔ D.source n
      · rw [D.here _ (hp (show a i *ᵥ v ∈ D.source i from ⟨_,hv.1,rfl⟩)),mul_zero,zero_smul]
      rw [D.hY i hm (fun h => hp (h.le.trans le_sup_left))
        (fun h => hp (h.le.trans le_sup_right)),zero_mul,zero_smul]
    have hr : i ∈ D.ridge := ⟨⟨hi',hm⟩,by_contra fun h => ht (Set.mem_toFinset.mpr ⟨⟨hi',hm⟩,h⟩)⟩
    rw [D.projected hr hv.1,show x ⬝ᵥ a k *ᵥ v = 0 from hv.2,zero_mul,mul_zero,zero_smul]
  exact (smul_eq_zero_iff_left hv').mp ((he y).symm.trans (D.smother (d := d) (v := v)
    (fun z => by rw [he];exact smul_mem _ _ (mem_span_singleton_self _)) y))

end Arch

end

namespace Sextet

variable (D : Sextet a b c P s f)
include D

theorem sole_bare (hm : D.mark m) (hi : i ∈ D.classAt m) (hi' : i ∉ D.painted)
    (hj : j ∈ D.classAt m) (hji : j ≠ i) : j ∈ D.painted := by
  obtain ⟨k,hk,hki,hkm,ht⟩ := D.one_more hm hi (fun h => hi' (h ▸ hm.1))
  rcases ht.le hj with h|h|h
  · rw [show j = m from h]
    exact hm.1
  · exact (hji h).elim
  rw [show j = k from h]
  by_contra hu
  obtain ⟨Z,hZ,hz⟩ := D.mark_test hm
  obtain ⟨y,hy⟩ := dual_vector ((D.flag_live D.hf hm.1.1.1).mpr hm.1.2)
  obtain ⟨v,hv,he⟩ := (D.point hm.1.1.1).1
  have hh := D.project_label hv Z y
  rw [sum_eq_single_of_mem m (Set.mem_toFinset.mpr hm.1.1.1)] at hh
  · exact smul_ne_zero hz (smul_ne_zero (show D.label m ⬝ᵥ y ≠ 0 from
      ne_of_eq_of_ne hy one_ne_zero) (show a m *ᵥ v ≠ 0 by
        rw [show a m *ᵥ v = _ from he];exact (D.point hm.1.1.1).2)) hh
  intro l hl hlm
  by_cases hh : trace (b l*Z) = 0
  · rw [hh,zero_smul]
  rcases ht.le (leaf_mem.mp hZ ⟨Set.mem_toFinset.mp hl,hh⟩) with he'|he'|he'
  · exact (hlm he').elim
  · rw [show l = i from he',label,D.flag_dead (covers_linear (D.one_source hm.1.1) hi) hi',
      zero_dotProduct,zero_smul,smul_zero]
  rw [show l = k from he',label,D.flag_dead (covers_linear (D.one_source hm.1.1) hk) hu,
    zero_dotProduct,zero_smul,smul_zero]

theorem pale_note (hm : D.mark m) (hi : i ∈ D.classAt m) (hi' : i ∉ D.painted)
    (hv : v ∈ P) (he : a m *ᵥ v = 0) (X : M F₃)
    (hj : j ∈ D.planePart) (hj' : D.source j = D.source m) :
    c j *ᵥ X *ᵥ a j *ᵥ v ∈ F₃ ∙ v := by
  by_cases h : j ∈ D.painted
  · rw [D.pale hm hi hi' hv he h hj',mulVec_zero,mulVec_zero]
    exact zero_mem _
  apply D.one_note D.hf hj h hv X
  intro l hl hlj
  have hh := D.same_face (D.one_source hj) hl
  have hjm : j ∈ D.classAt m := D.on_source hj.1 hj'.le
  have hlm : l ∈ D.classAt m := D.on_source (covers_linear (D.one_source hj) hl).1 (hh.trans hj').le
  exact D.pale hm hi hi' hv he (D.sole_bare hm hjm h hlm hlj) (hh.trans hj')

end Sextet

section

variable {v₀ : V F₃}

namespace Arch

variable (D : Arch a b c P s f m n k x v₀ Y)
include D

theorem axis_same (hi : i ∈ D.front) (hv : v ∈ P)
    (he : ∀ l ∈ D.painted, D.source l = D.source m → a l *ᵥ v = 0) :
    a i *ᵥ v = (x ⬝ᵥ a i *ᵥ v₀) • a k *ᵥ v := by
  obtain ⟨j,hj⟩ := D.other
  obtain ⟨y,hy,hy'⟩ := Sextet.dual hi.2
  obtain ⟨r,q,h⟩ := D.key D.hk.1.1.1 hj.1.1 (D.toPalette.flip.free_pair hj D.hk.1).symm hi.1.1
  obtain ⟨Z,hZ⟩ := D.pulse_surprise D.fabric_dim D.hk.1.1.1 hj.1.1 hi.1.1 h
  have hh := D.on_shade D.hm D.hn D.axes hy hv he Z
  rw [D.three_vanish D.hk.1.1.1 hj.1.1 hi.1.1 hZ,D.mute hj hy,zero_smul,smul_zero,
    sub_zero,sub_eq_zero] at hh
  have hu := D.here _ (mem_sup_left (D.piece h hy D.hv))
  rw [D.mute hj hy,zero_smul,smul_zero,sub_zero,dotProduct_sub,dotProduct_smul,
    dotProduct_smul,dotProduct_smul,D.hit,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    mul_one,sub_eq_zero] at hu
  apply smul_right_injective _ hy'
  dsimp only
  rw [hh,← mul_smul,← mul_smul,hu]

def residue (_D : Arch a b c P s f m n k x v₀ Y) (v w : V F₃) (i : I) :=
  trace (b i * Y) * (w ⬝ᵥ a i *ᵥ v - (w ⬝ᵥ a k *ᵥ v) * (x ⬝ᵥ a i *ᵥ v₀))

theorem reduce (hv : v ∈ P) (y w : V F₃) :
    (∑ i ∈ s.toFinset, D.residue v w i • c i *ᵥ y) = trace (dy y w * Y) • v := by
  have hh := D.strike v₀ y x D.hv
  rw [D.band_zero,zero_smul] at hh
  have ht (i) : D.residue v w i = trace (b i * Y) * (w ⬝ᵥ a i *ᵥ v) -
      (w ⬝ᵥ a k *ᵥ v) * (trace (b i * Y) * (x ⬝ᵥ a i *ᵥ v₀)) := by
    rw [residue,mul_sub,mul_left_comm (trace (b i * Y)) (w ⬝ᵥ a k *ᵥ v)]
  simp only [ht,sub_smul,sum_sub_distrib,mul_smul (w ⬝ᵥ a k *ᵥ v),
    ← Finset.smul_sum,hh,smul_zero,sub_zero]
  exact D.strike v y w hv

theorem on_edge (hi : i ∈ D.planePart) (hw : ∀ z ∈ D.source n, w ⬝ᵥ z = 0)
    (hv : v ∈ P) (h : D.residue v w i ≠ 0) : D.source i = D.source m := by
  by_contra ht
  by_cases hu : D.source i = D.source n
  · have hh (v) (hv : v ∈ P) : a i *ᵥ v ∈ D.source n := hu ▸ (show a i *ᵥ v ∈ D.source i from ⟨_,hv,rfl⟩)
    exact h (by rw [residue,hw _ (hh _ hv),D.here _ (mem_sup_right (hh _ D.hv)),mul_zero,sub_zero,mul_zero])
  exact h (by rw [residue,D.hY _ hi ht hu,zero_mul])

theorem on_side (hi : i ∈ D.ridge) (hw : ∀ z ∈ D.source n, w ⬝ᵥ z = 0)
    (hv : v ∈ P) (he : ∀ l ∈ D.painted, D.source l = D.source m → a l *ᵥ v = 0) :
    D.residue v w i = 0 := by
  rcases D.side hi with h|h
  · rw [residue,D.axis_same h hv he,dotProduct_smul,smul_eq_mul,mul_comm (x ⬝ᵥ _),sub_self,mul_zero]
  rw [residue,D.flip.off_axis h hv hw,sub_self,mul_zero]

theorem edge_move (hp : D.source i = D.source m) (y v w : V F₃) :
    D.residue v w i • c i *ᵥ y = trace (b i * Y) • c i *ᵥ dy y w *ᵥ a i *ᵥ v := by
  have hh : a i *ᵥ v₀ ∈ D.source m := hp ▸ (show a i *ᵥ v₀ ∈ D.source i from ⟨_,D.hv,rfl⟩)
  rw [residue,D.here _ (mem_sup_left hh),mul_zero,sub_zero,dy_project,mulVec_smul,mul_smul]

theorem mute_edge (hm : D.mark m) (hi : i ∈ D.classAt m) (hi' : i ∉ D.painted)
    (hv : v ∈ P) (he : a m *ᵥ v = 0) (hw : ∀ z ∈ D.source n, w ⬝ᵥ z = 0)
    (hj : j ∈ s) (hs : j ∉ D.spare) (y : V F₃) :
    D.residue v w j • c j *ᵥ y ∈ F₃ ∙ v ∧
    (y ∈ D.level (D.lead m) → D.residue v w j • c j *ᵥ y = 0) := by
  by_cases hh : D.residue v w j = 0
  · rw [hh,zero_smul]
    exact ⟨zero_mem _,fun _ => rfl⟩
  have hj' : j ∈ D.planePart := by
    by_contra ht
    have hr : j ∈ D.ridge := ⟨⟨hj,ht⟩,by_contra fun h => hs ⟨⟨hj,ht⟩,h⟩⟩
    exact hh (D.on_side hr hw hv (fun _ hl hl' => D.pale hm hi hi' hv he hl hl'))
  have hp := D.on_edge hj' hw hv hh
  rw [D.edge_move hp]
  refine ⟨smul_mem _ _ (D.pale_note hm hi hi' hv he _ hj' hp),?_⟩
  rintro ⟨X,hX,rfl⟩
  by_cases hu : j ∈ D.painted
  · rw [D.pale hm hi hi' hv he hu hp,mulVec_zero,mulVec_zero,smul_zero]
  have hz : X *ᵥ D.lead m ∈ D.level (D.lead j) := by
    have hl := (D.point hm.1.1.1).1
    rw [← hp,D.generated hj'] at hl
    obtain ⟨r,hr⟩ := mem_span_singleton.mp hl
    rw [← hr,mulVec_smul]
    exact smul_mem _ _ (show X *ᵥ D.lead j ∈ D.level (D.lead j) from ⟨_,hX,rfl⟩)
  change _ • c j *ᵥ dy (X *ᵥ D.lead m) w *ᵥ a j *ᵥ v = 0
  rw [dy_project,mulVec_smul,D.bare_silent D.hf hj' hu hz,smul_zero,smul_zero]

theorem quiet (hm : D.mark m) (h : ¬ D.classAt m ⊆ D.painted)
    (hw : ∀ z ∈ D.source n, w ⬝ᵥ z = 0) (hy : y ∈ D.level (D.lead m)) :
    trace (dy y w * Y) = 0 := by
  obtain ⟨i,hi,hi'⟩ := Set.not_subset.mp h
  obtain ⟨v,hv,hv',he⟩ := D.zero_on hm.1.1
  have hh (z) :
      (∑ j ∈ s.toFinset \ D.spare.toFinset, D.residue v w j • c j *ᵥ z) +
      (∑ j ∈ D.spare.toFinset, D.residue v w j • c j *ᵥ z) = trace (dy z w * Y) • v := by
    rw [sum_sdiff (show D.spare.toFinset ⊆ s.toFinset from
      fun _ hj => Set.mem_toFinset.mpr (Set.mem_toFinset.mp hj).1.1)]
    exact D.reduce hv z w
  have hh' (j) (hj : j ∈ s.toFinset \ D.spare.toFinset) (z) :=
    D.mute_edge hm hi hi' hv he hw (Set.mem_toFinset.mp (mem_sdiff.mp hj).1)
      (fun hh => (mem_sdiff.mp hj).2 (Set.mem_toFinset.mpr hh)) z
  have hs (z) : (∑ j ∈ D.spare.toFinset, D.residue v w j • c j *ᵥ z) ∈ F₃ ∙ v := by
    apply (Submodule.add_mem_iff_right _ (sum_mem fun j hj => (hh' j hj z).1)).mp
    rw [hh]
    exact smul_mem _ _ (mem_span_singleton_self _)
  have ht := hh y
  rw [D.smother hs y,sum_eq_zero (fun j hj => (hh' j hj y).2 hy),add_zero] at ht
  exact (smul_eq_zero_iff_left hv').mp ht.symm

theorem trace_only (G : SplitSix a b c P s f m n)
    (hp : X *ᵥ D.lead m = 0) (hq : X *ᵥ D.lead n = 0) :
    trace (X * Y) = 0 := by
  have he : G.deck ≤ X.mulVecLin.ker := by
    rw [SplitSix.deck,sup_le_iff,D.generated D.hm.1,D.generated D.hn.1,
      span_singleton_le_iff_mem,span_singleton_le_iff_mem]
    exact ⟨hp,hq⟩
  have hh : X ∈ byRows (normal G.deck) :=
    mem_rows.mpr fun k => normal_mem.mpr fun x hx => congrFun (show X *ᵥ x = 0 from he hx) k
  by_cases hn : X = 0
  · rw [hn,zero_mul,trace_zero]
  obtain ⟨y,z,hy,_,rfl⟩ := as_dy (pure_rows (normal_line G.deck_dim) le_rfl _ hh hn)
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (Twin.line_of_mem (normal_line G.deck_dim).le
    (normal_mem.mpr D.here) D.no_zero ((dy_rows_iff hy).mp hh))
  rw [← hr,dy,vecMulVec_smul,Matrix.smul_mul,trace_smul]
  exact (congrArg (r • ·) (D.band_zero y)).trans (smul_zero _)

theorem silent (G : SplitSix a b c P s f m n) (h : ¬ D.classAt m ⊆ D.painted)
    (hX : X ∈ D.atPoint (D.lead n)) : trace (X * Y) = 0 := by
  obtain ⟨w,hw,hw'⟩ := Sextet.dual G.axis.symm.2
  let z := (w ⬝ᵥ D.lead m)⁻¹ • w
  have hz : z ⬝ᵥ D.lead m = 1 := by
    dsimp only [z]
    rw [smul_dotProduct,smul_eq_mul,inv_mul_cancel₀]
    rwa [dotProduct_comm]
  have hq : z ⬝ᵥ D.lead n = 0 := by
    dsimp only [z]
    rw [smul_dotProduct,dotProduct_comm w (D.lead n),show D.lead n ⬝ᵥ w = 0 from hw,smul_zero]
  have hs : ∀ t ∈ D.source n, z ⬝ᵥ t = 0 := by
    rw [D.generated D.hn.1]
    intro t ht
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp ht
    rw [dotProduct_smul,hq,smul_zero]
  have hu := D.quiet G.hm h hs (show X *ᵥ D.lead m ∈ D.level (D.lead m) from ⟨_,hX.1,rfl⟩)
  have he := D.trace_only (X := X - dy (X *ᵥ D.lead m) z) G
    (by rw [sub_mulVec,dy_project,hz,one_smul,sub_self])
    (by rw [sub_mulVec,dy_project,hq,zero_smul,sub_zero];exact hX.2)
  rwa [sub_mul,trace_sub,hu,sub_zero] at he

end Arch

end

namespace DoubleSix

variable (D : DoubleSix a b c P s f m n)
include D

theorem decompose :
    D.host = D.atPoint D.peg ⊔ D.atPoint D.tip := by
  have hh : Disjoint (D.atPoint D.peg) (D.atPoint D.tip) :=
    disjoint_iff.mpr (eq_bot_iff.mpr fun _ h => D.joint_zero h.1.1 h.1.2 h.2.2)
  have he := Submodule.finrank_sup_add_finrank_inf_eq (D.atPoint D.peg) (D.atPoint D.tip)
  rw [disjoint_iff.mp hh,finrank_bot,add_zero] at he
  refine (Submodule.eq_of_le_of_finrank_le (sup_le inf_le_left inf_le_left) ?_).symm
  rw [D.host_dim,he]
  exact Nat.add_le_add (D.two_hidden D.hm) (D.two_hidden D.hn')

theorem need_y (ha : D.palette.band.Nonempty) (hb : D.palette.flip.band.Nonempty) :
    ∃ k x v₀ Y, Arch a b c P s f m n k x v₀ Y ∧
      ∃ X ∈ D.host, trace (X * Y) ≠ 0 := by
  obtain ⟨k,hk⟩ := D.palette.turns D.mixed
  have hh := D.palette.apical ha hb (D.outside hb) hk
  obtain ⟨Y,hY,X,hX,hy⟩ := D.reserve
  obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp
    (show ¬ (D.source k : Set (V F₃)) ⊆ D.deck from hh)
  obtain ⟨v,hv,rfl⟩ := hz
  change (a k).mulVecLin v ∉ D.deck at hz'
  rw [← normal_normal D.deck,normal_mem] at hz'
  push Not at hz'
  obtain ⟨x,hx,hx'⟩ := hz'
  rw [mulVecLin_apply,dotProduct_comm] at hx'
  refine ⟨k,(x ⬝ᵥ a k *ᵥ v)⁻¹ • x,v,Y,
    ⟨D.palette,ha,hb,hk,hv,?_,?_,?_⟩,X,hX,hy⟩
  · rw [smul_dotProduct,smul_eq_mul,inv_mul_cancel₀ hx']
  · exact normal_mem.mp (smul_mem _ _ hx)
  intro i hi hm hn
  apply mem_perp_hull.mp hY
  rw [D.crown_compl]
  exact ⟨hi,fun h => h.elim (fun h => hm (D.same_face (D.one_source D.hm.1.1) h))
    (fun h => hn (D.same_face (D.one_source D.hn.1) h))⟩

theorem one_full (ha : D.palette.band.Nonempty) (hb : D.palette.flip.band.Nonempty) :
    D.classAt m ⊆ D.painted ∨ D.classAt n ⊆ D.painted := by
  by_contra! h
  obtain ⟨k,x,v₀,Y,H,X,hX,hy⟩ := D.need_y ha hb
  obtain ⟨A,hA,B,hB,rfl⟩ := Submodule.mem_sup.mp (D.decompose.le hX)
  exact hy (by rw [add_mul,trace_add,H.flip.silent D.flip.toSplitSix h.2 hA,
    H.silent D.toSplitSix h.1 hB,zero_add])

end DoubleSix

section

variable {v₀ : V F₃}

namespace Arch

variable (D : Arch a b c P s f m n k x v₀ Y)
include D

abbrev pace (_D : Arch a b c P s f m n k x v₀ Y) (i : I) := x ⬝ᵥ a i *ᵥ v₀

def gather (D : Arch a b c P s f m n k x v₀ Y) (Z : M F₃) :=
  ∑ i ∈ D.regular.toFinset, trace (b i*Z) • D.pace i • c i

theorem gather_eq (Z : M F₃) :
    (∑ i ∈ D.regular.toFinset, trace (b i*Z) • D.pace i • D.label i) = 0 := by
  have hh : D.network ≤ (scan x).ker := by
    rw [D.net_span D.hm D.hn D.axes,sup_le_iff,span_singleton_le_iff_mem,
      span_singleton_le_iff_mem,LinearMap.mem_ker,LinearMap.mem_ker,FiveLeaves.joint,
      FiveLeaves.joint,scan_value,scan_value,D.here_p,D.flip.here_p,zero_smul,zero_smul]
    exact ⟨rfl,rfl⟩
  have he := LinearMap.mem_ker.mp (hh (D.closed D.hv Z))
  rw [Sextet.stack_eq] at he
  simp only [map_sum,map_smul,FiveLeaves.transit,scan_value] at he
  exact he

theorem gather_cols (Z : M F₃) : D.gather Z ∈ byCols P := by
  rw [mem_cols]
  intro j
  apply (normal_normal P).le
  rw [D.hf,normal_mem]
  intro t ht
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp ht
  rw [dotProduct_smul,dotProduct_comm]
  have hh : scan f (D.gather Z) = 0 := by
    simp only [gather,map_sum,map_smul]
    exact D.gather_eq Z
  rw [show f ⬝ᵥ (D.gather Z)ᵀ j = 0 from congrFun hh j,smul_zero]

theorem pace_shift (hi : i ∈ D.front) (hv : v ∈ P) :
    a i *ᵥ v - D.pace i • a k *ᵥ v ∈ D.source m := by
  obtain ⟨r,hr⟩ := D.close_axis hi
  have ht := D.here _ (mem_sup_left (hr _ D.hv))
  rw [dotProduct_sub,dotProduct_smul,sub_eq_zero,smul_eq_mul,D.hit,mul_one] at ht
  rw [pace,ht]
  exact hr _ hv

theorem pace_turn (hi : i ∈ D.mixed) (hv : v ∈ P) :
    a i *ᵥ v = D.pace i • a k *ᵥ v :=
  sub_eq_zero.mp (D.separate (D.pace_shift hi.1 hv) (D.flip.pace_shift hi.2 hv))

theorem gather_label (Z : M F₃) (y : V F₃) :
    (∑ i ∈ D.regular.toFinset, trace (b i*Z) • D.pace i • (D.label i ⬝ᵥ y)) = 0 := by
  have hh := congrArg (· ⬝ᵥ y) (D.gather_eq Z)
  simpa only [sum_dotProduct,smul_dotProduct,zero_dotProduct] using hh

open Hinge

theorem gather_shade (H : Hinge a b c P s f m n g h) (Y : M F₃) (y : V F₃) :
    D.gather Y *ᵥ y =
      (∑ i ∈ D.regular.toFinset, trace (b i*Y) • D.pace i • H.shade i *ᵥ y) := by
  have he := D.gather_label Y h
  simp only [shade,last,sub_mulVec,smul_mulVec,smul_sub,sum_sub_distrib,
    ← mul_smul,← sum_smul]
  simp only [smul_eq_mul] at he
  rw [he,zero_smul,sub_zero]
  simp only [Arch.gather,sum_mulVec,smul_mulVec,mul_smul]

theorem gather_ink (H : Hinge a b c P s f m n g h) (Y : M F₃) (y : V F₃) :
    D.gather Y *ᵥ y =
      (∑ i ∈ D.regular.toFinset, trace (b i*Y) • D.pace i • H.ink i *ᵥ y) := by
  have he := D.gather_label Y g
  simp only [ink,first,sub_mulVec,smul_mulVec,smul_sub,sum_sub_distrib,
    ← mul_smul,← sum_smul]
  simp only [smul_eq_mul] at he
  rw [he,zero_smul,sub_zero]
  rw [D.gather_shade H]
  simp only [shade,sub_mulVec,smul_mulVec,smul_sub,sum_sub_distrib,← mul_smul,← sum_smul]

theorem gather_value (hv : v ∈ P) (h : ∀ i ∈ D.regular, trace (b i*Z) ≠ 0 →
    a i *ᵥ v = D.pace i • a k *ᵥ v) (hX : X ∈ D.host) :
    D.gather Z *ᵥ X *ᵥ a k *ᵥ v = trace (X * Z) • v := by
  obtain ⟨g,h',H⟩ := D.toPalette.hinge
  rw [D.gather_ink H,← H.adjusted_all hX hv Z]
  refine sum_congr rfl fun i hi => ?_
  by_cases hh : trace (b i*Z) = 0
  · rw [hh,zero_smul,zero_smul]
  rw [h _ (Set.mem_toFinset.mp hi) hh,mulVec_smul,mulVec_smul]

abbrev within (D : Arch a b c P s f m n k x v₀ Y) (Z : M F₃) :=
  ∀ i ∈ D.regular, trace (b i*Z) ≠ 0 → i ∈ D.front

theorem gather_blank (G : DoubleSix a b c P s f m n) (hZ : D.within Z)
    (hy : D.label m ⬝ᵥ y = 0) : G.palette.blank Z y := by
  intro v hv
  have hh := D.gather_label Z y
  rw [← zero_smul F₃ (a k *ᵥ v),← hh,sum_smul]
  refine sum_congr rfl fun i hi => ?_
  by_cases ht : trace (b i * Z) = 0
  · rw [ht,zero_smul,zero_smul,zero_smul]
  have hu := hZ _ (Set.mem_toFinset.mp hi) ht
  by_cases h : D.label i ∈ F₃ ∙ D.label m
  · rw [D.toPalette.flip.mute ⟨hu.1,h⟩ hy,zero_smul,smul_zero,smul_zero,smul_zero,zero_smul]
  rw [D.pace_turn ⟨hu,hu.1,h⟩ hv,smul_comm (D.label i ⬝ᵥ y),smul_eq_mul,smul_eq_mul,
    mul_smul,mul_smul]

theorem gather_spoke (G : DoubleSix a b c P s f m n) (hf : G.classAt n ⊆ G.painted)
    (hZ : D.within Z) : ∃ U, Spoke a b c P s f m n k (D.gather Z) U := by
  obtain ⟨y,hy,hy'⟩ := Sextet.dual D.apart.2
  obtain ⟨U,hU,hu⟩ := G.palette.blank_purge G.hn' hy hy' (D.gather_blank G hZ hy)
  refine ⟨U,G,D.hk.1.1.1,D.gather_cols Z,fun y w hw v hv => ?_⟩
  rw [← G.leave (Y := U) (fun _ hl => hu _ hl (hf hl)) hw hv]
  congr 1
  have hp : ∀ t ∈ D.source m, w ⬝ᵥ t = 0 := by
    rw [D.generated D.hm.1]
    intro t ht
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp ht
    rw [dotProduct_smul,show w ⬝ᵥ D.lead m = 0 from hw,smul_zero]
  rw [gather,sum_mulVec,Finset.smul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Set.mem_toFinset.mp hi
  rw [hU _ hi',smul_mulVec,smul_mulVec]
  by_cases ht : trace (b i*Z) = 0
  · rw [ht,zero_smul,smul_zero,zero_smul]
  rw [dy_project,D.off_axis (hZ _ hi' ht) hv hp,mulVec_smul,mul_smul,smul_comm (w ⬝ᵥ _)]

theorem equal_at (hi : i ∈ D.front) :
    ∃ v ∈ P, v ≠ 0 ∧ a i *ᵥ v = D.pace i • a k *ᵥ v := by
  let F := (a i - D.pace i • a k).mulVecLin
  have hh : P.map F ≤ D.source m := by
    rintro _ ⟨v,hv,rfl⟩
    change (a i - D.pace i • a k) *ᵥ v ∈ D.source m
    rw [sub_mulVec,smul_mulVec]
    exact D.pace_shift hi hv
  have hd := dim_map F P
  rw [D.plane] at hd
  have := (finrank_mono hh).trans (D.one_source D.hm.1).le
  obtain ⟨v,hv,hv'⟩ := nonzero_of_dim (A := P ⊓ F.ker) (by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,add_zero] at hd
    omega)
  have he : (a i - D.pace i • a k) *ᵥ v = 0 := hv.2
  rw [sub_mulVec,smul_mulVec,sub_eq_zero] at he
  exact ⟨_,hv.1,hv',he⟩

theorem gather_key (hl : l ∈ D.mixed) (hlk : l ≠ k) :
    ∃ Z, D.within Z ∧ D.gather Z ≠ 0 := by
  obtain ⟨i,hi⟩ := D.one
  have hk := D.hk
  obtain ⟨Z,r,t,hZ⟩ := D.key_pair hi.1.1 hk.1.1.1 (D.free_pair hi hk.2) hl.1.1.1
  have he (j) (hj : j ∈ D.regular) (ht : trace (b j*Z) ≠ 0) : j = i ∨ j ∈ D.mixed := by
    by_cases h : j = i
    · exact Or.inl h
    by_cases h' : j = k
    · exact Or.inr (h'.symm ▸ hk)
    by_cases hu : j = l
    · exact Or.inr (hu.symm ▸ hl)
    exact (ht (by rw [hZ _ hj,ite_eq_right hu,ite_eq_right h,ite_eq_right h',sub_zero,sub_zero])).elim
  refine ⟨Z,fun j hj ht => ?_,fun hz => ?_⟩
  · rcases he _ hj ht with rfl|h
    · exact D.sub hi
    exact h.1
  obtain ⟨v,hv,hv',hu⟩ := D.equal_at (D.sub hi)
  have hh : ∀ j ∈ D.regular, trace (b j*Z) ≠ 0 → a j *ᵥ v = D.pace j • a k *ᵥ v := by
    intro j hj ht
    rcases he _ hj ht with rfl|h
    · exact hu
    exact D.pace_turn h hv
  have hli : l ≠ i := fun h => hl.2.2 (h.symm ▸ hi.2)
  have ht := D.gather_value hv hh (mem_hull b hl.1.1.1)
  rw [hz,zero_mulVec,hZ _ hl.1.1.1,ite_eq_left rfl,ite_eq_right hli,ite_eq_right hlk,sub_zero,
    sub_zero,one_smul] at ht
  exact hv' ht.symm

theorem required (G : DoubleSix a b c P s f m n) (hf : G.classAt n ⊆ G.painted) :
    D.source m ≤ D.source k := by
  obtain ⟨i,hi⟩ := D.one
  by_cases hh : ∃ j ∈ D.band, j ≠ i
  · obtain ⟨j,hj,hji⟩ := hh
    obtain ⟨σ,τ,H⟩ := D.unison D.one
    have hu := H.include_axis G hf hj hi hji
    rw [D.common_axis D.other D.hk.1 (D.sub hi) hu]
    exact hu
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
  obtain ⟨Z,hZ,hz⟩ := D.gather_key hl hlk
  obtain ⟨U,H⟩ := D.gather_spoke G hf hZ
  exact (H.close hz).1

theorem beyond : ¬ D.source k ≤ D.source m ⊔ D.source n := by
  intro h
  exact one_ne_zero (show (1 : F₃) = 0 from D.hit.symm.trans
    (D.here _ (h (show a k *ᵥ v₀ ∈ D.source k from ⟨_,D.hv,rfl⟩))))

theorem off_opposite (h : D.source m ≤ D.source k) : ¬ D.source n ≤ D.source k := by
  intro hh
  have ht : finrank F₃ (D.source m ⊔ D.source n : Lines F₃) = 2 := by
    have hu := Submodule.finrank_sup_add_finrank_inf_eq (D.source m) (D.source n)
    have he : D.source m ⊓ D.source n = ⊥ :=
      eq_bot_iff.mpr (fun _ hz => D.separate hz.1 hz.2)
    rwa [he,finrank_bot,D.one_source D.hm.1,D.one_source D.hn.1,add_zero] at hu
  exact D.beyond (Submodule.eq_of_le_of_finrank_le (sup_le h hh)
    (by rw [ht,D.source_dim D.hk.1.1.1])).ge

theorem one_only (G : DoubleSix a b c P s f m n) (hf : G.classAt n ⊆ G.painted) :
    ¬ G.classAt m ⊆ G.painted :=
  fun h => D.off_opposite (D.required G hf) (D.flip.required G.flip h)

end Arch

end

structure Crest (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m n k : I) (x v₀ : V F₃) (Y : M F₃) (v g : V F₃) : Prop
    extends Arch a b c P s f m n k x v₀ Y where
  hmark : toArch.toPalette.toSextet.toFiveLeaves.mark m
  hmark' : toArch.toPalette.toSextet.toFiveLeaves.mark n
  in_v : v ∈ P
  hpick : a k *ᵥ v = toArch.toPalette.toSextet.toFiveLeaves.lead n
  hg : toArch.toPalette.toSextet.label m ⬝ᵥ g = 1
  loud : ∃ X ∈ toArch.toPalette.toSextet.toFiveLeaves.atPoint
    (toArch.toPalette.toSextet.toFiveLeaves.lead n), trace (X * Y) ≠ 0

variable {v₀ : V F₃}

namespace Crest

variable (D : Crest a b c P s f m n k x v₀ Y v g)
include D

abbrev dbl : DoubleSix a b c P s f m n := ⟨⟨D.toSextet,D.hmark,D.hn,D.apart.2⟩,D.hmark'⟩
abbrev pos (D : Crest a b c P s f m n k x v₀ Y v g) := D.lead m
abbrev tip (D : Crest a b c P s f m n k x v₀ Y v g) := D.lead n
abbrev high (D : Crest a b c P s f m n k x v₀ Y v g) := D.atPoint D.tip
abbrev low (D : Crest a b c P s f m n k x v₀ Y v g) := D.atPoint D.pos
abbrev left (D : Crest a b c P s f m n k x v₀ Y v g) := D.level D.pos
abbrev right (D : Crest a b c P s f m n k x v₀ Y v g) := D.level D.tip
abbrev lit (D : Crest a b c P s f m n k x v₀ Y v g) := {i ∈ D.ridge | a i *ᵥ v ∉ D.source n}
abbrev coeff (D : Crest a b c P s f m n k x v₀ Y v g) (i : I) := D.label i ⬝ᵥ g
abbrev shade (D : Crest a b c P s f m n k x v₀ Y v g) (i : I) := c i - D.coeff i • c m

theorem nonzero : v ≠ 0 := fun h =>
  (D.point D.hn.1.1).2 (by rw [← D.hpick,h,mulVec_zero])

theorem turn_zero : x ⬝ᵥ a k *ᵥ v = 0 := by rw [D.hpick];exact D.flip.here_p

theorem off : v₀ ∉ F₃ ∙ v := by
  intro h
  obtain ⟨r,hr⟩ := mem_span_singleton.mp h
  have ht := D.hit
  rw [← hr,mulVec_smul,dotProduct_smul,D.turn_zero,smul_zero] at ht
  exact one_ne_zero ht.symm

theorem lit_exists : D.lit.Nonempty := by
  obtain ⟨i,hi,hu⟩ := D.sight D.hmark' D.in_v D.nonzero
  exact ⟨i,hi,hu⟩

theorem unlit (hi : i ∈ D.toPalette.flip.front) : a i *ᵥ v ∈ D.source n := by
  have hh := D.flip.pace_shift hi D.in_v
  rw [D.hpick] at hh
  exact (Submodule.sub_mem_iff_left _ (smul_mem _ _ (D.point D.hn.1.1).1)).mp hh

theorem lit_sub : D.lit ⊆ D.band :=
  fun _ hi => ⟨hi.1,by_contra (fun h => hi.2 (D.unlit ⟨hi.1,h⟩))⟩

theorem high_two : finrank F₃ D.high = 2 := by
  have hh : Disjoint D.low D.high :=
    disjoint_iff.mpr (eq_bot_iff.mpr fun _ h => D.dbl.joint_zero h.1.1 h.1.2 h.2.2)
  have he := Submodule.finrank_sup_add_finrank_inf_eq D.low D.high
  rw [disjoint_iff.mp hh,finrank_bot,add_zero,← show D.host = D.low ⊔ D.high from D.dbl.decompose,
    D.host_dim] at he
  have hv : 2 ≤ finrank F₃ D.low := D.two_hidden D.hmark
  exact Nat.le_antisymm (by omega) (D.two_hidden D.hmark')

theorem low_two : finrank F₃ D.low = 2 := by
  have hh : Disjoint D.low D.high :=
    disjoint_iff.mpr (eq_bot_iff.mpr fun _ h => D.dbl.joint_zero h.1.1 h.1.2 h.2.2)
  have he := Submodule.finrank_sup_add_finrank_inf_eq D.low D.high
  rw [disjoint_iff.mp hh,finrank_bot,add_zero,← show D.host = D.low ⊔ D.high from D.dbl.decompose,
    D.host_dim,D.high_two] at he
  omega

theorem left_dim : finrank F₃ D.left = 2 := by
  have he := dim_map (BasisCase.pick D.pos) D.host
  change finrank F₃ D.left + finrank F₃ D.low = _ at he
  rw [D.host_dim,D.low_two] at he
  omega

theorem right_dim : finrank F₃ D.right = 2 := by
  have he := dim_map (BasisCase.pick D.tip) D.host
  change finrank F₃ D.right + finrank F₃ D.high = _ at he
  rw [D.host_dim,D.high_two] at he
  omega

theorem raise (hy : y ∈ D.left) : ∃ X ∈ D.high, X *ᵥ D.pos = y := by
  obtain ⟨X,hX,rfl⟩ := hy
  obtain ⟨A,hA,B,hB,rfl⟩ := Submodule.mem_sup.mp (D.dbl.decompose.le hX)
  exact ⟨_,hB,by change B *ᵥ D.pos = (A + B) *ᵥ D.pos;rw [add_mulVec,
    show A *ᵥ D.pos = 0 from hA.2,zero_add]⟩

theorem lower (hy : y ∈ D.right) : ∃ X ∈ D.low, X *ᵥ D.tip = y := by
  obtain ⟨X,hX,rfl⟩ := hy
  obtain ⟨A,hA,B,hB,rfl⟩ := Submodule.mem_sup.mp (D.dbl.decompose.le hX)
  exact ⟨_,hA,by change A *ᵥ D.tip = (A + B) *ᵥ D.tip;rw [add_mulVec,
    show B *ᵥ D.tip = 0 from hB.2,add_zero]⟩

theorem spread (h : D.left ≠ D.right) : D.left ⊔ D.right = ⊤ := by
  refine eq_top_of_finrank_eq ?_
  have hi := finrank_lt_finrank_of_lt
    (show D.left < D.left ⊔ D.right from lt_of_le_not_ge le_sup_left
      (fun hh => h (Submodule.eq_of_le_of_finrank_le (le_sup_right.trans hh)
        (by rw [D.right_dim,D.left_dim])).symm))
  rw [D.left_dim] at hi
  have hh := D.left ⊔ D.right
  apply Nat.le_antisymm (Submodule.finrank_le _)
  rw [show finrank F₃ (V F₃) = 3 from by simp [V,Axis]]
  exact hi

theorem high_filter (hX : X ∈ D.high) (hw : w ∈ P) (Z : M F₃) :
    (∑ i ∈ D.regular.toFinset, trace (b i*Z) • D.shade i *ᵥ X *ᵥ a i *ᵥ w) =
      trace (X * Z) • w :=
  D.toPalette.flip.filter D.hg hX.1 hX.2 hw Z

theorem vanish (hX : X ∈ D.high) (hy : y ∈ D.source n) : X *ᵥ y = 0 := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp ((D.generated D.hn.1).le hy)
  rw [← hr,mulVec_smul,show X *ᵥ D.lead n = 0 from hX.2,smul_zero]

theorem high_hull : D.high ≤ hull b (D.lit ∪ D.spare) := by
  intro X hX
  rw [← perp_perp (hull b _),mem_perp]
  intro Z hZ
  apply (smul_eq_zero_iff_left D.nonzero).mp
  rw [← D.high_filter hX D.in_v Z]
  refine sum_eq_zero fun i hi => ?_
  by_cases hh : a i *ᵥ v ∈ D.source n
  · rw [D.vanish hX hh,mulVec_zero,smul_zero]
  have hu : i ∈ D.lit ∪ D.spare := by
    by_cases hl : i ∈ labels c P s
    · exact Or.inl ⟨⟨Set.mem_toFinset.mp hi,hl⟩,hh⟩
    exact Or.inr ⟨Set.mem_toFinset.mp hi,hl⟩
  rw [mem_perp_hull.mp hZ _ hu,zero_smul]

theorem lit_load (hi : i ∈ D.lit) :
    ∃ r : F₃, r ≠ 0 ∧ ∀ X ∈ D.high, X *ᵥ a i *ᵥ v = r • X *ᵥ D.pos := by
  have hh := D.pace_shift (D.sub (D.lit_sub hi)) D.in_v
  rw [D.hpick,D.generated D.hm.1] at hh
  obtain ⟨r,hr⟩ := mem_span_singleton.mp hh
  refine ⟨r,fun h => hi.2 ?_,fun X hX => ?_⟩
  · rw [h,zero_smul,eq_comm,sub_eq_zero] at hr
    rw [hr]
    exact smul_mem _ _ (D.point D.hn.1.1).1
  rw [← mulVec_smul,show r • D.pos = _ from hr,mulVec_sub,mulVec_smul,
    show X *ᵥ D.lead n = 0 from hX.2,smul_zero,sub_zero]

theorem lit_left (hi : i ∈ D.lit) (hy : y ∈ D.left) : D.shade i *ᵥ y ∈ F₃ ∙ v := by
  obtain ⟨X,hX,rfl⟩ := D.raise hy
  obtain ⟨j,hj⟩ := D.other
  obtain ⟨Z,r,t,hZ⟩ := D.key_pair D.hk.1.1.1 hj.1.1
    (D.toPalette.flip.free_pair hj D.hk.1).symm hi.1.1
  obtain ⟨d,hd,hh⟩ := D.lit_load hi
  have ht := D.high_filter hX D.in_v Z
  rw [D.three_vanish D.hk.1.1.1 hj.1.1 hi.1.1 hZ,D.vanish hX (D.unlit D.hk.2),
    D.vanish hX (D.unlit (D.toPalette.flip.sub hj)),mulVec_zero,mulVec_zero,smul_zero,
    smul_zero,sub_zero,sub_zero,hh _ hX,mulVec_smul] at ht
  apply ((F₃ ∙ v).smul_mem_iff hd).mp
  rw [ht]
  exact smul_mem _ _ (mem_span_singleton_self _)

section

variable {σ τ : I → F₃}
variable (U : Unison a b c P s f m D.band σ τ)
include U

theorem shade_output (hi : i ∈ D.band) : U.output i = τ i • D.shade i := by
  have he : τ i * D.coeff i = 1 := by
    rw [coeff,← smul_eq_mul,← smul_dotProduct,U.tone hi]
    exact D.hg
  rw [shade,smul_sub,← mul_smul,he,one_smul]

theorem lit_output (hi : i ∈ D.lit) (hy : y ∈ D.left) : U.output i *ᵥ y ∈ F₃ ∙ v := by
  rw [D.shade_output U (D.lit_sub hi),smul_mulVec]
  exact smul_mem _ _ (D.lit_left hi hy)

theorem low_load (hi : i ∈ D.band) :
    ∃ r : F₃, r ≠ 0 ∧ ∀ X ∈ D.low, X *ᵥ U.input i *ᵥ v = r • X *ᵥ D.tip := by
  obtain ⟨r,hr,hu⟩ := D.line_shift D.other (D.sub hi) D.hk.1
  refine ⟨σ i * r,mul_ne_zero (U.left hi) hr,fun X hX => ?_⟩
  have hh := hu _ D.in_v
  rw [D.hpick,D.generated D.hm.1] at hh
  obtain ⟨t,ht⟩ := mem_span_singleton.mp hh
  rw [Unison.input,smul_mulVec,mulVec_smul,mul_smul]
  congr 1
  rw [← mulVec_smul,← sub_eq_zero,← mulVec_sub,tip,← ht,mulVec_smul,
    show X *ᵥ D.lead m = 0 from hX.2,smul_zero]

theorem gap_right (hi : i ∈ D.band) (hj : j ∈ D.band) (hy : y ∈ D.right) :
    U.gap i j *ᵥ y ∈ F₃ ∙ v := by
  obtain ⟨X,hX,rfl⟩ := D.lower hy
  obtain ⟨r,hr,hu⟩ := D.low_load U hi
  obtain ⟨t,ht⟩ := mem_span_singleton.mp (U.shift hj hi D.in_v)
  have he : X *ᵥ U.input j *ᵥ v = X *ᵥ U.input i *ᵥ v := by
    rw [← sub_eq_zero,← mulVec_sub,← ht,mulVec_smul,show X *ᵥ U.pos = 0 from hX.2,smul_zero]
  have hh := U.sound hi hj D.in_v hX.1
  rw [he,hu _ hX,← sub_mulVec,mulVec_smul] at hh
  apply ((F₃ ∙ v).smul_mem_iff hr).mp
  rw [Unison.gap,hh]
  exact smul_mem _ _ (mem_span_singleton_self _)

end

theorem left_same (h : D.left = D.right) (hi : i ∈ D.band) (hy : y ∈ D.left) :
    D.shade i *ᵥ y ∈ F₃ ∙ v := by
  obtain ⟨j,hj⟩ := D.lit_exists
  obtain ⟨σ,τ,U⟩ := D.unison D.one
  have hh := D.gap_right U hi (D.lit_sub hj) (h.le hy)
  rw [Unison.gap,sub_mulVec] at hh
  have ht := (Submodule.sub_mem_iff_left _ (D.lit_output U hj hy)).mp hh
  rw [D.shade_output U hi,smul_mulVec] at ht
  exact ((F₃ ∙ v).smul_mem_iff (U.right hi)).mp ht

theorem lit_gap (h : D.left ≠ D.right) (hi : i ∈ D.lit) (hj : j ∈ D.lit)
    {σ τ : I → F₃} (U : Unison a b c P s f m D.band σ τ) (y : V F₃) :
    U.gap i j *ᵥ y ∈ F₃ ∙ v := by
  obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp (show y ∈ D.left ⊔ D.right by
    rw [D.spread h];exact Submodule.mem_top)
  rw [mulVec_add]
  refine add_mem ?_ (D.gap_right U (D.lit_sub hi) (D.lit_sub hj) hw)
  rw [Unison.gap,sub_mulVec]
  exact sub_mem (D.lit_output U hi hz) (D.lit_output U hj hz)

theorem one_lit (h : D.left ≠ D.right) (hi : i ∈ D.lit) (hj : j ∈ D.lit) : i = j := by
  by_contra hij
  obtain ⟨σ,τ,U⟩ := D.unison D.one
  have hi' := D.lit_sub hi
  have hj' := D.lit_sub hj
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (U.shift hi' hj' D.hv)
  have he : b i *ᵥ (U.input i *ᵥ v₀ - U.input j *ᵥ v₀) ∈ D.left := by
    rw [← hr,mulVec_smul]
    exact smul_mem _ _ (show b i *ᵥ D.pos ∈ D.left from ⟨_,mem_hull b hi.1.1,rfl⟩)
  have ht := add_mem (D.lit_output U hi he) (D.lit_gap h hi hj U (b i *ᵥ U.input j *ᵥ v₀))
  rw [Unison.gap,mulVec_sub,mulVec_sub,sub_mulVec (U.output i) (U.output j),sub_add_sub_cancel,
    U.sound hi' hj' D.hv (mem_hull b hi.1.1)] at ht
  exact D.off (((F₃ ∙ v).smul_mem_iff (U.loud hi' hj' hij)).mp ht)

theorem reserve_sum (hw : w ∈ P) (y : V F₃) :
    (∑ i ∈ D.regular.toFinset, trace (b i*Y) • (x ⬝ᵥ a i *ᵥ w) • c i *ᵥ y) = 0 := by
  have hh := D.strike w y x hw
  rw [D.band_zero,zero_smul] at hh
  simp only [mul_smul] at hh
  rw [← hh]
  refine sum_subset (fun _ hi => Set.mem_toFinset.mpr (Set.mem_toFinset.mp hi).1) ?_
  intro i hi ht
  have hm : i ∈ D.planePart := by_contra (fun h => ht (Set.mem_toFinset.mpr ⟨Set.mem_toFinset.mp hi,h⟩))
  by_cases hp : D.source i ≤ D.source m ⊔ D.source n
  · rw [D.here _ (hp (show a i *ᵥ w ∈ D.source i from ⟨_,hw,rfl⟩)),zero_smul,smul_zero]
  rw [D.hY i hm (fun h => hp (h.le.trans le_sup_left))
    (fun h => hp (h.le.trans le_sup_right)),zero_smul]

theorem cancel (y : V F₃) :
    (∑ i ∈ D.regular.toFinset, trace (b i*Y) • D.pace i • D.shade i *ᵥ y) = 0 := by
  have hh := D.reserve_sum D.hv y
  have he := D.gather_label Y g
  simp only [shade,sub_mulVec,smul_mulVec,smul_sub,sum_sub_distrib]
  rw [show (∑ i ∈ D.regular.toFinset, trace (b i*Y) • D.pace i • c i *ᵥ y) = 0 from hh]
  simp only [coeff,← mul_smul,← sum_smul]
  simp only [smul_eq_mul] at he
  rw [he,zero_smul,sub_zero]

theorem spare_light (hi : i ∈ D.spare) (ht : trace (b i*Y) ≠ 0) : x ⬝ᵥ a i *ᵥ v = 0 := by
  have hh := D.reserve_sum D.in_v (b i *ᵥ a i *ᵥ v)
  rw [sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi.1)] at hh
  · rw [D.diagonal_spare hi _ D.in_v] at hh
    exact (smul_eq_zero_iff_left D.nonzero).mp ((smul_eq_zero_iff_right ht).mp hh)
  intro j hj hji
  have hu : j ∈ D.ridge := ⟨Set.mem_toFinset.mp hj,by_contra (fun h => hji
    ((Set.ncard_le_one (Set.toFinite _)).mp D.one_spare _ ⟨Set.mem_toFinset.mp hj,h⟩ _ hi))⟩
  rw [D.projected hu D.in_v,D.turn_zero,zero_mul,zero_smul,smul_zero]

theorem covered (hy : x ⬝ᵥ y = 0) : y ∈ D.source m ⊔ D.source n := by
  rw [← normal_normal (D.source m ⊔ D.source n : Lines F₃),normal_mem]
  intro z hz
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (Twin.line_of_mem (normal_line D.dbl.deck_dim).le
    (normal_mem.mpr D.here) D.no_zero hz)
  rw [← hr,dotProduct_smul,dotProduct_comm,hy,smul_zero]

theorem on_deck (hy : y ∈ D.source m ⊔ D.source n) :
    ∃ r t : F₃, y = r • D.pos + t • D.tip := by
  rw [D.generated D.hm.1,D.generated D.hn.1] at hy
  obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hz
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hw
  exact ⟨r,t,rfl⟩

theorem spare_value (hi : i ∈ D.spare) (hX : X ∈ D.host) :
    D.shade i *ᵥ X *ᵥ a i *ᵥ v ∈ F₃ ∙ v := by
  obtain ⟨Z,hZ,hz⟩ := D.solo hi
  obtain ⟨F,hF⟩ := D.interpolate D.hf hX
  have hh := D.aligned_sum D.hf D.in_v hF Z
  have hu : D.label i = 0 := by_contra (fun he => hi.2 ((D.flag_live D.hf hi.1.1).mp he))
  have hl : D.flag f i = 0 := hu
  rw [sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi.1)
    (fun j hj hji => by rw [hz _ (Set.mem_toFinset.mp hj) hji,zero_smul]),
    FiveLeaves.transit,hl,dy,vecMulVec_zero,map_zero,sub_zero] at hh
  rw [shade,coeff,hu,zero_dotProduct,zero_smul,sub_zero]
  apply ((F₃ ∙ v).smul_mem_iff hZ).mp
  rw [hh]
  exact smul_mem _ _ (mem_span_singleton_self _)

theorem spare_left (hi : i ∈ D.spare) (ht : trace (b i*Y) ≠ 0)
    (hy : y ∈ D.left) (h : D.left = D.right ∨ b i ∈ D.high) :
    D.shade i *ᵥ y ∈ F₃ ∙ v := by
  obtain ⟨r,t,he⟩ := D.on_deck (D.covered (D.spare_light hi ht))
  by_cases hr : r = 0
  · rw [hr,zero_smul,zero_add] at he
    have hu := D.point_nonzero hi.1 D.in_v D.nonzero
    have ht' : t ≠ 0 := fun h => hu (by rw [he,h,zero_smul])
    have hh := h.resolve_right fun h => D.nonzero (by
      rw [← D.diagonal_spare hi _ D.in_v,he,mulVec_smul,show b i *ᵥ D.tip = 0 from h.2,
        smul_zero,mulVec_zero])
    obtain ⟨X,hX,rfl⟩ := D.lower (hh.le hy)
    have hz := D.spare_value hi hX.1
    rw [he,mulVec_smul,mulVec_smul] at hz
    exact ((F₃ ∙ v).smul_mem_iff ht').mp hz
  obtain ⟨X,hX,rfl⟩ := D.raise hy
  have hz := D.spare_value hi hX.1
  rw [he,mulVec_add,mulVec_smul,mulVec_smul,show X *ᵥ D.tip = 0 from hX.2,smul_zero,
    add_zero,mulVec_smul] at hz
  exact ((F₃ ∙ v).smul_mem_iff hr).mp hz

theorem left_drop (hX : X ∈ D.high) (hh : ∀ y ∈ D.left, D.shade i *ᵥ y ∈ F₃ ∙ v) :
    D.shade i *ᵥ X *ᵥ a i *ᵥ v₀ - D.pace i • D.shade i *ᵥ X *ᵥ a k *ᵥ v₀ ∈ F₃ ∙ v := by
  obtain ⟨r,t,he⟩ := D.on_deck (D.covered (y := a i *ᵥ v₀ - D.pace i • a k *ᵥ v₀)
    (by rw [dotProduct_sub,dotProduct_smul,D.hit,smul_eq_mul,mul_one,Arch.pace,sub_self]))
  rw [← mulVec_smul,← mulVec_smul,← mulVec_sub,← mulVec_sub,he,mulVec_add,mulVec_smul,
    mulVec_smul,show X *ᵥ D.tip = 0 from hX.2,smul_zero,add_zero]
  exact hh _ (smul_mem _ _ (show X *ᵥ D.pos ∈ D.left from ⟨_,hX.1,rfl⟩))

theorem cancelled (h : ∀ i ∈ D.band, trace (b i*Y) ≠ 0 →
    ∀ y ∈ D.left, D.shade i *ᵥ y ∈ F₃ ∙ v)
    (hs : ∀ i ∈ D.spare, D.left = D.right ∨ b i ∈ D.high) : False := by
  obtain ⟨X,hX,ht⟩ := D.loud
  apply D.off
  apply ((F₃ ∙ v).smul_mem_iff ht).mp
  rw [← D.high_filter hX D.hv Y,← sub_zero
    (∑ i ∈ D.regular.toFinset, trace (b i*Y) • D.shade i *ᵥ X *ᵥ a i *ᵥ v₀),
    ← D.cancel (X *ᵥ a k *ᵥ v₀),← sum_sub_distrib]
  refine sum_mem fun i hi => ?_
  rw [← smul_sub]
  by_cases hu : trace (b i*Y) = 0
  · rw [hu,zero_smul];exact zero_mem _
  apply smul_mem
  have hi' := Set.mem_toFinset.mp hi
  by_cases hl : i ∈ labels c P s
  · by_cases hg : i ∈ D.band
    · exact D.left_drop hX (h i hg hu)
    have hh := D.flip.pace_shift (show i ∈ D.toPalette.flip.front from
      ⟨⟨hi',hl⟩,fun h => hg ⟨⟨hi',hl⟩,h⟩⟩) D.hv
    rw [← mulVec_smul,← mulVec_smul,← mulVec_sub,← mulVec_sub,D.vanish hX hh,mulVec_zero]
    exact zero_mem _
  exact D.left_drop hX (fun _ hy => D.spare_left ⟨hi',hl⟩ hu hy (hs i ⟨hi',hl⟩))

theorem different : D.left ≠ D.right := fun h =>
  D.cancelled (fun _ hi _ _ hy => D.left_same h hi hy) (fun _ _ => Or.inl h)

end Crest

end

end Lemmata.MatmulRank23.Ternary.Splice
