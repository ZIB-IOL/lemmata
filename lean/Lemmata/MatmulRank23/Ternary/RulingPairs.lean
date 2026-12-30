module

public import Lemmata.MatmulRank23.Ternary.PhysicalSpaces1

/-!
# Two ruling restrictions
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Twin

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

section

variable {K I E : Type} [Field K] [AddCommGroup E] [Module K E]
    {i j : I} {x y : K} {u v : V K}

section Space

variable {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {A B : Submodule K W} {p q : W}

theorem one (K : Type) [Field K] {W : Type} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (p : W) : finrank K (K ∙ p : Submodule K W) ≤ 1 := by
  by_cases hp : p = 0
  · rw [hp,span_zero_singleton,finrank_bot];decide
  exact (finrank_span_singleton hp).le

theorem two (p q : W) : finrank K (K ∙ p ⊔ K ∙ q : Submodule K W) ≤ 2 :=
  (dim_join _ _).trans (Nat.add_le_add (one _ _) (one _ _))

theorem line_of_mem (h : finrank K A ≤ 1) (hp : p ∈ A) (hn : p ≠ 0) : A ≤ K ∙ p :=
  (Submodule.eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr hp)
    (by rwa [finrank_span_singleton hn])).ge

theorem other_eq (hp : p ≠ 0) (h : p ∈ K ∙ q) : q ∈ K ∙ p :=
  line_of_mem (one _ _) h hp (mem_span_singleton_self _)

end Space

theorem apart_disjoint {u v : E} (h : Apart K u v) : Disjoint (K ∙ u) (K ∙ v) := by
  refine Submodule.disjoint_def.mpr fun x hx hx' => by_contra fun hn => ?_
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hx'
  exact h.2 (((K ∙ u).smul_mem_iff (left_ne_zero_of_smul hn)).mp hx)

theorem projection {P Q : Submodule K E} (h : Disjoint P Q) :
    ∃ T : E →ₗ[K] E, (∀ x ∈ P, T x = x) ∧ (∀ x ∈ Q, T x = 0) := by
  let f := Q.mkQ.comp P.subtype
  have he : f.ker = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    have hx' : Q.mkQ x.val = 0 := hx
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ] at hx'
    rw [Submodule.mem_bot]; exact Subtype.ext (Submodule.disjoint_def.mp h _ x.2 hx')
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective he
  refine ⟨P.subtype.comp (g.comp Q.mkQ),fun x hx => ?_,fun x hx => ?_⟩
  · exact congrArg P.subtype (DFunLike.congr_fun hg ⟨x,hx⟩)
  have he : Q.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
  rw [LinearMap.comp_apply,LinearMap.comp_apply,he,map_zero,map_zero]

theorem coordinates [FiniteDimensional K E] {p q : E}
    (h : Apart K p q) (hd : finrank K E = 2) (z : E) :
    ∃ a b : K, z = a • p + b • q := by
  have he := Submodule.eq_top_of_finrank_eq (h.dim.trans hd.symm)
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp (he.ge (mem_top (x := z)))
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hu
  obtain ⟨b,rfl⟩ := mem_span_singleton.mp hv
  exact ⟨a,b,rfl⟩

end

variable {K I E : Type} [Field K] [AddCommGroup E] [Module K E] [Fintype I]
    {i j : I} {x y : K} {u v : V K}

abbrev Rows (K : Type) := V K × V K

def pick {A : Type} (p : Bool) (x : A × A) : A := if p then x.2 else x.1

@[simp] theorem pick0 {A : Type} (x : A × A) : pick false x = x.1 := rfl
@[simp] theorem pick1 {A : Type} (x : A × A) : pick true x = x.2 := rfl

/-- Two marks with special companions, in the coordinates in which the
first mark supplies the extra dimension and the second supplies beta. -/
structure Data (K I : Type) [Field K] [Fintype I] where
  card : Fintype.card I = 8
  h : I → K × K
  k : I → K × K
  q : I → K
  c : I → V K
  g : I → V K
  d : Rows K →ₗ[K] (I → K)
  h₁ : K × K
  h₂ : K × K
  k₁ : K × K
  k₂ : K × K
  m : Rows K →ₗ[K] K
  n : Rows K →ₗ[K] K
  u : Rows K →ₗ[K] K
  v : Rows K →ₗ[K] K
  f₁ : V K
  f₂ : V K
  b : V K
  g₂ : V K
  a : K
  beta : b ≠ 0
  not_beta : f₁ ∉ K ∙ b
  firstH : ∀ Y p, (∑ i, d Y i • pick p (h i) • c i) + n Y • pick p h₂ • b = pick p Y
  firstK : ∀ Y p, (∑ i, d Y i • pick p (k i) • c i) + n Y • pick p k₂ • b = 0
  secondH : ∀ Y p, (∑ i, d Y i • pick p (h i) • g i) + n Y • pick p h₂ • g₂ +
    u Y • pick p h₁ • f₁ + v Y • pick p h₂ • f₂ = 0
  secondK : ∀ Y p, (∑ i, d Y i • pick p (k i) • g i) + n Y • pick p k₂ • g₂ +
    u Y • pick p k₁ • f₁ + v Y • pick p k₂ • f₂ = pick p Y
  extraH : ∀ Y p, (∑ i, d Y i * (pick p (h i) * q i)) + n Y * (pick p h₂ * a) +
    m Y * pick p h₁ = 0
  extraK : ∀ Y p, (∑ i, d Y i * (pick p (k i) * q i)) + n Y * (pick p k₂ * a) +
    m Y * pick p k₁ = 0
  present : ∀ i, c i ≠ 0 ∨ q i ≠ 0
  flag : ∃ i, q i ≠ 0
  sep₁ : ∀ i (t : K), h i = t • h₁ → k i = t • k₁ → False
  sep₂ : ∀ i (t : K), h i = t • h₂ → k i = t • k₂ → False
  guard : ∀ Y, Y ≠ 0 → Y.1 ∈ K ∙ b → Y.2 ∈ K ∙ b →
    (a = 0 ∨ m Y = 0 ∧ n Y = 0 ∧ u Y = 0 ∧ v Y = 0) →
    ∃ i j, d Y i ≠ 0 ∧ q j ≠ 0 ∧ ∃ t : K, t ≠ 0 ∧ h j = t • h i ∧ k j = t • k i
  apart : Apart K f₁ f₂

namespace Data

section

variable (D : Data K I)

theorem injective : Function.Injective D.d := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro Y hY
  rw [Submodule.mem_bot]
  have hy : D.d Y = 0 := hY
  have he (p : Bool) : pick p Y = D.n Y • pick p D.h₂ • D.b := by
    simpa [hy] using (D.firstH Y p).symm
  have hh (p : Bool) : D.n Y * pick p D.k₂ = 0 := by
    apply (smul_eq_zero.mp ?_).resolve_right D.beta
    simpa [hy,smul_smul] using D.firstK Y p
  have ht (p : Bool) : pick p Y = 0 := by
    have hk : pick p D.k₂ = 0 ∨ D.n Y = 0 := (mul_eq_zero.mp (hh p)).symm
    rcases hk with hk|hk
    · have hp := D.secondK Y p
      simp only [hy,hk,Pi.zero_apply,zero_smul,sum_const_zero,smul_zero,add_zero,zero_add] at hp
      rw [← hp,smul_smul]
      by_cases h : D.u Y * pick p D.k₁ = 0
      · rw [h,zero_smul]
      exfalso
      apply D.not_beta
      apply ((K ∙ D.b).smul_mem_iff h).mp
      rw [← smul_smul,hp,he]
      exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _))
    rw [he,hk,zero_smul]
  exact Prod.ext (ht false) (ht true)

abbrev residue := (I → K) ⧸ D.d.range

theorem plane : finrank K D.residue = 2 := by
  have hh := D.d.range.finrank_quotient_add_finrank
  rw [LinearMap.finrank_range_of_inj D.injective,finrank_fintype_fun_eq_card,D.card,
    finrank_prod,dimV] at hh
  unfold residue
  omega

def point (i : I) : D.residue := D.d.range.mkQ (Pi.single i 1)

theorem at_point (hw : D.point i = 0) : ∃ Y, D.d Y = Pi.single i 1 :=
  (Submodule.Quotient.mk_eq_zero _).mp hw

theorem lin_single (f : I → E) (i : I) :
    Fintype.linearCombination K f (Pi.single i 1) = f i := by
  rw [Fintype.linearCombination_apply,sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji,zero_smul]
  simp

theorem descend (f : I → E) (hf : ∀ Y, ∑ i, D.d Y i • f i = 0) :
    ∃ R : D.residue →ₗ[K] E, ∀ i, f i = R (D.point i) := by
  let L := Fintype.linearCombination K f
  have hh : D.d.range ≤ L.ker := by
    rintro _ ⟨Y,rfl⟩
    rw [LinearMap.mem_ker]
    exact (Fintype.linearCombination_apply _ _ _).trans (hf Y)
  refine ⟨D.d.range.liftQ L hh,fun i => ?_⟩
  exact (lin_single f i).symm

theorem extend (f : Rows K →ₗ[K] K) :
    ∃ t : I → K, ∀ Y, ∑ i, D.d Y i * t i = f Y := by
  obtain ⟨g,hg⟩ := D.d.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr D.injective)
  let F := f.comp g
  refine ⟨fun i => F (Pi.single i 1),fun Y => ?_⟩
  have he : ∑ i, D.d Y i • (Pi.single i (1 : K) : I → K) = D.d Y := by
    ext j
    rw [Finset.sum_apply,sum_eq_single j]
    · simp
    · intro i _ hij
      rw [Pi.smul_apply,Pi.single_eq_of_ne (Ne.symm hij),smul_zero]
    simp
  have hh := congrArg F he
  rw [map_sum] at hh
  simpa only [map_smul,smul_eq_mul,F,LinearMap.comp_apply,show g (D.d Y) = Y from
    DFunLike.congr_fun hg Y] using hh

theorem linear_full (f g : I → V K)
    (hf : ∀ Y, ∑ i, D.d Y i • f i = Y.1)
    (hg : ∀ Y, ∑ i, D.d Y i • g i = Y.2)
    (x y : V K) : (x,y,(0 : D.residue)) ∈
      span K (Set.range fun i => (f i,g i,D.point i)) := by
  let Y : Rows K := (x,y)
  have he : ∑ i, D.d Y i • D.point i = 0 := by
    unfold point
    simp_rw [← map_smul]
    rw [← map_sum]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    convert LinearMap.mem_range_self D.d Y using 1
    ext j
    rw [Finset.sum_apply,sum_eq_single j]
    · simp
    · intro i _ hij
      rw [Pi.smul_apply,Pi.single_eq_of_ne (Ne.symm hij),smul_zero]
    simp
  have hs : ∑ i, D.d Y i • (f i,g i,D.point i) = (x,y,(0 : D.residue)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simpa only [Prod.fst_sum,Prod.smul_mk] using hf Y
    · simpa only [Prod.fst_sum,Prod.snd_sum,Prod.smul_mk] using hg Y
    simpa only [Prod.snd_sum,Prod.smul_mk] using he
  rw [← hs]
  exact sum_mem fun i _ => smul_mem _ _ (subset_span (Set.mem_range_self i))

end

def Axes (D : Data K I) := D.k₁ = (1,0) ∧ D.k₂ = (0,1)

variable (D : Data K I)

def row (p : Bool) (i : I) : K :=
  pick p (D.h i) - pick p D.h₁ * (D.k i).1 - pick p D.h₂ * (D.k i).2

theorem row_add (p : Bool) (Y : Rows K) (z : I → E) :
    ∑ i, D.d Y i • D.row p i • z i =
    (∑ i, D.d Y i • pick p (D.h i) • z i) -
      pick p D.h₁ • (∑ i, D.d Y i • (D.k i).1 • z i) -
      pick p D.h₂ • (∑ i, D.d Y i • (D.k i).2 • z i) := by
  rw [Finset.smul_sum,Finset.smul_sum,← sum_sub_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold row;module

theorem row_g (H : D.Axes) (Y : Rows K) (p : Bool) :
    ∑ i, D.d Y i • D.row p i • D.g i =
      -(pick p D.h₁ • Y.1) - pick p D.h₂ • Y.2 := by
  have hx := D.secondK Y false
  have hy := D.secondK Y true
  simp only [H.1,H.2,pick0,pick1,one_smul,zero_smul,smul_zero,add_zero] at hx hy
  rw [D.row_add]
  linear_combination (norm := module) D.secondH Y p - pick p D.h₁ • hx - pick p D.h₂ • hy

theorem row_c (H : D.Axes) (Y : Rows K) (p : Bool) :
    ∑ i, D.d Y i • D.row p i • D.c i = pick p Y := by
  have hx := D.firstK Y false
  have hy := D.firstK Y true
  simp only [H.2,pick0,pick1,one_smul,zero_smul,smul_zero,add_zero] at hx hy
  rw [D.row_add]
  linear_combination (norm := module) D.firstH Y p - pick p D.h₁ • hx - pick p D.h₂ • hy

theorem row_q (H : D.Axes) (Y : Rows K) (p : Bool) :
    ∑ i, D.d Y i • (D.row p i * D.q i) = 0 := by
  have hx := D.extraK Y false
  have hy := D.extraK Y true
  simp only [H.1,H.2,pick0,pick1,one_mul,zero_mul,mul_zero,mul_one,add_zero] at hx hy
  rw [show (fun i => D.d Y i • (D.row p i * D.q i)) =
    (fun i => D.d Y i • D.row p i • D.q i) from rfl,D.row_add]
  simp only [smul_eq_mul]
  linear_combination D.extraH Y p - pick p D.h₁ * hx - pick p D.h₂ * hy

def sub (s : Set I) : Rows K →ₗ[K] (s → K) where
  toFun Y i := D.d Y i
  map_add' x y := by ext; simp
  map_smul' c x := by ext;simp

@[simp] theorem sub_apply (s : Set I) (Y : Rows K) (i : s) :
    D.sub s Y i = D.d Y i := rfl

theorem sub_rank (s : Set I) :
    finrank K (D.sub s).range + finrank K (D.sub s).ker = 6 ∧
    finrank K (D.sub s).range ≤ s.ncard := by
  refine ⟨(D.sub s).finrank_range_add_finrank_ker.trans ?_,?_⟩
  · rw [finrank_prod,dimV]
  exact (Submodule.finrank_le _).trans (by rw [finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard])

theorem sub_zero (s : Set I) (Y : Rows K) :
    Y ∈ (D.sub s).ker ↔ ∀ i ∈ s, D.d Y i = 0 := by
  rw [LinearMap.mem_ker,funext_iff]
  exact ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h _ i.property⟩

theorem split_kernel (s : Set I) : Disjoint (D.sub s).ker (D.sub sᶜ).ker := by
  refine Submodule.disjoint_def.mpr fun Y hY hY' => D.injective ?_
  rw [map_zero]
  ext i
  by_cases h : i ∈ s
  · exact (D.sub_zero _ _).mp hY i h
  exact (D.sub_zero _ _).mp hY' i h

theorem sub_cap [FiniteDimensional K E] (s : Set I) (f : I → E) (t : I → K)
    (hs : ∀ i, i ∈ s ↔ t i ≠ 0)
    (h : ∀ Y, ∑ i, D.d Y i • t i • f i = 0) :
    finrank K (D.sub s).range + finrank K (span K (f '' s)) ≤ s.ncard := by
  let L := Fintype.linearCombination K (fun i : s => t i • f i)
  have he : span K (f '' s) ≤ L.range := by
    refine span_le.mpr ?_
    rintro _ ⟨i,hi,rfl⟩
    apply (L.range.smul_mem_iff ((hs i).mp hi)).mp
    exact ⟨_,lin_single (fun i : s => t i • f i) ⟨i,hi⟩⟩
  have hc : (D.sub s).range ≤ L.ker := by
    rintro _ ⟨Y,rfl⟩
    rw [LinearMap.mem_ker,Fintype.linearCombination_apply,← h Y]
    symm
    simp only [sub_apply]
    rw [← sum_subtype (p := (· ∈ s)) s.toFinset (fun _ => Set.mem_toFinset)
      (fun i => D.d Y i • t i • f i)]
    symm
    refine sum_subset (subset_univ _) ?_
    intro i _ hi
    have hh := of_not_not (mt (hs i).mpr (mt Set.mem_toFinset.mpr hi))
    rw [hh,zero_smul,smul_zero]
  have := finrank_mono hc
  have := finrank_mono he
  have hh := L.finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard] at hh
  omega

/-- Transfer through the complement of a coordinate set. -/
theorem crossing (s : Set I) (f : Rows K →ₗ[K] V K) (hf : Function.Surjective f)
    (hs : (D.sub s).ker ≤ f.ker) :
    3 + finrank K (D.sub sᶜ).ker ≤
      finrank K ((D.sub sᶜ).ker.map f) + finrank K (D.sub s).range := by
  let L := (D.sub s).ker
  let R := (D.sub sᶜ).ker
  have hd : Disjoint L (R ⊓ f.ker) := (D.split_kernel s).mono_right inf_le_left
  have hh := finrank_sup_add_finrank_inf_eq L (R ⊓ f.ker)
  rw [hd.eq_bot,finrank_bot] at hh
  have hc := finrank_mono (sup_le hs (inf_le_right (a := R)))
  have hb := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf,finrank_top,dimV,finrank_prod,dimV] at hb
  have := dim_map f R
  have := (D.sub_rank s).1
  unfold L R at *
  omega

theorem tight [FiniteDimensional K E]
    (s : Set I) (f : Rows K →ₗ[K] V K) (hf : Function.Surjective f)
    (hs : (D.sub s).ker ≤ f.ker)
    (z : I → E) (t : I → K) (hz : ∀ i, i ∈ s ↔ t i ≠ 0)
    (h : ∀ Y, ∑ i, D.d Y i • t i • z i = 0)
    (hcost : finrank K ((D.sub sᶜ).ker.map f) ≤ finrank K (span K (z '' s)) + 1) :
    finrank K ((D.sub sᶜ).ker.map f) = finrank K (span K (z '' s)) + 1 ∧
      Function.Surjective (D.sub sᶜ) := by
  have := D.crossing s f hf hs
  have := D.sub_cap s z t hz h
  have := D.sub_rank sᶜ
  have := D.card
  have := ncard_parts s
  refine ⟨by omega,LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)⟩
  rw [finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard]
  omega

end Data

abbrev Aug (K : Type) := V K × K

namespace Data

variable (D : Data K I)

/-- Both marks vanish on one axis of the special row. -/
def Plain (D : Data K I) := D.k₁.2 = 0 ∧ D.k₂.2 = 0

def rangeSet := {i | (D.k i).2 ≠ 0}

def aug (i : I) : Aug K := (D.c i,D.q i)
def lead : Aug K := (0,1)
def tail : Aug K := (D.b,D.a)

theorem graphH (Y : Rows K) (p : Bool) :
    (∑ i, D.d Y i • pick p (D.h i) • D.aug i) + D.n Y • pick p D.h₂ • D.tail +
      D.m Y • pick p D.h₁ • lead = (pick p Y,0) := by
  refine Prod.ext ?_ ?_
  · simpa only [Prod.fst_add,Prod.fst_zero,Prod.fst_sum,Prod.smul_mk,aug,tail,lead,smul_zero,add_zero]
      using D.firstH Y p
  simpa only [Prod.snd_add,Prod.snd_zero,Prod.snd_sum,Prod.smul_mk,aug,tail,lead,smul_eq_mul,mul_one]
    using D.extraH Y p

theorem graphK (Y : Rows K) (p : Bool) :
    (∑ i, D.d Y i • pick p (D.k i) • D.aug i) + D.n Y • pick p D.k₂ • D.tail +
      D.m Y • pick p D.k₁ • lead = 0 := by
  refine Prod.ext ?_ ?_
  · simpa only [Prod.fst_add,Prod.fst_zero,Prod.fst_sum,Prod.smul_mk,aug,tail,lead,smul_zero,add_zero]
      using D.firstK Y p
  simpa only [Prod.snd_add,Prod.snd_zero,Prod.snd_sum,Prod.smul_mk,aug,tail,lead,smul_eq_mul,mul_one]
    using D.extraK Y p

abbrev inside := (D.sub D.rangeSetᶜ).ker
abbrev outReading := D.inside.map (LinearMap.snd K _ _)
abbrev observed := span K (D.c '' D.rangeSet)
abbrev observedPlus := span K (D.aug '' D.rangeSet)

theorem cls (Y : Rows K) (hY : Y ∈ D.inside) (t : I → K) (z : I → E) :
    (∑ i, D.d Y i • t i • z i) ∈ span K (z '' D.rangeSet) := by
  refine sum_mem fun i _ => ?_
  by_cases hi : i ∈ D.rangeSet
  · exact smul_mem _ _ (smul_mem _ _ (subset_span (Set.mem_image_of_mem z hi)))
  rw [(D.sub_zero _ _).mp hY i hi,zero_smul]
  exact zero_mem _

theorem cover : D.outReading ≤ D.observed ⊔ K ∙ D.b := by
  rintro _ ⟨Y,hY,rfl⟩
  change pick true Y ∈ _
  rw [← D.firstH]
  exact add_mem (mem_sup_left (D.cls Y hY _ _))
    (mem_sup_right (smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _))))

theorem cost_le : finrank K D.observed ≤ finrank K D.observedPlus := by
  suffices hh : D.observed ≤ D.observedPlus.map (LinearMap.fst K _ _) from
    (finrank_mono hh).trans (Submodule.finrank_map_le _ _)
  refine span_le.mpr ?_
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨_,subset_span (Set.mem_image_of_mem D.aug hi),rfl⟩

end Data

namespace Data.Plain

variable {D : Data K I} (H : D.Plain)
include H

theorem first :
    finrank K D.outReading = finrank K D.observedPlus + 1 ∧
      Function.Surjective (D.sub D.rangeSetᶜ) := by
  refine D.tight _ (LinearMap.snd K _ _) LinearMap.snd_surjective ?_
    D.aug (fun i => (D.k i).2) (fun _ => Iff.rfl) ?_ ?_
  · intro Y hY
    change pick true Y = 0
    rw [← D.secondK]
    have he : ∑ i, D.d Y i • pick true (D.k i) • D.g i = 0 := by
      refine sum_eq_zero fun i _ => ?_
      by_cases hi : (D.k i).2 = 0
      · rw [pick1,hi,zero_smul,smul_zero]
      rw [(D.sub_zero _ _).mp hY i hi,zero_smul]
    rw [he,pick1,pick1,H.1,H.2]
    simp
  · intro Y
    simpa [H.1,H.2] using D.graphK Y true
  exact (finrank_mono D.cover).trans ((dim_join _ _).trans (Nat.add_le_add D.cost_le (one _ _)))

theorem beta : D.b ∉ D.observed := by
  intro hb
  have he := D.cover.trans (sup_le le_rfl ((span_singleton_le_iff_mem _ _).mpr hb))
  have := finrank_mono he
  have := H.first.1
  have := D.cost_le
  omega

theorem sees : ∃ Y ∈ D.inside, D.n Y ≠ 0 ∧ D.h₂.2 ≠ 0 := by
  by_contra! h
  have hc : D.outReading ≤ D.observed := by
    rintro _ ⟨Y,hY,rfl⟩
    change pick true Y ∈ _
    rw [← D.firstH]
    have he : D.n Y • pick true D.h₂ • D.b = 0 := by
      by_cases hn : D.n Y = 0
      · rw [hn,zero_smul]
      rw [pick1,h Y hY hn,zero_smul,smul_zero]
    rw [he,add_zero]
    exact D.cls Y hY _ _
  have := finrank_mono hc
  have := H.first.1
  have := D.cost_le
  omega

theorem lost : D.k₂ = 0 := by
  obtain ⟨Y,hY,hN,_⟩ := H.sees
  refine Prod.ext ?_ H.2
  change D.k₂.1 = 0
  by_contra hk
  apply H.beta
  apply (D.observed.smul_mem_iff hk).mp
  apply (D.observed.smul_mem_iff hN).mp
  rw [← pick0,eq_neg_of_add_eq_zero_right (D.firstK Y false)]
  exact neg_mem (D.cls Y hY _ _)

theorem no_extra : (D.observedPlus.map (LinearMap.fst K _ _)) = D.observed ∧
    finrank K D.observedPlus = finrank K D.observed := by
  have he : (D.observedPlus.map (LinearMap.fst K _ _)) = D.observed := by
    rw [observedPlus,map_span,Set.image_image]
    rfl
  have := D.cover
  have := finrank_mono this
  have := dim_join D.observed (K ∙ D.b)
  have := one K D.b
  have := D.cost_le
  have := H.first.1
  exact ⟨he,by omega⟩

theorem no_tail (h : D.k₁.1 ≠ 0) {Y : Rows K} (hY : Y ∈ D.inside) :
    D.m Y = 0 := by
  let L : Aug K →ₗ[K] V K := LinearMap.fst K _ _
  have hh := D.graphK Y false
  rw [H.lost,pick0,Prod.fst_zero,zero_smul,smul_zero,add_zero] at hh
  have hm : D.m Y • pick false D.k₁ • lead ∈ D.observedPlus ⊓ L.ker := by
    refine ⟨?_,?_⟩
    · rw [eq_neg_of_add_eq_zero_right hh]
      exact neg_mem (D.cls Y hY _ _)
    apply LinearMap.mem_ker.mpr
    simp [lead,L]
  have hi := dim_map L D.observedPlus
  rw [show D.observedPlus.map L = D.observed from H.no_extra.1] at hi
  have := H.no_extra.2
  rw [Submodule.finrank_eq_zero.mp (show finrank K (D.observedPlus ⊓ L.ker : Submodule K (Aug K)) = 0
    by omega),Submodule.mem_bot] at hm
  have he := congrArg Prod.snd hm
  simpa [lead,h] using he

theorem physical (h : D.k₁.1 ≠ 0) :
    D.a = 0 ∧ ∀ i ∈ D.rangeSet, D.q i = 0 := by
  let L : V K →ₗ[K] Aug K := LinearMap.inl K _ _
  have hL : Function.Injective L := fun x y h => congrArg Prod.fst h
  have hh : D.outReading.map L ≤ D.observedPlus ⊔ K ∙ D.tail := by
    rintro _ ⟨_,⟨Y,hY,rfl⟩,rfl⟩
    change (pick true Y,(0:K)) ∈ _
    rw [← D.graphH,H.no_tail h hY,zero_smul,add_zero]
    exact add_mem (mem_sup_left (D.cls Y hY _ _))
      (mem_sup_right (smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _))))
  have he := (Submodule.eq_of_le_of_finrank_le hh
    (by rw [dim_inj _ _ hL,H.first.1]
        exact (dim_join _ _).trans (Nat.add_le_add (le_refl _) (one _ _)))).ge
  obtain ⟨x,_,hx⟩ := he (mem_sup_right (mem_span_singleton_self D.tail))
  refine ⟨(congrArg Prod.snd hx).symm,fun i hi => ?_⟩
  obtain ⟨y,_,hy⟩ := he (mem_sup_left (subset_span (Set.mem_image_of_mem D.aug hi)))
  exact (congrArg Prod.snd hy).symm

theorem vanish : D.k₁ = 0 := by
  refine Prod.ext ?_ H.1
  change D.k₁.1 = 0
  by_contra hk
  obtain ⟨i,hi⟩ := D.flag
  obtain ⟨ha,hq⟩ := H.physical hk
  have hn : i ∈ D.rangeSetᶜ := fun h => hi (hq i h)
  obtain ⟨Y,hY⟩ := H.first.2 (Pi.single (⟨i,hn⟩ : ↥(D.rangeSetᶜ)) (1:K))
  have he (f : I → K) : ∑ j, D.d Y j * (f j * D.q j) = f i * D.q i := by
    rw [sum_eq_single i]
    · have h := (congrFun hY ⟨i,hn⟩).trans (Pi.single_eq_same _ _)
      rw [show D.d Y i = 1 from h,one_mul]
    · intro j _ hji
      by_cases hj : j ∈ D.rangeSet
      · rw [hq j hj,mul_zero,mul_zero]
      have h := (congrFun hY ⟨j,hj⟩).trans
        (Pi.single_eq_of_ne (fun he => hji (congrArg Subtype.val he)) _)
      rw [show D.d Y j = 0 from h,zero_mul]
    simp
  have val (x y : K) (h : x * D.q i + D.m Y * y = 0) : x = (-D.m Y / D.q i) * y := by
    rw [div_mul_eq_mul_div,eq_div_iff hi,neg_mul]
    exact eq_neg_of_add_eq_zero_left h
  have hh (p : Bool) := D.extraH Y p
  have hg (p : Bool) := D.extraK Y p
  apply D.sep₁ i (-D.m Y / D.q i)
  · have H' (p : Bool) := val (pick p (D.h i)) (pick p D.h₁) (by
        have tt := hh p
        rw [he (fun j => pick p (D.h j)),ha,mul_zero,mul_zero,add_zero] at tt
        exact tt)
    exact Prod.ext (H' false) (H' true)
  have H' (p : Bool) := val (pick p (D.k i)) (pick p D.k₁) (by
      have tt := hg p
      rw [he (fun j => pick p (D.k j)),ha,mul_zero,mul_zero,add_zero] at tt
      exact tt)
  exact Prod.ext (H' false) (H' true)

theorem all_live : ∀ i, D.k i ≠ 0 := by
  let s : Set I := {i | D.k i ≠ 0}
  have hh : Function.Injective (D.sub s) := by
    refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun Y hY => ?_)
    rw [Submodule.mem_bot]
    have he (p : Bool) : pick p Y = 0 := by
      have hh := D.secondK Y p
      rw [H.vanish,H.lost] at hh
      have hz : ∀ v : V K, pick p ((0:K),(0:K)) • v = 0 := by
        intro v
        cases p <;> simp
      have hzero : ∀ v : V K, pick p ((0:K × K)) • v = 0 := hz
      rw [hzero,hzero,hzero,smul_zero,smul_zero,smul_zero,add_zero,add_zero,add_zero] at hh
      rw [← hh]
      refine sum_eq_zero fun i _ => ?_
      by_cases hi : D.k i = 0
      · rw [hi,hzero,smul_zero]
      rw [(D.sub_zero _ _).mp hY i hi,zero_smul]
    exact Prod.ext (he false) (he true)
  let f (i : I) := ((D.k i).1 • D.aug i, (D.k i).2 • D.aug i)
  have he : finrank K (D.sub s).range = 6 := by
    rw [LinearMap.finrank_range_of_inj hh,finrank_prod,dimV]
  have hc := D.sub_cap s f (fun i => if i ∈ s then 1 else 0)
    (fun i => by split <;> simp_all only [ne_eq,one_ne_zero,not_false_eq_true,
      not_true_eq_false]) (fun Y => by
        have h₀ (i : I) : (if i ∈ s then (1:K) else 0) • f i = f i := by
          split
          · rw [one_smul]
          next h => simp [f,show D.k i = 0 from not_ne_iff.mp h];rfl
        simp_rw [h₀]
        have hg (p : Bool) : ∑ i, D.d Y i • pick p (D.k i) • D.aug i = 0 := by
          have hg := D.graphK Y p
          cases p <;> simpa only [H.vanish,H.lost,pick0,pick1,Prod.fst_zero,
            Prod.snd_zero,zero_smul,smul_zero,add_zero] using hg
        refine Prod.ext ?_ ?_
        · simpa only [pick0,Prod.fst_sum,Prod.smul_mk,f,Prod.fst_zero] using hg false
        simpa only [pick1,Prod.snd_sum,Prod.smul_mk,f,Prod.snd_zero] using hg true)
  have hl : 2 ≤ finrank K (span K (f '' s)) := by
    by_contra! hsmall
    have hh : ∃ i, (D.k i).1 ≠ 0 := by
      by_contra! hn
      have hh := D.secondK (D.b,0) false
      exact D.beta (by simpa [hn,H.vanish,H.lost] using hh.symm)
    obtain ⟨i,hi⟩ := hh
    have hi' : i ∈ s := fun h => hi (congrArg Prod.fst h)
    have hne (j : I) : D.aug j ≠ 0 := fun h => (D.present j).elim
      (fun h' => h' (congrArg Prod.fst h)) (fun h' => h' (congrArg Prod.snd h))
    have hfn : f i ≠ 0 := fun h => smul_ne_zero hi (hne i) (congrArg Prod.fst h)
    have hprop (j : I) : (D.k i).1 * (D.k j).2 = (D.k i).2 * (D.k j).1 := by
      by_cases hj : D.k j = 0
      · simp [hj]
      obtain ⟨a,ha⟩ := mem_span_singleton.mp
        (line_of_mem (Nat.le_of_lt_succ hsmall) (subset_span (Set.mem_image_of_mem f hi')) hfn
          (subset_span (Set.mem_image_of_mem f (show j ∈ s from hj))))
      have h₁ := congrArg Prod.fst ha
      have h₂ := congrArg Prod.snd ha
      simp only [f,Prod.smul_mk] at h₁ h₂
      apply sub_eq_zero.mp
      apply (smul_eq_zero.mp ?_).resolve_right (hne j)
      linear_combination (norm := module) (D.k i).2 • h₁ - (D.k i).1 • h₂
    have hh (p : Bool) := D.secondK (0,D.b) p
    have h₁ := hh false
    have h₂ := hh true
    simp only [pick0,pick1,H.lost,H.vanish,Prod.fst_zero,Prod.snd_zero,zero_smul,
      smul_zero,add_zero] at h₁ h₂
    have hz : (D.k i).1 • D.b = 0 := by
      calc
        _ = (D.k i).2 • (∑ j, D.d (0,D.b) j • (D.k j).1 • D.g j) := by
          erw [← h₂]
          rw [Finset.smul_sum,Finset.smul_sum]
          exact sum_congr rfl fun j _ => by
            rw [smul_comm (D.k i).1,smul_comm (D.k i).2,smul_smul (D.k i).1,hprop,
              smul_smul (D.k i).2]
            rw [h₂]
        _ = 0 := by rw [h₁,smul_zero]
    exact smul_ne_zero hi D.beta hz
  have hn := ncard_parts s
  have := D.card
  intro i
  by_contra h
  have hh : 0 < sᶜ.ncard := (Set.ncard_pos).mpr ⟨i,fun hi => hi h⟩
  omega

theorem plainK (p : Bool) (Y : Rows K) :
    (∑ i, D.d Y i • pick p (D.k i) • D.g i) = pick p Y ∧
    (∑ i, D.d Y i • pick p (D.k i) • D.aug i) = 0 := by
  constructor
  · have hh := D.secondK Y p
    cases p <;> simpa [H.lost,H.vanish] using hh
  have hh := D.graphK Y p
  cases p <;> simpa [H.lost,H.vanish] using hh

theorem onto (x y : K) (hn : x ≠ 0 ∨ y ≠ 0) (t : I → K)
    (ht : ∀ i, t i = x*(D.k i).1 + y*(D.k i).2)
    (s : Set I) (hs : ∀ i, i ∈ s ↔ t i ≠ 0) :
    Function.Surjective (D.sub sᶜ) := by
  let f : Rows K →ₗ[K] V K :=
    x • LinearMap.fst K _ _ + y • LinearMap.snd K _ _
  have hf : Function.Surjective f := by
    intro z
    rcases hn with h|h
    · exact ⟨(x⁻¹ • z,0),by simp [f,smul_inv_smul₀ h]⟩
    exact ⟨(0,y⁻¹ • z),by simp [f,smul_inv_smul₀ h]⟩
  have he (A : Type) [AddCommGroup A] [Module K A] (g : I → A) (Y : Rows K) :
      ∑ i, D.d Y i • t i • g i =
      x • (∑ i, D.d Y i • pick false (D.k i) • g i) +
      y • (∑ i, D.d Y i • pick true (D.k i) • g i) := by
    simp only [Finset.smul_sum,← sum_add_distrib,pick0,pick1]
    exact sum_congr rfl fun i _ => by rw [ht];module
  refine (D.tight s f hf ?_ D.aug t hs ?_ ?_).2
  · intro Y hY
    have hh := he _ D.g Y
    rw [(H.plainK false Y).1,(H.plainK true Y).1] at hh
    rw [LinearMap.mem_ker,show f Y = _ from hh.symm]
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : t i = 0
    · rw [hi,zero_smul,smul_zero]
    rw [(D.sub_zero _ _).mp hY i ((hs i).mpr hi),zero_smul]
  · intro Y
    rw [he,(H.plainK false Y).2,(H.plainK true Y).2,smul_zero,smul_zero,add_zero]
  let R := (span K (D.aug '' s)).map (LinearMap.fst K _ _)
  have hl : (D.sub sᶜ).ker.map f ≤ R ⊔ K ∙ D.b := by
    rintro _ ⟨Y,hY,rfl⟩
    have h (p : Bool) : pick p Y ∈ R ⊔ K ∙ D.b := by
      rw [← D.firstH]
      refine add_mem (mem_sup_left (sum_mem ?_)) (mem_sup_right (smul_mem _ _
        (smul_mem _ _ (mem_span_singleton_self _))))
      intro i _
      by_cases hi : i ∈ s
      · exact smul_mem _ _ (smul_mem _ _ ⟨_,subset_span (Set.mem_image_of_mem D.aug hi),rfl⟩)
      rw [(D.sub_zero _ _).mp hY i hi,zero_smul]
      exact zero_mem _
    exact add_mem (smul_mem _ x (h false)) (smul_mem _ y (h true))
  exact (finrank_mono hl).trans ((dim_join _ _).trans
    (Nat.add_le_add (Submodule.finrank_map_le _ _) (one _ _)))

theorem reach_all {s : Set I} (h : Function.Surjective (D.sub sᶜ)) :
    ∀ j, D.aug j ∈ span K (D.aug '' s) := by
  intro j
  by_cases hj : j ∈ s
  · exact subset_span (Set.mem_image_of_mem _ hj)
  have he : ∃ p, pick p (D.k j) ≠ 0 := by
    by_contra! h
    exact H.all_live j (Prod.ext (h false) (h true))
  obtain ⟨p,hp⟩ := he
  obtain ⟨Y,hY⟩ := h (Pi.single (⟨j,hj⟩ : ↥(sᶜ)) (1:K))
  have hz : D.d Y j = 1 := (congrFun hY ⟨j,hj⟩).trans (Pi.single_eq_same _ _)
  have hh := (H.plainK p Y).2
  rw [← add_sum_erase _ _ (mem_univ j),hz,one_smul] at hh
  apply ((span K (D.aug '' s)).smul_mem_iff hp).mp
  rw [eq_neg_of_add_eq_zero_left hh]
  refine neg_mem (sum_mem ?_)
  intro i hi
  by_cases ht : i ∈ s
  · exact smul_mem _ _ (smul_mem _ _ (subset_span (Set.mem_image_of_mem _ ht)))
  have hz : D.d Y i = 0 := (congrFun hY ⟨i,ht⟩).trans
    (Pi.single_eq_of_ne (fun he => (mem_erase.mp hi).1 (congrArg Subtype.val he)) _)
  rw [hz,zero_smul]
  exact zero_mem _

theorem impossible : False := by
  obtain ⟨i,hi⟩ := D.flag
  let t (j : I) := (D.k i).2 * (D.k j).1 + (-(D.k i).1) * (D.k j).2
  let s := {j | t j ≠ 0}
  have hn : (D.k i).2 ≠ 0 ∨ -(D.k i).1 ≠ 0 := by
    by_contra! h
    exact H.all_live i (Prod.ext (neg_eq_zero.mp h.2) h.1)
  have ht := H.onto _ _ hn t (fun _ => rfl) s (fun _ => Iff.rfl)
  let A := span K (D.aug '' s)
  have ha : 2 ≤ finrank K A := by
    suffices he : (⊤ : Lines K) ≤ A.map (LinearMap.fst K _ _) ⊔ K ∙ D.b by
      exact Nat.le_of_add_le_add_right ((finrank_mono he).trans' (by rw [finrank_top,dimV]) |>.trans ((dim_join _ _).trans
        (Nat.add_le_add (Submodule.finrank_map_le _ _) (one _ _))))
    intro x _
    rw [show x = _ from (D.firstH (x,0) false).symm]
    refine add_mem (mem_sup_left (sum_mem ?_)) (mem_sup_right (smul_mem _ _
      (smul_mem _ _ (mem_span_singleton_self _))))
    exact fun j _ => smul_mem _ _ (smul_mem _ _ ⟨_,H.reach_all ht j,rfl⟩)
  have he (Y : Rows K) : ∑ j, D.d Y j • t j • D.aug j = 0 := by
    have hg : ∑ j, D.d Y j • t j • D.aug j =
        (D.k i).2 • (∑ j, D.d Y j • pick false (D.k j) • D.aug j) +
        (-(D.k i).1) • (∑ j, D.d Y j • pick true (D.k j) • D.aug j) := by
      rw [Finset.smul_sum,Finset.smul_sum,← sum_add_distrib]
      simp only [pick0,pick1]
      exact sum_congr rfl fun j _ => by unfold t;module
    rw [hg,(H.plainK _ _).2,(H.plainK _ _).2]
    simp
  obtain ⟨L,hL⟩ := D.descend (fun j => t j • D.aug j) he
  have hL' : A ≤ L.range := by
    refine span_le.mpr ?_
    rintro _ ⟨j,hj,rfl⟩
    exact (L.range.smul_mem_iff (show t j ≠ 0 from hj)).mp ⟨_,(hL j).symm⟩
  have hh := ha.trans (finrank_mono hL')
  have hk := L.finrank_range_add_finrank_ker
  rw [D.plane] at hk
  have hz : D.point i = 0 := LinearMap.ker_eq_bot.mp
    (Submodule.finrank_eq_zero.mp (show finrank K L.ker = 0 by omega))
      (by rw [← hL,show t i = 0 by unfold t;ring,zero_smul,map_zero])
  obtain ⟨Y,hY⟩ := D.at_point hz
  have hv (p : Bool) : pick p (D.k i) = 0 := by
    have hh := (H.plainK p Y).2
    rw [sum_eq_single i] at hh
    · rw [hY,Pi.single_eq_same,one_smul] at hh
      exact (smul_eq_zero.mp hh).resolve_right (fun h => hi (congrArg Prod.snd h))
    · intro j _ hji
      rw [hY,Pi.single_eq_of_ne hji,zero_smul]
    simp
  exact H.all_live i (Prod.ext (hv false) (hv true))

end Data.Plain

/-- Coordinate equations of a twelve-term collected square with two
marked doubles, when their L row evaluations are independent.
The other eight positions are indexed by I. -/
structure Chart (K I E : Type) [Field K] [AddCommGroup E] [Module K E] [Fintype I] where
  card : Fintype.card I = 8
  plane : finrank K E = 2
  r : I → K
  s : I → K
  k : I → K
  l : I → K
  c : I → V K
  g : I → V K
  q : I → K
  m : I → K
  w : I → E
  f : V K
  h : V K
  b : V K
  p : V K
  a : K
  U : E →ₗ[K] V K
  T : E →ₗ[K] V K
  Uq : E →ₗ[K] K
  Tq : E →ₗ[K] K
  B : E →ₗ[K] V K
  D : E →ₗ[K] V K
  Dq : E →ₗ[K] K
  X : E →ₗ[K] V K
  η : K
  ξ : K
  δ : K
  Y : E →ₗ[K] V K
  full : ∀ x y z, (x,y,z) ∈
    span K (Set.range fun i => (r i • c i, s i • c i, w i))
  left : ∀ i, r i • g i + η • s i • c i = U (w i)
  right : ∀ i, s i • g i + ξ • r i • c i + δ • s i • c i = T (w i)
  left_q : ∀ i, r i * q i = Uq (w i)
  right_q : ∀ i, s i * q i = Tq (w i)
  first : ∀ i, k i • c i = B (w i)
  second : ∀ i, l i • c i = D (w i) + m i • b
  second_q : ∀ i, l i * q i = Dq (w i) + m i * a
  reach : ∀ i, r i • c i - k i • g i - X (w i) ∈ K ∙ f
  reach' : ∀ i, s i • c i - l i • g i - Y (w i) + m i • p ∈ K ∙ h
  present : ∀ i, c i ≠ 0 ∨ q i ≠ 0
  marked : ∀ i, r i = 0 → s i = 0 → k i ≠ 0 ∧ l i ≠ 0
  safe : ∀ t : I → K, (∑ i, t i • w i) = 0 →
    (∑ i, t i • r i • c i) ∈ K ∙ b → (∑ i, t i • s i • c i) ∈ K ∙ b →
    (a = 0 ∨ ((∑ i, t i * (k i * q i)) = 0 ∧ (∑ i, t i * (l i * q i)) = 0 ∧
      (∑ i, t i • k i • g i) = ∑ i, t i • r i • c i ∧
      (∑ i, t i • l i • g i) = ∑ i, t i • s i • c i)) →
    t ≠ 0 → ∃ i j, t i ≠ 0 ∧ q j ≠ 0 ∧
      ∃ z : K, z ≠ 0 ∧ r j = z * r i ∧ s j = z * s i ∧ k j = z * k i ∧ l j = z * l i
  apart : Apart K f h
  pure : f ∉ K ∙ b
  beta : b ≠ 0
  flag : ∃ i, q i ≠ 0

section

variable (C : Chart K I E)

theorem Chart.lift {P : V K → V K → E → Prop}
    (hi : ∀ i, P (C.r i • C.c i) (C.s i • C.c i) (C.w i))
    (h0 : P 0 0 0)
    (ha : ∀ x y w x' y' w', P x y w → P x' y' w' → P (x+x') (y+y') (w+w'))
    (hs : ∀ (c : K) x y w, P x y w → P (c • x) (c • y) (c • w))
    (x y : V K) : P x y 0 := by
  refine Submodule.span_induction (p := fun v _ => P v.1 v.2.1 v.2.2)
    (fun z hz => ?_) h0 (fun _ _ _ _ => ha _ _ _ _ _ _)
    (fun c _ _ => hs c _ _ _) (C.full x y 0)
  obtain ⟨i,rfl⟩ := hz
  exact hi i

theorem Chart.out {A : Type} [AddCommGroup A] [Module K A]
    (F : V K × V K →ₗ[K] A) (L : E →ₗ[K] A) (M : Submodule K A)
    (h : ∀ i, F (C.r i • C.c i,C.s i • C.c i) - L (C.w i) ∈ M)
    (x y : V K) : F (x,y) ∈ M := by
  have hh := C.lift (P := fun x y w => F (x,y) - L w ∈ M) h
    (by change F 0 - _ ∈ _; simp)
    (by
      intro x y w x' y' w' h h'
      rw [← Prod.mk_add_mk,map_add,map_add,add_sub_add_comm]
      exact add_mem h h')
    (by
      intro a x y w h
      rw [show (a • x,a • y) = a • (x,y) from rfl,map_smul,map_smul,← smul_sub]
      exact smul_mem _ _ h) x y
  simpa using hh

theorem Chart.axis (L : E →ₗ[K] V K) (M : Lines K)
    (h : ∀ i, C.r i • C.c i - L (C.w i) ∈ M) : 3 ≤ finrank K M := by
  have he : (⊤ : Lines K) ≤ M := fun x _ =>
    C.out (LinearMap.fst K _ _) L M h x 0
  have := finrank_mono he
  rwa [finrank_top,dimV] at this

theorem Chart.both (L : E →ₗ[K] V K × V K) (M : Submodule K (V K × V K))
    (h : ∀ i, (C.r i • C.c i,C.s i • C.c i) - L (C.w i) ∈ M) :
    6 ≤ finrank K M := by
  have he : (⊤ : Submodule K (V K × V K)) ≤ M := fun x _ =>
    C.out LinearMap.id L M h x.1 x.2
  have := finrank_mono he
  rwa [finrank_top,finrank_prod,dimV] at this

end

namespace Data

variable (D : Data K I)

def shifted (i : I) := D.g i + D.h₁.1 • D.c i

def special := D.g₂ + D.h₁.1 • D.b

theorem shift (Y : Rows K) (f : I → K) :
    (∑ i, D.d Y i • f i • D.shifted i) =
    (∑ i, D.d Y i • f i • D.g i) + D.h₁.1 • (∑ i, D.d Y i • f i • D.c i) := by
  rw [Finset.smul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold shifted;module

theorem coordinates_full (H : D.Axes) (x y : V K) (z : D.residue) :
    (x,y,z) ∈ span K (Set.range fun i =>
      (D.row false i • D.c i,D.row true i • D.c i,D.point i)) := by
  let S := span K (Set.range fun i => (D.row false i • D.c i,D.row true i • D.c i,D.point i))
  have hl (x y : V K) : (x,y,(0 : D.residue)) ∈ S :=
    D.linear_full _ _ (fun Y => D.row_c H Y false) (fun Y => D.row_c H Y true) x y
  have ht (i : I) : ((0:V K),(0:V K),D.point i) ∈ S := by
    have hh := sub_mem (show (_,_,D.point i) ∈ S from subset_span (Set.mem_range_self i))
      (hl (D.row false i • D.c i) (D.row true i • D.c i))
    simpa [Prod.mk_sub_mk] using hh
  obtain ⟨f,rfl⟩ := D.d.range.mkQ_surjective z
  have he : ∑ i, f i • D.point i = D.d.range.mkQ f := by
    unfold point
    simp_rw [← map_smul]
    rw [← map_sum]
    congr 1
    ext j
    rw [Finset.sum_apply,sum_eq_single j]
    · simp
    · intro i _ hij
      rw [Pi.smul_apply,Pi.single_eq_of_ne (Ne.symm hij),smul_zero]
    simp
  have hm : ∑ i, f i • ((0:V K),(0:V K),D.point i) ∈ S := sum_mem fun i _ => smul_mem _ _ (ht i)
  have hh := add_mem (hl x y) hm
  convert hh using 1
  ext <;> simp [Prod.fst_sum,Prod.snd_sum,he]

theorem read_all {t : I → K} (h : ∑ i, t i • D.point i = 0) : ∃ Y, D.d Y = t := by
  change t ∈ D.d.range
  apply (Submodule.Quotient.mk_eq_zero _).mp
  have he : ∑ i, t i • (Pi.single i (1:K) : I → K) = t := by
    ext j
    rw [Finset.sum_apply,sum_eq_single j]
    · simp
    · intro i _ hij
      rw [Pi.smul_apply,Pi.single_eq_of_ne (Ne.symm hij),smul_zero]
    simp
  unfold point at h
  simp_rw [← map_smul] at h
  rwa [← map_sum,he] at h

theorem pos_marked (H : D.Axes) (i : I) (hr : D.row false i = 0) (hs : D.row true i = 0) :
    (D.k i).1 ≠ 0 ∧ (D.k i).2 ≠ 0 := by
  simp only [row,pick0,pick1] at hr hs
  constructor
  · intro hk
    refine D.sep₂ i (D.k i).2 ?_ ?_
    · ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> rw [hk] at hr hs <;> grind
    rw [H.2];ext <;> simp [hk]
  intro hl
  refine D.sep₁ i (D.k i).1 ?_ ?_
  · ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> rw [hl] at hr hs <;> grind
  rw [H.1];ext <;> simp [hl]

theorem pos_safe (H : D.Axes) (t : I → K) (hw : ∑ i, t i • D.point i = 0)
    (hr : (∑ i, t i • D.row false i • D.c i) ∈ K ∙ D.b)
    (hs : (∑ i, t i • D.row true i • D.c i) ∈ K ∙ D.b)
    (hh : D.a = 0 ∨
      (∑ i, t i * ((D.k i).1 * D.q i)) = 0 ∧ (∑ i, t i * ((D.k i).2 * D.q i)) = 0 ∧
      (∑ i, t i • (D.k i).1 • D.shifted i) = ∑ i, t i • D.row false i • D.c i ∧
      (∑ i, t i • (D.k i).2 • D.shifted i) = ∑ i, t i • D.row true i • D.c i)
    (ht : t ≠ 0) :
    ∃ i j, t i ≠ 0 ∧ D.q j ≠ 0 ∧ ∃ z : K, z ≠ 0 ∧
      D.row false j = z * D.row false i ∧ D.row true j = z * D.row true i ∧
      (D.k j).1 = z * (D.k i).1 ∧ (D.k j).2 = z * (D.k i).2 := by
  obtain ⟨Y,rfl⟩ := D.read_all hw
  rw [D.row_c H] at hr hs
  have he : D.a = 0 ∨ D.m Y = 0 ∧ D.n Y = 0 ∧ D.u Y = 0 ∧ D.v Y = 0 := by
    by_cases ha : D.a = 0
    · exact Or.inl ha
    obtain ⟨hx,hy,hg,hg'⟩ := hh.resolve_left ha
    have hm := D.extraK Y false
    have hn := D.extraK Y true
    simp only [H.1,H.2,pick0,pick1,hx,hy,zero_mul,one_mul,mul_zero,
      mul_one,zero_add,add_zero] at hm hn
    have hz := (mul_eq_zero.mp hn).resolve_right ha
    have hu := D.secondK Y false
    have hv := D.secondK Y true
    have hc := D.firstK Y false
    have hc' := D.firstK Y true
    simp only [H.1,H.2,pick0,pick1,hz,zero_smul,one_smul,smul_zero,add_zero] at hu hv hc hc'
    rw [D.shift,D.row_c H,hc,smul_zero,add_zero,pick0] at hg
    rw [D.shift,D.row_c H,hc',smul_zero,add_zero,pick1] at hg'
    rw [hg,add_eq_left] at hu
    rw [hg',add_eq_left] at hv
    exact Or.inr ⟨hm,hz,(smul_eq_zero.mp hu).resolve_right D.apart.1,
      (smul_eq_zero.mp hv).resolve_right D.apart.symm.1⟩
  obtain ⟨i,j,hi,hj,z,hz,hH,hK⟩ :=
    D.guard Y (fun h => ht (by rw [h,map_zero])) hr hs he
  refine ⟨i,j,hi,hj,z,hz,?_,?_,congrArg Prod.fst hK,congrArg Prod.snd hK⟩ <;>
    simp only [row,hH,hK,Prod.smul_fst,Prod.smul_snd,pick0,pick1,smul_eq_mul] <;> ring

theorem scalar_out (t : I → K) (Y : Rows K) (x : V K) :
    ∑ i, D.d Y i • t i • x = (∑ i, D.d Y i * t i) • x := by
  simp only [smul_smul,sum_smul]

theorem realize (H : D.Axes) : Nonempty (Chart K I D.residue) := by
  obtain ⟨t,ht⟩ := D.extend D.n
  obtain ⟨u,hu⟩ := D.extend D.u
  obtain ⟨v,hv⟩ := D.extend D.v
  obtain ⟨U,hU⟩ := D.descend (fun i =>
      D.row false i • D.shifted i + D.h₂.1 • D.row true i • D.c i) (by
    intro Y
    simp_rw [smul_add,smul_comm (D.d Y _) D.h₂.1]
    rw [sum_add_distrib,← Finset.smul_sum,D.shift,D.row_g H,D.row_c H,D.row_c H]
    simp only [pick0,pick1]
    module)
  obtain ⟨T,hT⟩ := D.descend (fun i => D.row true i • D.shifted i +
      D.h₁.2 • D.row false i • D.c i + (D.h₂.2 - D.h₁.1) • D.row true i • D.c i) (by
    intro Y
    simp_rw [smul_add,smul_comm (D.d Y _) D.h₁.2,smul_comm (D.d Y _) (D.h₂.2 - D.h₁.1)]
    rw [sum_add_distrib,sum_add_distrib,← Finset.smul_sum,← Finset.smul_sum,
      D.shift,D.row_g H,D.row_c H,D.row_c H]
    simp only [pick0,pick1]
    module)
  obtain ⟨Uq,hUq⟩ := D.descend (fun i => D.row false i * D.q i) fun Y => D.row_q H Y false
  obtain ⟨Tq,hTq⟩ := D.descend (fun i => D.row true i * D.q i) fun Y => D.row_q H Y true
  obtain ⟨B,hB⟩ := D.descend (fun i => (D.k i).1 • D.c i) (by
    intro Y
    simpa [H.2] using D.firstK Y false)
  obtain ⟨A,hA⟩ := D.descend (fun i => (D.k i).2 • D.c i + t i • D.b) (by
    intro Y
    simp_rw [smul_add]
    rw [sum_add_distrib,D.scalar_out,ht]
    simpa [H.2] using D.firstK Y true)
  obtain ⟨Aq,hAq⟩ := D.descend (fun i => (D.k i).2 * D.q i + t i * D.a) (by
    intro Y
    simp_rw [smul_eq_mul,mul_add,← mul_assoc (D.d Y _) (t _) D.a]
    rw [sum_add_distrib,← Finset.sum_mul,ht]
    simpa [H.1,H.2] using D.extraK Y true)
  obtain ⟨X,hX⟩ := D.descend (fun i =>
      D.row false i • D.c i - (D.k i).1 • D.shifted i - u i • D.f₁) (by
    intro Y
    simp_rw [smul_sub]
    rw [sum_sub_distrib,sum_sub_distrib,D.scalar_out,hu,D.shift,D.row_c H,pick0]
    have hx := D.secondK Y false
    have hc := D.firstK Y false
    simp only [H.1,H.2,pick0,zero_smul,one_smul,smul_zero,add_zero] at hx hc
    rw [hc,smul_zero,add_zero]
    linear_combination (norm := module) -hx)
  obtain ⟨Y,hY⟩ := D.descend (fun i =>
      D.row true i • D.c i - (D.k i).2 • D.shifted i - t i • D.special - v i • D.f₂) (by
    intro Y
    simp_rw [smul_sub]
    rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,D.scalar_out,ht,D.scalar_out,
      hv,D.shift,D.row_c H,pick1]
    have hx := D.secondK Y true
    have hc := D.firstK Y true
    simp only [H.1,H.2,pick1,zero_smul,one_smul,smul_zero,add_zero] at hx hc
    unfold special
    linear_combination (norm := module) -hx - D.h₁.1 • hc)
  refine ⟨{
    card := D.card
    plane := D.plane
    r := D.row false
    s := D.row true
    k := fun i => (D.k i).1
    l := fun i => (D.k i).2
    c := D.c
    g := D.shifted
    q := D.q
    m := fun i => -t i
    w := D.point
    f := D.f₁
    h := D.f₂
    b := D.b
    p := D.special
    a := D.a
    U := U
    T := T
    Uq := Uq
    Tq := Tq
    B := B
    D := A
    Dq := Aq
    X := X
    η := D.h₂.1
    ξ := D.h₁.2
    δ := D.h₂.2 - D.h₁.1
    Y := Y
    full := D.coordinates_full H
    left := hU
    right := hT
    left_q := hUq
    right_q := hTq
    first := hB
    second := ?_
    second_q := ?_
    reach := ?_
    reach' := ?_
    present := D.present
    marked := D.pos_marked H
    safe := D.pos_safe H
    apart := D.apart
    pure := D.not_beta
    beta := D.beta
    flag := D.flag
  }⟩
  · intro i
    rw [← hA,neg_smul,add_neg_cancel_right]
  · intro i
    rw [← hAq,neg_mul,add_neg_cancel_right]
  · intro i
    rw [← hX,sub_sub_cancel]
    exact smul_mem _ _ (mem_span_singleton_self _)
  intro i
  rw [← hY,neg_smul]
  convert smul_mem (K ∙ D.f₂) (v i) (mem_span_singleton_self D.f₂) using 1
  module

end Data

namespace Chart

section

variable (C : Chart K I E) [FiniteDimensional K E]

theorem independent :
    LinearIndependent K fun i => (C.r i • C.c i,C.s i • C.c i,C.w i) := by
  refine linearIndependent_of_top_le_span_of_card_eq_finrank (fun _ _ => C.full _ _ _) ?_
  rw [C.card,finrank_prod,finrank_prod,dimV,C.plane]

theorem strong (hw : C.w i = 0) :
    C.c i ≠ 0 ∧ C.q i = 0 ∧ C.k i = 0 ∧ (C.r i ≠ 0 ∨ C.s i ≠ 0) := by
  have hn := C.independent.ne_zero i
  simp only [hw,ne_eq,Prod.mk_eq_zero,not_and] at hn
  have hr : C.r i ≠ 0 ∨ C.s i ≠ 0 := by
    by_contra! h
    exact hn (by rw [h.1,zero_smul]) (by rw [h.2,zero_smul]) trivial
  have hq : C.q i = 0 := by
    rcases hr with h|h
    · exact (mul_eq_zero.mp (by rw [C.left_q,hw,map_zero])).resolve_left h
    exact (mul_eq_zero.mp (by rw [C.right_q,hw,map_zero])).resolve_left h
  have hc := (C.present i).resolve_right (not_not.mpr hq)
  exact ⟨hc,hq,(smul_eq_zero.mp (by rw [C.first,hw,map_zero])).resolve_right hc,hr⟩

theorem free (hw : C.w i = 0) (hl : C.l i ≠ 0) :
    ∃ j, C.q j ≠ 0 ∧ C.k j = 0 ∧ C.l j ≠ 0 ∧ C.r j = 0 ∧ C.s j ≠ 0 := by
  obtain ⟨hc,hq,hk,hr⟩ := C.strong hw
  have hd := C.second i
  rw [hw,map_zero,zero_add] at hd
  have hm := left_ne_zero_of_smul (hd ▸ smul_ne_zero hl hc : C.m i • C.b ≠ 0)
  have he := C.second_q i
  rw [hw,map_zero,hq,mul_zero,zero_add] at he
  have ha := (mul_eq_zero.mp he.symm).resolve_left hm
  have hb : C.c i ∈ K ∙ C.b := ((K ∙ C.b).smul_mem_iff hl).mp
    (mem_span_singleton.mpr ⟨_,hd.symm⟩)
  have hr' : C.r i = 0 := by
    by_contra hr
    have hh := C.reach i
    rw [hw,hk,map_zero,zero_smul,sub_zero,sub_zero] at hh
    exact C.pure ((span_singleton_le_iff_mem _ _).mpr hb
      (other_eq hc (((K ∙ C.f).smul_mem_iff hr).mp hh)))
  have hs := hr.resolve_left (not_not.mpr hr')
  let t : I → K := Pi.single i 1
  have ht : t ≠ 0 := fun h => one_ne_zero (show (1 : K) = 0 from
    by simpa [t] using congrFun h i)
  have hh (f : I → V K) : ∑ j, t j • f j = f i := Fintype.linearCombination_apply _ _ _ |>.symm.trans (Data.lin_single f i)
  obtain ⟨d,j,hi,hj,z,hz,hrj,hsj,hkj,hlj⟩ := C.safe t ((Fintype.linearCombination_apply _ _ _).symm.trans ((Data.lin_single C.w i).trans hw))
    (by rw [hh];exact smul_mem _ _ hb) (by rw [hh];exact smul_mem _ _ hb) (Or.inl ha) ht
  have hdi : d = i := by
    by_contra h
    exact hi (Pi.single_eq_of_ne h _)
  subst d
  exact ⟨j,hj,by rw [hkj,hk,mul_zero],hlj.symm ▸ mul_ne_zero hz hl,
    by rw [hrj,hr',mul_zero],hsj.symm ▸ mul_ne_zero hz hs⟩

end

section

variable (C : Chart K I E)

theorem transfer (A : Lines K) (P Q : Submodule K E)
    (hd : Disjoint P Q)
    (h : ∀ i, (C.w i ∈ P ∧ C.r i • C.c i - C.X (C.w i) ∈ A) ∨
      (C.w i ∈ Q ∧ C.r i • C.c i ∈ A)) :
    3 ≤ finrank K A := by
  obtain ⟨T,ht,ht'⟩ := projection hd
  refine C.axis (C.X.comp T) A fun i => ?_
  rw [LinearMap.comp_apply]
  rcases h i with ⟨hi,hi'⟩|⟨hi,hi'⟩
  · rwa [ht _ hi]
  rwa [ht' _ hi,map_zero,sub_zero]

theorem sweep (i : I) : ∃ d, C.k d ≠ 0 ∧ C.w d ∉ K ∙ C.w i := by
  by_contra! h
  by_cases hb : C.B (C.w i) = 0
  · have he := C.axis C.X (K ∙ C.f ⊔ K ∙ C.X (C.w i)) fun d => by
      by_cases hk : C.k d = 0
      · have ht := C.reach d
        rw [hk,zero_smul,sub_zero] at ht
        exact mem_sup_left ht
      obtain ⟨x,hx⟩ := mem_span_singleton.mp (h d hk)
      have hd : C.c d = 0 := (smul_eq_zero.mp
        (by rw [C.first,← hx,map_smul,hb,smul_zero])).resolve_left hk
      rw [hd,smul_zero,zero_sub,← hx,map_smul]
      exact neg_mem (mem_sup_right (smul_mem _ _ (mem_span_singleton_self _)))
    have := two (K := K) C.f (C.X (C.w i))
    omega
  have hd : Disjoint C.B.ker (K ∙ C.w i) := by
    refine Submodule.disjoint_def.mpr fun x hx hx' => ?_
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hx'
    rw [LinearMap.mem_ker,map_smul] at hx
    rw [(smul_eq_zero.mp hx).resolve_right hb,zero_smul]
  have he := C.transfer (K ∙ C.f ⊔ K ∙ C.c i) _ _ hd (fun d => by
    by_cases hk : C.k d = 0
    · have ht := C.reach d
      rw [hk,zero_smul,sub_zero] at ht
      exact Or.inl ⟨by rw [LinearMap.mem_ker,← C.first,hk,zero_smul],mem_sup_left ht⟩
    refine Or.inr ⟨h d hk,mem_sup_right (smul_mem _ _ ?_)⟩
    obtain ⟨x,hx⟩ := mem_span_singleton.mp (h d hk)
    apply ((K ∙ C.c i).smul_mem_iff hk).mp
    rw [C.first,← hx,map_smul,← C.first]
    exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _)))
  have := two (K := K) C.f (C.c i)
  omega

variable [FiniteDimensional K E]

theorem common : ∀ d, C.k d ≠ 0 ∨ C.l d ≠ 0 → C.c d ∈ C.B.range ⊔ K ∙ C.b := by
  have ht (d : I) (hk : C.k d ≠ 0) : C.c d ∈ C.B.range :=
    (C.B.range.smul_mem_iff hk).mp ⟨_,(C.first d).symm⟩
  let L := C.B.range ⊔ K ∙ C.b
  have hd (d : I) (hk : C.k d ≠ 0) : C.D (C.w d) ∈ L := by
    rw [eq_sub_of_add_eq (C.second d).symm]
    exact sub_mem (mem_sup_left (smul_mem _ _ (ht d hk)))
      (mem_sup_right (smul_mem _ _ (mem_span_singleton_self _)))
  obtain ⟨i,hi,hi'⟩ := sweep C (Classical.choice (Fintype.card_pos_iff.mp (by rw [C.card];decide)))
  obtain ⟨j,hj,hj'⟩ := sweep C i
  intro d h
  rcases h with hk|hl
  · exact mem_sup_left (ht d hk)
  apply (L.smul_mem_iff hl).mp
  rw [C.second]
  refine add_mem ?_ (mem_sup_right (smul_mem _ _ (mem_span_singleton_self _)))
  obtain ⟨x,y,hxy⟩ := coordinates (show Apart K (C.w i) (C.w j) from
    ⟨show C.w i ≠ 0 from fun e => hi' (e ▸ zero_mem _),hj'⟩) C.plane (C.w d)
  rw [hxy,map_add,map_smul,map_smul]
  exact add_mem (smul_mem _ _ (hd _ hi)) (smul_mem _ _ (hd _ hj))

theorem common_dim (hn : ¬ Function.Injective C.B) : finrank K (C.B.range ⊔ K ∙ C.b : Lines K) ≤ 2 := by
  have hn := LinearMap.ker_eq_bot.not.mpr hn
  have he := C.B.finrank_range_add_finrank_ker
  have := one K C.b
  have := dim_join C.B.range (K ∙ C.b)
  have := C.plane
  have : finrank K C.B.ker ≠ 0 := Submodule.finrank_eq_zero.not.mpr hn
  omega

end

section

variable (C : Chart K I E) [FiniteDimensional K E]

omit [FiniteDimensional K E] in
theorem wings {i : I} (hk : C.k i = 0) (hl : C.l i = 0) (hw : C.w i = 0) :
    C.r i • C.c i ∈ K ∙ C.f ∧ C.s i • C.c i ∈ K ∙ C.h := by
  have hh := C.second i
  rw [hl,hw,map_zero,zero_add,zero_smul] at hh
  have hm := (smul_eq_zero.mp hh.symm).resolve_right C.beta
  exact ⟨by simpa only [hk,hw,map_zero,zero_smul,sub_zero] using C.reach i,
    by simpa only [hl,hw,hm,map_zero,zero_smul,sub_zero,add_zero] using C.reach' i⟩

omit [FiniteDimensional K E] in
theorem diagonal (P : Lines K) (hp : finrank K P ≤ 2)
    (hc : ∀ i, C.k i ≠ 0 ∨ C.l i ≠ 0 → C.c i ∈ P)
    (hw : ∀ i, C.k i = 0 → C.l i = 0 → C.w i = 0) :
    C.f ∉ P ∧ C.h ∉ P ∧ C.η = 0 ∧ C.ξ = 0 := by
  have ha : ∃ i, C.r i • C.c i ∉ P := by
    by_contra! h
    have := C.axis 0 P (fun i => by simpa using h i)
    omega
  have hb : ∃ j, C.s j • C.c j ∉ P := by
    by_contra! h
    have he : (⊤ : Lines K) ≤ P := fun x _ =>
      C.out (LinearMap.snd K _ _) 0 P (fun i => by
        simpa using h i) 0 x
    have := finrank_mono he
    rw [finrank_top,dimV] at this
    omega
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  have hu : C.k i = 0 ∧ C.l i = 0 := by
    by_contra! h
    apply hi;apply smul_mem;apply hc
    exact or_iff_not_imp_left.mpr fun hh => h (not_not.mp hh)
  have hv : C.k j = 0 ∧ C.l j = 0 := by
    by_contra! h
    apply hj;apply smul_mem;apply hc
    exact or_iff_not_imp_left.mpr fun hh => h (not_not.mp hh)
  have wi := hw _ hu.1 hu.2
  have wj := hw _ hv.1 hv.2
  obtain ⟨hif,hih⟩ := C.wings hu.1 hu.2 wi
  obtain ⟨hjf,hjh⟩ := C.wings hv.1 hv.2 wj
  have si : C.s i = 0 := by
    by_contra h
    apply hi
    rw [Submodule.disjoint_def.mp (apart_disjoint C.apart) _ hif
      (smul_mem _ _ (((K ∙ C.h).smul_mem_iff h).mp hih))]
    exact zero_mem _
  have rj : C.r j = 0 := by
    by_contra h
    apply hj
    rw [Submodule.disjoint_def.mp (apart_disjoint C.apart) _
      (smul_mem _ _ (((K ∙ C.f).smul_mem_iff h).mp hjf)) hjh]
    exact zero_mem _
  refine ⟨fun h => hi ((span_singleton_le_iff_mem _ _).mpr h hif),
    fun h => hj ((span_singleton_le_iff_mem _ _).mpr h hjh),?_,?_⟩
  · have hh := C.left j
    rw [rj,zero_smul,zero_add,wj,map_zero] at hh
    exact (smul_eq_zero.mp hh).resolve_right fun h => hj (h ▸ zero_mem _)
  have hh := C.right i
  rw [si,zero_smul,zero_smul,zero_add,smul_zero,add_zero,wi,map_zero] at hh
  exact (smul_eq_zero.mp hh).resolve_right fun h => hi (h ▸ zero_mem _)

end

/-- Two projections onto the relation coordinates, annihilating the
respective free axes. -/
structure Raised (C : Chart K I E) where
  F : V K →ₗ[K] E
  G : V K →ₗ[K] E
  F_id : ∀ x, F (C.B x) = x
  G_id : ∀ x, G (C.B x) = x
  F_eq : ∀ x ∈ K ∙ C.f, F x = 0
  G_eq : ∀ x ∈ K ∙ C.h, G x = 0
  η : C.η = 0
  ξ : C.ξ = 0
  free : ∀ i, C.k i = 0 → C.l i = 0 ∧ C.w i = 0

def z (C : Chart K I E) (i : I) := (C.k i)⁻¹ • C.w i

theorem raised (C : Chart K I E) [FiniteDimensional K E]
    (hi : Function.Injective C.B) : Nonempty (Raised C) := by
  let L := C.B.range
  have hd : finrank K L = 2 := (LinearMap.finrank_range_of_inj hi).trans C.plane
  have hz (d : I) (hk : C.k d = 0) : C.w d = 0 :=
    hi (by rw [← C.first,hk,zero_smul,map_zero])
  have hl (d : I) (hk : C.k d = 0) : C.l d = 0 := by
    by_contra he
    obtain ⟨j,hq,hk',_⟩ := C.free (hz d hk) he
    exact hq (C.strong (hz j hk')).2.1
  obtain ⟨hf,hg,he,hx⟩ := C.diagonal L hd.le (fun i h => by
    have hk : C.k i ≠ 0 := by
      intro hk
      exact h.elim (fun h => h hk) (fun h => h (hl _ hk))
    exact (L.smul_mem_iff hk).mp ⟨_,(C.first i).symm⟩) (fun i hk _ => hz i hk)
  have ht (x : V K) (hx : x ∉ L) :
      ∃ R : V K →ₗ[K] E, (∀ w, R (C.B w) = w) ∧ (∀ y ∈ K ∙ x, R y = 0) := by
    have hd : Disjoint L (K ∙ x) := by
      refine Submodule.disjoint_def.mpr fun y hy hy' => by_contra fun he => ?_
      exact hx ((span_singleton_le_iff_mem _ _).mpr hy (other_eq he hy'))
    obtain ⟨P,hP,hP'⟩ := projection hd
    obtain ⟨R,hR⟩ := C.B.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
    refine ⟨R.comp P,fun w => ?_,fun y hy => ?_⟩
    · rw [LinearMap.comp_apply,hP _ (LinearMap.mem_range_self _ _)]
      exact DFunLike.congr_fun hR w
    rw [LinearMap.comp_apply,hP' _ hy,map_zero]
  obtain ⟨F,hF,hF'⟩ := ht C.f hf
  obtain ⟨G,hG,hG'⟩ := ht C.h hg
  exact ⟨⟨F,G,hF,hG,hF',hG',he,hx,fun i hk => ⟨hl i hk,hz i hk⟩⟩⟩

namespace Raised

variable {C : Chart K I E} (H : Raised C)
include H

omit H in
theorem bz (hk : C.k i ≠ 0) : C.B (C.z i) = C.c i := by
  rw [z,map_smul,← C.first,inv_smul_smul₀ hk]

theorem kz (i : I) : C.k i • C.z i = C.w i := by
  by_cases hk : C.k i = 0
  · rw [hk,zero_smul,(H.free _ hk).2]
  exact smul_inv_smul₀ hk _

theorem projected (i : I) :
    H.F (C.r i • C.c i) = C.r i • C.z i ∧ H.G (C.s i • C.c i) = C.s i • C.z i := by
  by_cases hk : C.k i = 0
  · obtain ⟨h₁,h₂⟩ := H.free _ hk
    obtain ⟨hf,hg⟩ := C.wings hk h₁ h₂
    simp [z,H.F_eq _ hf,H.G_eq _ hg,hk]
  rw [← bz hk,map_smul,map_smul,H.F_id,H.G_id]
  exact ⟨rfl,rfl⟩

theorem weighed (x y z : E) :
    ∃ t : I → K,
      (∀ i, t i ≠ 0 → C.k i ≠ 0) ∧
      (∑ i, t i • C.r i • C.z i) = x ∧
      (∑ i, t i • C.s i • C.z i) = y ∧
      (∑ i, t i • C.k i • C.z i) = z := by
  obtain ⟨g,hg⟩ := (mem_span_range_iff_exists_fun K).mp (C.full (C.B x) (C.B y) z)
  have hx := congrArg (fun w => H.F w.1) hg
  have hy := congrArg (fun w => H.G w.2.1) hg
  have hz := congrArg (fun w => w.2.2) hg
  simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_mk,map_sum,map_smul,H.F_id,
    H.G_id] at hx hy hz
  have ll (f : I → K) (a : E) (hh : ∑ i, g i • f i • C.z i = a) :
      (∑ i, (if C.k i = 0 then 0 else g i) • f i • C.z i) = a := by
    rw [← hh]
    apply sum_congr rfl
    intro i _
    by_cases hk : C.k i = 0
    · simp [Chart.z,hk]
    rw [ite_eq_right hk]
  refine ⟨fun i => if C.k i = 0 then 0 else g i,
    fun i hi hk => hi (ite_eq_left hk),ll _ _ ?_,ll _ _ ?_,ll _ _ ?_⟩
  · simp_rw [← (H.projected _).1,map_smul];exact hx
  · simp_rw [← (H.projected _).2,map_smul];exact hy
  simp_rw [H.kz]
  exact hz

end Raised

end Chart

namespace Chart.Raised

variable {C : Chart K I E} (H : Raised C)
include H

theorem orthogonal {A : Type} [AddCommGroup A] [Module K A]
    (F G W : E →ₗ[K] A)
    (hi : ∀ i, C.k i ≠ 0 → C.r i • F (C.z i) + C.s i • G (C.z i) +
      C.k i • W (C.z i) = 0)
    (x y z : E) : F x + G y + W z = 0 := by
  obtain ⟨t,ht,hx,hy,hz⟩ := H.weighed x y z
  rw [← hx,← hy,← hz,map_sum,map_sum,map_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_eq_zero fun i _ => ?_
  simp only [map_smul,← smul_add]
  by_cases hh : t i = 0
  · rw [hh,zero_smul]
  rw [hi i (ht i hh),smul_zero]

theorem q_zero (i : I) : C.r i * C.q i = 0 ∧ C.s i * C.q i = 0 := by
  have hh := H.orthogonal C.Tq (-C.Uq) 0 (fun j hj => by
    apply smul_right_injective _ hj
    dsimp only
    rw [smul_add,smul_add,smul_comm (C.k j),smul_comm (C.k j) (C.s j),
      ← map_smul C.Tq,← map_smul (-C.Uq),H.kz,LinearMap.neg_apply,← C.left_q,← C.right_q]
    simp only [LinearMap.zero_apply,smul_eq_mul]
    ring)
  have he := hh (C.w i) 0 0
  have hf := hh 0 (C.w i) 0
  constructor
  · simpa [C.left_q] using hf
  simpa [C.right_q] using he

theorem left (i : I) : C.r i • C.g i = C.k i • C.U (C.z i) := by
  rw [← map_smul,H.kz,← C.left,H.η,zero_smul,add_zero]

theorem right (i : I) : C.s i • C.g i + C.δ • C.s i • C.c i = C.k i • C.T (C.z i) := by
  rw [← map_smul,H.kz,← C.right,H.ξ,zero_smul,add_zero]

theorem reach (i : I) : C.r i • C.z i =
    C.k i • H.F (C.g i) + C.k i • H.F (C.X (C.z i)) := by
  have hh := H.F_eq _ (C.reach i)
  rw [map_sub,map_sub,(H.projected i).1,map_smul,← H.kz i,map_smul,map_smul] at hh
  linear_combination (norm := module) hh

theorem commute (i : I) (hk : C.k i ≠ 0) :
    C.r i • (-C.T) (C.z i) +
      C.s i • (C.U + C.δ • (C.B.comp (H.F.comp C.X)) - C.δ • C.δ • C.B) (C.z i) +
      C.k i • (C.δ • (C.B.comp (H.F.comp C.T))) (C.z i) = 0 := by
  have ht := H.right i
  have hu := H.left i
  have hx := congrArg C.B (H.reach i)
  have he := congrArg (C.B.comp H.F) ht
  simp only [map_add,map_smul,LinearMap.comp_apply,bz hk] at hx he
  rw [show H.F (C.c i) = C.z i by rw [← bz hk,H.F_id],bz hk] at he
  apply smul_right_injective _ hk
  dsimp only
  simp only [LinearMap.neg_apply,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.comp_apply,bz hk]
  linear_combination (norm := module) C.r i • ht - C.s i • hu -
    C.δ • C.s i • hx - C.δ • C.k i • he

theorem evaluated (x : E) :
    C.T x = 0 ∧ C.U x = C.δ • (C.δ • C.B x - C.B (H.F (C.X x))) := by
  have hh := H.orthogonal (-C.T)
    (C.U + C.δ • (C.B.comp (H.F.comp C.X)) - C.δ • C.δ • C.B)
    (C.δ • (C.B.comp (H.F.comp C.T))) H.commute
  constructor
  · simpa using hh x 0 0
  have he := hh 0 x 0
  rw [map_zero,map_zero,zero_add,add_zero,LinearMap.sub_apply,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    LinearMap.comp_apply,LinearMap.comp_apply] at he
  linear_combination (norm := module) he

theorem g_left (hk : C.k i ≠ 0) (hr : C.r i ≠ 0) : (C.r i - C.δ * C.k i) •
    (C.g i + C.δ • C.c i) = 0 := by
  have hl := H.left i
  rw [(H.evaluated _).2,bz hk] at hl
  have hx := congrArg C.B (H.reach i)
  simp only [map_add,map_smul,bz hk] at hx
  have hg : C.B (H.F (C.g i)) = C.g i := by
    apply smul_right_injective _ hr
    dsimp only
    rw [← map_smul,← map_smul,H.left,(H.evaluated _).2]
    simp only [map_sub,map_smul,H.F_id]
  rw [hg] at hx
  linear_combination (norm := module) hl + C.δ • hx

theorem g_right (hs : C.s i ≠ 0) : C.g i + C.δ • C.c i = 0 := by
  have ht := H.right i
  rw [(H.evaluated _).1,smul_zero,smul_comm C.δ,← smul_add] at ht
  exact (smul_eq_zero.mp ht).resolve_left hs

theorem standard (hk : C.k i ≠ 0) (hs : C.s i ≠ 0) :
    C.r i • C.z i = (H.F.comp C.X - C.δ • LinearMap.id : E →ₗ[K] E) (C.k i • C.z i) := by
  have hh := H.reach i
  have hg := congrArg H.F (H.g_right hs)
  rw [map_add,map_smul,show H.F (C.c i) = C.z i by rw [← bz hk,H.F_id],map_zero] at hg
  rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
    LinearMap.comp_apply,map_smul,map_smul]
  linear_combination (norm := module) hh + C.k i • hg

theorem flagged (hq : C.q i ≠ 0) : C.r i = 0 ∧ C.s i = 0 ∧ C.k i ≠ 0 ∧ C.l i ≠ 0 := by
  obtain ⟨hr,hs⟩ := H.q_zero i
  have hr := (mul_eq_zero.mp hr).resolve_right hq
  have hs := (mul_eq_zero.mp hs).resolve_right hq
  exact ⟨hr,hs,C.marked i hr hs⟩

theorem transverse : C.a ≠ 0 := by
  intro ha
  have hh := H.orthogonal 0 C.Dq 0 (fun i hk => by
    rw [LinearMap.zero_apply,smul_zero,smul_zero,zero_add,add_zero]
    apply smul_right_injective _ hk
    dsimp only
    rw [smul_comm,← map_smul,H.kz,smul_zero,eq_sub_of_add_eq (C.second_q _).symm,ha,mul_zero,
      sub_zero,smul_eq_mul,mul_left_comm,(H.q_zero i).2,mul_zero])
  obtain ⟨i,hq⟩ := C.flag
  have he := hh 0 (C.w i) 0
  rw [map_zero,zero_add,add_zero,eq_sub_of_add_eq (C.second_q _).symm,ha,mul_zero,
    sub_zero] at he
  exact mul_ne_zero (H.flagged hq).2.2.2 hq he

omit H in
def step (C : Chart K I E) :=
  C.D - C.Dq.smulRight (C.a⁻¹ • C.b)

def L := H.G.comp (step C)

def J := H.G.comp (C.Y - C.δ • C.D + C.Dq.smulRight (C.a⁻¹ • (C.p + C.δ • C.b)))

theorem second (i : I) :
    step C (C.w i) = C.l i • C.c i - (C.l i * C.q i) • C.a⁻¹ • C.b := by
  rw [step,LinearMap.sub_apply,LinearMap.smulRight_apply,eq_sub_of_add_eq (C.second i).symm,
    eq_sub_of_add_eq (C.second_q i).symm,sub_smul,mul_smul (C.m i),smul_inv_smul₀ H.transverse]
  abel

theorem second_mem (x : E) : step C x ∈ C.B.range := by
  obtain ⟨t,ht,_,hy,_⟩ := H.weighed 0 x 0
  rw [← hy,map_sum]
  refine sum_mem fun i _ => ?_
  by_cases hh : t i = 0
  · rw [hh,zero_smul,map_zero]
    exact zero_mem _
  by_cases hs : C.s i = 0
  · rw [hs,zero_smul,smul_zero,map_zero]
    exact zero_mem _
  have hk := ht i hh
  have hq := (mul_eq_zero.mp (H.q_zero i).2).resolve_left hs
  rw [map_smul,map_smul]
  apply smul_mem;apply smul_mem
  apply (C.B.range.smul_mem_iff hk).mp
  rw [← map_smul,H.kz,H.second,hq,mul_zero,zero_smul,sub_zero,← bz hk]
  exact smul_mem _ _ (LinearMap.mem_range_self _ _)

theorem beta_mem : C.b ∈ C.B.range := by
  obtain ⟨i,hq⟩ := C.flag
  obtain ⟨_,_,hk,hl⟩ := H.flagged hq
  have he := H.second_mem (C.w i)
  rw [H.second] at he
  have hh : C.l i • C.c i ∈ C.B.range := by
    rw [← bz hk];exact smul_mem _ _ (LinearMap.mem_range_self _ _)
  apply (C.B.range.smul_mem_iff (inv_ne_zero H.transverse)).mp
  apply (C.B.range.smul_mem_iff (mul_ne_zero hl hq)).mp
  simpa only [sub_sub_cancel] using sub_mem hh he

theorem beta_eq : C.B (H.G C.b) = C.b := by
  obtain ⟨x,hx⟩ := H.beta_mem
  rw [← hx,H.G_id]

theorem L_eq (hk : C.k i ≠ 0) :
    H.L (C.k i • C.z i) =
      C.l i • C.z i - (C.l i * C.q i) • C.a⁻¹ • H.G C.b := by
  rw [L,LinearMap.comp_apply,H.kz,H.second,map_sub,map_smul,map_smul,map_smul,
    ← bz hk,H.G_id]

theorem J_eq (hq : C.q i = 0) :
    H.J (C.k i • C.z i) =
      C.s i • C.z i - C.l i • H.G (C.g i + C.δ • C.c i) := by
  have hh := H.G_eq _ (C.reach' i)
  have he : C.Dq (C.w i) = -(C.m i * C.a) := by
    rw [eq_sub_of_add_eq (C.second_q _).symm,hq,mul_zero,zero_sub]
  rw [J,LinearMap.comp_apply,H.kz,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,LinearMap.smulRight_apply,he,neg_smul,mul_smul,
    smul_inv_smul₀ H.transverse,eq_sub_of_add_eq (C.second _).symm,← (H.projected i).2,
    ← map_smul,← map_sub]
  rw [← sub_eq_zero,← map_sub]
  convert neg_eq_zero.mpr hh using 1
  rw [← map_neg]
  congr 1
  module

theorem J_s (hs : C.s i ≠ 0) :
    H.J (C.k i • C.z i) = C.s i • C.z i := by
  have hq := (mul_eq_zero.mp (H.q_zero i).2).resolve_left hs
  rw [H.J_eq hq,H.g_right hs,map_zero,smul_zero,sub_zero]

theorem J_surj : Function.Surjective H.J := by
  intro x
  change x ∈ H.J.range
  obtain ⟨t,_,_,hy,_⟩ := H.weighed 0 x 0
  rw [← hy]
  refine sum_mem fun i _ => smul_mem _ _ ?_
  by_cases hs : C.s i = 0
  · rw [hs,zero_smul]
    exact zero_mem _
  exact ⟨_,H.J_s hs⟩

theorem J_inj [FiniteDimensional K E] : Function.Injective H.J :=
  LinearMap.injective_iff_surjective.mpr H.J_surj

theorem row_only [FiniteDimensional K E]
    (hk : C.k i ≠ 0) (hr : C.r i ≠ 0) (hs : C.s i = 0) :
    C.r i = C.δ * C.k i ∧ C.l i ≠ 0 ∧ C.q i = 0 := by
  have hq := (mul_eq_zero.mp (H.q_zero i).1).resolve_left hr
  have he : H.J (C.k i • C.z i) ≠ 0 := by
    intro he
    rw [H.kz] at he
    exact hk (C.strong (H.J_inj (he.trans (map_zero _).symm))).2.2.1
  rw [H.J_eq hq,hs,zero_smul,zero_sub,neg_ne_zero] at he
  refine ⟨?_,left_ne_zero_of_smul he,hq⟩
  apply sub_eq_zero.mp
  apply (smul_eq_zero.mp (H.g_left hk hr)).resolve_right
  intro hh
  rw [hh,map_zero,smul_zero] at he
  contradiction

theorem row_spans [FiniteDimensional K E] {A : Type} [AddCommGroup A] [Module K A]
    (N : E →ₗ[K] A)
    (hi : ∀ i, C.k i ≠ 0 → C.r i ≠ 0 → C.s i = 0 → N (C.z i) = 0)
    (x : E) : N x = 0 := by
  obtain ⟨R,hR⟩ := H.J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr H.J_inj)
  let W := (H.F.comp C.X - C.δ • LinearMap.id : E →ₗ[K] E)
  have he := H.orthogonal N (-(N.comp (W.comp R))) 0 (fun i hk => by
    rw [LinearMap.zero_apply,smul_zero,add_zero]
    by_cases hs : C.s i = 0
    · rw [hs,zero_smul,add_zero]
      by_cases hr : C.r i = 0
      · rw [hr,zero_smul]
      rw [hi i hk hr hs,smul_zero]
    rw [LinearMap.neg_apply,smul_neg,← map_smul N,← map_smul,LinearMap.comp_apply,
      LinearMap.comp_apply,← H.J_s hs,show R (H.J _) = _ from DFunLike.congr_fun hR _,LinearMap.id_apply,
      H.standard hk hs,add_neg_cancel]) x 0 0
  simpa using he

variable [FiniteDimensional K E]

omit [FiniteDimensional K E] in
theorem gb_ne : H.G C.b ≠ 0 := by
  intro hh
  exact C.beta (H.beta_eq.symm.trans (by rw [hh,map_zero]))

theorem delta : C.δ ≠ 0 := by
  intro hh
  exact H.gb_ne (H.row_spans (LinearMap.id : E →ₗ[K] E) (fun i hk hr hs => by
    exact False.elim (hr (by rw [(H.row_only hk hr hs).1,hh,zero_mul]))) (H.G C.b))

theorem null_spans {A : Type} [AddCommGroup A] [Module K A]
    (N : E →ₗ[K] A)
    (hi : ∀ i, C.k i ≠ 0 → C.r i = 0 → C.s i = 0 → N (C.z i) = 0)
    (x : E) : N x = 0 := by
  obtain ⟨R,hR⟩ := H.J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr H.J_inj)
  let W := (H.F.comp C.X - C.δ • LinearMap.id : E →ₗ[K] E)
  let F : E →ₗ[K] A := -(C.δ⁻¹ • N)
  have he := H.orthogonal F (-((N + F.comp W).comp R)) N (fun i hk => by
    by_cases hs : C.s i = 0
    · rw [hs,zero_smul,add_zero]
      by_cases hr : C.r i = 0
      · rw [hr,zero_smul,hi i hk hr hs,smul_zero,add_zero]
      rw [(H.row_only hk hr hs).1,show F (C.z i) = -(C.δ⁻¹ • N (C.z i)) from rfl,
        smul_neg,mul_comm,mul_smul,smul_inv_smul₀ H.delta,neg_add_cancel]
    rw [← map_smul F,← map_smul (-((N + F.comp W).comp R)),← map_smul N,
      LinearMap.neg_apply ((N + F.comp W).comp R),
      LinearMap.comp_apply,← H.J_s hs,show R (H.J _) = _ from DFunLike.congr_fun hR _,
      LinearMap.id_apply,LinearMap.add_apply,LinearMap.comp_apply,H.standard hk hs]
    dsimp only [W]
    abel) 0 0 x
  simpa using he

theorem U_zero (x : E) : C.U x = 0 := by
  exact H.null_spans C.U (fun i hk hr _ =>
    (smul_eq_zero.mp (by rw [← H.left i,hr,zero_smul])).resolve_left hk) x

theorem X_eq (x : E) : H.F (C.X x) = C.δ • x := by
  have he := (H.evaluated x).2.symm.trans (H.U_zero x)
  have ht := congrArg H.F (sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left H.delta))
  rw [map_smul,H.F_id,H.F_id] at ht
  exact ht.symm

theorem g_zero (hr : C.r i ≠ 0) : C.g i = 0 :=
  (smul_eq_zero.mp (by rw [H.left,H.U_zero,smul_zero])).resolve_left hr

theorem J_L (x : E) : H.J x = -(C.δ • H.L x) := by
  apply eq_neg_of_add_eq_zero_left
  exact H.row_spans (H.J + C.δ • H.L) (fun i hk hr hs => by
    obtain ⟨_,_,hq⟩ := H.row_only hk hr hs
    apply smul_right_injective _ hk
    dsimp only
    rw [← map_smul,LinearMap.add_apply,LinearMap.smul_apply,H.J_eq hq,H.L_eq hk,
      H.g_zero hr,hs,zero_smul,zero_sub,zero_add,map_smul,hq,mul_zero,
      zero_smul,sub_zero,← bz hk,H.G_id,smul_zero,smul_comm (C.l i),neg_add_cancel]) x

omit [FiniteDimensional K E] in
theorem L_zero (hk : C.k i ≠ 0) (hq : C.q i = 0) :
    C.k i • H.L (C.z i) = C.l i • C.z i := by
  rw [← map_smul,H.L_eq hk,hq,mul_zero,zero_smul,sub_zero]

theorem col_only (hk : C.k i ≠ 0) (hs : C.s i ≠ 0) :
    C.r i = 0 ∧ C.s i = -(C.δ * C.l i) ∧ C.q i = 0 := by
  have hq := (mul_eq_zero.mp (H.q_zero i).2).resolve_left hs
  have hh := H.J_s hs
  rw [H.J_L,map_smul,H.L_zero hk hq,smul_smul,← neg_smul] at hh
  have hz : C.z i ≠ 0 := by
    intro hz
    exact hk (C.strong (show C.w i = 0 by rw [← H.kz,hz,smul_zero])).2.2.1
  refine ⟨?_,smul_left_injective _ hz hh.symm,hq⟩
  have he := H.standard hk hs
  rw [LinearMap.sub_apply,LinearMap.comp_apply,H.X_eq,LinearMap.smul_apply,
    LinearMap.id_apply,sub_self] at he
  exact (smul_eq_zero.mp he).resolve_right hz

section

variable (hsq : ∀ x : K, x ≠ 0 → x*x = 1)
include hsq

theorem involution (x : E) : H.L (H.L x) = x := by
  apply sub_eq_zero.mp
  exact H.row_spans (H.L.comp H.L - LinearMap.id : E →ₗ[K] E) (fun i hk hr hs => by
    obtain ⟨_,hl,hq⟩ := H.row_only hk hr hs
    have hh := H.L_zero hk hq
    have he := congrArg H.L hh
    rw [map_smul,map_smul] at he
    rw [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,sub_eq_zero]
    conv_lhs => rw [← one_smul K (H.L (H.L (C.z i))),← hsq _ hk,mul_smul,he,
      smul_comm,H.L_zero hk hq,smul_smul,hsq _ hl,one_smul]) x

theorem beta_line : H.L (H.G C.b) ∈ K ∙ H.G C.b := by
  obtain ⟨i,hq⟩ := C.flag
  obtain ⟨_,_,hk,hl⟩ := H.flagged hq
  have hh := H.L_eq hk
  rw [map_smul] at hh
  have he := congrArg H.L hh
  rw [map_smul,H.involution hsq,map_sub,map_smul,map_smul,map_smul] at he
  have hz : C.k i • C.k i • C.z i = C.l i • C.l i • C.z i := by
    rw [smul_smul,smul_smul,hsq _ hk,hsq _ hl]
  have hv : (C.l i * C.q i) • C.a⁻¹ • (C.l i • H.G C.b + C.k i • H.L (H.G C.b)) = 0 := by
    linear_combination (norm := module) C.k i • he + C.l i • hh - hz
  have ht := (smul_eq_zero.mp hv).resolve_left (mul_ne_zero hl hq)
  have he := (smul_eq_zero.mp ht).resolve_left (inv_ne_zero H.transverse)
  apply ((K ∙ H.G C.b).smul_mem_iff hk).mp
  rw [eq_neg_of_add_eq_zero_right he]
  exact neg_mem (smul_mem _ _ (mem_span_singleton_self _))

theorem weighted (hk : C.k i ≠ 0) (hr : C.r i ≠ 0 ∨ C.s i ≠ 0) :
    C.δ • C.w i = C.r i • C.z i - H.L (C.s i • C.z i) := by
  rw [← H.kz i]
  by_cases hs : C.s i = 0
  · have hh := hr.resolve_right (not_not.mpr hs)
    rw [hs,zero_smul,map_zero,sub_zero,(H.row_only hk hh hs).1,mul_smul]
  obtain ⟨h₁,h₂,hq⟩ := H.col_only hk hs
  rw [h₁,h₂,neg_smul,mul_smul,map_neg,map_smul,← H.L_zero hk hq,map_smul,
    H.involution hsq,zero_smul,zero_sub,neg_neg]

theorem cancel (t : I → K) (ht : ∀ i, t i ≠ 0 → C.k i ≠ 0)
    (hx : (∑ i, t i • C.r i • C.z i) = H.L (H.G C.b))
    (hy : (∑ i, t i • C.s i • C.z i) = H.G C.b)
    (hz : (∑ i, t i • C.k i • C.z i) = 0)
    (i : I) (hi : t i ≠ 0) : C.r i ≠ 0 ∨ C.s i ≠ 0 := by
  let f (i : I) := if C.r i = 0 ∧ C.s i = 0 then t i else 0
  have hw : (∑ i, f i • C.w i) = 0 := by
    have hh : C.δ • (∑ i, f i • C.w i) =
        C.δ • (∑ i, t i • C.k i • C.z i) -
          ((∑ i, t i • C.r i • C.z i) - H.L (∑ i, t i • C.s i • C.z i)) := by
      rw [Finset.smul_sum,Finset.smul_sum,map_sum,← sum_sub_distrib,← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      rw [H.kz]
      by_cases hp : C.r j = 0 ∧ C.s j = 0
      · simp [f,hp]
      have hh : C.r j ≠ 0 ∨ C.s j ≠ 0 := by tauto
      rw [show f j = 0 from ite_eq_right hp,zero_smul,smul_zero]
      by_cases hn : t j = 0
      · simp [hn]
      rw [smul_comm,H.weighted hsq (ht _ hn) hh,smul_sub,← map_smul H.L,sub_self]
    rw [hx,hy,hz,sub_self,sub_zero,smul_zero] at hh
    exact (smul_eq_zero.mp hh).resolve_left H.delta
  have he : ∑ j, f j • (C.r j • C.c j,C.s j • C.c j,C.w j) = 0 := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [Prod.fst_sum]
      exact sum_eq_zero fun j _ => by
        by_cases hp : C.r j = 0 ∧ C.s j = 0
        · simp [hp]
        simp [f,hp]
    · rw [Prod.snd_sum,Prod.fst_sum]
      exact sum_eq_zero fun j _ => by
        by_cases hp : C.r j = 0 ∧ C.s j = 0
        · simp [hp]
        simp [f,hp]
    rw [Prod.snd_sum,Prod.snd_sum];exact hw
  by_contra! h
  have hh := Fintype.linearIndependent_iff.mp C.independent f he i
  exact hi ((ite_eq_left h).symm.trans hh)

end

theorem clean (hk : C.k i ≠ 0) (hr : C.r i ≠ 0 ∨ C.s i ≠ 0) :
    C.q i = 0 ∧ C.k i • C.g i = C.r i • C.c i - C.δ • C.k i • C.c i ∧
    C.l i • C.g i = C.s i • C.c i := by
  by_cases hs : C.s i = 0
  · have hh := hr.resolve_right (not_not.mpr hs)
    obtain ⟨he,_,hq⟩ := H.row_only hk hh hs
    rw [H.g_zero hh,he,mul_smul,hs]
    simp [hq]
  obtain ⟨h₁,h₂,hq⟩ := H.col_only hk hs
  rw [h₁,h₂,eq_neg_of_add_eq_zero_left (H.g_right hs)]
  refine ⟨hq,?_,?_⟩ <;> module

omit H [FiniteDimensional K E] in
theorem map_weight {t : I → K} (ht : ∀ i, t i ≠ 0 → C.k i ≠ 0)
    (u : I → K) :
    (∑ i, t i • u i • C.c i) = C.B (∑ i, t i • u i • C.z i) := by
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hh : t i = 0
  · rw [hh,zero_smul,zero_smul,map_zero]
  rw [map_smul,map_smul,bz (ht _ hh)]

theorem impossible (hsq : ∀ x : K, x ≠ 0 → x*x = 1) : False := by
  obtain ⟨t,ht,hx,hy,hz⟩ := H.weighed (H.L (H.G C.b)) (H.G C.b) 0
  have hc := H.cancel hsq t ht hx hy hz
  have hh (i : I) (hi : t i ≠ 0) := H.clean (ht i hi) (hc i hi)
  have he (f : I → K) : ∑ i, t i * (f i * C.q i) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : t i = 0
    · rw [hi,zero_mul]
    rw [(hh i hi).1,mul_zero,mul_zero]
  have hw : (∑ i, t i • C.w i) = 0 := by simpa only [H.kz] using hz
  have ha : (∑ i, t i • C.r i • C.c i) ∈ K ∙ C.b := by
    rw [map_weight ht,hx]
    obtain ⟨a,ha⟩ := mem_span_singleton.mp (H.beta_line hsq)
    rw [← ha,map_smul,H.beta_eq]
    exact smul_mem _ _ (mem_span_singleton_self _)
  have hb : (∑ i, t i • C.s i • C.c i) ∈ K ∙ C.b := by
    rw [map_weight ht,hy,H.beta_eq]
    exact mem_span_singleton_self _
  have hu : (∑ i, t i • C.k i • C.g i) = ∑ i, t i • C.r i • C.c i := by
    have hu : (∑ i, t i • C.k i • C.c i) = 0 := by rw [map_weight ht,hz,map_zero]
    conv_rhs => rw [← sub_zero (∑ i, _),← smul_zero C.δ,← hu,Finset.smul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : t i = 0
    · simp [hi]
    rw [(hh i hi).2.1,smul_sub,smul_comm (t i) C.δ]
  have hv : (∑ i, t i • C.l i • C.g i) = ∑ i, t i • C.s i • C.c i := by
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : t i = 0
    · rw [hi,zero_smul,zero_smul]
    rw [(hh i hi).2.2]
  have ht' : t ≠ 0 := by
    intro ht'
    exact H.gb_ne (hy.symm.trans (by simp [ht']))
  obtain ⟨i,j,hi,hj,a,ha,hr,hs,_⟩ :=
    C.safe t hw ha hb (Or.inr ⟨he _,he _,hu,hv⟩) ht'
  obtain ⟨hr',hs',_⟩ := H.flagged hj
  rcases hc i hi with hr₀|hs₀
  · exact mul_ne_zero ha hr₀ (hr.symm.trans hr')
  exact mul_ne_zero ha hs₀ (hs.symm.trans hs')

end Chart.Raised

theorem Chart.high {I E : Type} [AddCommGroup E] [Module F₃ E] [Fintype I]
    [FiniteDimensional F₃ E] (C : Chart F₃ I E) (hi : Function.Injective C.B) : False := by
  obtain ⟨H⟩ := C.raised hi
  exact H.impossible (by decide)

end

end Lemmata.MatmulRank23.Ternary.Twin

namespace Lemmata.MatmulRank23.Ternary.Twin.Chart

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I E : Type} [Field K] [AddCommGroup E] [Module K E] [Fintype I]
    {i j d e : I} {x y : K} {u v : V K}
    (C : Chart K I E)

/- Normalize the coefficient of the second mark by its physical coordinate. -/

section

variable (φ : V K →ₗ[K] K)

def shiftedD : E →ₗ[K] V K := C.D - (φ.comp C.D).smulRight C.b
def shiftedY : E →ₗ[K] V K := C.Y + (φ.comp C.D).smulRight C.p
def shiftedQ : E →ₗ[K] K := C.Dq - (φ.comp C.D).smulRight C.a

def null : Submodule K E := C.B.ker ⊓ (C.shiftedD φ).ker ⊓ (C.shiftedQ φ).ker

variable {φ}

theorem lnorm (hf : φ C.b = 1) (i : I) :
    C.l i * φ (C.c i) = φ (C.D (C.w i)) + C.m i := by
  simpa only [map_add,map_smul,hf,smul_eq_mul,mul_one] using congrArg φ (C.second i)

theorem shiftD (hf : φ C.b = 1) (i : I) :
    C.l i • (C.c i - φ (C.c i) • C.b) = C.shiftedD φ (C.w i) := by
  rw [smul_sub,smul_smul,C.second,C.lnorm hf,add_smul]
  change _ = _ - φ (C.D _) • C.b
  abel

theorem shiftQ (hf : φ C.b = 1) (i : I) :
    C.l i * (C.q i - φ (C.c i) * C.a) = C.shiftedQ φ (C.w i) := by
  change _ = _ - φ (C.D (C.w i))*C.a
  linear_combination C.second_q i - C.a * C.lnorm hf i

theorem shiftY (hf : φ C.b = 1) (i : I) :
    C.s i • C.c i - C.l i • (C.g i - φ (C.c i) • C.p) - C.shiftedY φ (C.w i) ∈ K ∙ C.h := by
  rw [smul_sub,smul_smul,C.lnorm hf,add_smul]
  convert C.reach' i using 1
  change _ - (C.Y _ + φ (C.D _) • C.p) = _
  abel

theorem pure_null (hf : φ C.b = 1) (hk : C.k i = 0) (hl : C.l i = 0) :
    C.w i ∈ C.null φ := by
  unfold null
  simp only [Submodule.mem_inf,LinearMap.mem_ker]
  exact ⟨⟨by rw [← C.first,hk,zero_smul],
    by rw [← C.shiftD hf,hl,zero_smul]⟩,
    by rw [← C.shiftQ hf,hl,zero_mul]⟩

theorem axis' (L : E →ₗ[K] V K) (M : Lines K)
    (h : ∀ i, C.s i • C.c i - L (C.w i) ∈ M) : 3 ≤ finrank K M := by
  have he : (⊤ : Lines K) ≤ M := fun x _ =>
    C.out (LinearMap.snd K _ _) L M h 0 x
  have := finrank_mono he
  rwa [finrank_top,dimV] at this

def dot (u : V K) : V K →ₗ[K] K :=
  ⟨⟨fun v => v ⬝ᵥ u,(add_dotProduct · · u)⟩,fun a v => smul_dotProduct a v u⟩

end

section

variable [FiniteDimensional K E] {φ : V K →ₗ[K] K}

theorem null_dim (hf : φ C.b = 1) : finrank K (C.null φ) ≤ 1 := by
  by_contra! h
  have he := Submodule.eq_top_of_finrank_eq (show finrank K (C.null φ) = finrank K E by
    exact le_antisymm (Submodule.finrank_le _) (by rw [C.plane];omega))
  have hz (i : I) := he.ge (show C.w i ∈ (⊤ : Submodule K E) from mem_top)
  have hc (i : I) (hk : C.k i ≠ 0) : C.c i = 0 := (smul_eq_zero.mp
    ((C.first i).trans (hz i).1.1)).resolve_left hk
  have hy (i : I) (hk : C.k i ≠ 0) : C.shiftedY φ (C.w i) ∈ K ∙ C.h := by
    have hh := (C.shiftQ hf i).trans (show C.shiftedQ φ (C.w i) = 0 from (hz i).2)
    rw [hc i hk,map_zero,zero_mul,sub_zero] at hh
    have hl := (mul_eq_zero.mp hh).resolve_right ((C.present i).resolve_left (not_not.mpr (hc i hk)))
    simpa [hl,hc i hk] using C.shiftY hf i
  obtain ⟨i,hi,hi'⟩ := C.sweep (Classical.choice (Fintype.card_pos_iff.mp (by rw [C.card];decide) : Nonempty I))
  obtain ⟨j,hj,hj'⟩ := C.sweep i
  have ha : Apart K (C.w i) (C.w j) := ⟨fun h => hi' (h ▸ zero_mem _),hj'⟩
  have hh := C.axis' 0 (K ∙ C.h ⊔ K ∙ C.b) fun d => by
    rw [LinearMap.zero_apply,sub_zero]
    by_cases hl : C.l d = 0
    · have hY := C.shiftY hf d
      rw [hl,zero_smul,sub_zero] at hY
      have hw : C.shiftedY φ (C.w d) ∈ K ∙ C.h := by
        obtain ⟨x,y,hxy⟩ := coordinates ha C.plane (C.w d)
        rw [hxy,map_add,map_smul,map_smul]
        exact add_mem (smul_mem _ _ (hy _ hi)) (smul_mem _ _ (hy _ hj))
      exact mem_sup_left (by simpa using add_mem hY hw)
    have hd := (C.shiftD hf d).trans (show C.shiftedD φ (C.w d) = 0 from (hz d).1.2)
    exact mem_sup_right (smul_mem _ _ (mem_span_singleton.mpr
      ⟨_,(sub_eq_zero.mp ((smul_eq_zero.mp hd).resolve_left hl)).symm⟩))
  have := two (K := K) C.h C.b
  omega

omit [FiniteDimensional K E] in
theorem pure_x (hk : C.k i = 0) : C.r i • C.c i - C.X (C.w i) ∈ K ∙ C.f := by
  simpa only [hk,zero_smul,sub_zero] using C.reach i

omit [FiniteDimensional K E] in
theorem pure_y (hf : φ C.b = 1) (hl : C.l i = 0) :
    C.s i • C.c i - C.shiftedY φ (C.w i) ∈ K ∙ C.h := by
  simpa only [hl,zero_smul,sub_zero] using C.shiftY hf i

theorem spread : ¬ C.B.range ≤ K ∙ C.b := by
  intro hn
  obtain ⟨u,hu⟩ := dual_vector C.beta
  let φ := dot u
  let A := (K ∙ C.b).prod (K ∙ C.b)
  let B := (K ∙ C.f).prod (K ∙ C.h)
  let D := (C.null φ).map (C.X.prod (C.shiftedY φ))
  have hh := C.both 0 (A ⊔ (B ⊔ D)) (fun d => by
    rw [LinearMap.zero_apply,sub_zero]
    by_cases h : C.k d ≠ 0 ∨ C.l d ≠ 0
    · have he := (sup_le hn le_rfl) (C.common d h)
      exact mem_sup_left ⟨smul_mem _ _ he,smul_mem _ _ he⟩
    push Not at h
    apply mem_sup_right
    have hz : (C.X.prod (C.shiftedY φ)) (C.w d) ∈ D :=
      Submodule.mem_map_of_mem (C.pure_null (φ := φ) hu h.1 h.2)
    exact mem_sup.mpr ⟨_,⟨C.pure_x h.1,C.pure_y (φ := φ) hu h.2⟩,_,hz,sub_add_cancel _ _⟩)
  have ha : finrank K A ≤ 2 := by unfold A;rw [prod_dim,finrank_span_singleton C.beta]
  have hb : finrank K B ≤ 2 := by unfold B;rw [prod_dim,finrank_span_singleton C.apart.1,
      finrank_span_singleton C.apart.symm.1]
  have hd : finrank K D ≤ 1 := (Submodule.finrank_map_le _ _).trans (C.null_dim (φ := φ) hu)
  have := dim_join A (B ⊔ D)
  have := dim_join B D
  omega

end

structure Line (C : Chart K I E) (φ : V K →ₗ[K] K) : Prop where
  range : finrank K C.B.range = 1
  ker : finrank K C.B.ker = 1
  dim : finrank K (C.B.range ⊔ K ∙ C.b : Lines K) ≤ 2
  mark : φ C.b = 1
  vanish : ∀ x ∈ C.B.range, φ x = 0

section

variable [FiniteDimensional K E]

theorem line (hn : ¬ Function.Injective C.B) : ∃ φ, Line C φ := by
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp C.spread
  have ha : Apart K C.b x := ⟨C.beta,hx'⟩
  have hb := LinearMap.ker_eq_bot.not.mpr hn
  have ht := C.B.finrank_range_add_finrank_ker
  have := C.plane
  have : finrank K C.B.ker ≠ 0 := Submodule.finrank_eq_zero.not.mpr hb
  have h₁ := finrank_mono ((span_singleton_le_iff_mem _ _).mpr hx)
  rw [finrank_span_singleton ha.symm.1] at h₁
  obtain ⟨u,hu,hu'⟩ := ha.dual_first
  refine ⟨dot u,by omega,by omega,C.common_dim hn,hu,fun y hy => ?_⟩
  obtain ⟨z,rfl⟩ := mem_span_singleton.mp (line_of_mem (by omega) hx ha.symm.1 hy)
  rw [map_smul,show dot u x = 0 from hu',smul_zero]

omit [FiniteDimensional K E] in
theorem onB (hk : C.k i ≠ 0) : C.c i ∈ C.B.range :=
  (C.B.range.smul_mem_iff hk).mp ⟨_,(C.first i).symm⟩

omit [FiniteDimensional K E] in
theorem onW (hk : C.k i = 0) : C.w i ∈ C.B.ker := by
  rw [LinearMap.mem_ker,← C.first,hk,zero_smul]

namespace Line

variable {C : Chart K I E} {φ : V K →ₗ[K] K} (H : Line C φ)
include H

theorem scale (hi : C.k i = 0) (hw : C.w i ≠ 0) (hj : C.k j = 0) :
    ∃ r : K, C.w j = r • C.w i :=
  (mem_span_singleton.mp (line_of_mem H.ker.le (C.onW hi) hw (C.onW hj))).imp
    fun _ e => e.symm

omit H in
theorem cancel {P : Lines K} {u v : V K} (hu : u ∉ P) (hv : v ∈ P) (he : v ∈ K ∙ u) : v = 0 :=
  by_contra fun hn => hu ((span_singleton_le_iff_mem _ _).mpr hv (other_eq hn he))

omit [FiniteDimensional K E] in
theorem flat_D (hi : C.k i ≠ 0) : C.l i • C.c i = C.shiftedD φ (C.w i) := by
  simpa only [H.vanish _ (C.onB hi),zero_smul,sub_zero] using C.shiftD H.mark i

omit [FiniteDimensional K E] in
theorem flat_Q (hi : C.k i ≠ 0) : C.l i * C.q i = C.shiftedQ φ (C.w i) := by
  simpa only [H.vanish _ (C.onB hi),zero_mul,sub_zero] using C.shiftQ H.mark i

omit [FiniteDimensional K E] in
theorem flat_Y (hi : C.k i ≠ 0) :
    C.s i • C.c i - C.l i • C.g i - C.shiftedY φ (C.w i) ∈ K ∙ C.h := by
  simpa only [H.vanish _ (C.onB hi),zero_smul,sub_zero] using C.shiftY H.mark i

end Line

end

namespace Line

variable {C : Chart K I E} {φ : V K →ₗ[K] K} (H : Line C φ)
include H

section

variable [FiniteDimensional K E]
    (h : C.null φ = ⊥)
include h

omit [FiniteDimensional K E] in
theorem unmarked (hk : C.k i = 0) (hl : C.l i = 0) : C.w i = 0 :=
  h.le (C.pure_null H.mark hk hl)

theorem diagonal :
    C.f ∉ (C.B.range ⊔ K ∙ C.b : Lines K) ∧ C.h ∉ (C.B.range ⊔ K ∙ C.b : Lines K) ∧ C.η = 0 :=
  let he := C.diagonal _ H.dim C.common (fun _ => H.unmarked h)
  ⟨he.1,he.2.1,he.2.2.1⟩

omit [FiniteDimensional K E] in
theorem focus :
    ∃ i, C.k i = 0 ∧ C.l i ≠ 0 ∧ C.r i ≠ 0 ∧ C.c i ≠ 0 ∧ C.w i ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, C.r i • C.c i ∉ (C.B.range ⊔ K ∙ C.f : Lines K) := by
    by_contra! h
    have := C.axis 0 _ fun i => by simpa using h i
    have := dim_join C.B.range (K ∙ C.f)
    have := H.range
    have := one K C.f
    omega
  have hk : C.k i = 0 := by_contra fun hn => hi (mem_sup_left (smul_mem _ _ (C.onB hn)))
  have hw : C.w i ≠ 0 := by
    intro hn
    have he := C.pure_x hk
    rw [hn,map_zero,sub_zero] at he
    exact hi (mem_sup_right he)
  have he : C.r i • C.c i ≠ 0 := fun h => hi (h ▸ zero_mem _)
  exact ⟨i,hk,fun hn => hw (H.unmarked h hk hn),left_ne_zero_of_smul he,
    right_ne_zero_of_smul he,hw⟩

omit H h in
theorem along_x
    (hk : C.k i = 0) (hl : C.l i ≠ 0) (hk' : C.k j = 0) (hl' : C.l j ≠ 0)
    (hf : C.f ∉ (C.B.range ⊔ K ∙ C.b : Lines K)) (hw : C.w j = x • C.w i) :
    C.r j • C.c j = x • C.r i • C.c i := by
  apply sub_eq_zero.mp
  apply cancel hf (sub_mem (smul_mem _ _ (C.common _ (Or.inr hl')))
    (smul_mem _ _ (smul_mem _ _ (C.common _ (Or.inr hl)))))
  have he := sub_mem (C.pure_x hk') (smul_mem _ x (C.pure_x hk))
  rw [hw,map_smul,smul_sub,sub_sub_sub_cancel_right] at he
  exact he

theorem active_r (hk : C.k i = 0) (hl : C.l i ≠ 0) : C.r i ≠ 0 := by
  obtain ⟨j,hj,hj',hr,hc,hw⟩ := H.focus h
  have ht (d : I) (hd : C.k d = 0) (hl : C.l d ≠ 0) (hw' : C.w d ≠ 0) :
      C.r d ≠ 0 := by
    obtain ⟨r,hwx⟩ := H.scale hj hw hd
    have hn : r ≠ 0 := fun hn => hw' (by rw [hwx,hn,zero_smul])
    have he := along_x hj hj' hd hl (H.diagonal h).1 hwx
    exact left_ne_zero_of_smul (he.symm ▸ smul_ne_zero hn (smul_ne_zero hr hc))
  by_cases hw' : C.w i = 0
  · obtain ⟨d,hq,hk',hl',hr',_⟩ := C.free hw' hl
    exact False.elim (ht d hk' hl' (fun h => hq (C.strong h).2.1) hr')
  exact ht _ hk hl hw'

end

omit H in
theorem proportion {A : Type} [AddCommGroup A] [Module K A] {u v : A}
    (hu : u ≠ 0) (hx : x ≠ 0)
    (hr : C.r j • v = x • C.r i • u) (hl : C.l j • v = x • C.l i • u) :
    C.l j * C.r i = C.r j * C.l i := by
  apply sub_eq_zero.mp
  apply (smul_eq_zero.mp ?_).resolve_right (smul_ne_zero hx hu)
  linear_combination (norm := module) C.r j • hl - C.l j • hr

omit H in
theorem interchange {A : Type} [AddCommGroup A] [Module K A] {u v : A}
    (ha : C.l j * C.r i = C.r j * C.l i)
    (hr : C.r j • v = x • C.r i • u) (hj : C.r j ≠ 0) :
    C.l j • v = x • C.l i • u := by
  apply sub_eq_zero.mp
  apply (smul_eq_zero.mp ?_).resolve_left hj
  linear_combination (norm := module) C.l j • hr + ha • (x • u)

variable [FiniteDimensional K E]
    (h : C.null φ = ⊥)
include h

theorem ratio
    (hk : C.k i = 0) (hl : C.l i ≠ 0) (hk' : C.k j = 0) (hl' : C.l j ≠ 0)
    (hwi : C.w i ≠ 0) (hw : C.w j = x • C.w i) :
    C.l j * C.r i = C.r j * C.l i := by
  have hwj : C.w j ≠ 0 := by
    intro hz
    obtain ⟨d,hq,hk,hl,hr,_⟩ := C.free hz hl'
    exact H.active_r h hk hl hr
  have hx : x ≠ 0 := fun h => hwj (by rw [hw,h,zero_smul])
  have he := along_x hk hl hk' hl' (H.diagonal h).1 hw
  have hm := congrArg φ he
  rw [map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hm
  by_cases hd : C.c i - φ (C.c i) • C.b ≠ 0
  · refine proportion (v := C.c j - φ (C.c j) • C.b) hd hx ?_ ?_
    · simp only [smul_sub,he,smul_smul,hm]
    rw [C.shiftD H.mark,C.shiftD H.mark,hw,map_smul]
  have hq : C.q i - φ (C.c i) * C.a ≠ 0 := by
    intro hh
    apply hwi
    apply h.le
    simp only [null,Submodule.mem_inf,LinearMap.mem_ker,← C.first,hk,zero_smul,
      ← C.shiftD H.mark,← C.shiftQ H.mark,not_not.mp hd,hh,smul_zero,mul_zero,and_self]
  refine proportion (v := C.q j - φ (C.c j) * C.a) hq hx ?_ ?_
  · have hh := C.left_q j
    rw [hw,map_smul,← C.left_q,smul_eq_mul] at hh
    simp only [smul_eq_mul]
    linear_combination hh - C.a * hm
  simp only [smul_eq_mul]
  rw [C.shiftQ H.mark,C.shiftQ H.mark,hw,map_smul,smul_eq_mul]

theorem along_y
    (hk : C.k i = 0) (hl : C.l i ≠ 0) (hk' : C.k j = 0) (hl' : C.l j ≠ 0)
    (hwi : C.w i ≠ 0) (hw : C.w j = x • C.w i) :
    C.s j • C.c j = x • C.s i • C.c i := by
  obtain ⟨hf,hh,hη⟩ := H.diagonal h
  have he := along_x hk hl hk' hl' hf hw
  have hm := congrArg φ he
  rw [map_smul,map_smul,map_smul] at hm
  have ht := C.left j
  rw [hw,map_smul,← C.left,hη,zero_smul,zero_smul,add_zero,add_zero] at ht
  have hu : C.r j • (C.g j - φ (C.c j) • C.p) =
      x • C.r i • (C.g i - φ (C.c i) • C.p) := by
    simp only [smul_eq_mul] at hm
    simp only [smul_sub,ht,smul_smul,hm]
  have hv := interchange (H.ratio h hk hl hk' hl' hwi hw) hu (H.active_r h hk' hl')
  apply sub_eq_zero.mp
  apply cancel hh (sub_mem (smul_mem _ _ (C.common _ (Or.inr hl')))
    (smul_mem _ _ (smul_mem _ _ (C.common _ (Or.inr hl)))))
  have hw' := sub_mem (C.shiftY H.mark j) (smul_mem _ x (C.shiftY H.mark i))
  simp only [hw,map_smul,hv,smul_sub,sub_sub_sub_cancel_right,
    sub_sub_sub_cancel_right] at hw'
  exact hw'

theorem two_case : False := by
  obtain ⟨i,hi,hi',_,_,hw⟩ := H.focus h
  let A := C.B.range.prod C.B.range
  let B := (K ∙ C.f).prod (K ∙ C.h)
  let D := K ∙ (C.r i • C.c i,C.s i • C.c i)
  have he := C.both 0 (A ⊔ (B ⊔ D)) (fun d => by
    rw [LinearMap.zero_apply,sub_zero]
    by_cases hk : C.k d = 0
    · apply mem_sup_right
      by_cases hl : C.l d = 0
      · exact mem_sup_left (C.wings hk hl (H.unmarked h hk hl))
      obtain ⟨x,hx⟩ := H.scale hi hw hk
      exact mem_sup_right (mem_span_singleton.mpr ⟨x,Prod.ext
        (along_x hi hi' hk hl (H.diagonal h).1 hx).symm
        (H.along_y h hi hi' hk hl hw hx).symm⟩)
    exact mem_sup_left ⟨smul_mem _ _ (C.onB hk),smul_mem _ _ (C.onB hk)⟩)
  have ha : finrank K A ≤ 2 := by unfold A;rw [prod_dim,H.range]
  have hb : finrank K B ≤ 2 := by unfold B;rw [prod_dim,finrank_span_singleton C.apart.1,
      finrank_span_singleton C.apart.symm.1]
  have hd : finrank K D ≤ 1 := one _ _
  have := dim_join A (B ⊔ D)
  have := dim_join B D
  omega

end Line

structure Narrow (C : Chart K I E) (φ : V K →ₗ[K] K) : Prop extends Line C φ where
  flat : C.B.ker ≤ C.null φ

def ordinary (i : I) := C.k i ≠ 0 ∧ C.c i ≠ 0
def leftOnly (i : I) := C.k i ≠ 0 ∧ C.c i = 0
def rightOnly (i : I) := C.k i = 0 ∧ C.l i ≠ 0
def off (i : I) := C.k i = 0 ∧ C.l i = 0
abbrev col (i : I) := (C.r i • C.c i,C.s i • C.c i,C.w i)

theorem categories (i : I) :
    C.ordinary i ∨ C.leftOnly i ∨ C.rightOnly i ∨ C.off i := by
  unfold ordinary leftOnly rightOnly off
  tauto

namespace Narrow

variable {C : Chart K I E} {φ : V K →ₗ[K] K} (H : Narrow C φ)
include H

theorem clear (hw : C.B (C.w i) = 0) :
    C.shiftedD φ (C.w i) = 0 ∧ C.shiftedQ φ (C.w i) = 0 :=
  ⟨(H.flat hw).1.2,(H.flat hw).2⟩

theorem left (hi : C.leftOnly i) :
    C.w i ∈ C.B.ker ∧ C.l i = 0 ∧ C.w i ≠ 0 := by
  have hw : C.B (C.w i) = 0 := by rw [← C.first,hi.2,smul_zero]
  have hq := (C.present i).resolve_left (not_not.mpr hi.2)
  have he := (H.flat_Q hi.1).trans (H.clear hw).2
  have hl := (mul_eq_zero.mp he).resolve_right hq
  have hh (hw' : C.w i = 0) : False := by
    have hr := C.left_q i
    have hs := C.right_q i
    rw [hw',map_zero] at hr hs
    exact (C.marked i ((mul_eq_zero.mp hr).resolve_right hq)
      ((mul_eq_zero.mp hs).resolve_right hq)).2 hl
  exact ⟨hw,hl,hh⟩

theorem right (hi : C.rightOnly i) :
    C.c i = φ (C.c i) • C.b ∧ C.q i = φ (C.c i) * C.a := by
  obtain ⟨hd,hq⟩ := H.clear (show C.B (C.w i) = 0 from C.onW hi.1)
  exact ⟨sub_eq_zero.mp ((smul_eq_zero.mp ((C.shiftD H.mark i).trans hd)).resolve_left hi.2),
    sub_eq_zero.mp ((mul_eq_zero.mp ((C.shiftQ H.mark i).trans hq)).resolve_left hi.2)⟩

theorem guarded (ha : C.a = 0) (t : I → K) (hs : ∀ i, t i ≠ 0 → C.rightOnly i)
    (hw : Fintype.linearCombination K C.w t = 0) : t = 0 := by
  by_contra ht
  have he (f : I → K) : ∑ i, t i • f i • C.c i ∈ K ∙ C.b := by
    apply Submodule.sum_mem
    intro i _
    by_cases h : t i = 0
    · rw [h,zero_smul];exact zero_mem _
    exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton.mpr ⟨_,(H.right (hs i h)).1.symm⟩))
  obtain ⟨i,j,hi,hq,z,hz,_,_,hk,hl⟩ := C.safe t hw (he C.r) (he C.s) (Or.inl ha) ht
  have hj : C.rightOnly j := ⟨by rw [hk,(hs i hi).1,mul_zero],by
    rw [hl];exact mul_ne_zero hz (hs i hi).2⟩
  apply hq
  rw [(H.right hj).2,ha,mul_zero]

section

variable [FiniteDimensional K E]

theorem right_live (hi : C.rightOnly i) : C.w i ≠ 0 := by
  intro hw
  obtain ⟨j,hq,hk,hl,_,_⟩ := C.free hw hi.2
  obtain ⟨hc,he⟩ := H.right hi
  rw [(C.strong hw).2.1] at he
  have ha := (mul_eq_zero.mp he.symm).resolve_left (fun h => (C.strong hw).1 (by
    rw [hc,h,zero_smul]))
  exact hq (by rw [(H.right (i := j) ⟨hk,hl⟩).2,ha,mul_zero])

omit [FiniteDimensional K E] in
theorem right_scale (hi : C.rightOnly i) (hj : C.rightOnly j) (hw : C.w j = x • C.w i) :
    C.col j = x • C.col i := by
  by_cases ha : C.a = 0
  · let t : I → K := Pi.single j 1 - x • Pi.single i 1
    have he := H.guarded ha t (fun d hd => by
      by_cases h : d = i
      · exact h.symm ▸ hi
      by_cases h' : d = j
      · exact h'.symm ▸ hj
      exact False.elim (hd (by simp [t,Pi.single_eq_of_ne h,Pi.single_eq_of_ne h']))) (by
        unfold t
        rw [map_sub,map_smul,Data.lin_single,Data.lin_single,hw,sub_self])
    have hh := congrArg (Fintype.linearCombination K C.col) (sub_eq_zero.mp he)
    rwa [Data.lin_single,map_smul,Data.lin_single] at hh
  have he (f : I → K) (l : E →ₗ[K] K) (h : ∀ i, f i*C.q i = l (C.w i)) :
      f j • C.c j = x • f i • C.c i := by
    have hh := h j
    rw [hw,map_smul,smul_eq_mul,← h,(H.right hj).2,(H.right hi).2] at hh
    have h' : f j * φ (C.c j) = x * (f i * φ (C.c i)) := by
      apply mul_right_cancel₀ ha
      linear_combination hh
    rw [(H.right hi).1,(H.right hj).1,smul_smul,smul_smul,smul_smul]
    rw [h',mul_assoc]
  exact Prod.ext (he _ _ C.left_q) (Prod.ext (he _ _ C.right_q) hw)

theorem right_line :
    ∃ z : V K × V K × E, ∀ i, C.rightOnly i → C.col i ∈ K ∙ z := by
  by_cases hh : ∃ i, C.rightOnly i
  · obtain ⟨i,hi⟩ := hh
    refine ⟨C.col i,fun j hj => ?_⟩
    obtain ⟨x,hx⟩ := H.scale hi.1 (H.right_live hi) hj.1
    exact mem_span_singleton.mpr ⟨_,(H.right_scale hi hj hx).symm⟩
  exact ⟨0,fun j hj => False.elim (hh ⟨j,hj⟩)⟩

end

variable [FiniteDimensional K E]
    {S : Submodule K (V K × V K × E)}

theorem mixed :
    ∃ i, C.ordinary i ∧ C.l i ≠ 0 := by
  by_contra! h
  obtain ⟨z,hz⟩ := H.right_line
  have he := C.axis' (C.shiftedY φ) (K ∙ C.h ⊔ K ∙ (z.2.1 - C.shiftedY φ z.2.2)) fun i => by
    by_cases hr : C.rightOnly i
    · obtain ⟨x,hx⟩ := mem_span_singleton.mp (hz _ hr)
      have hs : C.s i • C.c i = x • z.2.1 := congrArg (fun y => y.2.1) hx.symm
      have hw : C.w i = x • z.2.2 := congrArg (fun y => y.2.2) hx.symm
      rw [hs,hw,map_smul,← smul_sub]
      exact mem_sup_right (smul_mem _ _ (mem_span_singleton_self _))
    apply mem_sup_left
    apply C.pure_y H.mark
    rcases C.categories i with hi|hi|hi|hi
    · exact h i hi
    · exact (H.left hi).2.1
    · exact False.elim (hr hi)
    exact hi.2
  have := two (K := K) C.h (z.2.1 - C.shiftedY φ z.2.2)
  omega

theorem cover (ht : ∀ i, C.ordinary i → C.col i ∈ S)
    (M : Submodule K (V K × V K × E)) (hm : ∀ i, C.leftOnly i → C.col i ∈ M) :
    4 ≤ finrank K S + finrank K M := by
  let A := (K ∙ C.f).prod ((K ∙ C.h).prod (⊥ : Submodule K E))
  let D := C.X.prod ((C.shiftedY φ).prod LinearMap.id)
  let B := C.B.ker.map D
  obtain ⟨z,hz⟩ := H.right_line
  have he : (⊤ : Submodule K (V K × V K × E)) ≤ S ⊔ M ⊔ K ∙ z ⊔ (A ⊔ B) := by
    intro x _
    apply Submodule.span_le.mpr _ (C.full x.1 x.2.1 x.2.2)
    rintro _ ⟨i,rfl⟩
    rcases C.categories i with hi|hi|hi|hi
    · exact mem_sup_left (mem_sup_left (mem_sup_left (ht i hi)))
    · exact mem_sup_left (mem_sup_left (mem_sup_right (hm i hi)))
    · exact mem_sup_left (mem_sup_right (hz i hi))
    have hw : D (C.w i) ∈ B := Submodule.mem_map_of_mem (C.onW hi.1)
    have ha : C.col i - D (C.w i) ∈ A :=
      ⟨C.pure_x hi.1,C.pure_y H.mark hi.2,show C.w i - C.w i = 0 from sub_self _⟩
    exact mem_sup_right (mem_sup.mpr ⟨_,ha,_,hw,sub_add_cancel _ _⟩)
  have := finrank_mono he
  rw [finrank_top,finrank_prod,finrank_prod,dimV,C.plane] at this
  have := dim_join (S ⊔ M ⊔ K ∙ z) (A ⊔ B)
  have := dim_join (S ⊔ M) (K ∙ z)
  have := dim_join S M
  have := dim_join A B
  have := one K z
  have ha : finrank K A ≤ 2 := by
    unfold A
    rw [prod_dim,prod_dim,finrank_span_singleton C.apart.1,
      finrank_span_singleton C.apart.symm.1,finrank_bot]
  have hb : finrank K B ≤ 1 := (Submodule.finrank_map_le _ _).trans H.ker.le
  omega

theorem triple (ht : ∀ i, C.ordinary i → C.col i ∈ S) :
    3 ≤ finrank K S := by
  let M := (⊥ : Lines K).prod ((⊥ : Lines K).prod C.B.ker)
  have he := H.cover ht M fun i hi => by
    rw [col,hi.2,smul_zero,smul_zero]
    exact ⟨zero_mem _,zero_mem _,(H.left hi).1⟩
  unfold M at he
  rw [prod_dim,prod_dim,finrank_bot,H.ker] at he
  omega

theorem left_present (ht : ∀ i, C.ordinary i → C.col i ∈ S)
    (hs : finrank K S ≤ 3) : ∃ i, C.leftOnly i := by
  by_contra! h
  have he := H.cover ht ⊥ fun i hi => False.elim (h i hi)
  rw [finrank_bot] at he
  omega

end Narrow

end

end Lemmata.MatmulRank23.Ternary.Twin.Chart
