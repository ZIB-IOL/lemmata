module

public import Lemmata.MatmulRank23.Ternary.Base
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Tactic.Module

/-!
# Block multiplication and the equality case
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Submodule K (M K)} {P Q : Submodule K (V K)} {p q r : V K}
    {s t u : Set I} {i j : I}
variable [Infinite K]

omit [Field K] in
theorem three_colors {D : Type} [Finite D] (f : K → D) :
    ∃ r s t, r ≠ s ∧ r ≠ t ∧ s ≠ t ∧ f r = f s ∧ f r = f t := by
  obtain ⟨d,hd⟩ := Finite.exists_infinite_fiber f
  have hh := Set.infinite_coe_iff.mp hd
  obtain ⟨r,hr⟩ := hh.nonempty
  obtain ⟨s,hs,hn⟩ := hh.exists_notMem_finset {r}
  obtain ⟨t,ht,hm⟩ := hh.exists_notMem_finset {r,s}
  simp only [Finset.mem_singleton,Finset.mem_insert,not_or] at hn hm
  exact ⟨r,s,t,Ne.symm hn,Ne.symm hm.1,Ne.symm hm.2,(show f r = d from hr).trans
    (show f s = d from hs).symm,(show f r = d from hr).trans (show f t = d from ht).symm⟩

omit [Fintype I] [Infinite K] in
theorem line_recover {E : Type} [AddCommGroup E] [Module K E]
    {A : Submodule K E} {x y : E} {r s : K}
    (hne : r ≠ s) (hr : x + r • y ∈ A) (hs : x + s • y ∈ A) : x ∈ A ∧ y ∈ A := by
  have hy : y ∈ A := by
    refine (A.smul_mem_iff (sub_ne_zero.mpr hne)).mp ?_
    rw [sub_smul,← add_sub_add_left_eq_sub (r • y) (s • y) x]
    exact sub_mem hr hs
  exact ⟨by simpa using sub_mem hr (A.smul_mem r hy),hy⟩

theorem join_support (a : I → M K) (hx : X ∈ S) (hy : Y ∈ S) :
    ∃ Z ∈ S, seen a X ∪ seen a Y ⊆ seen a Z := by
  obtain ⟨r,t,_,hrt,_,_,he,_⟩ := three_colors fun z : K => seen a (X + z • Y)
  refine ⟨X + r • Y,add_mem hx (smul_mem _ _ hy),?_⟩
  intro i hi
  by_contra hn
  have ht := he ▸ hn
  have hh := line_recover (A := (pairing (a i)).ker) hrt (x := X) (y := Y)
    (not_not.mp hn) (not_not.mp ht)
  exact hi.elim (fun h => h hh.1) (fun h => h hh.2)

theorem generic (a : I → M K) (S : Family K) : ∃ X ∈ S, seen a X = active a S := by
  suffices hh : ∀ t : Finset I, ∃ X ∈ S, (↑t : Set I) ∩ active a S ⊆ seen a X by
    obtain ⟨X,hx,h⟩ := hh univ
    exact ⟨X,hx,Set.Subset.antisymm (seen_active a hx) (by simpa using h)⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨0,zero_mem _,by simp⟩
  | @insert i t _ ih =>
    obtain ⟨X,hx,h⟩ := ih
    by_cases hi : i ∈ active a S
    · obtain ⟨Y,hy,hi⟩ := hi
      obtain ⟨Z,hz,he⟩ := join_support a hx hy
      refine ⟨Z,hz,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj.1 with hji|hj'
      · subst j;exact he (Or.inr hi)
      exact he (Or.inl (h ⟨hj',hj.2⟩))
    refine ⟨X,hx,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj.1 with hji|hj'
    · subst j;exact (hi hj.2).elim
    exact h ⟨hj',hj.2⟩

end

section

variable {K I : Type} [Field K] {a b c : I → M K} {X Y Z : M K}
    {S T L : Submodule K (M K)} {P Q : Submodule K (V K)} {p q r : V K}
    {s t u : Set I} {i j : I}

abbrev sectionAt (S : Family K) (p : V K) := S ⊓ byCols (K ∙ p)
abbrev fiber (S : Family K) (p : V K) := S.comap (fan p)

theorem at_iff : X ∈ sectionAt S p ↔ ∃ q ∈ fiber S p, dy p q = X := by
  rw [sectionAt,← fan_image,Submodule.mem_inf]
  exact ⟨by rintro ⟨hx,q,rfl⟩;exact ⟨q,hx,rfl⟩,by rintro ⟨q,hq,rfl⟩;exact ⟨hq,q,rfl⟩⟩

theorem fiber_at (h : q ∈ fiber S p) : dy p q ∈ sectionAt S p :=
  at_iff.mpr ⟨q,h,rfl⟩

theorem fiber_image (S : Family K) (p : V K) :
    (fiber S p).map (fan p) = sectionAt S p := by
  rw [fiber,map_comap_eq,fan_image,inf_comm]

theorem fiber_dim (S : Family K) (hp : p ≠ 0) :
    finrank K (sectionAt S p) = finrank K (fiber S p) := by
  rw [← fiber_image]
  exact dim_inj _ _ (dy_inj hp)

theorem fiber_lower (hs : S ≤ byCols P) (hp : p ∈ P) (hp0 : p ≠ 0) :
    finrank K S + 3 ≤ 3 * finrank K P + finrank K (fiber S p) := by
  have he := finrank_mono (sup_le hs (cols_sub ((span_singleton_le_iff_mem _ _).mpr hp)))
  rw [cols_dim] at he
  have hh := finrank_sup_add_finrank_inf_eq S (byCols (K ∙ p))
  rw [cols_dim,finrank_span_singleton hp0] at hh
  rw [← fiber_dim S hp0,sectionAt]
  omega

theorem slope_apart {x : V K} (hp : Apart K p x) {u v : K} (hne : u ≠ v) :
    Apart K (p + u • x) (p + v • x) := by
  constructor
  · intro h
    exact one_ne_zero ((hp.cancel 1 u (by rwa [one_smul])).1)
  intro h
  obtain ⟨t,ht⟩ := mem_span_singleton.mp h
  have hh := hp.cancel (t-1) (t*u-v) (by
    simp only [sub_smul,one_smul,mul_smul]
    rw [← add_sub_add_comm,← smul_add,ht,sub_self])
  exact hne (by have := sub_eq_zero.mp hh.1;simpa [this] using sub_eq_zero.mp hh.2)

variable [Fintype I]

/-- Choose three different short directions with identical active positions. -/
theorem repeated_fibers [Infinite K] (a : I → M K) (s : Set I) (S : Family K)
    (hp : finrank K P = 2) :
    ∃ p ∈ P, ∃ x ∈ P, ∃ z ∈ P, Apart K p x ∧ Apart K p z ∧ Apart K x z ∧
      s ∩ active a (sectionAt S p) = s ∩ active a (sectionAt S x) ∧
      s ∩ active a (sectionAt S p) = s ∩ active a (sectionAt S z) := by
  obtain ⟨p,hp',x,hx,h⟩ := some_pair hp.ge
  obtain ⟨r,u,v,hru,hrv,huv,he,hf⟩ := three_colors fun t : K =>
    s ∩ active a (sectionAt S (p + t • x))
  exact ⟨_,add_mem hp' (smul_mem _ r hx),_,add_mem hp' (smul_mem _ u hx),_,
    add_mem hp' (smul_mem _ v hx),slope_apart h hru,slope_apart h hrv,
    slope_apart h huv,he,hf⟩

end

section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Submodule K (M K)} {P Q : Submodule K (V K)} {p q r : V K}
    {s t u : Set I} {i j : I}

theorem Gives.add (h : Gives a b c s X) (k : Gives a b c s Y) : Gives a b c s (X+Y) := by
  intro U V
  simp only [Matrix.mul_add,trace_add,add_mul,sum_add_distrib,h U V,k U V]

theorem Gives.smul (h : Gives a b c s X) (t : K) : Gives a b c s (t • X) := by
  intro U V
  simp only [Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul,h U V,Finset.mul_sum]
  simp only [mul_assoc]

def valid (a b c : I → M K) (s : Set I) : Family K where
  carrier := {X | Gives a b c s X}
  zero_mem' := by intro U V;simp
  add_mem' h k := Gives.add h k
  smul_mem' t _ h := Gives.smul h t

theorem Computes.on_section (h : Computes a b c s S) (p : V K) :
    Computes a b c (s ∩ active a (sectionAt S p)) (sectionAt S p) :=
  (h.restrict inf_le_left).shrink Set.inter_subset_left (.refl _)

theorem Computes.section_nonzero (h : Computes a b c t (sectionAt S p))
    (hf : 0 < finrank K (fiber S p)) (hp : p ≠ 0) : 0 < t.ncard := by
  obtain ⟨q,hq,hq'⟩ := nonzero_of_dim hf
  have hh := (h (fiber_at hq)).size
  rw [dy_rank hp hq'] at hh
  omega

theorem Computes.generic_section [Infinite K] (h : Computes a b c s S)
    (ht : t = s ∩ active a (sectionAt S p)) (hf : 0 < finrank K (fiber S p)) (hp : p ≠ 0) :
    ∃ q ∈ fiber S p, q ≠ 0 ∧ t ⊆ seen a (dy p q) := by
  subst t
  obtain ⟨X,hx,he⟩ := generic a (sectionAt S p)
  obtain ⟨q,hq,rfl⟩ := at_iff.mp hx
  refine ⟨q,hq,?_,by rw [he];exact Set.inter_subset_right⟩
  intro hq0
  have hh := (h.on_section p).section_nonzero hf hp
  rw [← he,hq0] at hh
  simp [seen,dy] at hh

theorem Computes.ray_le (h : Computes a b c t (sectionAt S p)) (hf : 0 < finrank K (fiber S p)) :
    byCols (K ∙ p) ≤ hull c t := by
  obtain ⟨q,hq,hq'⟩ := nonzero_of_dim hf
  have := (h (fiber_at hq)).left_space
  rwa [cPart_dy hq'] at this

theorem Computes.short_width {x : V K}
    (h : Computes a b c t (sectionAt S p)) (k : Computes a b c t (sectionAt S x))
    (he : Apart K p x) (hf : 0 < finrank K (fiber S p)) (hg : 0 < finrank K (fiber S x)) :
    6 ≤ width c t := by
  have hh := finrank_mono (sup_le (h.ray_le hf) (k.ray_le hg))
  rwa [← cols_sup,cols_dim,he.dim] at hh

theorem Computes.same_section (h : Computes a b c s S)
    (ht : t = s ∩ active a (sectionAt S p)) : Computes a b c t (sectionAt S p) :=
  ht.symm ▸ h.on_section p

section

variable {E F : Type} [AddCommGroup E] [AddCommGroup F] [Module K E] [Module K F]
  [FiniteDimensional K E] [FiniteDimensional K F]

theorem prod_dim (A : Submodule K E) (B : Submodule K F) :
    finrank K (A.prod B) = finrank K A + finrank K B := by
  rw [(A.prodEquiv B).finrank_eq,finrank_prod]

theorem dim_comap_le (A : Submodule K F) (f : E →ₗ[K] F) :
    finrank K (A.comap f) ≤ finrank K A + finrank K f.ker :=
  (dim_map_le_add f _).trans (Nat.add_le_add_right (finrank_mono (map_comap_le _ _)) _)

theorem dim_synth (c : I → M K) (s : Set I) (L : Family K) :
    finrank K (L.comap (synth c s)) + width c s ≤ finrank K L + s.ncard := by
  have hh := (synth c s).finrank_range_add_finrank_ker
  have he : (synth c s).range = hull c s := sum_image c s
  rw [he,finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard] at hh
  have := dim_comap_le L (synth c s)
  unfold width
  omega

end

omit [Fintype I] in
theorem words_ker (a : I → M K) (s : Set I) :
    finrank K (words a s).ker + width a s = 9 := by
  rw [words,read_ker,add_comm]
  exact perp_dim _

omit [Fintype I] in
theorem scale_cancel (hx : s ⊆ seen a X) {u v : s → K}
    (h : words a s X * u = words a s X * v) : u = v :=
  scale_inj (v := words a s X) (fun i => hx i.property) h

omit [Fintype I] in
theorem scale_eq_zero (hx : s ⊆ seen a X) {u : s → K}
    (h : words a s X * u = 0) : u = 0 :=
  scale_cancel hx (h.trans (mul_zero _).symm)

omit [Fintype I] in
theorem exchange (hx : s ⊆ seen a X) {u v w : s → K}
    (h₁ : words a s Y * u = words a s X * v)
    (h₂ : words a s Z * u = words a s X * w) :
    words a s Z * v = words a s Y * w := by
  apply scale_cancel hx
  rw [mul_left_comm,← h₁,mul_left_comm (words a s X),← h₂,mul_left_comm]

theorem synth_eq (hx : Gives a b c s X) (hy : Gives a b c s Y) {U V : M K}
    (he : words a s X * words b s U = words a s Y * words b s V) : X * U = Y * V := by
  rw [← hx.factor,he,hy.factor]

theorem synth_sub (hx : Gives a b c s X) (hy : Gives a b c s Y)
    (hX : X ∈ byCols P) (hY : Y ∈ byCols P) (U V : M K) :
    words a s X * words b s U - words a s Y * words b s V ∈
      (byCols P).comap (synth c s) := by
  rw [Submodule.mem_comap,map_sub,hx.factor,hy.factor]
  exact sub_mem (cols_sends le_rfl hX U) (cols_sends le_rfl hY V)

variable {x y : V K}

omit [Fintype I] in
theorem rows_perp_of_mul {B : M K} (h : q ᵥ* B = 0) : B ∈ perp (byRows (K ∙ q)) := by
  have he : byRows (K ∙ q) ≤ (pairing B).ker := by
    refine rows_ray.mpr fun p => ?_
    change trace (B * dy p q) = 0
    rw [trace_mul_comm,dy,vecMulVec_mul,h,vecMulVec_zero,trace_zero]
  exact mem_perp.mpr fun _ hY => he hY

theorem tangent_kernel (hp : Apart K p x) (hX : Gives a b c s (dy p q))
    (hY : Gives a b c s (dy p r)) (hZ : Gives a b c s (dy x q + dy p y))
    (hu : s ⊆ seen a (dy p q)) (B C D : M K)
    (h₁ : words a s (dy p r) * words b s B = words a s (dy p q) * words b s C)
    (h₂ : words a s (dy x q + dy p y) * words b s B = words a s (dy p q) * words b s D) :
    B ∈ perp (byRows (K ∙ q ⊔ K ∙ r)) := by
  have he := synth_eq hY hX h₁
  have hf := synth_eq hZ hX h₂
  have hg := synth_eq hZ hY (exchange hu h₁ h₂)
  simp only [dy,Matrix.add_mul,vecMulVec_mul] at he hf hg
  have hq := (dy_cancel hp hf).1
  have hr := (dy_inj hp.1 he).trans (dy_cancel hp hg).1
  rw [rows_sup]
  apply mem_perp.mpr
  intro X hx
  obtain ⟨U,hU,V,hV,rfl⟩ := mem_sup.mp hx
  rw [Matrix.mul_add,trace_add,mem_perp.mp (rows_perp_of_mul hq) U hU,
      mem_perp.mp (rows_perp_of_mul hr) V hV,add_zero]

abbrev Trio (K : Type) := M K × M K × M K
abbrev firstArg : Trio K →ₗ[K] M K := LinearMap.fst K _ _
abbrev secondArg : Trio K →ₗ[K] M K := (LinearMap.fst K _ _).comp (LinearMap.snd K _ _)
abbrev thirdArg : Trio K →ₗ[K] M K := (LinearMap.snd K _ _).comp (LinearMap.snd K _ _)

abbrev mix (a b : I → M K) (s : Set I) (X : M K) := (scale (words a s X)).comp (words b s)

def checks (a b : I → M K) (s : Set I) (X Y Z : M K) : Trio K →ₗ[K] (s → K) × (s → K) :=
  ((mix a b s Y).comp firstArg - (mix a b s X).comp secondArg).prod
    ((mix a b s Z).comp firstArg - (mix a b s X).comp thirdArg)

omit [Fintype I] in
theorem checks_mem (B C D : M K) :
    (B,C,D) ∈ (checks a b s X Y Z).ker ↔
      words a s Y * words b s B = words a s X * words b s C ∧
      words a s Z * words b s B = words a s X * words b s D := by
  rw [checks,LinearMap.ker_prod,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.mem_ker,
    LinearMap.sub_apply,LinearMap.sub_apply,sub_eq_zero,sub_eq_zero]
  rfl

omit [Fintype I] in
theorem checks_null (hu : s ⊆ seen a X) :
    (checks a b s X Y Z).ker ⊓ firstArg.ker ≤
      (⊥ : Family K).prod ((words b s).ker.prod (words b s).ker) := by
  rintro ⟨B,C,D⟩ ⟨h,hB⟩
  have he : B = 0 := hB
  subst B
  obtain ⟨h₁,h₂⟩ := (checks_mem _ _ _).mp h
  rw [map_zero,mul_zero] at h₁ h₂
  exact ⟨rfl,scale_eq_zero hu h₁.symm,scale_eq_zero hu h₂.symm⟩

theorem checks_rank (hX : Gives a b c s X) (hY : Gives a b c s Y) (hZ : Gives a b c s Z)
    (hx : X ∈ byCols P) (hy : Y ∈ byCols P) (hx' : X ∈ byCols Q) (hz : Z ∈ byCols Q) :
    finrank K (checks a b s X Y Z).range + 2 * width c s ≤
      2 * s.ncard + 3 * finrank K P + 3 * finrank K Q := by
  have he : (checks a b s X Y Z).range ≤
      ((byCols P).comap (synth c s)).prod ((byCols Q).comap (synth c s)) := by
    rintro _ ⟨⟨B,C,D⟩,rfl⟩
    exact ⟨synth_sub hY hX hy hx B C,synth_sub hZ hX hz hx' B D⟩
  have hh := finrank_mono he
  rw [prod_dim] at hh
  have h₁ := dim_synth c s (byCols P)
  have h₂ := dim_synth c s (byCols Q)
  rw [cols_dim] at h₁ h₂
  omega

omit [Fintype I] in
theorem checks_kernel_dim (hu : s ⊆ seen a X) (h : (checks a b s X Y Z).ker.map firstArg ≤ L) :
    finrank K (checks a b s X Y Z).ker + 2 * width b s ≤ finrank K L + 18 := by
  have hh := finrank_mono (checks_null (b := b) (Y := Y) (Z := Z) hu)
  rw [prod_dim,prod_dim,finrank_bot] at hh
  have := dim_map firstArg (checks a b s X Y Z).ker
  have := finrank_mono h
  have := words_ker b s
  omega

/-- Three contractions suffice. X has full support, Y varies its row,
and Z is tangent to the dyads in a direction moving its column. -/
theorem tangent_bound (hp : Apart K p x) (hq : Apart K q r)
    (hX : Gives a b c s (dy p q)) (hY : Gives a b c s (dy p r))
    (hZ : Gives a b c s (dy x q + dy p y)) (hu : s ⊆ seen a (dy p q)) :
    width b s + width c s ≤ s.ncard + 1 := by
  let f := checks a b s (dy p q) (dy p r) (dy x q + dy p y)
  let L := perp (byRows (K ∙ q ⊔ K ∙ r))
  have hl : f.ker.map firstArg ≤ L := by
    rintro _ ⟨⟨B,C,D⟩,h,rfl⟩
    obtain ⟨h₁,h₂⟩ := (checks_mem _ _ _).mp h
    exact tangent_kernel hp hX hY hZ hu B C D h₁ h₂
  have hn := checks_kernel_dim hu hl
  have he : finrank K L = 3 := by
    have hh := perp_dim (byRows (K ∙ q ⊔ K ∙ r))
    rw [rows_dim,hq.dim] at hh
    unfold L;omega
  rw [he] at hn
  have hi := checks_rank hX hY hZ (dy_cols (mem_span_singleton_self p) _)
    (dy_cols (mem_span_singleton_self p) _)
    (dy_cols (mem_sup_left (T := K ∙ x) (mem_span_singleton_self p)) _)
    (add_mem (dy_cols (mem_sup_right (mem_span_singleton_self x)) _)
      (dy_cols (mem_sup_left (mem_span_singleton_self p)) _))
  rw [finrank_span_singleton hp.1,hp.dim] at hi
  have hr := f.finrank_range_add_finrank_ker
  have hd : finrank K (Trio K) = 27 := by
    unfold Trio;rw [finrank_prod,finrank_prod,dimM]
  rw [hd] at hr
  unfold f at hr
  omega

end

section

variable {K I : Type} [Field K] {a b c : I → M K} {X Y Z : M K}
    {S T L : Submodule K (M K)} {P Q : Submodule K (V K)} {p q r : V K}
    {s t u : Set I} {i j : I}

theorem three_planes {A B C : Lines K} (hc : 2 ≤ finrank K C) :
    A ≤ B ⊔ C ∨ B ≤ A ⊔ C := by
  by_cases ht : B ⊔ C = ⊤
  · exact Or.inl (ht.symm ▸ le_top)
  have he : finrank K (B ⊔ C : Lines K) < 3 := by
    have := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ht)
    rwa [finrank_top,dimV] at this
  have hh : C = B ⊔ C := Submodule.eq_of_le_of_finrank_eq le_sup_right
    (le_antisymm (finrank_mono le_sup_right) (by omega))
  exact Or.inr (le_trans (show B ≤ C from le_sup_left.trans hh.ge) le_sup_right)

theorem tangent_in {x z : V K} (hP : finrank K P = 2)
    (hp : p ∈ P) (hx : x ∈ P) (hz : z ∈ P) (hpx : Apart K p x) (hpz : Apart K p z)
    (hxT : sectionAt S x ≤ T) (hzT : sectionAt S z ≤ T)
    (hq : q ∈ fiber S x ⊔ fiber S z) : ∃ y, dy x q + dy p y ∈ T := by
  obtain ⟨a,b,rfl⟩ := hpx.expand hP hp hx hz
  have hb : b ≠ 0 := by
    intro he
    exact hpz.2 (mem_span_singleton.mpr ⟨a,by rw [he,zero_smul,add_zero]⟩)
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hq
  have h₁ := hxT (fiber_at hu)
  have h₂ := T.smul_mem b⁻¹ (hzT (fiber_at hv))
  refine ⟨(b⁻¹*a) • v,?_⟩
  rw [dy,dy,vecMulVec_add,vecMulVec_smul]
  rw [dy,add_vecMulVec,smul_vecMulVec,smul_vecMulVec,smul_add,inv_smul_smul₀ hb,← mul_smul] at h₂
  rw [add_assoc,add_comm (vecMulVec x v)]
  exact add_mem h₁ h₂

variable [Fintype I]

theorem Computes.plane_step [Infinite K] {x z : V K} (h : Computes a b c s S)
    (hP : finrank K P = 2) (hp : p ∈ P) (hx : x ∈ P) (hz : z ∈ P)
    (hpx : Apart K p x) (hpz : Apart K p z)
    (hp' : 2 ≤ finrank K (fiber S p)) (hx' : 2 ≤ finrank K (fiber S x))
    (hf : fiber S p ≤ fiber S x ⊔ fiber S z)
    (ht : t = s ∩ active a (sectionAt S p))
    (hu : t = s ∩ active a (sectionAt S x))
    (hv : t = s ∩ active a (sectionAt S z)) :
    width b s + 5 ≤ s.ncard := by
  obtain ⟨q,hq,hq0,hseen⟩ := h.generic_section ht (by omega) hpx.1
  obtain ⟨r,hr,hqr⟩ := pair_inside hp' hq hq0
  have h₁ := h.same_section ht
  have h₂ := h.same_section hu
  have h₃ := h.same_section hv
  obtain ⟨y,hy⟩ := tangent_in (T := valid a b c t) hP hp hx hz hpx hpz
    (fun _ hw => h₂ hw) (fun _ hw => h₃ hw) (hf hq)
  have hsize := tangent_bound hpx hqr (h₁ (fiber_at hq)) (h₁ (fiber_at hr)) hy hseen
  have := h₁.short_width h₂ hpx (by omega) (by omega)
  have := width_drop b (show t ⊆ s by rw [ht];exact Set.inter_subset_left)
  omega

theorem Computes.double [Infinite K] (h : Computes a b c s S)
    (hP : finrank K P = 2) (bound : ∀ u ∈ P, u ≠ 0 → 2 ≤ finrank K (fiber S u)) :
    width b s + 5 ≤ s.ncard := by
  obtain ⟨p,hp,x,hx,z,hz,hpx,hpz,hxz,he,hf⟩ := repeated_fibers a s S hP
  have hp' := bound p hp hpx.1
  have hx' := bound x hx hpx.ne
  rcases three_planes (A := fiber S p) (B := fiber S x) (bound z hz hxz.ne) with hh|hh
  · exact h.plane_step hP hp hx hz hpx hpz hp' hx' hh rfl he hf
  exact h.plane_step hP hx hp hz hpx.symm hxz hx' hp' hh he rfl hf

theorem Computes.four [Infinite K] (h : Computes a b c s S)
    (hP : finrank K P = 2) (hl : S ≤ byCols P) (hd : 4 ≤ finrank K S) :
    width b s + 3 ≤ s.ncard := by
  obtain ⟨p,hp,x,hx,_,_,hpx,_,_,he,_⟩ := repeated_fibers a s S hP
  have hp' := fiber_lower hl hp hpx.1
  have hx' := fiber_lower hl hx hpx.ne
  obtain ⟨q,hq,hq0,hseen⟩ := h.generic_section rfl (by omega) hpx.1
  have h₁ := h.on_section p
  have h₂ := h.same_section he
  have hh := (h₁ (fiber_at hq)).factor_rank hseen
  rw [dy_rank hpx.1 hq0] at hh
  have := h₁.short_width h₂ hpx (by omega) (by omega)
  have := width_drop b (Set.inter_subset_left (s := s) (t := active a (sectionAt S p)))
  omega

end

section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Submodule K (M K)} {P Q : Submodule K (V K)} {p q r : V K}
    {s t u : Set I} {i j : I}

theorem Computes.right_full (h : Computes a b c s S) (hr : finrank K (rightDirs S) = 3) :
    width b s = 9 := by
  have hh := h.right_dim
  rw [hr] at hh
  exact le_antisymm (width_le_dim b s) hh

theorem Computes.size_pos (h : Computes a b c s S) (hd : 0 < finrank K S) : 0 < s.ncard := by
  obtain ⟨X,hx,hx'⟩ := nonzero_of_dim hd
  have := rank_nonzero hx'
  have := (h hx).size
  omega

theorem Computes.remove_one (h : Computes a b c s S) (_hi : i ∈ s) :
    ∃ T ≤ S, finrank K S ≤ finrank K T + 1 ∧ Computes a b c (s \ {i}) T := by
  let T := S ⊓ perp (hull a {i})
  refine ⟨T,inf_le_left,?_,?_⟩
  · have hh := dim_inter S (perp (hull a {i}))
    rw [dimM] at hh
    have := perp_dim (hull a {i})
    have hw : width a {i} ≤ 1 := by rw [← Set.ncard_singleton i];exact width_le _ _
    unfold width at hw
    unfold T
    omega
  intro X hx
  refine (h hx.1).shrink Set.sdiff_subset ?_
  rintro j ⟨hj,hj'⟩
  refine ⟨hj,fun he => ?_⟩
  exact hj' (mem_perp_hull.mp hx.2 j he)

theorem Computes.five [Infinite K] (h : Computes a b c s S)
    (hP : finrank K P = 2) (hl : S ≤ byCols P) (hd : 5 ≤ finrank K S) :
    14 ≤ s.ncard := by
  have hh := h.double hP (by
    intro u hu hu0
    have := fiber_lower hl hu hu0
    omega)
  rw [h.right_full (block_long hP hl hd)] at hh
  exact hh

variable (I) in
theorem cost_five [Infinite K] (hP : finrank K P = 2) (hl : S ≤ byCols P)
    (hd : 5 ≤ finrank K S) : Cost I S 14 :=
  fun _ _ _ _ h => h.five hP hl hd

variable (I) in
theorem cost_block [Infinite K] (hp : finrank K P = 2) : Cost I (byCols P) 15 := by
  intro a b c s h
  have he : finrank K (byCols P) = 6 := by rw [cols_dim,hp]
  obtain ⟨i,hi⟩ := (Set.ncard_pos (Set.toFinite s)).mp (h.size_pos (by omega))
  obtain ⟨T,ht,hd,hh⟩ := h.remove_one hi
  have := hh.five hp ht (by omega)
  have := delete_size hi
  omega

variable (I) in
theorem cost_square [Infinite K] (hp : finrank K P = 2) (hq : finrank K Q = 2) :
    Cost I (rectangle P Q) 11 := by
  intro a b c s h
  have hh := h.double hp (by
    intro u hu _
    have hl : Q ≤ fiber (rectangle P Q) u := fun _ hq' => dy_rect hu hq'
    exact hq.ge.trans (finrank_mono hl))
  obtain ⟨p,hp',hp0⟩ := nonzero_of_dim (A := P) (by omega)
  have he : byRows Q ≤ hull b s := by
    refine rows_le_iff.mpr fun q hq' u => ?_
    have hl := (h (dy_rect hp' hq')).right_space
    rw [rPart_dy hp0] at hl
    exact rows_ray.mp hl u
  have hw := finrank_mono he
  rw [rows_dim,hq] at hw
  change 3 * 2 ≤ width b s at hw
  omega

variable (I) in
theorem cost_wide_four [Infinite K] (hP : finrank K P = 2) (hl : S ≤ byCols P)
    (hd : 4 ≤ finrank K S) (hr : finrank K (rightDirs S) = 3) : Cost I S 12 := by
  intro a b c s h
  have hh := h.four hP hl hd
  rw [h.right_full hr] at hh
  exact hh

variable (I) in
theorem cost_four [Infinite K] (hP : finrank K P = 2) (hl : S ≤ byCols P)
    (hd : 4 ≤ finrank K S) : Cost I S 11 := by
  intro a b c s h
  have he := rect_bound hP hl
  have hh := (rightDirs S).finrank_le
  rw [dimV] at hh
  by_cases hr : finrank K (rightDirs S) = 3
  · exact Nat.le_trans (by decide : 11 ≤ 12) (cost_wide_four I hP hl hd hr h)
  have hr' : finrank K (rightDirs S) = 2 := by omega
  exact cost_square I hP hr' ((rect_full hP hl (by omega) hr').symm ▸ h)

end

section

variable {K I : Type} [Field K] {a b c : I → M K} {X Y Z : M K}
    {S T L : Submodule K (M K)} {P Q : Submodule K (V K)} {p q r : V K}
    {s t u : Set I} {i j : I}
variable {E : Type} [Field E] (f : K →+* E)

abbrev up (X : M K) : M E := X.map f
abbrev spread (S : Family K) : Family E := Submodule.span E (up f '' S)

theorem up_trace (X : M K) : trace (up f X) = f (trace X) := by
  simp [trace,up,map_sum]

theorem up_mul (X Y : M K) : up f (X * Y) = up f X * up f Y := Matrix.map_mul

theorem up_smul (t : K) (X : M K) : up f (t • X) = f t • up f X := by
  ext i j;simp [up]

theorem in_spread (hx : X ∈ S) : up f X ∈ spread f S :=
  Submodule.subset_span ⟨_,hx,rfl⟩

theorem spread_le {U : Family E} :
    spread f S ≤ U ↔ ∀ X ∈ S, up f X ∈ U := by
  simp [spread,span_le,Set.subset_def]

theorem spread_mono (h : S ≤ T) : spread f S ≤ spread f T :=
  (spread_le f).mpr fun _ hx => in_spread f (h hx)

theorem spread_perp (S : Family K) : spread f (perp S) ≤ perp (spread f S) := by
  refine (spread_le f).mpr fun X hx => ?_
  have he : spread f S ≤ (pairing (up f X)).ker := by
    refine (spread_le f).mpr fun Y hy => ?_
    change trace (up f X * up f Y) = 0
    rw [← up_mul,up_trace,mem_perp.mp hx Y hy,map_zero]
  exact mem_perp.mpr fun _ hy => he hy

theorem up_mem : up f X ∈ spread f S ↔ X ∈ S := by
  refine ⟨fun h => ?_,in_spread f⟩
  rw [← perp_perp S,mem_perp']
  intro Y hy
  have he := mem_perp.mp (spread_perp f S (in_spread f hy)) (up f X) h
  rwa [← up_mul,up_trace,map_eq_zero_iff f f.injective] at he

theorem spread_diff (h : S ≤ T) :
    finrank K T + finrank E (spread f S) ≤ finrank E (spread f T) + finrank K S := by
  induction S using WellFounded.induction (measure (fun S : Family K => finrank K T - finrank K S)).wf with
  | h S ih =>
    by_cases hd : finrank K T ≤ finrank K S
    · have := finrank_mono (spread_mono f h);omega
    obtain ⟨X,hx,hx'⟩ := outside (lt_of_not_ge hd)
    let L := S ⊔ K ∙ X
    have hl : L ≤ T := sup_le h ((span_singleton_le_iff_mem _ _).mpr hx)
    have he : finrank K L = finrank K S + 1 := dim_extend hx'
    have hlt : spread f S < spread f L := by
      refine lt_of_le_not_ge (spread_mono f le_sup_left) fun hn => hx' ((up_mem f).mp ?_)
      exact hn (in_spread f (mem_sup_right (mem_span_singleton_self X)))
    have hh := ih L (show finrank K T - finrank K L < finrank K T - finrank K S by omega) hl
    have := finrank_lt_finrank_of_lt hlt
    omega

theorem spread_dim (S : Family K) : finrank E (spread f S) = finrank K S := by
  have h₁ := spread_diff f (bot_le : ⊥ ≤ S)
  have h₂ := spread_diff f (le_top : S ≤ ⊤)
  have h₃ := (spread f ⊤).finrank_le
  rw [finrank_bot] at h₁
  rw [finrank_top,dimM] at h₂
  rw [dimM] at h₃
  omega

abbrev upList (a : I → M K) := up f ∘ a

theorem up_hull (a : I → M K) (s : Set I) :
    hull (upList f a) s = spread f (hull a s) := by
  refine le_antisymm (hull_le.mpr fun _ hi => in_spread f (mem_hull _ hi)) ?_
  refine (spread_le f).mpr fun X hx => ?_
  change (X.map f) ∈ _
  induction hx using Submodule.span_induction with
  | mem X hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    exact mem_hull (upList f a) hi
  | zero => rw [Matrix.map_zero _ (map_zero f)];exact zero_mem _
  | add X Y _ _ hx hy =>
    rw [Matrix.map_add _ (map_add f)];exact add_mem hx hy
  | smul t X _ hx =>
    change up f (t • X) ∈ _
    rw [up_smul]
    exact smul_mem _ _ hx

theorem up_width (a : I → M K) (s : Set I) :
    width (upList f a) s = width a s := by
  rw [width,up_hull,spread_dim]

theorem spread_ann (S : Family K) : spread f (perp S) = perp (spread f S) := by
  refine Submodule.eq_of_le_of_finrank_eq (spread_perp f S) ?_
  have h := perp_dim (spread f S)
  rw [spread_dim] at h
  rw [spread_dim]
  have := perp_dim S
  omega

theorem spread_sup (S T : Family K) :
    spread f (S ⊔ T) = spread f S ⊔ spread f T := by
  refine le_antisymm ((spread_le f).mpr ?_) (sup_le (spread_mono f le_sup_left)
    (spread_mono f le_sup_right))
  intro X hx
  obtain ⟨Y,hy,Z,hz,rfl⟩ := mem_sup.mp hx
  rw [up,Matrix.map_add _ (map_add f)]
  exact mem_sup.mpr ⟨_,in_spread f hy,_,in_spread f hz,rfl⟩

theorem spread_inf (S T : Family K) :
    spread f (S ⊓ T) = spread f S ⊓ spread f T := by
  have he := le_inf (spread_mono f (inf_le_left : S ⊓ T ≤ S))
    (spread_mono f (inf_le_right : S ⊓ T ≤ T))
  refine Submodule.eq_of_le_of_finrank_eq he ?_
  have h₁ := finrank_sup_add_finrank_inf_eq (spread f S) (spread f T)
  have h₂ := finrank_sup_add_finrank_inf_eq S T
  rw [← spread_sup,spread_dim,spread_dim,spread_dim] at h₁
  rw [spread_dim]
  omega

abbrev upVec (p : V K) : V E := f ∘ p
abbrev grow (P : Lines K) : Lines E := Submodule.span E (upVec f '' P)

theorem up_dy (p q : V K) : up f (dy p q) = dy (upVec f p) (upVec f q) := by
  ext i j;exact map_mul f _ _

theorem up_unit (i : Axis) : upVec f (Pi.single i (1 : K)) = Pi.single i 1 := by
  funext j
  simp [upVec,Pi.single_apply,apply_ite f]

theorem grow_le {U : Lines E} :
    grow f P ≤ U ↔ ∀ p ∈ P, upVec f p ∈ U := by
  simp [grow,span_le,Set.subset_def]

theorem up_cols (hx : X ∈ byCols P) : up f X ∈ byCols (grow f P) :=
  fun i => (grow_le f).mp le_rfl _ (mem_cols.mp hx i)
theorem up_rows (hx : X ∈ byRows Q) : up f X ∈ byRows (grow f Q) :=
  fun i => (grow_le f).mp le_rfl _ (mem_rows.mp hx i)

theorem span_units {U : Lines E} (h : ∀ i, Pi.single i (1 : E) ∈ U) (x : V E) : x ∈ U := by
  have he : x = ∑ i, x i • Pi.single i (1 : E) := by
    funext j;simp [Finset.sum_apply,Pi.single_apply]
  rw [he]
  exact sum_mem fun i _ => smul_mem _ _ (h i)

theorem spread_cols (P : Lines K) :
    spread f (byCols P) = byCols (grow f P) := by
  refine le_antisymm ((spread_le f).mpr fun _ hx => up_cols f hx) ?_
  let U := spread f (byCols P)
  refine cols_le_iff.mpr fun p hp q => ?_
  have h : grow f P ≤ (turn U).comap (fan q) := by
    refine (grow_le f).mpr fun x hx => ?_
    change fan q (upVec f x) ∈ turn U
    rw [turn_mem,fan_apply,dy,transpose_vecMulVec]
    refine span_units (U := U.comap (fan (upVec f x))) ?_ q
    intro i
    change dy (upVec f x) (Pi.single i 1) ∈ U
    rw [← up_unit f,← up_dy]
    exact in_spread f (dy_cols hx _)
  have he : fan q p ∈ turn U := h hp
  rwa [turn_mem,fan_apply,dy,transpose_vecMulVec] at he

theorem grow_dim (P : Lines K) : finrank E (grow f P) = finrank K P := by
  have hh := spread_dim f (byCols P)
  rw [spread_cols,cols_dim,cols_dim] at hh
  omega

theorem spread_rows (Q : Lines K) :
    spread f (byRows Q) = byRows (grow f Q) :=
  Submodule.eq_of_le_of_finrank_eq ((spread_le f).mpr fun _ hx => up_rows f hx)
    (by rw [spread_dim,rows_dim,rows_dim,grow_dim])

theorem spread_rectangle (P Q : Lines K) :
    spread f (rectangle P Q) = rectangle (grow f P) (grow f Q) := by
  rw [rectangle,spread_inf,spread_rows,spread_cols]

end

section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Submodule K (M K)} {P Q : Submodule K (V K)} {p q r : V K}
    {s t u : Set I} {i j : I}
variable {E : Type} [Field E] (f : K →+* E)

theorem Gives.up_gives (h : Gives a b c s X) :
    Gives (upList f a) (upList f b) (upList f c) s (up f X) := by
  apply gives_iff_out.mpr
  intro Y
  induction Y using Matrix.induction_on' with
  | h_zero => simp
  | h_add Y Y' hy hy' =>
    simp only [trace_add,mul_add,add_smul,sum_add_distrib,hy,hy']
  | h_std_basis i j t =>
    have hh := congrArg (f.mapMatrix (m := Axis)) (h.out (single i j 1))
    rw [map_sum] at hh
    have hf (Y : M K) : f.mapMatrix Y = up f Y := rfl
    simp only [hf,up_mul,up_smul,map_mul,← up_trace] at hh
    have hu : up f (single i j 1) = single i j 1 := by rw [up,map_single,map_one]
    rw [hu] at hh
    have he : single i j t = t • single i j 1 := by simp
    rw [he,Matrix.mul_smul,hh,Finset.smul_sum]
    simp only [upList,Function.comp_apply,Matrix.mul_smul,trace_smul,smul_eq_mul,← mul_smul]
    apply sum_congr rfl
    intro k _
    rw [mul_left_comm]

theorem Computes.extend (h : Computes a b c s S) :
    Computes (upList f a) (upList f b) (upList f c) s (spread f S) :=
  have hh : spread f S ≤ valid (upList f a) (upList f b) (upList f c) s :=
    (spread_le f).mpr fun _ hx => (h hx).up_gives f
  fun _ hx => hh hx

theorem Cost.descend {n : ℕ} (h : Cost I (spread f S) n) : Cost I S n :=
  fun _ _ _ _ hc => h (hc.extend f)

abbrev extension (K : Type) [Field K] := algebraMap K (AlgebraicClosure K)

variable (I) in
theorem block_lb (hp : finrank K P = 2) : Cost I (byCols P) 15 := by
  apply Cost.descend (extension K)
  rw [spread_cols]
  exact cost_block I ((grow_dim _ _).trans hp)

variable (I) in
theorem square_lb (hp : finrank K P = 2) (hq : finrank K Q = 2) :
    Cost I (rectangle P Q) 11 := by
  apply Cost.descend (extension K)
  rw [spread_rectangle]
  exact cost_square I ((grow_dim _ _).trans hp) ((grow_dim _ _).trans hq)

variable (I) in
theorem five_lb (hp : finrank K P = 2) (hl : S ≤ byCols P)
    (hd : 5 ≤ finrank K S) : Cost I S 14 := by
  apply Cost.descend (extension K)
  apply cost_five I ((grow_dim (extension K) _).trans hp)
  · rw [← spread_cols]
    exact spread_mono _ hl
  rwa [spread_dim]

variable (I) in
theorem four_lb (hp : finrank K P = 2) (hl : S ≤ byCols P)
    (hd : 4 ≤ finrank K S) : Cost I S 11 := by
  apply Cost.descend (extension K)
  apply cost_four I ((grow_dim (extension K) _).trans hp)
  · rw [← spread_cols]
    exact spread_mono _ hl
  rwa [spread_dim]

theorem Computes.long_lb (h : Computes a b c s S)
    (hp : finrank K P = 2) (hl : S ≤ byCols P) (hd : 4 ≤ finrank K S) :
    width b s + 3 ≤ s.ncard := by
  have hh := (h.extend (extension K)).four ((grow_dim _ _).trans hp)
    ((spread_mono _ hl).trans (spread_cols _ _).le) (by rwa [spread_dim])
  rwa [up_width] at hh

variable (I) in
theorem wide_four_lb (hp : finrank K P = 2) (hl : S ≤ byCols P)
    (hd : 4 ≤ finrank K S) (hr : finrank K (rightDirs S) = 3) : Cost I S 12 := by
  intro a b c s h
  have hh := h.long_lb hp hl hd
  rw [h.right_full hr] at hh
  exact hh

end

section

variable {K I : Type} [Field K] {a b c : I → M K} {X Y Z : M K}
    {S T L : Submodule K (M K)} {P Q : Submodule K (V K)} {p q r : V K}
    {s t u : Set I} {i j : I}

def normal (P : Lines K) : Lines K where
  carrier := {q | ∀ p ∈ P, q ⬝ᵥ p = 0}
  zero_mem' := by intro p _;simp
  add_mem' hu hv p hp := by rw [add_dotProduct,hu p hp,hv p hp,add_zero]
  smul_mem' a _ hu p hp := by rw [smul_dotProduct,hu p hp,smul_zero]

theorem normal_mem : q ∈ normal P ↔ ∀ p ∈ P, q ⬝ᵥ p = 0 := Iff.rfl

theorem perp_cols (P : Lines K) : perp (byCols P) = byRows (normal P) := by
  ext X
  constructor
  · intro hx i p hp
    have := mem_perp.mp hx _ (dy_cols hp (Pi.single i 1))
    rwa [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_single_one] at this
  intro hx
  have he : byCols P ≤ (pairing X).ker := by
    refine cols_le_iff.mpr fun p hp q => ?_
    have hh : X *ᵥ p = 0 := funext fun i => normal_mem.mp (mem_rows.mp hx i) p hp
    change trace (X * dy p q) = 0
    rw [dy,mul_vecMulVec,hh,zero_vecMulVec,trace_zero]
  exact mem_perp.mpr fun _ hy => he hy

theorem turn_perp (S : Family K) : turn (perp S) = perp (turn S) := by
  ext X
  rw [turn_mem,mem_perp,mem_perp]
  exact ⟨fun h Y hy => (read_flip X Yᵀ).symm.trans (h _ (turn_mem.mp hy)),
    fun h Y hy => (read_flip X Y).trans (h Yᵀ (turn_mem.mpr hy))⟩

theorem perp_rows (Q : Lines K) : perp (byRows Q) = byCols (normal Q) := by
  rw [← turn_cols,← turn_perp,perp_cols,turn_rows]

theorem normal_dim (P : Lines K) : finrank K P + finrank K (normal P) = 3 := by
  have hh := perp_dim (byCols P)
  rw [perp_cols,cols_dim,rows_dim] at hh
  omega

@[simp] theorem normal_normal (P : Lines K) : normal (normal P) = P := by
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · intro p hp q hq
    rw [dotProduct_comm]
    exact normal_mem.mp hq p hp
  have := normal_dim P
  have := normal_dim (normal P)
  omega

theorem perp_hull_le_rows (h : byCols P ≤ hull a s) :
    perp (hull a s) ≤ byRows (normal P) := by
  rw [← perp_cols];exact perp_anti h

theorem perp_hull_le_cols (h : byRows P ≤ hull a s) :
    perp (hull a s) ≤ byCols (normal P) := by
  rw [← perp_rows];exact perp_anti h

theorem perp_scope (a : I → M K) (s : Set I) :
    active a (perp (hull a s)) ⊆ sᶜ := by
  rintro i ⟨X,hx,hi⟩ hs
  exact hi (mem_perp_hull.mp hx i hs)

theorem flip_subset (h : S ≤ T) : turn S ≤ turn T :=
  fun _ hx => turn_mem.mpr (h (turn_mem.mp hx))

end

section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Submodule K (M K)} {P Q : Submodule K (V K)} {p q r : V K}
    {s t u : Set I} {i j : I}

omit [Fintype I] in
theorem line_shape (hp : finrank K P = 1) : ∃ p ≠ 0, P = K ∙ p := by
  obtain ⟨p,hp',hp0⟩ := nonzero_of_dim (A := P) (by omega)
  exact ⟨p,hp0,(Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hp')
    ((finrank_span_singleton hp0).trans hp.symm)).symm⟩

omit [Fintype I] in
theorem plane_normal (hp : finrank K P = 1) : finrank K (normal P) = 2 := by
  have := normal_dim P
  omega

omit [Fintype I] in
theorem normal_line (hp : finrank K P = 2) : finrank K (normal P) = 1 := by
  have := normal_dim P
  omega

omit [Fintype I] in
theorem column_ruling_dim (hp : finrank K P = 1) (hs : S ≤ byCols P) :
    finrank K S ≤ finrank K (rightDirs S) := by
  obtain ⟨p,h0,rfl⟩ := line_shape hp
  have hl : S ≤ rectangle (K ∙ p) (rightDirs S) := le_inf hs (right_min.mp le_rfl)
  rw [ray_rectangle _ h0] at hl
  exact (finrank_mono hl).trans (finrank_map_le _ _)

theorem Computes.on_ruling (h : Computes a b c s S) (hp : finrank K P = 1) (hs : S ≤ byCols P) :
    3 * finrank K S ≤ s.ncard :=
  (Nat.mul_le_mul_left _ (column_ruling_dim hp hs)).trans (h.right_dim.trans (width_le _ _))

theorem Computes.on_row_ruling (h : Computes a b c s S) (hp : finrank K P = 1)
    (hs : S ≤ byRows P) : 3 * finrank K S ≤ s.ncard := by
  rw [← turn_dim]
  exact h.flip.on_ruling hp (flip_subset hs)

theorem Formula.on_orthogonal (h : Formula a b c) (hs : hull a s ≤ S) :
    Computes a b c sᶜ (perp S) := by
  refine h.computes ?_
  rintro i ⟨X,hx,hi⟩ hs'
  exact hi (mem_perp'.mp hx _ (hs (mem_hull a hs')))

theorem Formula.opposite_computes (h : Formula a b c) (s : Set I) :
    Computes a b c sᶜ (perp (hull a s)) := h.on_orthogonal le_rfl

theorem Formula.holds_left (h : Formula a b c) (hs : byCols P ≤ hull a s)
    (hp : finrank K P = 2) : 27 ≤ sᶜ.ncard + 3 * width a s := by
  have hh := (h.opposite_computes s).on_row_ruling (normal_line hp) (perp_hull_le_rows hs)
  have he : width a s + finrank K (perp (hull a s)) = 9 := perp_dim _
  omega

theorem Computes.has_plane (h : Computes a b c s S) (hp : finrank K P = 2)
    (hs : S ≤ byCols P) (hd : 4 ≤ finrank K S) : byCols P ≤ hull c s := by
  have he := left_min.mpr hs
  have hh : finrank K S ≤ 3 * finrank K (leftDirs S) := by
    rw [← cols_dim];exact finrank_mono (left_min.mp le_rfl)
  have hm : finrank K (leftDirs S) ≤ finrank K P := finrank_mono he
  have hdim : finrank K (leftDirs S) = finrank K P := by omega
  have ht := Submodule.eq_of_le_of_finrank_eq he hdim
  rw [← ht]
  exact h.left_dirs

theorem ncardSum (s : Set I) : ∑ i, (if i ∈ s then 1 else 0 : ℕ) = s.ncard := by
  rw [sum_boole,Nat.cast_id,Set.ncard_eq_toFinset_card']
  congr 1
  ext i;simp

theorem wtSum (a : I → M K) (X : M K) :
    wt a X = ∑ i, (if trace (a i * X) ≠ 0 then 1 else 0 : ℕ) := by
  rw [wt,← ncardSum]
  apply sum_congr rfl
  intro i _;split <;> simp_all [seen]

section

variable [Fintype K] (hK : Fintype.card K = 3)
include hK

omit [Fintype I] in
theorem ternary_count {E : Type} [AddCommGroup E] [Module K E] [Fintype E]
    (f : E →ₗ[K] K) (hf : ∃ x, f x ≠ 0) :
    3 * ∑ x, (if f x ≠ 0 then 1 else 0 : ℕ) = 2 * 3 ^ finrank K E := by
  have h0 : 0 < finrank K f.range := by
    obtain ⟨x,hx⟩ := hf
    by_contra! h
    have := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    have he : f x ∈ f.range := ⟨x,rfl⟩
    rw [this] at he
    exact hx he
  have h1 := f.range.finrank_le
  rw [finrank_self] at h1
  have h2 := f.finrank_range_add_finrank_ker
  have h3 : finrank K E = finrank K f.ker + 1 := by omega
  rw [sum_boole,Nat.cast_id,← Fintype.card_subtype,
    Fintype.card_subtype_compl (fun x => f x = 0),Module.card_eq_pow_finrank (K := K)]
  have he : Fintype.card {x // f x = 0} = 3 ^ finrank K f.ker := by
    have := Module.natCard_eq_pow_finrank (K := K) (V := f.ker)
    rw [Nat.card_eq_fintype_card (α := K),hK] at this
    exact (Nat.card_eq_fintype_card (α := {x // f x = 0})).symm.trans this
  rw [he,hK,h3,pow_succ]
  omega

omit [Fintype I] in
theorem term_sum (a : I → M K) (S : Family K) (i : I) :
    3 * ∑ X : S, (if trace (a i * X.val) ≠ 0 then 1 else 0 : ℕ) =
      2 * 3 ^ finrank K S * (if i ∈ active a S then 1 else 0) := by
  split
  next hi =>
    rw [mul_one]
    obtain ⟨X,hx,hxi⟩ := hi
    exact ternary_count hK ((pairing (a i)).domRestrict S) ⟨⟨X,hx⟩,hxi⟩
  next hi =>
    have he (X : S) : trace (a i * X.val) = 0 := mem_perp.mp (inactive.mp hi) X X.property
    simp [he]

theorem total_weight (a : I → M K) (S : Family K) :
    3 * ∑ X : S, wt a X.val = 2 * 3 ^ finrank K S * (active a S).ncard := by
  simp only [wtSum]
  rw [sum_comm,Finset.mul_sum,← ncardSum,Finset.mul_sum]
  exact sum_congr rfl fun i _ => term_sum hK a S i

theorem weight_average {d : ℕ} (hs : active a S ⊆ s)
    (hd : ∀ X ∈ S, X ≠ 0 → d ≤ wt a X) :
    3 * ((3 ^ finrank K S - 1) * d) ≤ 2 * 3 ^ finrank K S * s.ncard := by
  have hh : ∑ X : S, (if X ≠ 0 then 1 else 0 : ℕ) * d ≤ ∑ X : S, wt a X.val := by
    apply Finset.sum_le_sum
    intro X _
    split
    next hx => rw [one_mul];exact hd X X.property fun he => hx (Subtype.ext he)
    next => simp
  rw [← sum_mul,sum_boole,Nat.cast_id,← Fintype.card_subtype,
    Fintype.card_subtype_compl (fun X => X = 0),Fintype.card_subtype_eq,
    Module.card_eq_pow_finrank (K := K),hK] at hh
  exact (Nat.mul_le_mul_left 3 hh).trans ((total_weight hK a S).le.trans
    (Nat.mul_le_mul_left _ (Set.ncard_mono hs)))

end

def Heavy (a : I → M K) (d : ℕ) : Prop := ∀ X : M K, X.rank = 1 → d ≤ wt a X
def Pure (S : Family K) : Prop := ∀ X ∈ S, X ≠ 0 → X.rank = 1

section

variable {d e : ℕ}

theorem Formula.initial (h : Formula a b c) : Heavy a 3 := by
  intro X hx
  have hh := h.weight X
  rwa [hx,mul_one] at hh

omit [Fintype I] in
theorem Heavy.flip (h : Heavy a d) : Heavy (flipList a) d := by
  intro X hx
  have he : seen (flipList a) X = seen a Xᵀ := by
    ext i
    change trace ((a i)ᵀ * X) ≠ 0 ↔ _
    rw [read_flip];rfl
  rw [wt,he]
  exact h Xᵀ (by rwa [rank_transpose])

omit [Fintype I] in
theorem pure_cols (hp : finrank K P = 1) (hs : S ≤ byCols P) : Pure S :=
  fun _ hx h0 => le_antisymm ((rank_le_cols (hs hx)).trans hp.le) (rank_nonzero h0)

omit [Fintype I] in
theorem pure_rows (hp : finrank K P = 1) (hs : S ≤ byRows P) : Pure S :=
  fun _ hx h0 => le_antisymm ((rank_le_rows (hs hx)).trans hp.le) (rank_nonzero h0)

theorem Heavy.mono_support (h : Heavy a d) (hx : X.rank = 1) (hs : seen a X ⊆ s) :
    d ≤ s.ncard := (h X hx).trans (Set.ncard_mono hs)

variable [Fintype K] (hK : Fintype.card K = 3)
include hK

/-- The projective counts for a test space of dimension one, two or three. -/
theorem counts (hs : active a S ⊆ s) (h : ∀ X ∈ S, X ≠ 0 → d ≤ wt a X) :
    (finrank K S = 1 → d ≤ s.ncard) ∧ (finrank K S = 2 → 4*d ≤ 3*s.ncard) ∧
    (finrank K S = 3 → 13*d ≤ 9*s.ncard) := by
  have hh := weight_average hK hs h
  refine ⟨?_,?_,?_⟩ <;> intro he <;> rw [he] at hh <;> norm_num at hh <;> omega

theorem Heavy.counts (h : Heavy a d) (hu : Pure S) (hs : active a S ⊆ s) :
    (finrank K S = 1 → d ≤ s.ncard) ∧ (finrank K S = 2 → 4*d ≤ 3*s.ncard) ∧
    (finrank K S = 3 → 13*d ≤ 9*s.ncard) :=
  Lemmata.MatmulRank23.Ternary.counts hK hs (fun X hx h0 => h X (hu X hx h0))

theorem Heavy.max (h : Heavy a d) : 13*d ≤ 9*Fintype.card I := by
  let p : V K := fun _ => 1
  have hp : p ≠ 0 := by intro he;exact one_ne_zero (congrFun he 0)
  have he := h.counts hK (pure_cols (finrank_span_singleton hp) le_rfl)
    (Set.subset_univ _)
  simpa only [Set.ncard_univ,Nat.card_eq_fintype_card] using
    he.2.2 (by rw [cols_dim,finrank_span_singleton hp])

end

omit [Fintype I] in
theorem dim_perp_hull (a : I → M K) (s : Set I) :
    width a s + finrank K (perp (hull a s)) = 9 := perp_dim _

omit [Fintype I] in
theorem plane_width (hp : finrank K P = 2) (hs : byCols P ≤ hull a s) :
    6 ≤ width a s := by
  have hh := finrank_mono hs
  rwa [cols_dim,hp] at hh

omit [Fintype I] in
theorem plane_width' (hp : finrank K P = 2) (hs : byRows P ≤ hull a s) :
    6 ≤ width a s := by
  have hh := finrank_mono hs
  rwa [rows_dim,hp] at hh

section

variable {d : ℕ} [Fintype K] (hK : Fintype.card K = 3)
include hK

theorem Heavy.plane (h : Heavy a d) (hp : finrank K P = 2) (hs : byCols P ≤ hull a s) :
    6 ≤ width a s ∧
    (width a s = 6 → 13*d ≤ 9*sᶜ.ncard) ∧
    (width a s = 7 → 4*d ≤ 3*sᶜ.ncard) ∧
    (width a s = 8 → d ≤ sᶜ.ncard) := by
  have he := h.counts hK (pure_rows (normal_line hp) (perp_hull_le_rows hs)) (perp_scope a s)
  have := dim_perp_hull a s
  exact ⟨plane_width hp hs,fun _ => he.2.2 (by omega),
    fun _ => he.2.1 (by omega),fun _ => he.1 (by omega)⟩

theorem Heavy.plane' (h : Heavy a d) (hp : finrank K P = 2) (hs : byRows P ≤ hull a s) :
    6 ≤ width a s ∧
    (width a s = 6 → 13*d ≤ 9*sᶜ.ncard) ∧
    (width a s = 7 → 4*d ≤ 3*sᶜ.ncard) ∧
    (width a s = 8 → d ≤ sᶜ.ncard) := by
  have he := h.counts hK (pure_cols (normal_line hp) (perp_hull_le_cols hs)) (perp_scope a s)
  have := dim_perp_hull a s
  exact ⟨plane_width' hp hs,fun _ => he.2.2 (by omega),
    fun _ => he.2.1 (by omega),fun _ => he.1 (by omega)⟩

end

structure MinBound (a b c : I → M K) (d : ℕ) : Prop where
  formula : Formula a b c
  fst : Heavy a d
  snd : Heavy b d
  trd : Heavy c d

section

variable {d : ℕ}

theorem MinBound.cycle (h : MinBound a b c d) : MinBound b c a d :=
  ⟨h.formula.cycle,h.snd,h.trd,h.fst⟩

theorem MinBound.flip (h : MinBound a b c d) :
    MinBound (flipList a) (flipList c) (flipList b) d :=
  ⟨h.formula.flip,h.fst.flip,h.trd.flip,h.snd.flip⟩

omit [Fintype I] in
theorem seen_transpose (a : I → M K) (X : M K) : seen (flipList a) Xᵀ = seen a X := by
  ext i
  simp only [seen,Set.mem_ofPred_eq,flipList,read_flip,transpose_transpose]

omit [Fintype I] in
theorem wt_transpose (a : I → M K) (X : M K) : wt (flipList a) Xᵀ = wt a X := by
  rw [wt,seen_transpose]

variable [Fintype K] (hK : Fintype.card K = 3)
include hK

theorem MinBound.fourteen (h : MinBound a b c d)
    (hn : 3 * Fintype.card I < 33 + 4*d) (hp : finrank K P = 2)
    (hl : S ≤ byCols P) (hd : 4 ≤ finrank K S) :
    14 ≤ (active a S).ncard := by
  have hc := h.formula.computes (Set.Subset.refl (active a S))
  have hk := four_lb I hp hl hd
  have ht := hk hc
  have hm := ncard_parts (active a S)
  have he := h.trd.plane hK hp (hc.has_plane hp hl hd)
  have hh : 8 ≤ width c (active a S) := by omega
  by_cases hr : finrank K (rightDirs S) = 3
  · have := (wide_four_lb I hp hl hd hr).output hc (cols_sends hl)
    rw [cols_dim,hp] at this
    omega
  have hr' : finrank K (rightDirs S) = 2 := by
    have := rect_bound hp hl
    have hj := (rightDirs S).finrank_le
    rw [dimV] at hj
    omega
  have hb := h.snd.plane' hK hr' hc.right_dirs
  have hf := hk.joint hc (.refl _) hl (right_min.mp le_rfl)
  rw [hp,hr'] at hf
  omega

theorem MinBound.small_of_five (h : MinBound a b c d) (hx : X.rank = 1)
    (hn : 3 * Fintype.card I < 33 + 4*d) (hw : width b (seen a X) ≤ 5) :
    wt a X + 14 ≤ Fintype.card I := by
  have hl := (h.formula.gives (Set.Subset.refl (seen a X))).right_space
  have he := dim_perp_hull b (seen a X)
  have hh := h.cycle.fourteen hK hn (plane_normal ((rPart_dim X).trans hx))
    (perp_hull_le_cols hl) (by omega)
  have := hh.trans (Set.ncard_mono (perp_scope b (seen a X)))
  have := ncard_parts (seen a X)
  unfold wt;omega

end

section

variable {d : ℕ} [Fintype K] (hK : Fintype.card K = 3)
include hK

omit [Fintype I] in
theorem nz_size (S : Family K) :
    (∑ X : S, (if X ≠ 0 then 1 else 0 : ℕ)) = 3 ^ finrank K S - 1 := by
  rw [sum_boole,Nat.cast_id,← Fintype.card_subtype,
    Fintype.card_subtype_compl (fun X => X = 0),Fintype.card_subtype_eq,
    Module.card_eq_pow_finrank (K := K),hK]

omit [Fintype I] in
theorem sub_size (S T : Family K) :
    ∑ X : S, (if X.val ∈ T then 1 else 0 : ℕ) ≤ 3 ^ finrank K T := by
  rw [sum_boole,Nat.cast_id,← Fintype.card_subtype]
  have hh : Fintype.card T = 3 ^ finrank K T := by
    rw [Module.card_eq_pow_finrank (K := K),hK]
  rw [← hh]
  exact Fintype.card_le_of_injective (fun X => ⟨X.val.val,X.property⟩)
    fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun t : T => t.val) he))

theorem pencil_tight (hs : finrank K S = 2) (ha : (active a S).ncard ≤ 8)
    (hm : ∀ X ∈ S, X ≠ 0 → 6 ≤ wt a X) (hx : X ∈ S) : wt a X ≤ 6 := by
  by_contra! h
  have hh : ∑ Y : S, (if Y ≠ 0 then 1 else 0 : ℕ) * 6 < ∑ Y : S, wt a Y.val := by
    apply Finset.sum_lt_sum
    · intro Y _
      split
      · next hy => rw [one_mul];exact hm _ Y.property fun he => hy (Subtype.ext he)
      simp
    refine ⟨⟨X,hx⟩,mem_univ _,?_⟩
    change (if (⟨X,hx⟩ : S) ≠ 0 then 1 else 0 : ℕ) * 6 < wt a X
    split <;> omega
  rw [← sum_mul,nz_size hK,hs] at hh
  have ht := total_weight hK a S
  rw [hs] at ht
  omega

end

end

section

variable {K I : Type} [Field K] [Fintype I] {u v w f g : I → K}

abbrev Space (K I : Type) [Field K] := Submodule K (I → K)

section

variable {E F : Type} [AddCommGroup E] [AddCommGroup F] [Module K E] [Module K F]
    [FiniteDimensional K F] {A : Submodule K E}
    {B U : Submodule K F}

theorem dim_ann (l : E →ₗ[K] Dual K F)
    (hi : ∀ x ∈ A, (∀ y : F, l x y = 0) → x = 0)
    (ho : ∀ x ∈ A, ∀ y ∈ B, l x y = 0) :
    finrank K A + finrank K B ≤ finrank K F := by
  let r := l.domRestrict A
  have hr : r.range ≤ B.dualAnnihilator := by
    rintro _ ⟨x,rfl⟩
    exact (mem_dualAnnihilator _).mpr (ho _ x.property)
  have he : Function.Injective r := LinearMap.ker_eq_bot.mp
    (LinearMap.ker_eq_bot'.mpr fun x hx => Subtype.ext (hi _ x.property
      fun y => DFunLike.congr_fun hx y))
  have hh := finrank_mono hr
  rw [LinearMap.finrank_range_of_inj he] at hh
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq B
  omega

end

theorem dot_move (u v w : I → K) : (u * v) ⬝ᵥ w = v ⬝ᵥ (u * w) := by
  apply sum_congr rfl
  intro i _
  simp only [Pi.mul_apply]
  ring

theorem zero_of_dot (h : ∀ v : I → K, u ⬝ᵥ v = 0) : u = 0 := by
  funext i
  exact (dotProduct_single_one u i).symm.trans (h _)

theorem code_orth {A B : Space K I} (h : ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ y = 0) :
    finrank K A + finrank K B ≤ Fintype.card I := by
  rw [← finrank_fintype_fun_eq_card K]
  exact dim_ann (dotProductBilin K K) (fun _ _ hx => zero_of_dot hx) h

abbrev DoubleWord (K I : Type) := (I → K) × (I → K)

def alternating : DoubleWord K I →ₗ[K] Dual K (DoubleWord K I) where
  toFun x :=
    { toFun := fun y => x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1
      map_add' := by intros;simp [dotProduct_add];ring
      map_smul' := by intros;simp [dotProduct_smul,mul_sub] }
  map_add' := by intros;apply LinearMap.ext;intro;simp [add_dotProduct];ring
  map_smul' := by intros;apply LinearMap.ext;intro;simp [smul_dotProduct,mul_sub]

theorem alternating_faithful (x : DoubleWord K I) (h : ∀ y, alternating x y = 0) : x = 0 := by
  change ∀ y : DoubleWord K I, x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1 = 0 at h
  exact Prod.ext (zero_of_dot fun v => by simpa using h (0,v))
    (zero_of_dot fun v => by simpa using h (v,0))

section

variable (A B : Space K I) (m : V K →ₗ[K] (I → K))

def conductor : Space K I where
  carrier := {u | ∀ q, m q * u ∈ A}
  zero_mem' := by intro q;rw [mul_zero];exact zero_mem _
  add_mem' hu hv q := by rw [mul_add];exact add_mem (hu q) (hv q)
  smul_mem' a _ hu q := by rw [mul_smul_comm];exact smul_mem _ _ (hu q)

def multiplied : Space K I := ⨆ q : V K, A.map (scale (m q))

omit [Fintype I] in
theorem mult_mem {q : V K} (hu : u ∈ A) : m q * u ∈ multiplied A m :=
  (le_iSup (fun v => A.map (scale (m v))) q) (show m q * u ∈ A.map (scale (m q))
    from ⟨u,hu,rfl⟩)

omit [Fintype I] in
theorem mult_le : multiplied A m ≤ B ↔ ∀ q, ∀ u ∈ A, m q * u ∈ B := by
  rw [multiplied,iSup_le_iff]
  exact ⟨fun h q u hu => h q ⟨u,hu,rfl⟩,by rintro h q _ ⟨u,hu,rfl⟩;exact h q u hu⟩

omit [Fintype I] in
theorem conductor_le {q : V K} (hq : m q = 1) : conductor A m ≤ A := by
  intro u hu
  have he : m q * u ∈ A := hu q
  rwa [hq,one_mul] at he

theorem mult_orth (h : ∀ q, ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ (m q * y) = 0)
    (x : I → K) (hx : x ∈ A) (y : I → K) (hy : y ∈ multiplied B m) : x ⬝ᵥ y = 0 :=
  have hh : multiplied B m ≤ (dotProductBilin K K x).ker :=
    (mult_le B _ m).mpr fun q _ hv => h q _ hx _ hv
  hh hy

omit [Fintype I] in
theorem complete_three {q : V K} (hq : q ≠ 0) :
    ∃ r t : V K, ∀ S : Lines K, q ∈ S → r ∈ S → t ∈ S → S = ⊤ := by
  obtain ⟨r,_,h⟩ := pair_inside (A := (⊤ : Lines K)) (by rw [finrank_top,dimV];decide) mem_top hq
  obtain ⟨t,_,ht⟩ := outside (A := ⊤) (B := K ∙ q ⊔ K ∙ r) (by rw [finrank_top,dimV,h.dim];decide)
  refine ⟨r,t,fun S hq hr ht' => ?_⟩
  have he : K ∙ q ⊔ K ∙ r ⊔ K ∙ t ≤ S := sup_le
    (sup_le ((span_singleton_le_iff_mem _ _).mpr hq) ((span_singleton_le_iff_mem _ _).mpr hr))
    ((span_singleton_le_iff_mem _ _).mpr ht')
  have hh := finrank_mono he
  rw [dim_extend ht,h.dim] at hh
  exact eq_top_of_finrank_eq (le_antisymm S.finrank_le (by rw [dimV];exact hh))

abbrev cubed (A : Space K I) := A × A × A

def differences (f g : I → K) : cubed A →ₗ[K] DoubleWord K I where
  toFun x := (f * x.1.val - x.2.1.val,g * x.1.val - x.2.2.val)
  map_add' := by intros;apply Prod.ext <;> simp [mul_add] <;> abel
  map_smul' := by intros;apply Prod.ext <;> simp [smul_sub]

def headWord : cubed A →ₗ[K] (I → K) := A.subtype.comp (LinearMap.fst K _ _)

omit [Fintype I] in
theorem differences_inj (f g : I → K) :
    Function.Injective ((headWord A).domRestrict (differences A f g).ker) := by
  rintro ⟨⟨x,y,z⟩,h⟩ ⟨⟨u,v,w⟩,k⟩ he
  change x.val = u.val at he
  change (f * x.val - y.val, g * x.val - z.val) = (0,0) at h
  change (f * u.val - v.val, g * u.val - w.val) = (0,0) at k
  simp only [he,Prod.mk.injEq,sub_eq_zero] at h k
  exact Subtype.ext (Prod.ext (Subtype.ext he)
    (Prod.ext (Subtype.ext (h.1.symm.trans k.1)) (Subtype.ext (h.2.symm.trans k.2))))

theorem difference_bound {q r t : V K} (hq : m q = 1)
    (hqrt : ∀ S : Lines K, q ∈ S → r ∈ S → t ∈ S → S = ⊤) :
    3 * finrank K A ≤ finrank K (differences A (m r) (m t)).range + finrank K (conductor A m) := by
  let d := differences A (m r) (m t)
  have he : ((headWord A).domRestrict d.ker).range ≤ conductor A m := by
    rintro _ ⟨⟨⟨x,y,z⟩,h⟩,rfl⟩
    change (m r * x.val - y.val, m t * x.val - z.val) = (0,0) at h
    simp only [Prod.mk.injEq,sub_eq_zero] at h
    let S := A.comap ((scale x.val).comp m)
    have hh : S = ⊤ := by
      apply hqrt
      · change x.val * m q ∈ A
        rw [hq,mul_one];exact x.property
      · change x.val * m r ∈ A
        rw [mul_comm,h.1];exact y.property
      change x.val * m t ∈ A
      rw [mul_comm,h.2];exact z.property
    intro v
    change m v * x.val ∈ A
    rw [mul_comm]
    exact (show v ∈ S by rw [hh];exact mem_top)
  have hj := finrank_mono he
  rw [LinearMap.finrank_range_of_inj (differences_inj A (m r) (m t))] at hj
  have hh := d.finrank_range_add_finrank_ker
  have h3 : finrank K (cubed A) = 3 * finrank K A := by
    unfold cubed
    rw [finrank_prod,finrank_prod];omega
  rw [h3] at hh
  exact hh.ge.trans (Nat.add_le_add_left hj _)

theorem conductor_bound {q : V K} (hq : m q = 1) (hq0 : q ≠ 0)
    (h : ∀ q, ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ (m q * y) = 0) :
    3 * finrank K A + 3 * finrank K B ≤ 2 * Fintype.card I +
      finrank K (conductor A m) + finrank K (conductor B m) := by
  obtain ⟨r,t,hqrt⟩ := complete_three hq0
  have ho : ∀ x ∈ (differences A (m r) (m t)).range,
      ∀ y ∈ (differences B (m r) (m t)).range, alternating x y = 0 := by
    rintro _ ⟨⟨x,y,z⟩,rfl⟩ _ ⟨⟨u,v,w⟩,rfl⟩
    have hh (i : A) (j : B) : i.val ⬝ᵥ j.val = 0 := by
      simpa only [hq,one_mul] using h q _ i.property _ j.property
    have he (v : V K) (i : A) (j : B) : i.val ⬝ᵥ (m v * j.val) = 0 :=
      h v _ i.property _ j.property
    change (m r * x.val - y.val) ⬝ᵥ (m t * u.val - w.val) -
      (m t * x.val - z.val) ⬝ᵥ (m r * u.val - v.val) = 0
    simp only [sub_dotProduct,dotProduct_sub,dot_move,he,hh]
    rw [mul_left_comm];ring
  have hu := dim_ann (K := K) (A := (differences A (m r) (m t)).range)
    (B := (differences B (m r) (m t)).range) alternating (fun x _ => alternating_faithful x) ho
  have hd : finrank K (DoubleWord K I) = 2 * Fintype.card I := by
    unfold DoubleWord
    rw [finrank_prod,finrank_fintype_fun_eq_card];omega
  rw [hd] at hu
  have := difference_bound A m hq hqrt
  have := difference_bound B m hq hqrt
  omega

end

def silent (i : I) := (LinearMap.proj i : (I → K) →ₗ[K] K).ker

variable {A B C : Space K I} {m : V K →ₗ[K] (I → K)}

theorem silent_loss (A : Space K I) (i : I) :
    finrank K A ≤ finrank K (A ⊓ silent i : Space K I) + 1 := by
  let f : (I → K) →ₗ[K] K := LinearMap.proj i
  have hh := dim_map f A
  have := (A.map f).finrank_le
  rw [finrank_self] at this
  change finrank K A ≤ finrank K (A ⊓ f.ker : Space K I) + 1
  omega

/-- Kill at most dim C coordinates of A so that every multiple of a
surviving word which belongs to C vanishes. -/
theorem avoid_pivots (A C : Space K I) :
    ∃ T ≤ A, finrank K A ≤ finrank K T + finrank K C ∧
      ∀ w ∈ T, ∀ f, f * w ∈ C → f * w = 0 := by
  induction C using WellFounded.induction (measure (fun C : Space K I => finrank K C)).wf
      generalizing A with
  | h C ih =>
    by_cases hz : C = ⊥
    · subst C;exact ⟨A,le_rfl,by simp,fun _ _ _ h => h⟩
    obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h0
    have he : C ⊓ silent i < C :=
      lt_of_le_not_ge inf_le_left (fun h => hi (h hx).2)
    have hh := finrank_lt_finrank_of_lt he
    obtain ⟨T,ht,hh',hT⟩ := ih _ hh (A ⊓ silent i)
    refine ⟨T,ht.trans inf_le_left,?_,fun w hw f hf => hT w hw f ⟨hf,?_⟩⟩
    · have := silent_loss A i
      omega
    change f i * w i = 0
    rw [show w i = 0 from (ht hw).2,mul_zero]

theorem quotient_dim (h : C ≤ B) :
    finrank K (B.map C.mkQ) + finrank K C = finrank K B := by
  have := dim_map C.mkQ B
  rwa [ker_mkQ,inf_eq_right.mpr h] at this

def multQuot (w : I → K) (m : V K →ₗ[K] (I → K)) (C : Space K I) :
    V K →ₗ[K] ((I → K) ⧸ C) := C.mkQ.comp ((scale w).comp m)

omit [Fintype I] in
theorem multQuot_apply (w : I → K) (v : V K) :
    multQuot w m C v = C.mkQ (m v * w) := congrArg C.mkQ (mul_comm w (m v))

def insideMult {w : I → K} (C : Space K I) (hw : w ∈ conductor B m) :
    V K →ₗ[K] (B.map C.mkQ) :=
  (multQuot w m C).codRestrict _ fun v => ⟨_,hw v,(multQuot_apply w v).symm⟩

omit [Fintype I] in
theorem inside_apply {w : I → K} (hw : w ∈ conductor B m) (v : V K) :
    (insideMult C hw v).val = C.mkQ (m v * w) := multQuot_apply w v

/- A nonzero vector on which two maps become proportional. -/
omit [Fintype I] in
theorem meets_pencil {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [IsAlgClosed K] (hd : finrank K E = 3) (f g : V K →ₗ[K] E) (hf : Function.Injective f) :
    ∃ (t : K) (v : V K), v ≠ 0 ∧ g v = t • f v := by
  let e := LinearEquiv.ofInjectiveOfFinrankEq f hf (dimV.trans hd.symm)
  obtain ⟨t,ht⟩ := Module.End.exists_eigenvalue (e.symm.toLinearMap.comp g)
  obtain ⟨v,hv⟩ := ht.exists_hasEigenvector
  refine ⟨t,v,hv.2,?_⟩
  have he : e.symm (g v) = t • v := hv.apply_eq_smul
  exact (e.symm_apply_eq.mp he).trans (map_smul e _ _)

theorem conductor_upper [IsAlgClosed K] (hcb : C ≤ B)
    (hd : finrank K B = finrank K C + 3)
    (hfill : ∀ w ∈ B, ∀ v, v ≠ 0 → m v * w = 0 → w ∈ C)
    {q : V K} (hq : m q = 1) :
    finrank K (conductor B m) ≤ finrank K C + 1 := by
  obtain ⟨T,ht,he,havoid⟩ := avoid_pivots (conductor B m) C
  have hh (w) (hw : w ∈ T) (v) (hv : v ≠ 0) (h : m v * w ∈ C) : w = 0 := by
    have hc := hfill w (conductor_le B m hq (ht hw)) v hv (havoid w hw _ h)
    simpa using havoid w hw 1 (by rwa [one_mul])
  by_contra! hlarge
  obtain ⟨w,hw,u,hu,h⟩ := some_pair (A := T) (by omega)
  have hi : Function.Injective (insideMult C (ht hw)) := by
    intro x y heq
    have he' := congrArg Subtype.val heq
    rw [inside_apply,inside_apply] at he'
    by_contra hne
    refine h.1 (hh _ hw (x-y) (sub_ne_zero.mpr hne) ?_)
    rw [← Submodule.Quotient.mk_eq_zero,← mkQ_apply,map_sub,sub_mul,map_sub,he',sub_self]
  have h3 := quotient_dim hcb
  obtain ⟨t,v,hv,hvu⟩ := meets_pencil (by omega)
    (insideMult C (ht hw)) (insideMult C (ht hu)) hi
  have hq' := congrArg Subtype.val hvu
  rw [coe_smul_of_tower,inside_apply,inside_apply] at hq'
  have hz : u - t • w = 0 := hh _ (T.sub_mem hu (T.smul_mem t hw)) v hv (by
    rw [← Submodule.Quotient.mk_eq_zero,← mkQ_apply,mul_sub,mul_smul_comm,map_sub,map_smul,hq',sub_self])
  exact h.2 (mem_span_singleton.mpr ⟨t,(sub_eq_zero.mp hz).symm⟩)

end

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {P Q : Lines K} {p q r x : V K} {s : Set I}

/-- Reads in the short slot annihilating the block with column space P. -/
def exteriorTests (c : I → M K) (s : Set I) (P : Lines K) : Space K s :=
  (perp (byCols P)).map (words c s)

/-- Reads on the first input restricted to the ruling along p. -/
def exteriorFan (a : I → M K) (s : Set I) (p : V K) : V K →ₗ[K] (s → K) :=
  (words a s).comp (fan p)

omit [Fintype I] in
theorem exteriorFan_apply (a : I → M K) (s : Set I) (p q : V K) :
    exteriorFan a s p q = words a s (dy p q) := rfl

omit [Fintype I] in
theorem exteriorFan_at (a : I → M K) (s : Set I) (p q : V K) (i : s) :
    exteriorFan a s p q i = (a i *ᵥ p) ⬝ᵥ q := by
  change trace (a i * dy p q) = _
  rw [dy,mul_vecMulVec,trace_vecMulVec]

omit [Fintype I] in
theorem exteriorTests_dim (hc : byCols P ≤ hull c s) :
    finrank K (exteriorTests c s P) + 3 * finrank K P = width c s := by
  have hh := dim_map (words c s) (perp (byCols P))
  rw [words,read_ker,inf_eq_right.mpr (perp_anti hc)] at hh
  have he := perp_dim (byCols P)
  rw [cols_dim] at he
  have := perp_dim (hull c s)
  unfold exteriorTests words width
  omega

omit [Fintype I] in
theorem exteriorTests_anti (c : I → M K) (s : Set I) (h : P ≤ Q) :
    exteriorTests c s Q ≤ exteriorTests c s P :=
  Submodule.map_mono (perp_anti (cols_sub h))

theorem Computes.exterior_dim (h : Computes a b c s (byCols P)) (hP : finrank K P = 2) :
    finrank K (exteriorTests c s P) + 6 = width c s := by
  have := exteriorTests_dim (h.has_plane hP le_rfl (by rw [cols_dim,hP];decide))
  rwa [hP] at this

theorem Gives.words_dot (h : Gives a b c s X) (Y Z : M K) :
    words b s Y ⬝ᵥ (words a s X * words c s Z) = trace (X * Y * Z) := by
  rw [h,dotProduct]
  rw [sum_subtype (p := (· ∈ s)) s.toFinset (fun i => Set.mem_toFinset)
    (fun i => trace (a i * X) * trace (b i * Y) * trace (c i * Z))]
  apply sum_congr rfl
  intro i _
  change trace (b i * Y) * (trace (a i * X) * trace (c i * Z)) = _
  ring

theorem Computes.exterior_zero (h : Computes a b c s (byCols P)) (hp : p ∈ P)
    (hp' : p ∈ Q) (q : V K) (x : s → K) (hx : x ∈ (words b s).range)
    (y : s → K) (hy : y ∈ exteriorTests c s Q) :
    x ⬝ᵥ (exteriorFan a s p q * y) = 0 := by
  obtain ⟨Y,rfl⟩ := hx
  obtain ⟨Z,hz,rfl⟩ := hy
  rw [exteriorFan_apply,(h (dy_cols hp q)).words_dot]
  exact mem_perp'.mp hz _ (cols_sends le_rfl (dy_cols hp' q) Y)

theorem Computes.exterior_orth (h : Computes a b c s (byCols P)) (hp : p ∈ P)
    (x : s → K) (hx : x ∈ (words b s).range) (y : s → K)
    (hy : y ∈ multiplied (exteriorTests c s P) (exteriorFan a s p)) : x ⬝ᵥ y = 0 :=
  mult_orth _ _ _ (h.exterior_zero hp hp) x hx y hy

theorem Computes.exterior_full (h : Computes a b c s (byCols P)) (hp : p ∈ P)
    (hp0 : p ≠ 0) : width b s = 9 := by
  have he : byRows (⊤ : Lines K) ≤ hull b s := by
    refine rows_le_iff.mpr fun q _ x => ?_
    have hh := (h (dy_cols hp q)).right_space
    rw [rPart_dy hp0] at hh
    exact rows_ray.mp hh _
  have := finrank_mono he
  rw [rows_dim,finrank_top,dimV] at this
  exact le_antisymm (width_le_dim b s) this

/-- The extra word products cut down the available functionals. An explicit
function on tests need only be linear in the argument yielding the function. -/
theorem exterior_kernel_bound {F : Type} [AddCommGroup F] [Module K F]
    (f : (I → K) →ₗ[K] F) (R : M K →ₗ[K] F) (inj : Function.Injective R)
    (w : M K →ₗ[K] (I → K)) (A H N E : Space K I)
    (ha : ∀ x ∈ A, ∀ y ∈ H, x ⬝ᵥ y = 0)
    (hn : N ≤ A) (hn' : N ≤ f.ker)
    (he : E ≤ ((A.map f).comap R).map w) :
    finrank K E + finrank K H + finrank K N ≤ Fintype.card I := by
  have h₁ := (finrank_mono he).trans (finrank_map_le _ _)
  have h₂ := finrank_mono (map_comap_le R (A.map f))
  rw [dim_inj _ R inj] at h₂
  have h₃ := dim_map f A
  have h₄ := finrank_mono (le_inf hn hn')
  have := code_orth ha
  omega

/-- All responses to tests vanishing on the ruling of p. -/
abbrev ExteriorResponse (K : Type) [Field K] (p : V K) :=
  V K → perp (byCols (K ∙ p)) → K

def exteriorValue (p x : V K) : M K →ₗ[K] ExteriorResponse K p where
  toFun Y v Z := trace (dy x v * Y * Z.val)
  map_add' := by intros;funext v Z;simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' := by intros;funext v Z;simp

def exteriorEval (a c : I → M K) (s : Set I) (p : V K) :
    (s → K) →ₗ[K] ExteriorResponse K p where
  toFun w v Z := w ⬝ᵥ (exteriorFan a s p v * words c s Z.val)
  map_add' := by intros;funext v Z;simp [add_dotProduct]
  map_smul' := by intros;funext v Z;simp [smul_dotProduct]

omit [Fintype I] in
theorem exteriorValue_inj (h : Apart K p x) : Function.Injective (exteriorValue p x) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro Y hy
  have hz (v : V K) : v ᵥ* Y = 0 := by
    have hc : dy x v * Y ∈ byCols (K ∙ p) := by
      rw [← perp_perp (byCols (K ∙ p)), mem_perp]
      exact fun Z hz => congrFun (congrFun hy v) ⟨Z,hz⟩
    rw [dy,vecMulVec_mul] at hc
    exact by_contra fun hn => h.2 ((dy_cols_iff hn).mp hc)
  ext i j
  have hu := hz (Pi.single i 1)
  rw [single_one_vecMul] at hu
  exact congrFun hu j

def exteriorAnn (H : Space K I) : Space K I :=
  H.dualAnnihilator.comap (dotProductBilin K K)

theorem exteriorAnn_mem {H : Space K I} {w : I → K} :
    w ∈ exteriorAnn H ↔ ∀ u ∈ H, w ⬝ᵥ u = 0 := mem_dualAnnihilator _

/-- Multipliers normalized by an everywhere nonzero member of the family. -/
def ratio (f : V K →ₗ[K] (I → K)) (q : V K) : V K →ₗ[K] (I → K) :=
  (scale (f q)⁻¹).comp f

omit [Fintype I] in
theorem ratio_apply (f : V K →ₗ[K] (I → K)) (q v : V K) :
    ratio f q v = (f q)⁻¹ * f v := rfl

omit [Fintype I] in
theorem ratio_one {f : V K →ₗ[K] (I → K)} (hu : ∀ i, f q i ≠ 0) : ratio f q q = 1 := by
  funext i
  exact inv_mul_cancel₀ (hu i)

omit [Fintype I] in
theorem ratio_mul {f : V K →ₗ[K] (I → K)} (hu : ∀ i, f q i ≠ 0) (v : V K) :
    ratio f q v * f q = f v := by
  rw [ratio_apply,mul_right_comm,← ratio_apply,ratio_one hu,one_mul]

/-- Pull a family of long inputs back along the change from p to x. The
symmetry in v and r follows from the factorization through the ruling p. -/
theorem Computes.exterior_move (h : Computes a b c s (byCols P))
    (hp : p ∈ P) (hp0 : p ≠ 0) (hx : x ∈ P) (y : s → K)
    (hy : y ∈ conductor (words b s).range (ratio (exteriorFan a s p) q)) (r : V K) :
    ∃ (Y : M K) (w : s → K),
      words b s Y = ratio (exteriorFan a s p) q r * y ∧
      ∀ v Z, w ⬝ᵥ (exteriorFan a s p v * words c s Z) = trace (dy x v * Y * Z) := by
  let f := exteriorFan a s p
  let g := exteriorFan a s x
  let m := ratio f q
  obtain ⟨Y,hY⟩ : m r * y ∈ (words b s).range := hy r
  refine ⟨Y, g r * ((f q)⁻¹ * y), hY, fun v Z => ?_⟩
  obtain ⟨U,hU⟩ : m v * y ∈ (words b s).range := hy v
  have he : f v * words b s Y = f r * words b s U := by
    rw [hY,hU]
    dsimp only [m,ratio_apply]
    ac_rfl
  have hv := synth_eq (h (dy_cols hp v)) (h (dy_cols hp r)) he
  rw [dy,dy,vecMulVec_mul,vecMulVec_mul] at hv
  have hs : dy x v * Y = dy x r * U := by
    rw [dy,dy,vecMulVec_mul,vecMulVec_mul,dy_inj hp0 hv]
  rw [hs,← (h (dy_cols hx r)).words_dot,← dot_move,← dot_move]
  have hw : f v * (g r * ((f q)⁻¹ * y)) = g r * words b s U := by
    rw [hU]
    dsimp only [m,ratio_apply]
    ac_rfl
  exact congrArg (· ⬝ᵥ words c s Z) hw

/-- Nonzero multipliers see the physical part of the short labels. -/
theorem Computes.exterior_fill (h : Computes a b c s (byCols P))
    (hp : p ∈ P) (hg : ∀ t ⊆ s, byCols (K ∙ p) ≤ hull c t → byCols P ≤ hull c t)
    (w : s → K) (hw : w ∈ (words c s).range)
    (v : V K) (hv : v ≠ 0) (hz : exteriorFan a s p v * w = 0) :
    w ∈ exteriorTests c s P := by
  obtain ⟨Z,rfl⟩ := hw
  let t := s ∩ seen a (dy p v)
  have he := ((h (dy_cols hp v)).shrink Set.inter_subset_left (.refl t)).left_space
  rw [cPart_dy hv] at he
  refine ⟨Z,perp_anti (hg t Set.inter_subset_left he) ?_,rfl⟩
  refine mem_perp_hull.mpr ?_
  intro i hi
  exact (mul_eq_zero.mp (congrFun hz ⟨i,hi.1⟩)).resolve_left hi.2

omit [Fintype I] in
theorem ratio_product {f : V K →ₗ[K] (I → K)} (hu : ∀ i, f q i ≠ 0)
    (v : V K) (w : I → K) : ratio f q v * scale (f q) w = f v * w := by
  rw [scale,LinearMap.mulLeft_apply,← mul_assoc,ratio_mul hu]

theorem Computes.exterior_generic [Infinite K] (h : Computes a b c s (byCols P))
    (hp : p ∈ P) (hp0 : p ≠ 0) (ha : ∀ i ∈ s, a i *ᵥ p ≠ 0) :
    ∃ q : V K, q ≠ 0 ∧ ∀ i, exteriorFan a s p q i ≠ 0 := by
  have hf : 0 < finrank K (fiber (byCols P) p) := by
    have := fiber_lower le_rfl hp hp0
    rw [cols_dim] at this
    omega
  obtain ⟨q,_,hq,hs⟩ := h.generic_section rfl hf hp0
  refine ⟨q,hq,fun i => hs ⟨i.property,?_⟩⟩
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (ha i i.property)
  refine ⟨_,fiber_at (p := p) (q := Pi.single j 1) (dy_cols hp _),?_⟩
  change exteriorFan a s p (Pi.single j 1) i ≠ 0
  rwa [exteriorFan_at,dotProduct_single_one]

omit [Fintype I] in
theorem mult_contains {f : V K →ₗ[K] (I → K)} (A : Space K I) (hq : f q = 1) :
    A ≤ multiplied A f := by
  intro u hu
  simpa only [hq,one_mul] using mult_mem A f (q := q) hu

section

variable {B C : Space K I} {m : V K →ₗ[K] (I → K)} {u v w : I → K}

/-- A surviving pivot-free conductor word covers the physical quotient. -/
theorem conductor_covers (hcb : C ≤ B) (hd : finrank K B = finrank K C + 3)
    (hfill : ∀ w ∈ B, ∀ v, v ≠ 0 → m v * w = 0 → w ∈ C)
    (hq : m q = 1) (hz : finrank K C < finrank K (conductor B m)) :
    ∃ w ∈ conductor B m, ∀ y ∈ B, ∃ v, y - m v * w ∈ C := by
  obtain ⟨T,ht,he,havoid⟩ := avoid_pivots (conductor B m) C
  obtain ⟨w,hw,hw0⟩ := nonzero_of_dim (A := T) (by omega)
  have hi : Function.Injective (insideMult C (ht hw)) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hh : m x * w ∈ C := by
      rw [← Submodule.Quotient.mk_eq_zero,← mkQ_apply,← inside_apply (ht hw),hx]
      rfl
    by_contra hn
    have hc := hfill w (conductor_le B m hq (ht hw)) x hn (havoid w hw _ hh)
    exact hw0 (by simpa using havoid w hw 1 (by rwa [one_mul]))
  have h3 := quotient_dim hcb
  let e := LinearEquiv.ofInjectiveOfFinrankEq (insideMult C (ht hw)) hi
    (dimV.trans (by omega))
  refine ⟨w,ht hw,?_⟩
  intro y hy
  obtain ⟨v,hv⟩ := e.surjective ⟨C.mkQ y,⟨y,hy,rfl⟩⟩
  have heq : C.mkQ (m v * w) = C.mkQ y :=
    (inside_apply (C := C) (ht hw) v).symm.trans (congrArg Subtype.val hv)
  refine ⟨v,?_⟩
  rw [← Submodule.Quotient.mk_eq_zero,← mkQ_apply,map_sub,heq,sub_self]

theorem Apart.complete {p q : V K} (h : Apart K p q) :
    ∃ r : V K, ∀ S : Lines K, p ∈ S → q ∈ S → r ∈ S → S = ⊤ := by
  obtain ⟨r,_,hr⟩ := outside (A := ⊤) (B := K ∙ p ⊔ K ∙ q) (by rw [finrank_top,dimV,h.dim];decide)
  refine ⟨r,fun S hp hq hr' => ?_⟩
  have he : K ∙ p ⊔ K ∙ q ⊔ K ∙ r ≤ S := sup_le
    (sup_le ((span_singleton_le_iff_mem _ _).mpr hp) ((span_singleton_le_iff_mem _ _).mpr hq))
    ((span_singleton_le_iff_mem _ _).mpr hr')
  have hh := finrank_mono he
  rw [dim_extend hr,h.dim] at hh
  exact eq_top_of_finrank_eq (le_antisymm S.finrank_le (by rw [dimV];exact hh))

omit [Fintype I] in
theorem triple_mult {T : Space K I} (m : V K →ₗ[K] (I → K)) (w : I → K)
    (hh : ∀ S : Lines K, p ∈ S → q ∈ S → r ∈ S → S = ⊤)
    (hp : m p * w ∈ T) (hq : m q * w ∈ T) (hr : m r * w ∈ T) :
    ∀ x, m x * w ∈ T := by
  let S := T.comap ((scale w).comp m)
  have he (v : V K) : v ∈ S ↔ m v * w ∈ T := by
    change w * m v ∈ T ↔ _
    rw [mul_comm]
  have ht := hh S ((he _).mpr hp) ((he _).mpr hq) ((he _).mpr hr)
  exact fun x => (he x).mp (ht.symm ▸ mem_top)

omit [Fintype I] in
theorem lift_multiple {T : Space K I}
    (ht : multiplied C m ≤ T) (hu : ∀ y ∈ B, ∃ v, y - m v * u ∈ C)
    (hx : ∀ v, m x * (m v * u) ∈ T) : ∀ y ∈ B, m x * y ∈ T := by
  intro y hy
  obtain ⟨v,hv⟩ := hu y hy
  have hh := ht (mult_mem C m (q := x) hv)
  rw [mul_sub] at hh
  exact (sub_add_cancel _ _ : m x * y - m x * (m v * u) + _ = m x * y) ▸ add_mem hh (hx v)

/-- If two independent directions match on conductor words modulo C and
one word covers B/C, the products modulo MC have dimension at most four.
For a basis p,q,r it suffices to retain the p row and the (r,r) product. -/
theorem conductor_mult_four (hu : ∀ y ∈ B, ∃ v, y - m v * u ∈ C)
    (hw : w ∈ conductor B m) (hpq : Apart K p q) (he : m p * w - m q * u ∈ C) :
    finrank K (multiplied B m) ≤ finrank K (multiplied C m) + 4 := by
  obtain ⟨r,htr⟩ := hpq.complete
  let f := (scale (m p * u)).comp m
  let z := m r * (m r * u)
  let T := multiplied C m ⊔ f.range ⊔ K ∙ z
  have ht : multiplied C m ≤ T := le_sup_left.trans le_sup_left
  have hp (v : V K) : m p * (m v * u) ∈ T := by
    refine mem_sup_left (mem_sup_right ⟨v,?_⟩)
    change (m p * u) * m v = _
    ac_rfl
  have hq (v : V K) : m q * (m v * u) ∈ T := by
    have hh := ht (mult_mem C m (q := v) he)
    rw [mul_sub,mul_left_comm (m v) (m p),mul_left_comm (m v) (m q)] at hh
    simpa using sub_mem (lift_multiple ht hu hp _ (hw v)) hh
  have hr (v : V K) : m r * (m v * u) ∈ T := by
    rw [mul_left_comm]
    exact triple_mult m _ htr (hp r) (hq r) (mem_sup_right (mem_span_singleton_self _)) v
  have hm : multiplied B m ≤ T := by
    refine (mult_le _ _ _).mpr ?_
    intro x
    exact lift_multiple ht hu fun v => triple_mult m _ htr (hp v) (hq v) (hr v) x
  have h₁ := (finrank_mono hm).trans (dim_join (multiplied C m ⊔ f.range) (K ∙ z))
  have h₂ := dim_join (multiplied C m) f.range
  have h₃ := dim_line_le (K := K) z
  have h₄ := f.finrank_range_le
  rw [dimV] at h₄
  omega

/-- A large gap between the two product dimensions forces a unique
physical conductor, hence every extra lies in the conductor. -/
theorem conductor_extras (hu : ∀ y ∈ B, ∃ v, y - m v * u ∈ C)
    (hq : m q = 1) (hq0 : q ≠ 0) (hz : finrank K C < finrank K (conductor B m))
    (hgap : finrank K (multiplied C m) + 5 ≤ finrank K (multiplied B m)) :
    C ≤ conductor B m := by
  have he : conductor B m ≤ C ⊔ K ∙ u := by
    intro w hw
    obtain ⟨r,hr⟩ := hu (m q * w) (hw q)
    have hmem : r ∈ K ∙ q := by
      by_contra hn
      have := conductor_mult_four hu hw ⟨hq0,hn⟩ hr
      omega
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp hmem
    rw [map_smul,hq,smul_mul_assoc,one_mul,one_mul] at hr
    exact mem_sup.mpr ⟨_,hr,_,mem_span_singleton.mpr ⟨t,rfl⟩,sub_add_cancel _ _⟩
  have hf := dim_join C (K ∙ u)
  have := dim_line_le (K := K) u
  exact le_sup_left.trans (Submodule.eq_of_le_of_finrank_eq he
    (le_antisymm (finrank_mono he) (by omega))).ge

omit [Fintype I] in
theorem Apart.sum (h : Apart K q p) : Apart K p (q + p) := by
  refine ⟨h.ne,fun he => h.symm.2 ?_⟩
  simpa using sub_mem he (mem_span_singleton_self p)

omit [Fintype I] in
theorem Apart.both (h : Apart K p q) (hr : r ∈ K ∙ p) (hr' : r ∈ K ∙ q) : r = 0 := by
  by_contra hn
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hr'
  have ht : t ≠ 0 := by rintro rfl;exact hn (zero_smul _ _)
  exact h.2 (((K ∙ p).smul_mem_iff ht).mp hr)

/-- When the conductor is larger than C and MB modulo MC has at least five
dimensions, the extras are stable under all normalized multipliers. -/
theorem conductor_stable (hcb : C ≤ B) (hd : finrank K B = finrank K C + 3)
    (hfill : ∀ w ∈ B, ∀ v, v ≠ 0 → m v * w = 0 → w ∈ C)
    (hq : m q = 1) (hq0 : q ≠ 0) (hz : finrank K C < finrank K (conductor B m))
    (hgap : finrank K (multiplied C m) + 5 ≤ finrank K (multiplied B m)) :
    multiplied C m = C := by
  obtain ⟨u,_,hu⟩ := conductor_covers hcb hd hfill hq hz
  have hc := conductor_extras hu hq hq0 hz hgap
  apply le_antisymm _ (mult_contains C hq)
  refine (mult_le _ _ _).mpr ?_
  intro p w hw
  by_cases hp : p ∈ K ∙ q
  · obtain ⟨t,rfl⟩ := mem_span_singleton.mp hp
    rw [map_smul,hq,smul_mul_assoc,one_mul]
    exact C.smul_mem t hw
  have ha : Apart K q p := ⟨hq0,hp⟩
  have hw' := hc hw
  obtain ⟨r,hr⟩ := hu _ (hw' p)
  have hh (v : V K) (hv : v ≠ 0) (he : m v * w - m r * u ∈ C) : r ∈ K ∙ v := by
    by_contra hn
    have := conductor_mult_four hu hw' ⟨hv,hn⟩ he
    omega
  have hh' : m (q + p) * w - m r * u ∈ C := by
    rw [map_add,add_mul,hq,one_mul,add_sub_assoc]
    exact add_mem hw hr
  have hr0 := ha.sum.both (hh p ha.ne hr) (hh _ ha.sum.ne hh')
  rwa [hr0,map_zero,zero_mul,sub_zero] at hr

end

theorem exteriorAnn_dim (U : Space K I) :
    finrank K U + finrank K (exteriorAnn U) = Fintype.card I := by
  let e : (I → K) ≃ₗ[K] Dual K (I → K) :=
    LinearEquiv.ofInjectiveOfFinrankEq (dotProductBilin K K) (by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      exact fun _ hx => zero_of_dot fun v => DFunLike.congr_fun hx v)
      Subspace.dual_finrank_eq.symm
  change finrank K U + finrank K (U.dualAnnihilator.comap e.toLinearMap) = _
  rw [comap_equiv_eq_map_symm,dim_inj _ _ e.symm.injective,
    Subspace.finrank_add_finrank_dualAnnihilator_eq,finrank_fintype_fun_eq_card]

omit [Fintype I] in
theorem mult_mono {A B : Space K I} (h : A ≤ B) (m : V K →ₗ[K] (I → K)) :
    multiplied A m ≤ multiplied B m :=
  (mult_le _ _ _).mpr fun _ _ hu => mult_mem B m (h hu)

omit [Fintype I] in
theorem ratio_multiplied {f : V K →ₗ[K] (I → K)} (hu : ∀ i, f q i ≠ 0)
    (B : Space K I) : multiplied (B.map (scale (f q))) (ratio f q) = multiplied B f := by
  apply le_antisymm
  · refine (mult_le _ _ _).mpr ?_
    rintro v _ ⟨y,hy,rfl⟩
    rw [ratio_product hu]
    exact mult_mem _ _ hy
  refine (mult_le _ _ _).mpr ?_
  intro v y hy
  rw [← ratio_product hu]
  exact mult_mem _ _ ⟨y,hy,rfl⟩

/-- The gap between the products contains all inputs generated on the
other side by the conductor. -/
theorem Computes.exterior_gap (h : Computes a b c s (byCols P))
    (hP : finrank K P = 2) (hp : p ∈ P) (hp0 : p ≠ 0) (q : V K) :
    let m := ratio (exteriorFan a s p) q
    finrank K (multiplied (conductor (words b s).range m) m) +
    finrank K (multiplied (exteriorTests c s P) (exteriorFan a s p)) ≤
      finrank K (multiplied (exteriorTests c s (K ∙ p)) (exteriorFan a s p)) := by
  intro m
  obtain ⟨x,hx,hpx⟩ := pair_inside hP.ge hp hp0
  let N := (words b s).range
  let H := multiplied (exteriorTests c s P) (exteriorFan a s p)
  let U := multiplied (exteriorTests c s (K ∙ p)) (exteriorFan a s p)
  let A := exteriorAnn H
  let f := exteriorEval a c s p
  let R := exteriorValue p x
  have hh : H ≤ U := mult_mono (exteriorTests_anti c s
    ((span_singleton_le_iff_mem _ _).mpr hp)) _
  have hn : exteriorAnn U ≤ A := fun _ h => exteriorAnn_mem.mpr fun _ hy =>
    exteriorAnn_mem.mp h _ (hh hy)
  have hk : exteriorAnn U ≤ f.ker := by
    intro w hw
    refine LinearMap.mem_ker.mpr ?_
    funext v Z
    exact exteriorAnn_mem.mp hw _ (mult_mem _ _ ⟨Z.val,Z.property,rfl⟩)
  have he : multiplied (conductor N m) m ≤ ((A.map f).comap R).map (words b s) := by
    refine (mult_le _ _ _).mpr ?_
    intro r y hy
    obtain ⟨Y,w,hY,hw⟩ := h.exterior_move hp hpx.1 hx y hy r
    refine ⟨Y,⟨w,?_,funext fun v => funext fun Z => hw v Z.val⟩,hY⟩
    refine exteriorAnn_mem.mpr ?_
    have hw' : H ≤ (dotProductBilin K K w).ker := by
      refine (mult_le _ _ _).mpr ?_
      rintro v _ ⟨Z,hz,rfl⟩
      exact (hw v Z).trans (mem_perp'.mp hz _ (cols_sends le_rfl (dy_cols hx v) Y))
    exact fun u hu => hw' hu
  have ht := exterior_kernel_bound f R (exteriorValue_inj hpx) (words b s) A H (exteriorAnn U) _
    (fun u hu => exteriorAnn_mem.mp hu) hn hk he
  rw [← exteriorAnn_dim U] at ht
  exact Nat.le_of_add_le_add_right ht

/-- In a block with equality in cost plus excess, the extra words are stable
under normalized multiplication. The two-conductor count and the transfer
bound force a covered quotient if equality fails. -/
theorem exterior_tight [IsAlgClosed K] (N B C : Space K I)
    (m : V K →ₗ[K] (I → K)) (hq : m q = 1) (hq0 : q ≠ 0)
    (hcb : C ≤ B) (hd : finrank K B = finrank K C + 3)
    (hfill : ∀ w ∈ B, ∀ v, v ≠ 0 → m v * w = 0 → w ∈ C)
    (ho : ∀ v, ∀ x ∈ N, ∀ y ∈ B, x ⬝ᵥ (m v * y) = 0)
    (hn : finrank K N = 9) (ht : Fintype.card I = 15 + finrank K C)
    (hgap : finrank K (conductor N m) + finrank K (multiplied C m) ≤
      finrank K (multiplied B m)) :
    multiplied C m = C := by
  by_contra he
  have hc := finrank_lt_finrank_of_lt (lt_of_le_of_ne (mult_contains C hq) (Ne.symm he))
  have hb := conductor_bound N B m hq hq0 ho
  have hz := conductor_upper hcb hd hfill hq
  have hw := code_orth (mult_orth N B m ho)
  exact he (conductor_stable hcb hd hfill hq hq0 (by omega) (by omega))

theorem exterior_tight_scaled [IsAlgClosed K] (N B C : Space K I)
    (f : V K →ₗ[K] (I → K)) (hu : ∀ i, f q i ≠ 0) (hq : q ≠ 0)
    (hcb : C ≤ B) (hd : finrank K B = finrank K C + 3)
    (hfill : ∀ w ∈ B, ∀ v, v ≠ 0 → f v * w = 0 → w ∈ C)
    (ho : ∀ v, ∀ x ∈ N, ∀ y ∈ B, x ⬝ᵥ (f v * y) = 0)
    (hn : finrank K N = 9) (ht : Fintype.card I = 15 + finrank K C)
    (hgap : finrank K (conductor N (ratio f q)) + finrank K (multiplied C f) ≤
      finrank K (multiplied B f)) :
    multiplied C f = C.map (scale (f q)) := by
  let B' := B.map (scale (f q))
  let C' := C.map (scale (f q))
  have hb : finrank K B' = finrank K B := dim_inj _ _ (scale_inj hu)
  have hc : finrank K C' = finrank K C := dim_inj _ _ (scale_inj hu)
  rw [← ratio_multiplied hu]
  refine exterior_tight N B' C' (ratio f q) (ratio_one hu) hq
    (Submodule.map_mono hcb) (by rw [hb,hc,hd]) ?_ ?_ hn (by rw [hc,ht]) ?_
  · rintro _ ⟨w,hw,rfl⟩ v hv h
    rw [ratio_product hu] at h
    exact ⟨w,hfill w hw v hv h,rfl⟩
  · rintro v x hx _ ⟨y,hy,rfl⟩
    rw [ratio_product hu]
    exact ho v x hx y hy
  unfold C' B'
  rwa [ratio_multiplied hu,ratio_multiplied hu]

theorem Computes.exterior_tight [IsAlgClosed K] (h : Computes a b c s (byCols P))
    (hP : finrank K P = 2) (hp : p ∈ P) (hp0 : p ≠ 0)
    (hu : ∀ i, exteriorFan a s p q i ≠ 0) (hq : q ≠ 0)
    (hg : ∀ t ⊆ s, byCols (K ∙ p) ≤ hull c t → byCols P ≤ hull c t)
    (hn : s.ncard = 9 + width c s) :
    multiplied (exteriorTests c s P) (exteriorFan a s p) =
      (exteriorTests c s P).map (scale (exteriorFan a s p q)) := by
  let f := exteriorFan a s p
  let N := (words b s).range
  let B := exteriorTests c s (K ∙ p)
  let C := exteriorTests c s P
  have hcb : C ≤ B := exteriorTests_anti c s ((span_singleton_le_iff_mem _ _).mpr hp)
  have hc : finrank K C + 6 = width c s := h.exterior_dim hP
  have hd : finrank K B = finrank K C + 3 := by
    have hu := h.has_plane hP le_rfl (by rw [cols_dim,hP];decide)
    have ht := exteriorTests_dim (c := c) (s := s) (P := K ∙ p)
      ((cols_sub ((span_singleton_le_iff_mem _ _).mpr hp)).trans hu)
    rw [finrank_span_singleton hp0] at ht
    unfold B
    omega
  have hf : B ≤ (words c s).range := by rintro _ ⟨Z,_,rfl⟩;exact ⟨Z,rfl⟩
  have hw : finrank K N = 9 := (read_rank b s).trans (h.exterior_full hp hp0)
  have ht : Fintype.card s = 15 + finrank K C := by rw [Set.fintypeCard_eq_ncard];omega
  refine exterior_tight_scaled N B C f hu hq hcb hd
    (fun w hw => h.exterior_fill hp hg w (hf hw)) (h.exterior_zero hp (mem_span_singleton_self p))
    hw ht ?_
  have hd' := finrank_mono (mult_contains (conductor N (ratio f q)) (ratio_one hu))
  exact (Nat.add_le_add_right hd' _).trans (h.exterior_gap hP hp hp0 q)

theorem Computes.exterior_equality [IsAlgClosed K] (h : Computes a b c s (byCols P))
    (hP : finrank K P = 2) (hp : p ∈ P) (hp0 : p ≠ 0) (ha : ∀ i ∈ s, a i *ᵥ p ≠ 0)
    (hg : ∀ t ⊆ s, byCols (K ∙ p) ≤ hull c t → byCols P ≤ hull c t)
    (hn : s.ncard = 9 + width c s) :
    finrank K (multiplied (exteriorTests c s P) (exteriorFan a s p)) =
      finrank K (exteriorTests c s P) := by
  obtain ⟨q,hq,hu⟩ := h.exterior_generic hp hp0 ha
  rw [h.exterior_tight hP hp hp0 hu hq hg hn,dim_inj _ _ (scale_inj hu)]

end

end Lemmata.MatmulRank23.Ternary
