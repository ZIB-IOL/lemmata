module

public import Lemmata.MatmulRank23.Ternary.SevenBounds

/-!
# The exterior of a weight-seven test (1 of 5)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Family K} {P Q : Lines K} {p q r : V K}
    {s t u : Set I} {i j : I}

namespace Diag

section

open Hyper High

variable {U W F : Space K I} {f g x y : I → K}

/-- Multiplication into a subspace with at most one extra dimension. -/
def Acts (F U W : Space K I) := ∀ f ∈ F, ∀ x ∈ U, f * x ∈ W

omit [Fintype I] in
theorem not_stable (hf : ¬Stable f U) : ∃ x ∈ U, f * x ∉ U := by
  by_contra! h
  exact hf h

omit [Fintype I] in
theorem joint (hu : ¬∀ f ∈ F, Stable f U) (hw : ¬∀ f ∈ F, Stable f W) :
    ∃ f ∈ F, ¬Stable f U ∧ ¬Stable f W := by
  push Not at hu hw
  obtain ⟨f,hf,hfu⟩ := hu
  obtain ⟨g,hg,hgw⟩ := hw
  by_cases hfw : Stable f W
  · by_cases hgu : Stable g U
    · refine ⟨f+g,add_mem hf hg,fun hh => hfu ?_,fun hh => hgw ?_⟩
      · intro x hx
        have := sub_mem (hh x hx) (hgu x hx)
        rwa [add_mul,add_sub_cancel_right] at this
      intro x hx
      have := sub_mem (hh x hx) (hfw x hx)
      rwa [add_mul,add_sub_cancel_left] at this
    exact ⟨g,hg,hgu,hgw⟩
  exact ⟨f,hf,hfu,hfw⟩

theorem subtract (hu : U ≤ W) (hd : finrank K W ≤ finrank K U + 1)
    (hf : ∀ x ∈ U, f * x ∈ W) (hg : ∀ x ∈ U, g * x ∈ W)
    (hfu : ¬Stable f U) (hfw : ¬Stable f W) :
    ∃ d : K, Stable (g - d • f) U ∧ Stable (g - d • f) W := by
  obtain ⟨x,hx,hx'⟩ := not_stable hfu
  have he := High.span_dim hu hd (hf _ hx) hx'
  obtain ⟨y,hy,z,hz,he'⟩ := mem_sup.mp (he.le (hg _ hx))
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hz
  let l := g - d • f
  have hl : l * x ∈ U := by
    unfold l
    rw [sub_mul,smul_mul_assoc,← he',add_sub_cancel_right]
    exact hy
  have hb (v) (hv : v ∈ U) : l * v ∈ W := by
    unfold l
    rw [sub_mul,smul_mul_assoc]
    exact sub_mem (hg _ hv) (smul_mem _ _ (hf _ hv))
  have hs : Stable l W := by
    intro w hw
    obtain ⟨u,hu',z,hz,rfl⟩ := mem_sup.mp (he.le hw)
    obtain ⟨e,rfl⟩ := mem_span_singleton.mp hz
    rw [mul_add,mul_smul_comm,mul_left_comm]
    exact add_mem (hb _ hu') (smul_mem _ _ (hf _ hl))
  refine ⟨d,?_,hs⟩
  intro u hu'
  change l * u ∈ U
  by_contra hno
  have he := High.span_dim hu hd (hb _ hu') hno
  apply hfw
  intro w hw
  obtain ⟨v,hv,z,hz,rfl⟩ := mem_sup.mp (he.le hw)
  obtain ⟨e,rfl⟩ := mem_span_singleton.mp hz
  rw [mul_add,mul_smul_comm,mul_left_comm]
  exact add_mem (hf _ hv) (smul_mem _ _ (hs _ (hf _ hu')))

def cls (F : Space K I) (i : I) := {j | ∀ f ∈ F, f j = f i}

def pick (K : Type) [Field K] (t : Set I) (i : I) : K := if i ∈ t then 1 else 0

theorem affine (h : 3 ≤ finrank K F) {f : I → K} (hf : f ∈ F) (h1 : 1 ∈ F)
    (ht : ∀ f ∈ F, (∀ i ∈ t, f i = 0) → f = 0) :
    ∃ g ∈ F, ∀ d : K, ∃ i ∈ t, ∃ j ∈ t, (g - d • f) i ≠ (g - d • f) j := by
  have hh : finrank K (K ∙ f ⊔ K ∙ (1 : I → K) : Space K I) ≤ 2 := by
    have := dim_join (K ∙ f) (K ∙ (1 : I → K))
    have single (x : I → K) : finrank K (K ∙ x) ≤ 1 := by
      by_cases hx : x = 0
      · rw [hx,span_zero_singleton];simp
      rw [finrank_span_singleton hx]
    have := single f
    have := single 1
    omega
  obtain ⟨g,hg,hg'⟩ := outside (B := K ∙ f ⊔ K ∙ (1 : I → K)) (hh.trans_lt h)
  refine ⟨g,hg,?_⟩
  intro d
  by_contra! hconst
  have hc : ∃ e : K, g - d • f = e • (1 : I → K) := by
    by_cases h : t.Nonempty
    · obtain ⟨i,hi⟩ := h
      refine ⟨(g - d • f) i,sub_eq_zero.mp (ht _ (sub_mem (sub_mem hg (smul_mem _ _ hf))
        (smul_mem _ _ h1)) (fun j hj => ?_))⟩
      rw [Pi.sub_apply,hconst j hj i hi];simp
    exact ⟨0,sub_eq_zero.mp (ht _ (sub_mem (sub_mem hg (smul_mem _ _ hf)) (smul_mem _ _ h1))
      (fun j hj => (h ⟨j,hj⟩).elim))⟩
  obtain ⟨e,he⟩ := hc
  exact hg' (mem_sup.mpr ⟨_,mem_span_singleton.mpr ⟨d,rfl⟩,_,mem_span_singleton.mpr ⟨e,rfl⟩,
    by rw [← he,add_sub_cancel]⟩)

theorem part (hu : U ≤ W) (hd : finrank K W ≤ finrank K U + 1)
    (hf : Stable f U) (hg : Stable f W) (hi : f i ≠ f j) (hi' : i ∈ s) (hj' : j ∈ s) :
    ∃ t : Set I, (t ∩ s).Nonempty ∧ (∀ k ∈ t, ∀ l, f l = f k → l ∈ t) ∧
      ∀ w ∈ W, pick K t * w ∈ U := by
  let t := {k | f k = f i}
  have hh : ∀ i j, f i = f j → pick K t i = pick K t j := by
    intro k l he
    simp [pick,t,he]
  have hw := hg.change hh
  have hv := hf.change hh
  by_cases he : ∀ w ∈ W, pick K t * w ∈ U
  · exact ⟨t,⟨i,rfl,hi'⟩,fun _ hk _ hl => hl.trans hk,he⟩
  push Not at he
  obtain ⟨w,hw',hno⟩ := he
  have hspan := High.span_dim hu hd (hw w hw') hno
  refine ⟨tᶜ,⟨j,hi.symm,hj'⟩,fun _ hk _ hl h => hk (hl.symm.trans h),?_⟩
  intro u hu'
  obtain ⟨v,hv',z,hz,rfl⟩ := mem_sup.mp (hspan.le hu')
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hz
  have he : pick K tᶜ * (v + d • (pick K t * w)) = v - pick K t * v := by
    funext k
    by_cases hk : k ∈ t <;> simp [pick,hk]
  rw [he]
  exact sub_mem hv' (hv _ hv')

end

section

open Hyper

variable {U W F : Space K I} {f g x y : I → K}

/-- Stable under each multiplication implies stable under restriction to a class. -/
theorem restrict_cell (hs : ∀ f ∈ F, Stable f U) (i : I) :
    Stable (pick K (cls F i)) U := by
  suffices hh : ∀ t : Set I, ∃ v, Stable v U ∧ (∀ j ∈ cls F i, v j = 1) ∧
      ∀ j ∈ t, j ∉ cls F i → v j = 0 by
    obtain ⟨v,hv,hv',hv''⟩ := hh Set.univ
    have he : v = pick K (cls F i) := by
      funext j
      by_cases hj : j ∈ cls F i
      · simp [pick,hj,hv' _ hj]
      simp [pick,hj,hv'' j trivial hj]
    exact he ▸ hv
  intro t
  induction t, Set.toFinite t using Set.Finite.induction_on with
  | empty => exact ⟨1,fun w hw => by simpa,fun j _ => rfl,by simp⟩
  | @insert j t hj _ ih =>
    obtain ⟨v,hv,hv',hv''⟩ := ih
    by_cases hji : j ∈ cls F i
    · exact ⟨v,hv,hv',fun k hk hn => hv'' k (hk.resolve_left (by rintro rfl;contradiction)) hn⟩
    change ¬∀ f ∈ F, f j = f i at hji
    push Not at hji
    obtain ⟨f,hf,hneq⟩ := hji
    let r : I → K := fun k => if f k = f i then 1 else 0
    have hr : Stable r U := (hs f hf).change fun k l he => by simp [r,he]
    refine ⟨r * v,fun w hw => by rw [mul_assoc];exact hr _ (hv _ hw),?_,?_⟩
    · intro k hk
      simp [r,hk f hf,hv' k hk]
    intro k hk hkn
    rcases hk with rfl|hk
    · simp [r,hneq]
    simp [hv'' _ hk hkn]

theorem alternative (hu : U ≤ W) (hd : finrank K W ≤ finrank K U + 1)
    (hf : 3 ≤ finrank K F) (ha : Acts F U W) (h1 : 1 ∈ F)
    (hs : ∀ f ∈ F, (∀ i ∈ s, f i = 0) → f = 0) :
    (∀ i, Stable (pick K (cls F i)) U) ∨ (∀ f ∈ F, Stable f W) ∨
    (∃ i ∈ s, ∀ w ∈ W, pick K (cls F i) * w ∈ U) := by
  by_cases hU : ∀ f ∈ F, Stable f U
  · exact Or.inl (restrict_cell hU)
  by_cases hW : ∀ f ∈ F, Stable f W
  · exact Or.inr (Or.inl hW)
  obtain ⟨f,hf',hfu,hfw⟩ := joint hU hW
  obtain ⟨g,hg,hg'⟩ := affine hf hf' h1 hs
  obtain ⟨d,h₁,h₂⟩ := subtract hu hd (ha _ hf') (ha _ hg) hfu hfw
  obtain ⟨i,hi,j,hj,hij⟩ := hg' d
  obtain ⟨t,⟨k,hk,hks⟩,ht,hcut⟩ := part hu hd h₁ h₂ hij hi hj
  let V := W.map (scale (pick K t))
  have hv : V ≤ U := by rintro _ ⟨w,hw,rfl⟩;exact hcut w hw
  have he (m) (hm : m ∈ F) : Stable m V := by
    intro w hw
    refine ⟨m * w,ha m hm w (hv hw),?_⟩
    obtain ⟨v,hv',rfl⟩ := hw
    change pick K t * (m * (pick K t * v)) = m * (pick K t * v)
    funext l
    by_cases hl : l ∈ t <;> simp [pick,hl]
  refine Or.inr (Or.inr ⟨k,hks,fun w hw => hv ?_⟩)
  have heq : pick K (cls F k) * w = pick K (cls F k) * (pick K t * w) := by
    funext l
    by_cases hl : l ∈ cls F k
    · have hlt : l ∈ t := ht _ hk l (hl _ (sub_mem hg (smul_mem _ _ hf')))
      simp [pick,hlt]
    simp [pick,hl]
  rw [heq]
  exact restrict_cell he k _ ⟨w,hw,rfl⟩

end

section

open Hyper High

def mask (K : Type) [Field K] (s t : Set I) := pick K (Subtype.val ⁻¹' t : Set s)

omit [Fintype I] in
theorem mask_eq (K : Type) [Field K] (s t : Set I) (i : s) :
    mask K s t i = if i.val ∈ t then 1 else 0 := rfl

section

variable {U W : Space K s}

theorem mask_ker (ht : t ⊆ s) (b : I → M K) (S : Family K) :
    finrank K (S.map (words b s) ⊓ (scale (mask K s t)).ker : Space K s) +
    readWidth b S t = readWidth b S s := by
  have he : (S.map (words b s)).map (scale (mask K s t)) =
      S.map ((scale (mask K s t)).comp (words b s)) := by
    ext x
    constructor
    · rintro ⟨_,⟨Y,hY,rfl⟩,rfl⟩
      exact ⟨Y,hY,rfl⟩
    rintro ⟨Y,hY,rfl⟩
    exact ⟨_,⟨Y,hY,rfl⟩,rfl⟩
  have hk : ((scale (mask K s t)).comp (words b s)).ker = perp (hull b t) := by
    ext X
    rw [LinearMap.mem_ker,mem_perp_hull]
    constructor
    · intro h i hi
      have hh := congrFun h ⟨i,ht hi⟩
      change (if i ∈ t then (1:K) else 0) * trace (b i * X) = 0 at hh
      simpa [hi] using hh
    intro h
    funext i
    change (if i.val ∈ t then (1:K) else 0) * trace (b i.val * X) = 0
    split <;> simp_all
  have hh := dim_map (scale (mask K s t)) (S.map (words b s))
  rw [he] at hh
  have hv := dim_map ((scale (mask K s t)).comp (words b s)) S
  rw [hk] at hv
  have := read_sum b S t
  change _ + readWidth b S t = finrank K (S.map (words b s))
  omega

theorem join_cuts (h : ∀ w ∈ W, mask K s t * w ∈ U) (hu : U ≤ W) :
    finrank K W ≤ finrank K (W ⊓ (scale (mask K s t)).ker : Space K s) +
      finrank K (U ⊓ (scale (mask K s (s \ t))).ker : Space K s) := by
  apply le_trans _ (dim_join _ _)
  apply finrank_mono
  intro w hw
  refine mem_sup.mpr ⟨w - mask K s t * w,⟨sub_mem hw (hu (h _ hw)),?_⟩,_,⟨h _ hw,?_⟩,sub_add_cancel _ _⟩
  · apply LinearMap.mem_ker.mpr
    funext i
    change mask K s t i * (w i - mask K s t i * w i) = 0
    by_cases hi : i.val ∈ t <;> simp [mask_eq,hi]
  apply LinearMap.mem_ker.mpr
  funext i
  change mask K s (s \ t) i * (mask K s t i * w i) = 0
  by_cases hi : i.val ∈ t <;> simp [mask_eq,hi]

theorem stable_rank (ht : t ⊆ s) (h : Stable (mask K s t) (S.map (words c s))) :
    readWidth c S t + readWidth c S (s \ t) ≤ readWidth c S s := by
  have hh := join_cuts (s := s) (t := t) (U := S.map (words c s)) h le_rfl
  change readWidth c S s ≤ _ at hh
  have := mask_ker ht c S
  have := mask_ker (show s \ t ⊆ s from Set.sdiff_subset) c S
  omega

theorem stable_dual (h : Stable (mask K s t) (ann U)) : Stable (mask K s t) U := by
  rw [← ann_ann U]
  intro w hw
  exact mem_ann.mpr fun y hy => (dot_move _ _ _).trans (mem_ann.mp hw _ (h _ hy))

end

theorem silent_dual (b : I → M K) (s t : Set I) :
    finrank K (ann (words b s).range ⊓ (scale (mask K s t)).ker : Space K s)
      + width b (s \ t) ≤ (s \ t).ncard := by
  let W := (ann (words b s).range ⊓ (scale (mask K s t)).ker : Space K s)
  let f : W →ₗ[K] ((s \ t : Set I) → K) :=
    { toFun := fun x j => x.val ⟨j.val,j.property.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hz (x : W) (i : s) (hi : i.val ∈ t) : x.val i = 0 := by
    have hh := congrFun (LinearMap.mem_ker.mp x.property.2) i
    change mask K s t i * x.val i = 0 at hh
    simpa [mask_eq,hi] using hh
  have he : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    funext j
    by_cases hj : j.val ∈ t
    · rw [hz _ j hj,hz _ j hj]
    exact congrFun he ⟨j.val,j.property,hj⟩
  have ho : f.range ≤ ann (words b (s \ t)).range := by
    rintro _ ⟨x,rfl⟩
    refine mem_ann.mpr ?_
    rintro _ ⟨Y,rfl⟩
    let g : I → K := fun i => if hi : i ∈ s then x.val ⟨i,hi⟩ * trace (b i * Y) else 0
    have h₁ : ∑ i : s, g i.val = 0 := by
      refine Eq.trans ?_ (mem_ann.mp x.property.1 _ (show words b s Y ∈ (words b s).range from ⟨Y,rfl⟩))
      apply sum_congr rfl
      intro i _
      unfold g;rw [dite_eq_left i.property];rfl
    have h₂ : (∑ i : ↥(s \ t), g i.val) = 0 :=
      (sublist_sum _ _ _ (by
        intro i hi
        unfold g
        split
        · rename_i h
          rw [hz _ ⟨i,h⟩ hi,zero_mul]
        rfl)).trans h₁
    refine Eq.trans ?_ h₂
    apply sum_congr rfl
    intro i _
    unfold g
    rw [dite_eq_left i.property.1]
    rfl
  have hh := finrank_mono ho
  rw [LinearMap.finrank_range_of_inj he] at hh
  have hm := ann_dim (words b (s \ t)).range
  rw [Set.fintypeCard_eq_ncard,read_rank] at hm
  exact (Nat.add_le_add_right hh _).trans (by rw [add_comm];exact hm.le)

theorem cross_rank {f : s → K} (hf : ∀ i, f i ≠ 0)
    (hh : ∀ w ∈ ann (words b s).range,
      mask K s t * w ∈ (S.map (words c s)).map (scale f)) :
    width b (s \ t) + readWidth c S (s \ t) + s.ncard ≤
      (s \ t).ncard + width b s + readWidth c S s := by
  let W := ann (words b s).range
  have hl : W.map (scale (mask K s t)) ≤
      (S.map (words c s) ⊓ (scale (mask K s (s \ t))).ker : Space K s).map (scale f) := by
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨v,hv,he⟩ := hh _ hw
    refine ⟨v,⟨hv,?_⟩,he⟩
    apply LinearMap.mem_ker.mpr
    funext i
    change mask K s (s \ t) i * v i = 0
    by_cases hit : i.val ∈ t
    · simp [mask_eq,hit]
    have he' : f i * v i = mask K s t i * w i := congrFun he i
    rw [mask_eq,ite_eq_right hit,zero_mul] at he'
    rw [(mul_eq_zero.mp he').resolve_left (hf i),mul_zero]
  have hv := (finrank_mono hl).trans (Submodule.finrank_map_le _ _)
  have := mask_ker (show s \ t ⊆ s from Set.sdiff_subset) c S
  have := silent_dual b s t
  have hd := ann_dim (words b s).range
  rw [read_rank,Set.fintypeCard_eq_ncard] at hd
  have := dim_map (scale (mask K s t)) W
  unfold W at *
  omega

def ratios (a : I → M K) (S : Family K) (s : Set I) (f : s → K) :=
  (S.map (words a s)).map (scale f⁻¹)

theorem read_all (h : Formula a b c) (hs : active a S = s) :
    readWidth a S s = finrank K S := by
  have he : S ⊓ perp (hull a s) = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun X hx => ?_
    by_contra hn
    have hh := h.weight X
    have hv := rank_nonzero hn
    have he : seen a X = ∅ := Set.eq_empty_of_forall_notMem fun i hi =>
      hi (mem_perp_hull.mp hx.2 i (hs.le (seen_active a hx.1 hi)))
    rw [wt,he,Set.ncard_empty] at hh
    omega
  have hh := read_sum a S s
  rwa [he,finrank_bot,add_zero] at hh

omit [Fintype I] in
theorem ratio_cells (hs : active a S = s) (hx : X ∈ S)
    (hf : ∀ i, words a s X i ≠ 0) (i : s) :
    pick K (cls (ratios a S s (words a s X)) i) = mask K s (cell a S i.val) := by
  funext j
  refine if_congr ?_ rfl rfl
  constructor
  · intro hj
    refine ⟨hs.ge j.property,?_⟩
    rintro ⟨Y,hy,hyj⟩
    have he : (words a s X j)⁻¹ * trace (a j * Y) = (words a s X i)⁻¹ * trace (a i * Y) :=
      hj _ (show scale (words a s X)⁻¹ (words a s Y) ∈ ratios a S s (words a s X) from
        ⟨_,⟨Y,hy.1,rfl⟩,rfl⟩)
    rw [show trace (a i * Y) = 0 from hy.2,mul_zero] at he
    exact mul_ne_zero (inv_ne_zero (hf j)) hyj he
  intro hj
  obtain ⟨r,hr⟩ := cell_ratio (hs.ge j.property)
    (show i.val ∈ cell a S j.val from (cell_eq hj).le (in_cell (hs.ge i.property)))
  have he (Y) (hy : Y ∈ S) : words a s Y j = r * words a s Y i := by
    have hv := hr Y hy
    rw [Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul] at hv
    exact sub_eq_zero.mp hv
  rintro _ ⟨_,⟨Y,hy,rfl⟩,rfl⟩
  change (words a s X j)⁻¹ * words a s Y j = (words a s X i)⁻¹ * words a s Y i
  rw [← div_eq_inv_mul,← div_eq_inv_mul,div_eq_div_iff (hf j) (hf i),he _ hy,he _ hx]
  ring

theorem actions (h : Formula a b c) (hs : active a S = s) (hl : SendsTo S L)
    (hx : X ∈ S) (hf : ∀ i, words a s X i ≠ 0) :
    let U := ((perp L).map (words c s)).map (scale (words a s X))
    let W := ann (words b s).range
    U ≤ W ∧ Acts (ratios a S s (words a s X)) U W := by
  have hh (Y) (hy : Y ∈ S) (Z) (hz : Z ∈ perp L) :
      words a s Y * words c s Z ∈ ann (words b s).range := by
    apply mem_ann.mpr
    rintro _ ⟨V,rfl⟩
    rw [dotProduct_comm,(h.gives ((seen_active a hy).trans hs.le)).words_dot]
    exact mem_perp'.mp hz _ (hl hy V)
  constructor
  · rintro _ ⟨_,⟨Z,hz,rfl⟩,rfl⟩
    exact hh _ hx _ hz
  rintro _ ⟨_,⟨Y,hy,rfl⟩,rfl⟩ _ ⟨_,⟨Z,hz,rfl⟩,rfl⟩
  change ((words a s X)⁻¹ * words a s Y) * (words a s X * words c s Z) ∈ _
  rw [mul_mul_mul_comm,show (words a s X)⁻¹ * words a s X = 1 from funext fun i => inv_mul_cancel₀ (hf i),
    one_mul]
  exact hh _ hy _ hz

def Cases (a b c : I → M K) (S L : Family K) (s t u : Set I) :=
  (∀ i ∈ s, readWidth c (perp L) (cell a S i) + readWidth c (perp L) (s \ cell a S i)
    ≤ readWidth c (perp L) s) ∨
  ((∀ i ∈ s, width b (cell a S i) + width b (s \ cell a S i) ≤ width b s) ∧
    width b u + width b (s \ u) ≤ width b s) ∨
  (∃ i ∈ t, width b (cell a S i) + width b (s \ cell a S i) ≤ width b s ∧
      width b (s \ cell a S i) + readWidth c (perp L) (s \ cell a S i) + 1
    ≤ (s \ cell a S i).ncard)

theorem cases_generic [Infinite K] (h : Formula a b c) (hs : active a S = s)
    (hl : SendsTo S L) (hd : 3 ≤ finrank K S) (ht : t ⊆ s)
    (ht' : readWidth a S t = finrank K S) (hy : Y ∈ S)
    (hh : width b s + readWidth c (perp L) s + 1 = s.ncard) : Cases a b c S L s t (seen a Y) := by
  obtain ⟨X,hx,hX⟩ := generic a S
  have hf : ∀ i, words a s X i ≠ 0 := fun i => hX.ge (hs.ge i.property)
  let F := ratios a S s (words a s X)
  have he : finrank K F = finrank K S :=
    (dim_inj _ _ (scale_inj (v := (words a s X)⁻¹) (fun i => inv_ne_zero (hf i)))).trans (read_all h hs)
  let U := ((perp L).map (words c s)).map (scale (words a s X))
  let W := ann (words b s).range
  have hu : finrank K U = readWidth c (perp L) s := dim_inj _ _ (scale_inj hf)
  have hw : width b s + finrank K W = s.ncard := by
    have := ann_dim (words b s).range
    rwa [read_rank,Set.fintypeCard_eq_ncard] at this
  have he' (i : s) := ratio_cells hs hx hf i
  obtain ⟨hle,ha⟩ := actions h hs hl hx hf
  have h1 : 1 ∈ F := by
    refine ⟨_,⟨X,hx,rfl⟩,?_⟩
    exact funext fun i => inv_mul_cancel₀ (hf i)
  have ht0 : S ⊓ perp (hull a t) = ⊥ := by
    have := read_sum a S t
    exact finrank_eq_zero.mp (by omega)
  have htest (f) (hf' : f ∈ F) (hv : ∀ i ∈ (Subtype.val ⁻¹' t : Set s), f i = 0) : f = 0 := by
    obtain ⟨_,⟨A,hA,rfl⟩,rfl⟩ := hf'
    have hA0 : A ∈ S ⊓ perp (hull a t) := by
      refine ⟨hA,mem_perp_hull.mpr (fun i hi => ?_)⟩
      exact (mul_eq_zero.mp (show (words a s X ⟨i,ht hi⟩)⁻¹ * trace (a i * A) = 0 from
        hv ⟨i,ht hi⟩ hi)).resolve_left (inv_ne_zero (hf _))
    rw [ht0,mem_bot] at hA0
    rw [hA0,map_zero,map_zero]
  rcases alternative hle (show finrank K W ≤ finrank K U + 1 by omega)
    (hd.trans he.ge) ha h1 htest with h₁ | h₂ | ⟨i,hi,h₃⟩
  · left
    intro i hi
    have hm := h₁ ⟨i,hi⟩
    rw [he'] at hm
    exact stable_rank (cell_sub_active.trans hs.le) (stable_unscale hf hm)
  · right;left
    have hw' (v : Set I) (hv : v ⊆ s) (hm : Stable (mask K s v) W) :
        width b v + width b (s \ v) ≤ width b s := by
      have ht := stable_dual hm
      rw [← Submodule.map_top] at ht
      have := stable_rank hv ht
      rwa [read_top,read_top,read_top] at this
    constructor
    · intro i hi
      have hm := restrict_cell h₂ ⟨i,hi⟩
      rw [he'] at hm
      exact hw' _ (cell_sub_active.trans hs.le) hm
    apply hw' _ ((seen_active _ hy).trans hs.le)
    apply (h₂ _ (show scale (words a s X)⁻¹ (words a s Y) ∈ F from ⟨_,⟨Y,hy,rfl⟩,rfl⟩)).change
    intro i j heq
    have hh := congrArg (· ≠ (0:K)) heq
    change ((words a s X i)⁻¹ * words a s Y i ≠ 0) = ((words a s X j)⁻¹ * words a s Y j ≠ 0) at hh
    simp only [ne_eq,mul_eq_zero,inv_eq_zero,hf,false_or] at hh
    exact if_congr (Iff.of_eq hh) rfl rfl
  right;right
  rw [he'] at h₃
  have := cross_rank hf h₃
  refine ⟨i,hi,?_,by omega⟩
  have hv : Stable (mask K s (cell a S i.val)) W := fun w hw => hle (h₃ w hw)
  have ht := stable_dual hv
  rw [← Submodule.map_top] at ht
  have := stable_rank (cell_sub_active.trans hs.le) ht
  rwa [read_top,read_top,read_top] at this

end

variable {E : Type} [Field E]

omit [Fintype I] in
theorem spread_read (f : K →+* E) (a : I → M K) (S : Family K) (s : Set I) :
    readWidth (upList f a) (spread f S) s = readWidth a S s := by
  have hh := read_sum (upList f a) (spread f S) s
  rw [up_hull,← spread_ann,← spread_inf,spread_dim,spread_dim] at hh
  have := read_sum a S s
  omega

omit [Fintype I] in
theorem cut_single (a : I → M K) (S : Family K) (i : I) :
    cut a S i = S ⊓ perp (hull a {i}) := by
  ext X
  change X ∈ S ∧ trace (a i * X) = 0 ↔ X ∈ S ∧ X ∈ perp (hull a {i})
  simp [mem_perp_hull]

omit [Fintype I] in
theorem spread_cell (f : K →+* E) (a : I → M K) (S : Family K) (i : I) :
    cell (upList f a) (spread f S) i = cell a S i := by
  rw [cell,cell,cut_single,cut_single,up_hull,← spread_ann,← spread_inf,active_up,active_up]

theorem cases (h : Formula a b c) (hs : active a S = s) (hl : S ≤ byCols P)
    (hd : 3 ≤ finrank K S) (ht : t ⊆ s)
    (ht' : readWidth a S t = finrank K S) (hy : Y ∈ S) (hh : width b s + readWidth c (perp (byCols P)) s + 1 = s.ncard) :
    Cases a b c S (byCols P) s t (seen a Y) := by
  let f := extension K
  have hf : Formula (upList f a) (upList f b) (upList f c) := h.baseChange f
  have hl' : spread f S ≤ byCols (grow f P) := by rw [← spread_cols];exact spread_mono _ hl
  have he := cases_generic hf ((active_up f _ _).trans hs) (cols_sends hl')
    (by rwa [spread_dim]) ht (by rwa [spread_read,spread_dim]) (in_spread f hy)
    (by rwa [up_width,← spread_cols,← spread_ann,spread_read])
  have hs' : seen (upList f a) (up f Y) = seen a Y := by
    ext i
    change trace (up f (a i) * up f Y) ≠ 0 ↔ trace (a i * Y) ≠ 0
    rw [← up_mul,up_trace,map_ne_zero_iff f f.injective]
  rw [hs'] at he
  unfold Cases at *
  simpa only [← spread_cols,← spread_ann,spread_read,up_width,spread_cell] using he

end Diag

section

open Hyper Five

theorem square_tight_sparse [Infinite K] {n : ℕ} (h : Formula a b c)
    (H : Five.Square a b c s P Q) (ha : active a (rectangle P Q) = s)
    (hsize : ∀ t ⊆ s, (∀ i ∈ t, ∀ j ∈ t, same a (rectangle P Q) i j) → t.ncard ≤ n) :
    (s ∩ active b (byCols (normal Q))).ncard ≤ n * (width b s - 6) ∨
    (s ∩ active c (perp (byCols P))).ncard ≤ n * (width c s - 6) := by
  by_cases hr : Five.Rigid a b c s P Q
  · left
    let m (X : rectangle P Q) (i : s) := if trace (a i.val * X.val) = 0 then (1:K) else 0
    have hh (X : rectangle P Q) : Stable (m X) (inputs b s Q) :=
      H.split hr (m X) fun i j he => if_congr (he _ X.property) rfl rfl
    let t := active (onSet b s) (byCols (normal Q))
    have hu : t.ncard ≤ n * finrank K (inputs b s Q) := by
      refine stable_card hh ?_ ?_
      · rintro i ⟨X,hX,hi⟩
        exact ⟨_,⟨X,hX,rfl⟩,hi⟩
      intro w _ he
      rw [← Set.ncard_image_of_injective w Subtype.val_injective]
      refine hsize _ (by rintro _ ⟨i,_,rfl⟩;exact i.property) ?_
      rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ X hX
      have hh := he ⟨X,hX⟩ i hi j hj
      dsimp only [m] at hh
      split_ifs at hh <;> simp_all only [one_ne_zero,zero_ne_one,iff_self]
    rw [← active_on,Set.ncard_image_of_injective _ Subtype.val_injective]
    have hd : finrank K (inputs b s Q) = width b s - 6 := by
      have := ruling_read H.right H.rows
      change readWidth b (byCols (normal Q)) s = width b s - 6
      omega
    exact hu.trans (by rw [hd])
  right
  unfold Five.Rigid at hr
  push Not at hr
  obtain ⟨z,p,q,C,ht⟩ := hr
  have hh (X : rectangle P Q) : Stable (cellMult a s p q X) (exteriorTests c s P) :=
    extras H C ht (shorten_orth h inf_le_left (by rw [ha];exact Set.inter_subset_left) X.property)
  exact exterior_sparse H C hh fun t ht => hsize t (ht.trans Set.inter_subset_left)

/-- The same count applies to any lower bounds on the supports of
three-dimensional sections of the square and of opposite rulings. -/
theorem Formula.square_count (h : Formula a b c) {m r : ℕ}
    (hp : finrank K P = 2) (hq : finrank K Q = 2) (ha : active a (rectangle P Q) = s)
    (hw : width b s + width c s = s.ncard + 1)
    (hcut : ∀ U ≤ byCols P, 3 ≤ finrank K U → m ≤ (active a U).ncard)
    (hb : r ≤ (active b (byCols (normal Q))).ncard)
    (hc : r ≤ (active c (byRows (normal P))).ncard) :
    s.ncard + r ≤ Fintype.card I + (s.ncard - m) * (width b s - 6) ∨
    s.ncard + r ≤ Fintype.card I + (s.ncard - m) * (width c s - 6) := by
  have H : Five.Square a b c s P Q := ⟨hp,hq,h.computes ha.le,ha.ge,hw⟩
  let f := extension K
  have ha' : active (upList f a) (rectangle (grow f P) (grow f Q)) = s := by
    rwa [← spread_rectangle,active_up]
  have hf : Formula (upList f a) (upList f b) (upList f c) := h.baseChange f
  have he := square_tight_sparse (n := s.ncard - m) hf (H.extend f) ha'
  rw [← spread_rectangle,← perp_rows,← spread_rows,← spread_ann,active_up,
    ← spread_cols,← spread_ann,active_up,perp_rows,up_width,up_width,perp_cols] at he
  have hc' (v : Set I) (hv : r ≤ v.ncard) : s.ncard + r ≤ Fintype.card I + (s ∩ v).ncard := by
    have := Set.ncard_union_add_ncard_inter s v
    have hn := Set.ncard_le_card (s ∪ v)
    rw [Nat.card_eq_fintype_card] at hn
    omega
  apply Or.imp (fun ht => (hc' _ hb).trans (Nat.add_le_add_left ht _))
    (fun ht => (hc' _ hc).trans (Nat.add_le_add_left ht _))
  apply he
  intro t ht ht'
  rcases t.eq_empty_or_nonempty with h0|⟨i,hi⟩
  · simp [h0]
  have hm : active a (cut a (rectangle P Q) i) ⊆ s \ t := by
    rintro j ⟨X,hx,hxj⟩
    exact ⟨ha.le ⟨X,hx.1,hxj⟩,fun hj => hxj ((Five.same_down f
      (ht' _ hi _ hj) _ hx.1).mp hx.2)⟩
  have := dim_cut a (rectangle P Q) (ha.ge (ht hi))
  have hd : finrank K (rectangle P Q) = 4 := by rw [rect_dim hp,hq]
  have := hcut (cut a (rectangle P Q) i) (cut_le.trans inf_le_left) (by unfold cut;omega)
  have := Set.ncard_mono hm
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  omega

theorem Formula.square_fifteen (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank K P = 2) (hq : finrank K Q = 2)
    (ha : active a (rectangle P Q) = s) (hs : s.ncard = 15)
    (hb : 8 ≤ width b s) (hc : 8 ≤ width c s)
    (hcut : ∀ U ≤ byCols P, 3 ≤ finrank K U → 12 ≤ (active a U).ncard)
    (hr : 15 ≤ (active b (byCols (normal Q))).ncard)
    (hr' : 15 ≤ (active c (byRows (normal P))).ncard) : False := by
  have hh := (square_lb I hp hq).joint (h.computes ha.le) ha.ge inf_le_left inf_le_right
  rw [hp,hq] at hh
  have he := h.square_count hp hq ha (by omega) hcut hr hr'
  rw [hs] at he
  omega

end

section

variable {a b c : I → M F₃} {P Q : Lines F₃} {X Y Z : M F₃} {S T : Family F₃}

theorem Uniform.square16 (hu : Uniform I 7) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 2) (hq : finrank F₃ Q = 2)
    (ha : active a (rectangle P Q) = s) : 16 ≤ s.ncard := by
  by_contra! hsmall
  have hd : finrank F₃ (rectangle P Q) = 4 := by rw [rect_dim hp,hq]
  have hs : s.ncard = 15 := le_antisymm (by omega) (hu.four15 h hn hp inf_le_left hd.ge ha.le)
  have hc := h.computes ha.le
  have := (hu h).snd.plane' (by decide) hq (hc.rect_rows hp)
  have := (hu h).trd.plane (by decide) hp (hc.has_plane hp inf_le_left hd.ge)
  have := ncard_parts s
  apply h.square_fifteen hn hp hq ha hs (by omega) (by omega)
  · exact fun _ hl hd' => hu.triple12 h hn hp hl hd' (.refl _)
  · exact hu.ray15 h.cycle hn (normal_line hq) (.refl _)
  rw [← flip_active,turn_rows]
  exact hu.ray15 h.cycle.cycle.flip hn (normal_line hp) (.refl _)

theorem Uniform.four_direction (hu : Uniform I 7) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 2)
    (hl : S ≤ byCols P) (hd : finrank F₃ S = 4)
    (ha : active a S = s) (hs : s.ncard ≤ 15) : finrank F₃ (rightDirs S) = 3 := by
  by_contra hq
  have hq' : finrank F₃ (rightDirs S) = 2 := by
    have := rect_bound hp hl
    have hh := (rightDirs S).finrank_le
    rw [dimV] at hh
    omega
  have he := rect_full hp hl hd hq'
  have := hu.square16 h hn hp hq' (s := s) (by rwa [he])
  omega

structure OuterSeven (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (S : Family F₃) :
    Prop extends FourSection a b c s P S where
  size : s.ncard = 15
  inner : sᶜ.ncard = 7
  seven : ∃ Z ∈ byRows (normal P), seen c Z = sᶜ

namespace OuterSeven

theorem wide (h : OuterSeven a b c s P S) : width b s = 9 :=
  (h.formula.computes h.scope.le).right_full
    (h.min.four_direction h.formula h.length h.plane h.block h.dim h.scope h.size.le)

theorem limits (h : OuterSeven a b c s P S) (ht : t ⊆ s) :
    (1 ≤ t.ncard → 1 ≤ readWidth a S t) ∧
    (4 ≤ t.ncard → 2 ≤ readWidth a S t) ∧
    (6 ≤ t.ncard → 3 ≤ readWidth a S t) ∧
    (10 ≤ t.ncard → 4 ≤ readWidth a S t) := by
  have := h.read_bounds ht
  have := h.size
  omega

end OuterSeven

theorem Uniform.outerSeven (hu : Uniform I 7) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hz : Z.rank = 1) (hw : wt c Z = 7) :
    OuterSeven a b c (seen c Z)ᶜ (normal (rPart Z)) (perp (hull a (seen c Z))) := by
  let D := seen c Z
  let S := perp (hull a D)
  let P := normal (rPart Z)
  have he := (hu h.cycle.cycle).small22 hn hz (by omega)
  obtain ⟨_,ha,_⟩ := he.resolve_right (fun h => by omega)
  have hp := plane_normal ((rPart_dim Z).trans hz)
  have hl : S ≤ byCols P :=
    perp_hull_le_cols (h.cycle.cycle.gives (Set.Subset.refl D)).right_space
  have hd : finrank F₃ S = 4 := by
    have hh := dim_perp_hull a (seen c Z)
    rw [ha] at hh
    unfold S D;omega
  have hs := hu.four15 h hn hp hl hd.ge (Set.Subset.refl _)
  have hu' : active a S ⊆ Dᶜ := perp_scope a D
  have hc : Dᶜ.ncard = 15 := by
    have := ncard_parts D
    have := hs.trans (Set.ncard_mono hu')
    have : D.ncard = 7 := hw
    omega
  have he := Set.eq_of_subset_of_ncard_le hu' (hc.le.trans hs)
  refine ⟨⟨hu,h,hn,hp,hl,hd,he,?_⟩,hc,?_,Z,?_,?_⟩
  · intro a' b' c' h'
    rw [he,hc]
    exact hu.four15 h' hn hp hl hd.ge (.refl _)
  · rw [compl_compl];exact hw
  · rw [normal_normal];exact row_space Z
  exact (compl_compl D).symm

structure FarSeven (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (S T : Family F₃)
    (u : Set I) : Prop extends OuterSeven a b c s P S where
  pencil : T ≤ byRows (normal P)
  two : finrank F₃ T = 2
  total : active (maskList c s) T = u
  lower : ∀ Z ∈ T, Z ≠ 0 → 6 ≤ wt (maskList c s) Z

theorem OuterSeven.far (h : OuterSeven a b c s P S)
    (hz : Z ∈ byRows (normal P)) (hd : seen c Z = sᶜ)
    (hfar : ∀ Y ∈ byRows (normal P), Y ∉ F₃ ∙ Z → 6 ≤ (s ∩ seen c Y).ncard) :
    ∃ T u, FarSeven a b c s P S T u := by
  have hw : wt c Z = 7 := by rw [wt,hd,h.inner]
  let R := byRows (normal P)
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (seen c Z).ncard ≠ 0 by unfold wt at hw;omega)
  have hp := normal_line h.plane
  have hr : finrank F₃ R = 3 := by unfold R; rw [rows_dim,hp]
  obtain ⟨T,hl,ht,hzt,_⟩ := masked_pencil c hr hz hi hd.le
  refine ⟨T,_,h,hl,ht,rfl,?_⟩
  intro Y hy hy0
  rw [wt,mask_seen]
  exact hfar _ (hl hy) (Apart.symm (show Apart F₃ Y Z from
    ⟨hy0,fun h => hzt ((span_singleton_le_iff_mem _ _).mpr hy h)⟩)).2

namespace FarSeven

theorem sub (h : FarSeven a b c s P S T u) : u ⊆ s :=
  h.total.ge.trans (mask_sub _ _ _)

theorem sum (h : FarSeven a b c s P S T u) (hz : Z ∈ T) (hz0 : Z ≠ 0)
    (ht : seen (maskList c s) Z = t) :
    width b u + readWidth a S t + readWidth a S (u \ t) ≤ u.ncard := by
  obtain ⟨Y,hy,hzy⟩ := pair_inside h.two.ge hz hz0
  have he := hzy.symm.seen_union h.two hy hz (maskList c s)
  rw [h.total,ht] at he
  exact h.toOuterSeven.on_pair (h.pencil hz) (h.pencil hy) ht he

theorem hits (h : FarSeven a b c s P S T u) (ht : t ⊆ s) (hm : 10 ≤ t.ncard)
    (ht' : byCols P ≤ hull c t) : 8 ≤ width c t := by
  have he : T ⊓ perp (hull c t) = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun Z hz => ?_
    by_contra hn
    have hh := h.lower Z hz.1 hn
    have hh' : seen (maskList c s) Z ⊆ s \ t := by
      rw [mask_seen]
      exact Set.subset_inter Set.inter_subset_left
        (Set.inter_subset_right.trans ((seen_active c hz.2).trans (perp_scope _ _)))
    have := Set.ncard_mono hh'
    have := Set.ncard_sdiff_add_ncard_of_subset ht
    have := h.size
    unfold wt at hh;omega
  have hs := finrank_sup_add_finrank_inf_eq T (perp (hull c t))
  rw [h.two,finrank_eq_zero.mpr he] at hs
  have hr := finrank_mono (sup_le h.pencil (perp_hull_le_rows ht'))
  rw [rows_dim,normal_line h.plane] at hr
  have := dim_perp_hull c t
  omega

theorem pivot (h : FarSeven a b c s P S T u) (ht : t ⊆ s) (ht' : 4 ≤ t.ncard) :
    ∃ i ∈ t, ∀ U ≤ cut a S i, finrank F₃ U ≤ finrank F₃ (rightDirs U) := by
  exact h.projected_cut h.size.le
    (h.min.four_direction h.formula h.length h.plane h.block h.dim h.scope h.size.le)
    ht ht' (fun _ hv => h.hits (hv.trans Set.sdiff_subset))

end FarSeven

namespace OuterSeven

theorem drop (h : OuterSeven a b c s P S) (ht : t ⊆ s) (ht' : t.ncard ≤ 13) :
    t.ncard ≤ width b t + 5 := by
  obtain ⟨v,htv,hv,hv'⟩ := Set.exists_subsuperset_card_eq ht ht' (by rw [h.size];decide)
  have := h.size
  have := (h.surviving hv (by omega)).2 hv'.ge
  have := width_drop b htv
  omega

end OuterSeven

theorem Uniform.ten_nine (hu : Uniform I 7) (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 1) (hl : S ≤ byCols P)
    (hd : finrank F₃ S = 2) (ha : active a S ⊆ s) (hs : s.ncard ≤ 10) :
    ∃ X ∈ S, wt a X = 9 := by
  obtain ⟨X,hx,Y,hy,hxy⟩ := some_pair hd.ge
  have he := four_weights a X Y
  rw [hxy.seen_union hd hx hy] at he
  by_contra! hmiss
  have hh (Z) (hz : Z ∈ S) (hz0 : Z ≠ 0) : wt a Z = 7 ∨ 10 ≤ wt a Z := by
    have hr := pure_cols hp hl Z hz hz0
    have := (hu h).fst Z hr
    have := hu.no_eight h hn hr
    have := hmiss Z hz
    omega
  have := hh _ hx hxy.1
  have := hh _ hy hxy.ne
  have := hh _ (add_mem hx hy) hxy.add_nonzero
  have := hh _ (sub_mem hx hy) hxy.sub_nonzero
  have := Set.ncard_mono ha
  omega

theorem Uniform.ten_common (hu : Uniform I 7) (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 1) (hl : S ≤ byCols P)
    (hd : finrank F₃ S = 2) (ha : active a S ⊆ s) (hs : s.ncard ≤ 10)
    (ht : t ⊆ s) (hc : hull c t ≤ byCols P) : t.ncard ≤ 1 := by
  obtain ⟨X,hx,hX⟩ := hu.ten_nine h hn hp hl hd ha hs
  have hh := ((hu h).fst.counts (by decide) (pure_cols hp hl) (.refl (active a S))).2.1 hd
  have := Set.ncard_mono ha
  have hv : seen a X ⊆ s \ t := by
    intro i hi
    refine ⟨ha (seen_active a hx hi),?_⟩
    intro hi'
    obtain ⟨Z,hz,hzi,_⟩ := hu.full_private h hn hp hl hd (by omega) hx hX hi
    exact hzi (mem_perp'.mp hz _ (hc (mem_hull c hi')))
  have := Set.ncard_mono hv
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  unfold wt at hX
  omega

theorem Uniform.ten_common' (hu : Uniform I 7) (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 1) (hl : S ≤ byRows P)
    (hd : finrank F₃ S = 2) (ha : active a S ⊆ s) (hs : s.ncard ≤ 10)
    (ht : t ⊆ s) (hc : hull b t ≤ byRows P) : t.ncard ≤ 1 := by
  apply hu.ten_common h.flip hn hp (S := turn S) _ _ _ hs ht
  · rw [turn_hull,← turn_rows];exact flip_subset hc
  · rw [← turn_rows];exact flip_subset hl
  · rwa [turn_dim]
  rwa [flip_active]

theorem Uniform.varying7 (hu : Uniform I 7) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 1)
    (hl : S ≤ byCols P) (hd : finrank F₃ S = 2) (ha : active a S ⊆ s) :
    10 ≤ s.ncard ∧ 7 ≤ width b s := by
  have hh := (hu h).fst.counts (by decide) (pure_cols hp hl) ha
  have hs : 10 ≤ s.ncard := by have := hh.2.1 hd;omega
  refine ⟨hs,?_⟩
  have hc := h.computes ha
  have hv := column_ruling_dim hp hl
  have hw := hc.right_dim
  by_contra! hsmall
  have hq : finrank F₃ (rightDirs S) = 2 := by omega
  have he := Submodule.eq_of_le_of_finrank_le hc.right_dirs (by rw [rows_dim,hq];change width b s ≤ 6;omega)
  have := hu.cap7 h.cycle hn hq he.ge
  omega

theorem Uniform.ten_width (hu : Uniform I 7) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 1)
    (hl : S ≤ byCols P) (hd : finrank F₃ S = 2) (ha : active a S = s) (hs : s.ncard = 10) :
    width c s ≤ 6 := by
  have hh := h.flip.width_sum (S := turn S)
    (show turn S ≤ byRows P by rw [← turn_cols];exact flip_subset hl)
  rw [flip_active,flip_width,flip_width,ha] at hh
  have := hu.varying7 h hn hp hl hd ha.le
  omega

/-- Cutting a ruling down to a pencil. The active coordinates support
at least seven independent B labels and three independent exterior C
tests, increasing to four exterior tests at length eleven. -/
theorem Uniform.seven_pencil (hu : Uniform I 7) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 1)
    (hl : S ≤ byCols P) (hd : finrank F₃ S = 2) (ha : active a S = s) :
    10 ≤ s.ncard ∧ 7 ≤ width b s ∧
    readWidth c (perp (byCols P)) s + 3 = width c s ∧
    width b s + readWidth c (perp (byCols P)) s ≤ s.ncard ∧
    3 ≤ readWidth c (perp (byCols P)) s ∧
    (11 ≤ s.ncard → 4 ≤ readWidth c (perp (byCols P)) s) ∧
    (width b s ≤ 8 → finrank F₃ (rightDirs S) = 2) := by
  obtain ⟨hs,hb⟩ := hu.varying7 h hn hp hl hd ha.le
  have hh : width b s + readWidth c (perp (byCols P)) s ≤ s.ncard :=
    ha ▸ h.active_read (cols_sends hl)
  have hc := h.computes ha.le
  have he : byCols P ≤ hull c s := by
    obtain ⟨X,hx,hx0⟩ := nonzero_of_dim (A := S) (by omega)
    have hv := (hc hx).left_space
    rwa [Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr (hl hx))
      ((cPart_dim _).trans ((pure_cols hp hl _ hx hx0).trans hp.symm))] at hv
  have hr : readWidth c (perp (byCols P)) s + 3 * finrank F₃ P = width c s :=
    exteriorTests_dim he
  rw [hp] at hr
  have := dim_perp_hull c s
  have := hu.triple12' h.cycle.cycle hn (plane_normal hp)
    (perp_hull_le_rows he) (ha := perp_scope c s)
  have := hu.four15' h.cycle.cycle hn (plane_normal hp)
    (perp_hull_le_rows he) (ha := perp_scope c s)
  have := ncard_parts s
  have := hc.right_dim
  have := column_ruling_dim hp hl
  omega

structure RaySeven (a b c : I → M F₃) (s : Set I) (P : Lines F₃) : Prop where
  min : Uniform I 7
  formula : Formula a b c
  length : Fintype.card I ≤ 22
  line : finrank F₃ P = 1
  scope : active a (byCols P) = s
  size : s.ncard = 15
  inner : sᶜ.ncard = 7
  short : width c s = 8

namespace RaySeven

theorem wide (h : RaySeven a b c s P) : width b s = 9 :=
  ((h.formula.computes h.scope.le).ruling_width h.line).2.1

theorem least (h : RaySeven a b c s P) : LeastSupport a (byCols P) := by
  intro a' b' c' h'
  rw [h.scope,h.size]
  exact h.min.ray15 h' h.length h.line (.refl _)

theorem weight (h : RaySeven a b c s P) (hx : X ∈ byCols P) (hx0 : X ≠ 0) :
    7 ≤ wt a X ∧ wt a X ≠ 8 := by
  have hr := pure_cols h.line le_rfl _ hx hx0
  exact ⟨(h.min h.formula).fst X hr,h.min.no_eight h.formula h.length hr⟩

theorem projection (h : RaySeven a b c s P) :
    readWidth c (perp (byCols P)) s = 5 := by
  have he : readWidth c (perp (byCols P)) s + 3 * finrank F₃ P = width c s :=
    exteriorTests_dim ((h.formula.computes h.scope.le).ruling_width h.line).1
  rw [h.line,h.short] at he
  omega

theorem outer_add (h : RaySeven a b c s P) (hw : width a sᶜ = 6) (hi : i ∈ s)
    (ht : sᶜ ⊆ t) (hi' : i ∈ t) : 7 ≤ width a t := by
  have hlt : hull a sᶜ < hull a t := by
    refine lt_of_le_not_ge (hull_mono _ ht) fun he => ?_
    have hl := he (mem_hull a hi')
    obtain ⟨X,hx,hxi⟩ := h.scope.ge hi
    have hr : X ∈ perp (hull a sᶜ) := active_confined.mp h.scope.le hx
    exact hxi (mem_perp'.mp hr _ hl)
  have he : width a sᶜ < width a t := finrank_lt_finrank_of_lt hlt
  rw [hw] at he
  omega

theorem at_pencil (h : RaySeven a b c s P) (hl : T ≤ byCols P)
    (hd : finrank F₃ T = 2) (ha : active a T = t) :
    10 ≤ t.ncard ∧ 7 ≤ width b t ∧ (width a sᶜ = 6 → 12 ≤ t.ncard → 8 ≤ width b t) ∧
    (width a sᶜ = 6 → 14 ≤ t.ncard → 9 ≤ width b t) ∧ 3 ≤ readWidth c (perp (byCols P)) t ∧
    (11 ≤ t.ncard → 4 ≤ readWidth c (perp (byCols P)) t) := by
  obtain ⟨ht,hb,_,_,hr,hr',hdim⟩ :=
    h.min.seven_pencil h.formula h.length h.line hl hd ha
  have hs : t ⊆ s := ha.ge.trans ((active_mono a hl).trans h.scope.le)
  have hc := h.formula.computes ha.le
  have ht' := ncard_parts t
  have hn := h.length
  refine ⟨ht,hb,?_,?_,hr,hr'⟩
  · intro hph hm
    by_contra! hsmall
    have hq := hdim (by omega)
    have hL := perp_hull_le_cols hc.right_dirs
    have h₂ : finrank F₃ (perp (hull b t)) = 2 := by have := dim_perp_hull b t;omega
    have hv := h.min.varying7 h.formula.cycle hn (normal_line hq) hL h₂ (perp_scope b t)
    have hv' : active b (perp (hull b t)) = tᶜ := Set.eq_of_subset_of_ncard_le (perp_scope b t)
      ((show tᶜ.ncard ≤ 10 by omega).trans
        (h.min.varying7 h.formula.cycle hn (normal_line hq) hL h₂ (.refl _)).1)
    have hw := h.min.ten_width h.formula.cycle hn (normal_line hq) hL h₂ hv' (by omega)
    have hw' := h.size
    obtain ⟨j,hj,hjt⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
      (show t.ncard < s.ncard by
        have := ncard_parts s
        have := h.inner
        omega)
    have := h.outer_add hph hj (Set.compl_subset_compl.mpr hs) hjt
    omega
  intro hph hm
  by_contra! hsmall
  have hq := hdim (by omega)
  have hL := perp_hull_le_cols hc.right_dirs
  obtain ⟨Y,hy,hy0⟩ := nonzero_of_dim (A := perp (hull b t)) (by have := dim_perp_hull b t;omega)
  have hy' := (seen_active b hy).trans (perp_scope b t)
  have hy1 := pure_cols (normal_line hq) hL _ hy hy0
  have hw : wt b Y ≤ 8 := (Set.ncard_mono hy').trans (by omega)
  obtain ⟨h7,_,h5⟩ := ((h.min h.formula.cycle).small22 hn hy1 hw).resolve_right
    (fun h8 => h.min.no_eight h.formula.cycle hn hy1 h8.1)
  have htt : t.ncard < s.ncard := by
    apply lt_of_le_of_ne (Set.ncard_mono hs)
    intro heq
    have := Set.eq_of_subset_of_ncard_le hs heq.ge
    rw [this,h.wide] at hsmall
    omega
  obtain ⟨j,hj,hjt⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard htt
  have := h.outer_add hph hj (Set.compl_subset_compl.mpr hs) hjt
  have := width_drop a hy'
  unfold wt at h7
  omega

theorem data (h : RaySeven a b c s P) (hi : i ∈ s)
    (ht : cell a (byCols P) i = t) :
    t ⊆ s ∧ 1 ≤ t.ncard ∧ t.ncard ≤ 5 ∧
    3 ≤ readWidth c (perp (byCols P)) (s \ t) ∧
    (t.ncard ≤ 4 → 4 ≤ readWidth c (perp (byCols P)) (s \ t)) ∧
    (width a sᶜ = 6 → width b t + width b (s \ t) ≤ width b s →
      4 ≤ t.ncard ∧ 2 * width b t ≤ t.ncard ∧
      (s \ t).ncard ≤ width b (s \ t) + readWidth c (perp (byCols P)) (s \ t)) := by
  have hi' := h.scope.ge hi
  have hit := ht.le (in_cell hi')
  have he : active a (cut a (byCols P) i) = s \ t := by
    rw [← ht,cell,h.scope]
    exact (Set.sdiff_sdiff_cancel_left ((active_mono _ cut_le).trans h.scope.le)).symm
  have hd : finrank F₃ (cut a (byCols P) i) = 2 := by
    have := dim_cut a _ hi'
    rw [cols_dim,h.line] at this
    unfold cut;omega
  have := h.at_pencil cut_le hd he
  have hu := ht.ge.trans (cell_sub_active.trans h.scope.le)
  have := Set.ncard_sdiff_add_ncard_of_subset hu
  have := h.size
  have := h.wide
  have hb : 1 ≤ width b t := by
    have hf := h.least.nonzero h.formula hi'
    have hm : finrank F₃ (F₃ ∙ b i) ≤ width b t :=
      finrank_mono ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hit))
    rwa [finrank_span_singleton hf] at hm
  have := width_le b t
  refine ⟨hu,by omega,by omega,by omega,by omega,?_⟩
  intro hph hw
  have := h.least.cell_pair h.formula (show t ⊆ cell a (byCols P) i from ht.ge)
  omega

theorem separate (h : RaySeven a b c s P) (hph : width a sᶜ = 6) :
    ∀ i ∈ s, readWidth c (perp (byCols P)) (cell a (byCols P) i) +
      readWidth c (perp (byCols P)) (s \ cell a (byCols P) i) ≤ 5 := by
  have he := Diag.cases h.formula h.scope le_rfl (by rw [cols_dim,h.line])
    (Set.Subset.refl s) (Diag.read_all h.formula h.scope) (zero_mem _)
    (by rw [h.wide,h.projection,h.size])
  rcases he with he | ⟨he,_⟩ | ⟨i,hi,hb,hc⟩
  · rw [← h.projection];exact he
  · have hh := cell_average a b (byCols P) ⊤ (d := 2) (e := 1) (fun i hi => by
      rw [read_top,one_mul]
      exact ((h.data (h.scope.le hi) rfl).2.2.2.2.2 hph (he i (h.scope.le hi))).2.1)
    rw [h.scope,read_top,h.wide,h.size] at hh
    omega
  have := ((h.data hi rfl).2.2.2.2.2 hph hb).2.2
  omega

theorem cost (h : RaySeven a b c s P)
    (hsep : ∀ i ∈ s, readWidth c (perp (byCols P)) (cell a (byCols P) i) +
      readWidth c (perp (byCols P)) (s \ cell a (byCols P) i) ≤ 5) (hi : i ∈ s)
    (ht : cell a (byCols P) i = t) (hd : 1 ≤ readWidth c (perp (byCols P)) t) :
    (3 ≤ t.ncard ∧ readWidth c (perp (byCols P)) t = 1) ∨
    (t.ncard = 5 ∧ readWidth c (perp (byCols P)) t = 2) := by
  let L := perp (byCols P)
  have he := hsep i hi
  rw [ht] at he
  obtain ⟨hts,_,_,_,_,_⟩ := h.data hi ht
  have hhi := h.scope.ge hi
  obtain ⟨X,hx,hxi⟩ := h.scope.ge hi
  have hv := h.formula.read_orth hx (cols_sends (le_refl (byCols P)))
    ((seen_active a hx).trans h.scope.le)
    ((Set.sdiff_sdiff_cancel_left hts).le.trans (ht.ge.trans (cell_seen hx hxi)))
    (inf_le_left (b := perp (hull c (s \ t)))) (B := ⊤)
    (fun Y _ Z hz j hj => by rw [mem_perp_hull.mp hz.2 j hj,mul_zero])
  have hm := read_drop c L s (s \ t)
  rw [read_top,Set.sdiff_sdiff_cancel_left hts] at hv
  unfold L at hm
  rw [Set.sdiff_sdiff_cancel_left hts,h.projection] at hm
  by_cases hn : 2 ≤ t.ncard
  · have := h.least.cell_pair h.formula ht.ge hn
    omega
  subst t
  have hb := h.least.nonzero h.formula hhi
  have hj : finrank F₃ (F₃ ∙ b i) ≤ width b (cell a (byCols P) i) :=
    finrank_mono ((span_singleton_le_iff_mem _ _).mpr (mem_hull _ (in_cell hhi)))
  rw [finrank_span_singleton hb] at hj
  omega

end RaySeven

theorem RaySeven.impossible (h : RaySeven a b c s P)
    (hsep : ∀ i ∈ s, readWidth c (perp (byCols P)) (cell a (byCols P) i) +
      readWidth c (perp (byCols P)) (s \ cell a (byCols P) i) ≤ 5) : False := by
  have hs : (active a (byCols P)).ncard = 15 := by rw [h.scope,h.size]
  have hr : readWidth c (perp (byCols P)) (active a (byCols P)) = 5 := by rw [h.scope];exact h.projection
  refine no_large_cells (a := a) (c := c) (S := byCols P) (T := perp (byCols P))
    h.line rfl (by omega) (by omega) (by omega) ?_ ?_ ?_
  · exact fun _ hx h0 => ⟨(h.weight hx h0).1,fun _ => (h.weight hx h0).2⟩
  · exact fun _ _ hx h0 hw => ((h.min h.formula).seven_read h.length h.line hx h0 hw).2.2.le
  intro i hi hh
  have := h.cost hsep (h.scope.le hi) rfl hh
  omega

end

namespace Diag

open Hyper High

theorem tight_generic [Infinite K] (h : Formula a b c) (hs : active a S = s)
    (hl : SendsTo S L) (hh : width b s + readWidth c (perp L) s = s.ncard) (hi : i ∈ s) :
    width b (cell a S i) + width b (s \ cell a S i) ≤ width b s ∧
    readWidth c (perp L) (cell a S i) + readWidth c (perp L) (s \ cell a S i) ≤
      readWidth c (perp L) s := by
  obtain ⟨X,hx,hX⟩ := generic a S
  have hf : ∀ i, words a s X i ≠ 0 := fun i => hX.ge (hs.ge i.property)
  let U := ((perp L).map (words c s)).map (scale (words a s X))
  let W := ann (words b s).range
  have hu : finrank K U = readWidth c (perp L) s := dim_inj _ _ (scale_inj hf)
  have hw : width b s + finrank K W = s.ncard := by
    have := ann_dim (words b s).range
    rwa [read_rank,Set.fintypeCard_eq_ncard] at this
  obtain ⟨hle,ha⟩ := actions h hs hl hx hf
  have he : U = W := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hh' (f) (hf' : f ∈ ratios a S s (words a s X)) : Stable f U :=
    fun w hw => he.ge (ha _ hf' _ hw)
  have hm := restrict_cell hh' ⟨i,hi⟩
  rw [ratio_cells hs hx hf] at hm
  refine ⟨?_,stable_rank (cell_sub_active.trans hs.le) (stable_unscale hf hm)⟩
  rw [he] at hm
  have ht := stable_dual hm
  rw [← Submodule.map_top] at ht
  have := stable_rank (cell_sub_active.trans hs.le) ht
  rwa [read_top,read_top,read_top] at this

theorem tight (h : Formula a b c) (hs : active a S = s)
    (hl : S ≤ byCols P) (hh : width b s + readWidth c (perp (byCols P)) s = s.ncard)
    (hi : i ∈ s) :
    width b (cell a S i) + width b (s \ cell a S i) ≤ width b s ∧
    readWidth c (perp (byCols P)) (cell a S i) +
      readWidth c (perp (byCols P)) (s \ cell a S i) ≤ readWidth c (perp (byCols P)) s := by
  let f := extension K
  have hf : Formula (upList f a) (upList f b) (upList f c) := h.baseChange f
  have hl' : spread f S ≤ byCols (grow f P) := by rw [← spread_cols];exact spread_mono _ hl
  have he := tight_generic hf ((active_up f _ _).trans hs) (cols_sends hl')
    (by rwa [up_width,← spread_cols,← spread_ann,spread_read]) hi
  simpa only [← spread_cols,← spread_ann,spread_read,up_width,spread_cell] using he

omit [Fintype I] in
theorem extract (ht : t ⊆ s)
    (hw : width b t + width b (s \ t) ≤ width b s) (Y : M K) :
    ∃ Z, ∀ i ∈ s, i ∈ seen b Z ↔ i ∈ t ∩ seen b Y := by
  have hh : width b s ≤ readWidth b (perp (hull b (s \ t))) t + width b (s \ t) := by
    have hd := dim_shortened b s (s \ t)
    rwa [Set.sdiff_sdiff_cancel_left ht] at hd
  have he : (perp (hull b (s \ t))).map (words b t) = (words b t).range :=
    Submodule.eq_of_le_of_finrank_le (LinearMap.map_le_range) (by
      rw [read_rank];change width b t ≤ readWidth _ _ _;omega)
  obtain ⟨Z,hZ,hz⟩ := he.ge (show words b t Y ∈ (words b t).range from ⟨Y,rfl⟩)
  refine ⟨Z,fun i hi => ?_⟩
  by_cases hit : i ∈ t
  · have hzi : trace (b i * Z) = trace (b i * Y) := congrFun hz ⟨i,hit⟩
    simp [seen,hit,hzi]
  simp [seen,hit,mem_perp_hull.mp hZ i ⟨hi,hit⟩]

end Diag

end

end Lemmata.MatmulRank23.Ternary
