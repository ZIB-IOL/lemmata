module

public import Lemmata.MatmulRank23.Ternary.PrivatePencil1
public import Lemmata.MatmulRank23.Ternary.SevenComplements1

/-!
# Excluding one-dimensional private spaces when every private space has dimension at most one
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z : M F₃}
    {S T : Family F₃} {P Q L : Lines F₃} {p x z q y r : V F₃}
    {s t w u v : Set I} {i j k l e : I}

open Hyper High
open FiveOuter

variable {d e f g : Set I}

section

open FiveFinite FiveSlope

variable {x' y' z' x₁ x₂ y₁ y₂ : V F₃} {C : I → V F₃}

theorem FiveThinGroup.small_seven (H : FiveThinGroup a b c s P S T u g w)
    (hk : finrank F₃ (relations a c S T s) = 7) : w.ncard ≤ 7 := by
  by_contra! hsmall
  have hh : FiveTight a b c s P S T u g w := ⟨H,hk,hsmall⟩
  exact H.no_six hh.sizes.2.1.le hh.three.ge

namespace FiveThinGroup

theorem ceiling (H : FiveThinGroup a b c s P S T u g w) :
    w.ncard ≤ 9 ∧ (8 ≤ w.ncard → finrank F₃ (relations a c S T s) = 6 ∧
      3 ≤ (s \ u).ncard ∧ 4 ≤ g.ncard ∧ g.ncard ≤ 5 ∧ readWidth a S g ≤ 2 ∧
      3 ≤ readWidth a S (s \ u) ∧ readWidth a S w = 5) := by
  by_cases hw : 8 ≤ w.ncard
  · have hk : finrank F₃ (relations a c S T s) = 6 := by
      have := H.thin.six;have := H.thin.seven
      by_contra hn
      have := H.small_seven (by omega);omega
    have := H.margin;have := H.small
    have := H.at_six hk.ge
    have hr := H.high (.refl _) hw
    have hu := read_union a S g (s \ u)
    have hs := Set.ncard_union_le g (s \ u)
    rw [← H.decompose] at hu hs
    have := read_le a S (s \ u)
    have hg : g.ncard ≤ 5 := by
      by_contra! hsmall
      obtain ⟨i,hi,j,hj,hij⟩ := (Set.one_lt_ncard (s := s \ u)).mp (by omega)
      have hd : Disjoint g {i,j} := Set.disjoint_left.mpr fun k hk h =>
        h.elim (fun h => hi.2 (h ▸ H.sub_g hk)) (fun h => hj.2 ((show k = j from h) ▸ H.sub_g hk))
      have ht : g ∪ {i,j} ⊆ w := by
        rw [H.decompose];exact Set.union_subset_union_right _ (Set.pair_subset_iff.mpr ⟨hi,hj⟩)
      have hh := Set.ncard_union_eq hd
      rw [Set.ncard_pair hij] at hh
      have := H.high ht (by omega)
      have := read_union a S g {i,j}
      have := (read_le a S {i,j}).trans (Set.ncard_pair hij).le;omega
    exact ⟨by omega,fun _ => ⟨hk,by omega,by omega,hg,by omega,by omega,hr⟩⟩
  exact ⟨by omega,fun h => (hw h).elim⟩

end FiveThinGroup

namespace LeastSupport

variable {J : Finset I} {wgt : I → F₃}

theorem avoids_pair (hl : LeastSupport c (F₃ ∙ Z)) (h : Formula a b c)
    (ht : ∀ i ∈ J, i ∈ seen c Z) (hn : J.Nonempty) (hw : ∀ i ∈ J, wgt i ≠ 0)
    (he : ∑ i ∈ J, wgt i • a i = 0) : 2 < J.card := by
  obtain ⟨i,hi⟩ := hn
  by_contra! hsmall
  rw [← Finset.add_sum_erase J (fun i => wgt i • a i) hi] at he
  by_cases hh : (J.erase i).Nonempty
  · obtain ⟨j,hj⟩ := hh
    obtain ⟨hji,hj'⟩ := Finset.mem_erase.mp hj
    have hu := hl.apart h.cycle.cycle ((active_ray c Z).ge (ht i hi))
      (cell_ray (ht i hi) (ht j hj')) hji.symm
    rw [Finset.sum_eq_single_of_mem j hj] at he
    · apply hu.2
      refine (Submodule.smul_mem_iff _ (hw i hi)).mp ?_
      rw [eq_neg_of_add_eq_zero_left he]
      exact neg_mem (Submodule.smul_mem _ _ (mem_span_singleton_self _))
    intro k hk hkj
    obtain ⟨hki,hk'⟩ := Finset.mem_erase.mp hk
    have := Finset.two_lt_card.mpr ⟨k,hk',j,hj',i,hi,hkj,hki,hji⟩
    omega
  have hz : J.erase i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hh
  rw [hz,Finset.sum_empty,add_zero] at he
  exact hl.nonzero h.cycle.cycle ((active_ray c Z).ge (ht i hi))
    ((smul_eq_zero.mp he).resolve_left (hw i hi))

theorem avoids_two_colors (hl : LeastSupport c (F₃ ∙ Z)) (h : Formula a b c)
    (ht : ∀ i ∈ J, i ∈ seen c Z) (hn : J.Nonempty) (hw : ∀ i ∈ J, wgt i ≠ 0)
    (he : ∑ i ∈ J, wgt i • a i = 0)
    (hc : ∀ K ⊆ J, 2 < K.card → ∃ i ∈ K, ∃ j ∈ K, i ≠ j ∧ c i ∈ F₃ ∙ c j) : False := by
  induction J using Finset.strongInductionOn generalizing a b with
  | _ J ih =>
    obtain ⟨i,hi,j,hj,hij,hcij⟩ := hc J (Finset.Subset.refl _)
      (hl.avoids_pair h ht hn hw he)
    obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.mp hcij
    have hd' : d ≠ 0 := by
      intro h₀
      apply ht i hi
      rw [← hd,h₀,zero_smul,Matrix.zero_mul,trace_zero]
    let r := wgt i / wgt j / d
    have hr : wgt j * (r*d) = wgt i := by
      unfold r
      rw [div_mul_cancel₀ _ hd',mul_div_cancel₀ _ (hw j hj)]
    have hf := (h.cycle.pair_move hij hd.symm r).cycle.cycle
    have hj' := Finset.mem_erase.mpr ⟨hij.symm,hj⟩
    refine ih _ (Finset.erase_ssubset hi) hf
      (fun k hk => ht _ (Finset.mem_of_mem_erase hk))
      ⟨j,hj'⟩ (fun k hk => hw _ (Finset.mem_of_mem_erase hk)) ?_
      (fun K hK => hc K (hK.trans (Finset.erase_subset _ _)))
    rw [← Finset.add_sum_erase _ _ hj']
    rw [← Finset.add_sum_erase J (fun i => wgt i • a i) hi,
      ← Finset.add_sum_erase _ _ hj'] at he
    simp only [ite_true,smul_add,smul_smul,hr]
    rw [add_comm (wgt j • a j),add_assoc]
    refine Eq.trans ?_ he
    congr 2
    exact Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]

end LeastSupport

/-- A shortened b dyad whose selected c entries, outside the five,
belong to the same row ruling. -/
structure FiveArm (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (S : Family F₃)
    (Q : Lines F₃) (Y : M F₃) : Prop extends FiveOuter a b c s P S where
  line : finrank F₃ Q = 1
  mem : Y ∈ byRows Q
  nonzero : Y ≠ 0
  rows : hull c (s ∩ seen b Y) ≤ byRows Q

namespace FiveArm

theorem rank (H : FiveArm a b c s P S Q Y) : Y.rank = 1 := by
  have := rank_nonzero H.nonzero
  have := (rank_le_rows H.mem).trans H.line.le;omega

theorem silent (H : FiveArm a b c s P S Q Y) (hz : Z ∈ perp (byRows Q))
    (hi : i ∈ s) : trace (b i * Y) * trace (c i * Z) = 0 := by
  by_cases h : i ∈ seen b Y
  · rw [mem_perp'.mp hz _ (H.rows (mem_hull c ⟨hi,h⟩)),mul_zero]
  rw [show trace (b i * Y) = 0 from not_not.mp h,zero_mul]

theorem relation_at (H : FiveArm a b c s P S Q Y) (hz : Z ∈ perp (byRows Q)) :
    ∀ t : Set I, sᶜ ⊆ t → words b t Y * words c t Z ∈ (synth a t).ker := by
  intro t ht
  apply LinearMap.mem_ker.mpr
  rw [perp_rows] at hz
  refine Eq.trans ?_ (Panel.rows_zero H.mem hz)
  rw [H.formula.cycle.output,synth,Fintype.linearCombination_apply]
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
  intro k hk
  have h : k ∈ s := by_contra fun hn => hk ⟨⟨k,ht hn⟩,rfl⟩
  rw [H.silent ((perp_rows Q).ge hz) h,zero_smul]

theorem visible (H : FiveArm a b c s P S Q Y) :
    ∃ Z ∈ perp (byRows Q), words b sᶜ Y * words c sᶜ Z ≠ 0 := by
  by_contra! hsmall
  have hl : hull c (seen b Y) ≤ byRows Q := by
    refine hull_le.mpr fun i hi => ?_
    by_cases h : i ∈ s
    · exact H.rows (mem_hull c ⟨h,hi⟩)
    rw [← perp_perp (byRows Q)]
    refine mem_perp.mpr ?_
    intro Z hz
    have hh := congrFun (hsmall Z hz) ⟨i,h⟩
    exact (mul_eq_zero.mp hh).resolve_left hi
  have := ((H.caps.exterior_side H.min H.formula.cycle H.count H.rank).1.trans
    (finrank_mono hl)).trans (rows_dim Q).le
  rw [H.line] at this;omega

section

variable {wgt : I → F₃}

theorem coefficients (H : FiveArm a b c s P S Q Y) (ht : t = sᶜ)
    (hw : (fun i : t => wgt i.val) ∈ (synth a t).ker)
    (hw' : (fun i : t => wgt i.val) ≠ 0) (hz : Z ∈ perp (byRows Q)) :
    ∃ r : F₃, ∀ i ∈ t, trace (b i * Y) * trace (c i * Z) = r * wgt i := by
  let v : t → F₃ := fun i => wgt i.val
  have he : finrank F₃ (synth a t).ker = 1 := by
    have := synth_dim a t
    rw [show t.ncard = 5 from ht.symm ▸ H.inside,show width a t = 4 from ht.symm ▸ H.first.1] at this
    omega
  have heq : F₃ ∙ v = (synth a t).ker := Submodule.eq_of_le_of_finrank_eq
    ((span_singleton_le_iff_mem _ _).mpr hw) ((finrank_span_singleton hw').trans he.symm)
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp (heq.ge (H.relation_at hz t ht.ge))
  exact ⟨r,fun i hi => (congrFun hr ⟨i,hi⟩).symm⟩

theorem touched (H : FiveArm a b c s P S Q Y) (ht : t = sᶜ)
    (hw : (fun i : t => wgt i.val) ∈ (synth a t).ker)
    (hi : i ∈ t) (hwi : wgt i ≠ 0) : i ∈ seen b Y := by
  obtain ⟨Z,hz,hh⟩ := H.visible
  have hn : (fun i : t => wgt i.val) ≠ 0 := fun h => hwi (congrFun h ⟨i,hi⟩)
  obtain ⟨r,hr⟩ := H.coefficients ht hw hn hz
  have hr' : r ≠ 0 := by
    intro h₀
    apply hh
    funext j
    change trace (b j.val * Y) * trace (c j.val * Z) = 0
    rw [hr j.val (ht.ge j.property),h₀,zero_mul]
  exact fun h => mul_ne_zero hr' hwi ((hr i hi).symm.trans (by
    rw [show trace (b i * Y) = 0 from h,zero_mul]))

theorem difference (H : FiveArm a b c s P S Q Y) (ht : t = sᶜ)
    (hw : (fun i : t => wgt i.val) ∈ (synth a t).ker)
    (hi : i ∈ t) (hj : j ∈ t) (hwi : wgt i ≠ 0) (_hwj : wgt j ≠ 0) :
    (wgt j * trace (b i * Y)) • c i - (wgt i * trace (b j * Y)) • c j ∈ byRows Q := by
  rw [← perp_perp (byRows Q)]
  refine mem_perp.mpr fun Z hz => ?_
  have hn : (fun i : t => wgt i.val) ≠ 0 := fun h => hwi (congrFun h ⟨i,hi⟩)
  obtain ⟨r,hr⟩ := H.coefficients ht hw hn hz
  rw [Matrix.sub_mul,trace_sub,smul_mul,smul_mul,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,
    mul_assoc,mul_assoc,hr i hi,hr j hj]
  ring

theorem proportional (H : FiveArm a b c s P S Q Y) (G : FiveArm a b c s P S L X)
    (hql : Q ≠ L) (ht : t = sᶜ)
    (hw : (fun i : t => wgt i.val) ∈ (synth a t).ker)
    (hi : i ∈ t) (hj : j ∈ t) (hwi : wgt i ≠ 0) (hwj : wgt j ≠ 0)
    {r : F₃} (hi' : trace (b i * Y) = r * trace (b i * X))
    (hj' : trace (b j * Y) = r * trace (b j * X)) : c i ∈ F₃ ∙ c j := by
  have hh := G.difference ht hw hi hj hwi hwj
  have hh' : (wgt j * trace (b i * Y)) • c i -
      (wgt i * trace (b j * Y)) • c j ∈ byRows L := by
    have := smul_mem (byRows L) r hh
    rwa [smul_sub,smul_smul,smul_smul,mul_left_comm r (wgt j),mul_left_comm r (wgt i),
      ← hi',← hj'] at this
  have he : (wgt j * trace (b i * Y)) • c i -
      (wgt i * trace (b j * Y)) • c j = 0 :=
    (row_disjoint H.line G.line hql le_rfl le_rfl).le
      ⟨H.difference ht hw hi hj hwi hwj,hh'⟩
  apply (Submodule.smul_mem_iff _ (mul_ne_zero hwj
    (show trace (b i * Y) ≠ 0 from H.touched ht hw hi hwi))).mp
  rw [sub_eq_zero.mp he]
  exact smul_mem _ _ (mem_span_singleton_self _)

theorem colors (H : FiveArm a b c s P S Q Y) (G : FiveArm a b c s P S L X)
    (hql : Q ≠ L) (ht : t = sᶜ)
    (hw : (fun i : t => wgt i.val) ∈ (synth a t).ker)
    {J : Finset I} (hj : ∀ i ∈ J, i ∈ t ∧ wgt i ≠ 0) (hd : 2 < J.card) :
    ∃ i ∈ J, ∃ j ∈ J, i ≠ j ∧ c i ∈ F₃ ∙ c j := by
  have hu : ∀ x y : F₃, x ≠ 0 → y ≠ 0 → x = 1*y ∨ x = (-1)*y := by decide
  have hv (i) (hi : i ∈ J) := hu _ _
    (show trace (b i * Y) ≠ 0 from H.touched ht hw (hj _ hi).1 (hj _ hi).2)
    (show trace (b i * X) ≠ 0 from G.touched ht hw (hj _ hi).1 (hj _ hi).2)
  have he (i j) (hi : i ∈ J) (hj' : j ∈ J) (hne : i ≠ j)
      {r : F₃} (hi' : trace (b i * Y) = r * trace (b i * X))
      (hj'' : trace (b j * Y) = r * trace (b j * X)) :
      ∃ i ∈ J, ∃ j ∈ J, i ≠ j ∧ c i ∈ F₃ ∙ c j :=
    ⟨i,hi,j,hj',hne,H.proportional G hql ht hw (hj _ hi).1 (hj _ hj').1
      (hj _ hi).2 (hj _ hj').2 hi' hj''⟩
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := Finset.two_lt_card.mp hd
  rcases hv i hi with a|a <;> rcases hv j hj with b|b
  · exact he _ _ hi hj hij a b
  · rcases hv k hk with c|c
    · exact he _ _ hi hk hik a c
    exact he _ _ hj hk hjk b c
  · rcases hv k hk with c|c
    · exact he _ _ hj hk hjk b c
    exact he _ _ hi hk hik a c
  exact he _ _ hi hj hij a b

end

theorem unique (H : FiveArm a b c s P S Q Y) (G : FiveArm a b c s P S L X) : Q = L := by
  by_contra hql
  obtain ⟨Z,hz,hz',he⟩ := H.point
  have hw : wt c Z = 5 := by rw [wt,he,H.inside]
  have hl : LeastSupport c (F₃ ∙ Z) := by
    intro a' b' c' h'
    rw [active_ray,active_ray]
    exact hw.le.trans (H.min.any_five h' hz').1
  obtain ⟨D,hd,hd'⟩ := H.visible
  let t : Set I := sᶜ
  let v : I → F₃ := fun i => trace (b i * Y) * trace (c i * D)
  let J := t.toFinset.filter fun i => v i ≠ 0
  have hj : ∀ i ∈ J, i ∈ t ∧ v i ≠ 0 :=
    fun i hi => ⟨Set.mem_toFinset.mp (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩
  have hv : (fun i : t => v i.val) ∈ (synth a t).ker := H.relation_at hd t (.refl _)
  have heq : ∑ i ∈ J, v i • a i = 0 := by
    rw [show J = _ from rfl,Finset.sum_filter]
    have hf := LinearMap.mem_ker.mp hv
    rw [synth,Fintype.linearCombination_apply] at hf
    refine Eq.trans ?_ ((Finset.sum_subtype t.toFinset (fun _ => Set.mem_toFinset) (fun i =>
      v i • a i)).trans hf)
    exact Finset.sum_congr rfl fun i _ => by by_cases h : v i = 0 <;> simp [h]
  have hn : J.Nonempty := by
    by_contra hf
    apply hd'
    funext j
    exact by_contra fun h => hf ⟨_,Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr j.property,h⟩⟩
  exact hl.avoids_two_colors H.formula (fun i hi => he.ge (hj _ hi).1) hn
    (fun i hi => (hj _ hi).2) heq
    (fun _ hK => H.colors G hql rfl hv (fun i hi => hj i (hK hi)))

end FiveArm

namespace FiveOuter

theorem pair_arm (H : FiveOuter a b c s P S) (hh : Shape P S)
    (ht : t ⊆ s) (ht' : t.ncard = 2) (hd : 1 ≤ finrank F₃ (focus b s t)) :
    ∃ Q Y, FiveArm a b c s P S Q Y ∧ hull c t ≤ byRows Q := by
  obtain ⟨Q,hQ,h₁,h₂⟩ := H.shape_hiding hh ht ht' hd
  obtain ⟨Y,hy,hy'⟩ := nonzero_of_dim hd
  have hc : hull c t ≤ byRows Q := h₂.le.trans inf_le_right
  refine ⟨Q,Y,⟨H,hQ,h₁ hy,hy',?_⟩,hc⟩
  exact (hull_mono c (show s ∩ seen b Y ⊆ t from fun i hi => by_contra fun hn =>
    hi.2 (mem_perp_hull.mp hy _ ⟨hi.1,hn⟩))).trans hc

theorem no_disjoint_pairs (H : FiveOuter a b c s P S) (hh : Shape P S)
    (ht : t ⊆ s) (ht' : t.ncard = 2) (hd : 1 ≤ finrank F₃ (focus b s t))
    (hu : u ⊆ s) (hu' : u.ncard = 2) (he : 1 ≤ finrank F₃ (focus b s u))
    (htu : Disjoint t u) : False := by
  obtain ⟨Q,Y,hY,h₁⟩ := H.pair_arm hh ht ht' hd
  obtain ⟨L,X,hX,h₂⟩ := H.pair_arm hh hu hu' he
  rw [← hY.unique hX] at h₂
  have hm := Residual.row_cap H.formula.cycle.cycle H.count hY.line
    (show hull c (t ∪ u) ≤ byRows Q from hull_le.mpr fun i hi => hi.elim
      (fun h => h₁ (mem_hull c h)) (fun h => h₂ (mem_hull c h)))
  rw [Set.ncard_union_eq htu,ht',hu'] at hm
  omega

end FiveOuter

/-- Hypothetical independent a readings on four with two shortened tests. -/
structure FiveQuartet (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S : Family F₃) (t : Set I) : Prop extends FiveOuter a b c s P S where
  shape : Shape P S
  included : t ⊆ s
  total : t.ncard = 4
  pair : 2 ≤ finrank F₃ (focus b s t)
  rank : readWidth a S t = 4

namespace FiveQuartet

theorem ordinary (H : FiveQuartet a b c s P S t) (hi : i ∈ t) : c i ≠ 0 := by
  intro hn
  have hv : Panel.Rel a c s S (Pi.single i (1 : F₃)) := by
    intro X hx Y
    apply Finset.sum_eq_zero
    intro j hj
    by_cases h : j = i
    · subst j;simp [hn]
    simp [Pi.single_eq_of_ne h]
  have := H.shape_injective H.shape hv (H.included hi)
  simp at this

theorem isolate (H : FiveQuartet a b c s P S t) (hi : i ∈ t) :
    ∃ X ∈ S, X ≠ 0 ∧ ∀ Y ∈ focus b s t, X * Y = trace (b i * Y) • c i := by
  have he : S.map (words a t) = ⊤ := Submodule.eq_of_le_of_finrank_le le_top (by
    rw [finrank_top,Module.finrank_pi,Set.fintypeCard_eq_ncard,H.total]
    exact H.rank.ge)
  obtain ⟨X,hx,hX⟩ := (show Pi.single (⟨i,hi⟩ : t) (1 : F₃) ∈ S.map (words a t) by
    rw [he];trivial)
  have he := congrFun hX ⟨i,hi⟩
  rw [Pi.single_eq_same] at he
  refine ⟨X,hx,fun h => ?_,fun Y hy => ?_⟩
  · rw [h,map_zero] at he;simp at he
  rw [H.formula.output,Finset.sum_eq_single i]
  · rw [show trace (a i * X) = 1 from he,one_mul]
  · intro j _ hj
    by_cases h : j ∈ t
    · have h₀ := congrFun hX ⟨j,h⟩
      rw [Pi.single_eq_of_ne (show (⟨j,h⟩ : t) ≠ ⟨i,hi⟩ from
        fun h => hj (congrArg Subtype.val h))] at h₀
      rw [show trace (a j * X) = 0 from h₀,zero_mul,zero_smul]
    by_cases h' : j ∈ s
    · rw [mem_perp_hull.mp hy j ⟨h',h⟩,mul_zero,zero_smul]
    have h₀ : trace (a j * X) = 0 := by_contra fun hn => h' (H.scope ⟨_,hx,hn⟩)
    rw [h₀,zero_mul,zero_smul]
  simp

theorem full (H : FiveQuartet a b c s P S t) (hi : i ∈ t) :
    i ∈ active b (focus b s t) := by
  by_contra hn
  have hh : focus b s t ≤ focus b s (t \ {i}) := by
    intro Y hy
    refine mem_perp_hull.mpr fun j hj => by_contra fun h => ?_
    have ht : j ∈ t := by_contra fun ha => h (mem_perp_hull.mp hy _ ⟨hj.1,ha⟩)
    exact hj.2 ⟨ht,fun h₀ => hn ((show j = i from h₀) ▸
      (show j ∈ active b (focus b s t) from ⟨Y,hy,h⟩))⟩
  have := H.pair.trans (finrank_mono hh)
  have := H.total;have := delete_size hi
  have := H.three_drop H.shape (Set.sdiff_subset.trans H.included : t \ {i} ⊆ s) (by omega)
  omega

theorem dimension (H : FiveQuartet a b c s P S t) : finrank F₃ (focus b s t) = 2 := by
  have := Set.ncard_sdiff_add_ncard_of_subset H.included
  have := H.size;have := H.total
  have := H.triple_drop H.shape (show s \ t ⊆ s from Set.sdiff_subset) (by omega)
  have := dim_perp_hull b (s \ t)
  have := H.pair;unfold focus at *;omega

theorem shorten (H : FiveQuartet a b c s P S t) (hi : i ∈ t) :
    ∃ Y ∈ focus b s t, Y ≠ 0 ∧ i ∉ seen b Y := by
  have he := dim_cut b (focus b s t) (H.full hi)
  rw [H.dimension] at he
  obtain ⟨Y,hy,hY⟩ := nonzero_of_dim (A := cut b (focus b s t) i) (by unfold cut;omega)
  exact ⟨Y,hy.1,hY,fun h => h hy.2⟩

theorem dyad (H : FiveQuartet a b c s P S t) (hi : i ∈ t) (hy : Y ∈ focus b s t)
    (hy0 : Y ≠ 0) (hyi : i ∉ seen b Y) : Y.rank = 1 := by
  obtain ⟨Q,hQ,hq⟩ := H.short_plane H.rank.le
  have hr := rank_nonzero hy0
  have := (rank_le_cols (hq hy)).trans hQ.le
  by_contra hn
  have he : cPart Y = Q := Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr (hq hy))
    (by rw [cPart_dim];exact (show Y.rank = 2 by omega).trans hQ.symm)
  obtain ⟨X,_,_,hX⟩ := H.isolate hi
  have hh : X * Y = 0 := by
    rw [hX Y hy,show trace (b i * Y) = 0 from not_not.mp hyi,zero_smul]
  obtain ⟨Z,hz,hzi⟩ := H.full hi
  have h₀ : X * Z = 0 := by
    apply Matrix.mulVec_injective
    funext p
    have hu : Z *ᵥ p ∈ cPart Y := he.ge (cPart_le.mpr (hq hz) ⟨_,rfl⟩)
    obtain ⟨q,hq⟩ := hu
    change Y *ᵥ q = Z *ᵥ p at hq
    rw [← mulVec_mulVec,← hq,mulVec_mulVec,hh,zero_mulVec,zero_mulVec]
  rw [hX _ hz] at h₀
  exact H.ordinary hi ((smul_eq_zero.mp h₀).resolve_left hzi)

theorem carries (H : FiveQuartet a b c s P S t) (hy : Y ∈ focus b s t)
    (hi : i ∈ t) (hyi : i ∈ seen b Y) : c i ∈ byRows (rPart Y) := by
  obtain ⟨X,_,_,hX⟩ := H.isolate hi
  apply (Submodule.smul_mem_iff _ (show trace (b i * Y) ≠ 0 from hyi)).mp
  rw [← hX Y hy]
  exact rows_send (rPart_le.mp le_rfl) _

theorem support_pair (H : FiveQuartet a b c s P S t) (hy : Y ∈ focus b s t)
    (hy0 : Y ≠ 0) :
    2 ≤ (t ∩ seen b Y).ncard ∧ 1 ≤ finrank F₃ (focus b s (t ∩ seen b Y)) := by
  have hl : Y ∈ focus b s (t ∩ seen b Y) := by
    refine mem_perp_hull.mpr fun i hi => by_contra fun h => ?_
    exact hi.2 ⟨by_contra fun hn => h (mem_perp_hull.mp hy _ ⟨hi.1,hn⟩),h⟩
  have hh := finrank_mono ((span_singleton_le_iff_mem _ _).mpr hl)
  rw [finrank_span_singleton hy0] at hh
  refine ⟨?_,hh⟩
  by_contra! hsmall
  have := H.single_drop H.shape (Set.inter_subset_left.trans H.included :
    t ∩ seen b Y ⊆ s) (by omega)
  omega

theorem impossible (H : FiveQuartet a b c s P S t) : False := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show t.ncard ≠ 0 by rw [H.total];decide)
  obtain ⟨Y,hy,hy0,hyi⟩ := H.shorten hi
  obtain ⟨hd,hD⟩ := H.support_pair hy hy0
  obtain ⟨j,hj,hjy⟩ := Set.nonempty_of_ncard_ne_zero
    (show (t ∩ seen b Y).ncard ≠ 0 by omega)
  obtain ⟨Z,hz,hz0,hzj⟩ := H.shorten hj
  obtain ⟨he,hE⟩ := H.support_pair hz hz0
  have ha : Apart F₃ Z Y := by
    refine ⟨hz0,fun h => ?_⟩
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp h
    apply hjy
    rw [Matrix.mul_smul,trace_smul,show trace (b j * Z) = 0 from not_not.mp hzj,smul_zero]
  have hv : seen b Z ∪ seen b Y = active b (focus b s t) :=
    ha.seen_union H.dimension hz hy b
  have hl := (rPart_dim Y).trans (H.dyad hi hy hy0 hyi)
  have hl' := (rPart_dim Z).trans (H.dyad hj hz hz0 hzj)
  have hne : rPart Y ≠ rPart Z := by
    intro hn
    have hc : hull c t ≤ byRows (rPart Z) := by
      refine hull_le.mpr fun k hk => ?_
      rcases hv.ge (H.full hk) with h|h
      · exact H.carries hz hk h
      rw [← hn];exact H.carries hy hk h
    have := Residual.row_cap H.formula.cycle.cycle H.count hl' hc
    have := H.total;omega
  have hdj : Disjoint (t ∩ seen b Y) (t ∩ seen b Z) := by
    refine Set.disjoint_left.mpr fun k h h' => ?_
    exact H.ordinary h.1 ((row_disjoint hl hl' hne le_rfl le_rfl).le
      ⟨H.carries hy h.1 h.2,H.carries hz h'.1 h'.2⟩)
  have hh := Set.ncard_mono (Set.union_subset
    (Set.inter_subset_left : t ∩ seen b Y ⊆ t) (Set.inter_subset_left : t ∩ seen b Z ⊆ t))
  rw [Set.ncard_union_eq hdj,H.total] at hh
  exact H.no_disjoint_pairs H.shape (Set.inter_subset_left.trans H.included)
    (by omega) hD (Set.inter_subset_left.trans H.included) (by omega) hE hdj

end FiveQuartet

theorem FiveOuter.four_rank (H : FiveOuter a b c s P S) (hh : Shape P S)
    (ht : t ⊆ s) (ht' : t.ncard = 4) (hd : 2 ≤ finrank F₃ (focus b s t)) :
    readWidth a S t ≤ 3 := by
  by_contra! hsmall
  have := read_le a S t
  exact FiveQuartet.impossible ⟨H,hh,ht,ht',hd,by omega⟩

structure FiveLarge (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S T : Family F₃) (u g w : Set I) : Prop extends FiveThinGroup a b c s P S T u g w where
  large : 8 ≤ w.ncard

namespace FiveLarge

theorem data (H : FiveLarge a b c s P S T u g w) :
    4 ≤ g.ncard ∧ g.ncard ≤ 5 ∧ 3 ≤ (s \ u).ncard ∧ (s \ u).ncard ≤ 4 ∧
    finrank F₃ (focus b s (s \ u)) + 2 = (s \ u).ncard ∧
    readWidth a S g = 2 ∧ readWidth a S (s \ u) = 3 ∧ readWidth a S w = 5 := by
  obtain ⟨hk,hu,hl,hh,hr,hr',hw⟩ := H.ceiling.2 H.large
  have := H.at_six hk.ge
  have h₀ := H.silent_bound (Set.Subset.refl _)
  have he : finrank F₃ (focus b s (s \ u)) + 2 = (s \ u).ncard := by
    by_cases h : (s \ u).ncard = 3
    · have := H.three_drop H.shape Set.sdiff_subset h.le;omega
    have := H.triple_drop H.shape H.sub (by
      have := Set.ncard_sdiff_add_ncard_of_subset H.sub
      have := H.size;omega)
    have := dim_perp_hull b (s \ (s \ u))
    rw [Set.sdiff_sdiff_cancel_left H.sub] at this
    have := Set.ncard_sdiff_add_ncard_of_subset H.sub;have := H.size
    unfold focus at *;rw [Set.sdiff_sdiff_cancel_left H.sub] at h₀ ⊢;omega
  have hf : readWidth a S (s \ u) = 3 := by
    by_cases h : (s \ u).ncard = 3
    · have := read_le a S (s \ u);omega
    have := H.four_rank H.shape (Set.sdiff_subset : s \ u ⊆ s) (by omega) (by omega);omega
  have hv := read_union a S g (s \ u)
  rw [← H.decompose] at hv
  exact ⟨hl,hh,hu,by omega,he,by omega,hf,hw⟩

theorem span (H : FiveLarge a b c s P S T u g w) :
    S ≤ omitOn a S (s \ u) ⊔ omitOn a S g := by
  rw [sup_comm]
  exact H.span_of_ranks (by obtain ⟨_,_,_,_,_,_,_,_⟩ := H.data;omega)

theorem no_bottom (H : FiveLarge a b c s P S T u g w)
    (hq : finrank F₃ Q = 1) (he : omitOn a S (s \ u) = rectangle P Q) : False := by
  obtain ⟨q,hq',hq₀⟩ := nonzero_of_dim hq.ge
  have hh : F₃ ∙ q = Q := Submodule.eq_of_le_of_finrank_eq
    ((span_singleton_le_iff_mem _ _).mpr hq') ((finrank_span_singleton hq₀).trans hq.symm)
  let W := focus b s w
  let L := W.map (erow q)
  have h₀ : W ⊓ (erow q).ker ≤ focus b s (s \ u) := by
    rintro Y ⟨hy,hY⟩
    refine H.shape_part H.shape H.span (Z := 0)
      (by rw [add_zero,Set.union_comm,← H.decompose];exact hy) ?_ (fun _ _ => Matrix.mul_zero _)
    intro X hx
    refine Panel.rows_zero (he.le hx).2 (normal_test.mpr ?_)
    rw [← hh]
    intro x h
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp h
    rw [smul_vecMul,show q ᵥ* Y = 0 from hY,smul_zero]
  have hl : rectangle P L ≤ hull c g := by
    refine rect_le H.plane fun p hp r hr => ?_
    obtain ⟨Y,hy,rfl⟩ := hr
    have := H.split.2 _ (he.ge (dy_rect hp hq')) _ hy
    rwa [dy,vecMulVec_mul] at this
  obtain ⟨hg,hg',_,_,hd,_⟩ := H.data
  have h₁ : rectangle P L < hull c g := by
    refine lt_of_le_not_ge hl fun h => ?_
    obtain ⟨Z,hZ,hz⟩ := H.covers
    obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show g.ncard ≠ 0 by omega)
    exact hz hi (mem_perp'.mp hZ _ (h (mem_hull c hi)).1)
  have hm := (finrank_lt_finrank_of_lt h₁).trans_le (width_le c g)
  rw [rect_dim H.plane] at hm
  have hdj : Disjoint g (s \ u) := Set.disjoint_left.mpr fun _ h h' => h'.2 (H.sub_g h)
  have heq : w.ncard = g.ncard + (s \ u).ncard := by rw [H.decompose,Set.ncard_union_eq hdj]
  have h₂ : finrank F₃ L + finrank F₃ (W ⊓ (erow q).ker : Family F₃) = finrank F₃ W := dim_map _ _
  have := finrank_mono h₀
  have h₃ : w.ncard ≤ finrank F₃ W + 4 := H.localized (.refl _)
  omega

theorem col (H : FiveLarge a b c s P S T u g w) :
    ∃ Q : Lines F₃, finrank F₃ Q = 1 ∧ omitOn a S (s \ u) ≤ perp (byCols Q) ∧
      focus b s (s \ u) ≤ byCols Q := by
  let V := omitOn a S (s \ u)
  let R := rightDirs V
  have hv : V ≤ byCols P := inf_le_left.trans H.block
  have he : finrank F₃ V = 2 := by
    have := read_sum a S (s \ u);have := H.dim
    obtain ⟨_,_,_,_,_,_,_,_⟩ := H.data
    unfold V omitOn;omega
  have hl : 1 ≤ finrank F₃ R := by
    have hu : finrank F₃ V ≤ 2 * finrank F₃ R := rect_bound H.plane hv
    omega
  have hn : finrank F₃ R ≠ 1 := fun h =>
    H.no_bottom h (Submodule.eq_of_le_of_finrank_le (le_inf hv (right_min.mp le_rfl))
      (by rw [rect_dim H.plane,h];exact he.ge))
  have hm := finrank_mono (H.focus_cols (s \ u))
  rw [cols_dim] at hm
  change finrank F₃ (focus b s (s \ u)) ≤ 3 * finrank F₃ (normal R) at hm
  have hd : finrank F₃ R + finrank F₃ (normal R) = 3 := normal_dim R
  obtain ⟨_,_,_,_,_,_⟩ := H.data
  refine ⟨normal R,by omega,?_,H.focus_cols _⟩
  rw [perp_cols,normal_normal]
  exact right_min.mp le_rfl

end FiveLarge

end

theorem FiveFrame.product_drop (h : FiveFrame a b c s P S T u) (t : Set I) :
    finrank F₃ (relations a c S T (t ∪ (s \ u))) = finrank F₃ (relations a c S T t) := by
  let w := t ∪ (s \ u)
  have he : finrank F₃ (relations a c S T w) = finrank F₃ (relations a c S T t) := by
    let l := pull (show t ⊆ w from Set.subset_union_left)
    have hz : relations a c S T w ⊓ l.ker = ⊥ := by
      refine eq_bot_iff.mpr fun f hf => ?_
      change f = 0
      funext i
      rcases i.property with hi|hi
      · exact congrFun (show l f = 0 from hf.2) ⟨_,hi⟩
      have hh : relations a c S T w ≤ (LinearMap.proj i).ker := by
        refine iSup_le fun Z => iSup_le fun hz => ?_
        rintro _ ⟨_,_,rfl⟩
        have h₀ : words c w Z i = 0 := by
          by_contra hn
          exact hi.2 (h.total.le (seen_active _ hz (by rw [mask_seen];exact ⟨hi.1,hn⟩)))
        exact mul_eq_zero_of_left h₀ _
      exact hh hf.1
    have := dim_map l (relations a c S T w)
    rw [hz,finrank_bot,add_zero,show (relations a c S T w).map l = relations a c S T t from
      pull_relations Set.subset_union_left _ _ _ _] at this
    exact this.symm
  exact he

namespace FiveOuter

theorem relations_cover {v : Set I} (ht : t ⊆ s) (hv : v ⊆ s) (h : s ⊆ t ∪ v)
    (a c : I → M F₃) (S T : Family F₃) :
    finrank F₃ (relations a c S T s) ≤
      finrank F₃ (relations a c S T t) + finrank F₃ (relations a c S T v) := by
  let R := relations a c S T s
  let U := R ⊓ (pull ht).ker
  have hh : U ⊓ (pull hv).ker = ⊥ := by
    refine eq_bot_iff.mpr fun w hw => ?_
    change w = 0
    funext j
    rcases h j.property with hj|hj
    · exact congrFun (show pull ht w = 0 from hw.1.2) ⟨_,hj⟩
    exact congrFun (show pull hv w = 0 from hw.2) ⟨_,hj⟩
  have he := dim_map (pull ht) R
  change finrank F₃ (R.map (pull ht)) + finrank F₃ U = finrank F₃ R at he
  have he' := dim_map (pull hv) U
  rw [hh,finrank_bot,add_zero] at he'
  have hu : U ≤ R := inf_le_left
  rw [← pull_relations ht,← pull_relations hv]
  change finrank F₃ R ≤ _
  rw [← he,← he']
  exact Nat.add_le_add_left (finrank_mono (Submodule.map_mono hu)) _

theorem relations_union (a c : I → M F₃) (S T : Family F₃) (s t : Set I) :
    finrank F₃ (relations a c S T (s ∪ t)) ≤
      finrank F₃ (relations a c S T s) + finrank F₃ (relations a c S T t) :=
  relations_cover Set.subset_union_left Set.subset_union_right (.refl _) a c S T

theorem minimal (H : FiveOuter a b c s P S) :
    active a S = s ∧ LeastSupport a S := by
  have hh {a' b' c' : I → M F₃} (hf : Formula a' b' c') : 17 ≤ (active a' S).ncard :=
    (H.caps.block hf H.plane H.block (.refl _)).2.2 H.dim.ge
  exact ⟨Set.eq_of_subset_of_ncard_le H.scope (H.size.le.trans (hh H.formula)),
    fun _ _ _ hf => ((Set.ncard_mono H.scope).trans H.size.le).trans (hh hf)⟩

/-- A group of evaluation rank at most one consists of at most two
positions. The second list on the group has full rank. -/
theorem one_group (H : FiveOuter a b c s P S)
    (ht : t ⊆ s) (hr : readWidth a S t ≤ 1) :
    t.ncard ≤ 2 ∧ width b t = t.ncard := by
  have hd : readWidth a S t + finrank F₃ (omitOn a S t) = 5 :=
    (read_sum _ _ _).trans H.dim
  have hb : t.ncard ≤ 2 := by
    have := (H.caps.block H.formula (S := omitOn a S t) H.plane (inf_le_left.trans H.block)
      (H.on_subset t)).2.1 (by omega)
    have := Set.ncard_sdiff_add_ncard_of_subset ht
    have := H.size;omega
  refine ⟨hb,le_antisymm (width_le _ _) ?_⟩
  rcases t.eq_empty_or_nonempty with h|⟨i,hi⟩
  · simp [h]
  obtain ⟨he,hl⟩ := H.minimal
  have hi' := he.ge (ht hi)
  have hc : omitOn a S t = cut a S i := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · exact fun Y hy => ⟨hy.1,mem_perp_hull.mp hy.2 i hi⟩
    have := dim_cut a S hi'
    have := H.dim
    unfold cut;omega
  have hm : t ⊆ cell a S i := by
    refine fun k hk => ⟨he.ge (ht hk),?_⟩
    rintro ⟨U,hU,hu⟩
    exact hu (mem_perp_hull.mp (hc.ge hU).2 _ hk)
  by_cases h : 2 ≤ t.ncard
  · exact hb.trans (hl.cell_pair H.formula hm h)
  have hu := finrank_mono ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hi))
  rw [finrank_span_singleton (hl.nonzero H.formula hi')] at hu
  exact (show t.ncard ≤ 1 by omega).trans hu

end FiveOuter

namespace FiveThinGroup

theorem sizes_six (H : FiveThinGroup a b c s P S T u g w)
    (hk : finrank F₃ (relations a c S T s) = 6) (hz : (s \ u).ncard = 3) :
    (g.ncard ≤ 2 ∧ width b g = g.ncard ∧ finrank F₃ (relations a c S T g) ≤ 1) ∨
    (5 ≤ g.ncard ∧ finrank F₃ (relations a c S T g) = 2) := by
  obtain ⟨Z,hZ,hz',hg,_⟩ := H.witness
  rw [(H.word_rank hZ hz' hg.le).1]
  by_cases hr : readWidth a S g ≤ 1
  · obtain ⟨h,h'⟩ := H.one_group (H.sub_g.trans H.sub) hr
    exact Or.inl ⟨h,h',hr⟩
  have := H.margin
  have := H.small
  have he : readWidth a S (s \ w) + finrank F₃ (omitOn a S (s \ w)) = 5 :=
    (read_sum _ _ _).trans H.dim
  obtain ⟨X,hx,hx0⟩ := nonzero_of_dim (A := omitOn a S (s \ w)) (by omega)
  have ht := (seen_active a hx).trans (H.on_subset _)
  rw [Set.sdiff_sdiff_cancel_left H.sub_w] at ht
  have hw := H.private_weight H.small hk.ge hx.1 hx0 ht
  have hu := Set.ncard_union_le g (s \ u)
  rw [← H.decompose] at hu
  right;constructor <;> omega

end FiveThinGroup

theorem FiveLarge.only_three (H : FiveLarge a b c s P S T u g w) :
    (s \ u).ncard = 3 := by
  obtain ⟨_,_,hf,hf',hd,_⟩ := H.data
  by_contra hn
  obtain ⟨Q,hQ,_,hq⟩ := H.col
  have := (H.caps.pencil H.formula.cycle hQ hq (by omega) rfl).1
  have := Set.ncard_mono (focus_scope b s (s \ u))
  have := H.inside
  have := Set.ncard_union_le sᶜ (s \ u)
  omega

namespace FiveThin

/-- Deleting a group whose second list is independent does not decrease
the dimension of the product space. The other three groups must supply it. -/
theorem other_three (H : FiveThin a b c s P S T u)
    (hq : Quads u d e f g) (hg : width b g = g.ncard) :
    finrank F₃ (relations a c S T s) ≤ finrank F₃ (relations a c S T d) +
      finrank F₃ (relations a c S T e) + finrank F₃ (relations a c S T f) := by
  have ht : g ⊆ s := (show g ⊆ u from hq.cover ▸ Set.subset_union_right).trans H.sub
  have hi := H.toFiveOuter.lower H.pencil (s := s) (t := s \ g) Set.sdiff_subset
  have hm := dim_perp_hull b g
  have hs := Set.ncard_sdiff_add_ncard_of_subset ht
  have hn := H.size
  unfold focus at hi
  rw [Set.sdiff_sdiff_cancel_left ht] at hi
  have hr : finrank F₃ (relations a c S T s) ≤ finrank F₃ (relations a c S T (s \ g)) :=
    by omega
  have he : s \ g = (d ∪ e ∪ f) ∪ (s \ u) := by
    have := hq.cover
    have hd := Set.disjoint_left.mp hq.sw
    have he := Set.disjoint_left.mp hq.tw
    have hf := Set.disjoint_left.mp hq.vw
    have := H.sub
    grind
  rw [he,H.product_drop] at hr
  exact hr.trans ((relations_union a c S T _ _).trans
    (Nat.add_le_add_right (relations_union a c S T _ _) _))

end FiveThin

/-- At product dimension six, any group with two dimensions has five
positions or more. A smaller group would force three such large groups. -/
theorem FiveThin.no_dimension_six (H : FiveThin a b c s P S T u)
    (hk : finrank F₃ (relations a c S T s) = 6) (hz : (s \ u).ncard = 3) : False := by
  obtain ⟨d,e,f,g,hq,hd,he,hf,hg⟩ := H.four
  have hh := hq.total
  have := H.size
  have := Set.ncard_sdiff_add_ncard_of_subset H.sub
  have h₁ := H.other_three hq.perm.1
  have h₂ := H.other_three hq.perm.2.1
  have h₃ := H.other_three hq.perm.2.2
  have h₄ := H.other_three hq
  have := hd.sizes_six hk hz
  have := he.sizes_six hk hz
  have := hf.sizes_six hk hz
  have := hg.sizes_six hk hz
  omega

/-- A direction with at least two independent private tests. -/
theorem FiveFrame.private_pencil (H : FiveFrame a b c s P S T u) (hh : Shape P S) :
    ∃ g w, FiveSlice a b c s P S T u g w ∧ 2 ≤ finrank F₃ (omitOn a S (s \ w)) := by
  by_cases hn : ∀ Z ∈ T, Z ≠ 0 → 4 ≤ readWidth a S (seen (maskList c s) Z)
  · have K : FiveThin a b c s P S T u := ⟨H,hh,hn⟩
    obtain ⟨g,w,G,hw⟩ := K.large_group
    have L : FiveLarge a b c s P S T u g w := ⟨G,hw⟩
    exact (K.no_dimension_six (G.ceiling.2 hw).1 (L.only_three)).elim
  push Not at hn
  obtain ⟨Z,hz,hz',h⟩ := hn
  refine ⟨_,_,⟨H,hh,Z,hz,hz',rfl,rfl⟩,?_⟩
  rw [Set.sdiff_sdiff_cancel_left ((seen_active _ hz).trans (H.total.le.trans H.sub))]
  have := read_sum a S (seen (maskList c s) Z)
  have := H.dim
  unfold omitOn;omega

end

end Lemmata.MatmulRank23.Ternary
