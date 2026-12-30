module

public import Lemmata.MatmulRank23.Binary.OneCut

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {x : Cell} {U B : Label} (hr : Paired x U B)
include hr

theorem Paired.second {v : Pair} (hv : v ≠ 0) : applyLabel v B ≠ 0 := by
  obtain ⟨j,rfl⟩ := dirs _ hv
  intro he
  have hh (i : Axis) : diagonal x i = dir j :=
    (hr.on_diagonal i j).mp (by rw [he,dotProduct_zero])
  exact absurd (diagonal_inj hr.unit ((hh 0).trans (hh 1).symm)) (by decide)

theorem Paired.apply_inj {v w : Pair} (he : applyLabel v U = applyLabel w U) : v = w := by
  calc v = evalCell x v U B := (hr.dual _).symm
       _ = evalCell x w U B := by ext; simp [evalCell,he]
       _ = w := hr.dual _

theorem Paired.ker {v w : Vec} (hv : v ≠ 0) (hw : w ≠ 0)
    (hv' : ∀ i, v ⬝ᵥ applyLabel i B = 0)
    (hw' : ∀ i, w ⬝ᵥ applyLabel i B = 0) : v = w := by
  have hd : finrank F₂ (rows B) = 2 := by
    have hh : LinearIndependent F₂ B := by
      apply Fintype.linearIndependent_iff.mpr
      intro c hc
      suffices hh : c = 0 from fun i => congrFun hh i
      by_contra hn
      apply hr.second hn
      exact funext fun j => by simpa [applyLabel] using congrFun hc j
    exact finrank_span_eq_card hh
  have hh := perp_dim (rows B)
  rw [hd,show Fintype.card Axis = 3 by rfl] at hh
  apply unique_word (C := perp (rows B)) (by omega) _ _ hv hw
  · intro l hl
    change l ⬝ᵥ v = 0
    rw [dotProduct_comm]
    apply dot_zero_rows _ hl
    intro i
    simpa [dotProduct,applyLabel,Pi.single_apply,Fin.sum_univ_two] using hv' (Pi.single i 1)
  · intro l hl
    change l ⬝ᵥ w = 0
    rw [dotProduct_comm]
    apply dot_zero_rows _ hl
    intro i
    simpa [dotProduct,applyLabel,Pi.single_apply,Fin.sum_univ_two] using hw' (Pi.single i 1)

theorem Paired.exclusive {y : Cell} {V C : Label} (hs : Paired y V C)
    (he : ∀ v, evalCell y v V B = 0) : False := by
  have hh (i) := eval_unit_zero hs.unit (he (dir i))
  have hv := hr.ker (hs.nonzero (dir_ne _)) (hs.nonzero (dir_ne _)) (hh 0) (hh 1)
  exact absurd (dir_inj _ _ (hs.apply_inj hv)) (by decide)

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    (h : OneData g b n q u e β t z k)
include h
variable {R D : Cell} {c f : Wide → F₂}
    (hr : R ∈ invertibles) (hd : D ∈ invertibles)
    (hc : c ∈ secondSpace g b q R) (hf : f ∈ secondSpace g b q D)
    (hc' : extraMap c = 0) (hf' : extraMap f = 0)

include hr hc hc' in
theorem OneData.unit_of {l} (hl : c l = 1) :
    UnitPair g b n q u R (firstAt g n u R (inputs b q l)) (labelMap c) :=
  h.physical_unit (h.tight rfl) hr (by rw [pad_exact hc']; exact hc)
    (l := l) (by rwa [pad_exact hc'])

include hr hd hc hf hc' hf' in
theorem OneData.unit_required {l m} (hl : c l = 1) (hm : f m = 1)
    (he : R ≠ D ∨ f l = 0) : False := by
  apply (h.unit_of hd hf hf' hm).toPaired.exclusive (h.unit_of hr hc hc' hl).toPaired
  intro v
  have hh : padLabel (labelMap f) ∈ secondSpace g b q D := by rw [pad_exact hf']; exact hf
  rw [h.physical_rule (unit_ne hr) (h.tight rfl) (unit_ne hd) (unit_beam hd hh v),pad_exact hf']
  rcases he with hh|hh <;> simp [hh]

include hr hd hc hf hc' hf' in
theorem OneData.single_phys (hne : c ≠ 0) (hne' : f ≠ 0) : R = D ∧ c = f := by
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hne
  obtain ⟨m,hm⟩ := Function.ne_iff.mp hne'
  have hl := (bits _).resolve_left hl
  have hm := (bits _).resolve_left hm
  constructor
  · exact not_not.mp fun he => h.unit_required hr hd hc hf hc' hf' hl hm (.inl he)
  ext s
  rcases bits (c s) with hv|hv <;> rcases bits (f s) with hw|hw
  · exact hv.trans hw.symm
  · exact absurd (h.unit_required hd hr hf hc hf' hc' hw hl (.inr hv)) id
  · exact absurd (h.unit_required hr hd hc hf hc' hf' hv hm (.inr hw)) id
  · exact hv.trans hw.symm

include hr in
theorem OneData.cold_unit (hn : 0 < sizes g b n R) (hh : ¬hot g q R) :
    ∃ c ∈ secondSpace g b q R, extraMap c = 0 ∧ c ≠ 0 := by
  have he := h.slot_size (unit_ne hr)
  have ho : secondSpace g b q R ≠ ⊥ := by
    intro ho
    rw [ho,finrank_bot] at he
    omega
  obtain ⟨c,hc,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ho
  exact ⟨c,hc,h.cold hc hh,hne⟩

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    (h : OneData g b n q u e β t z k)
include h

theorem OneData.unit_hot (hm : unitCount (sizes g b n) = 2) : ∃ D ∈ invertibles, hot g q D := by
  by_contra! hn
  obtain ⟨R,hr,hp⟩ := unit_exists h.unit_range.1
  obtain ⟨c,hc,hc',hc0⟩ := h.cold_unit hr hp (hn R hr)
  have he : unitCount (sizes g b n) = sizes g b n R := by
    refine sum_eq_single_of_mem R hr ?_
    intro D hd hd'
    by_contra hh
    obtain ⟨f,hf,hf',hf0⟩ := h.cold_unit hd (Nat.pos_of_ne_zero hh) (hn D hd)
    exact hd' (h.single_phys hd hr hf hc hf' hc' hf0 hc0).1
  have hl : secondSpace g b q R ≤ Submodule.span F₂ {c} := by
    intro f hf
    by_cases hz : f = 0
    · exact hz.symm ▸ Submodule.zero_mem _
    rw [(h.single_phys hr hr hf hc (h.cold hf (hn R hr)) hc' hz hc0).2]
    exact Submodule.subset_span (by simp)
  have hh := Submodule.finrank_mono hl
  rw [h.slot_size (unit_ne hr),finrank_span_singleton hc0] at hh
  omega

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem unit_pair_count {m : Cell → ℕ} (hm : unitCount m = 2) {D : Cell}
    (hd : D ∈ invertibles) (hn : 0 < m D) :
    ∃ R ∈ invertibles, (∀ x ∈ invertibles, m x = (if x = D then 1 else 0) +
      (if x = R then 1 else 0)) := by
  by_cases hh : ∃ R ∈ invertibles, R ≠ D ∧ 0 < m R
  · obtain ⟨R,hr,hne,hp⟩ := hh
    have hl := sum_le_sum_of_subset (f := m)
      (show ({R,D} : Finset Cell) ⊆ invertibles from insert_subset hr (singleton_subset_iff.mpr hd))
    rw [sum_pair hne] at hl
    unfold unitCount at hm
    refine ⟨R,hr,fun x hx => ?_⟩
    by_cases he : x = D
    · simp [he,hne.symm]; omega
    by_cases he' : x = R
    · simp [he',hne]; omega
    have ht := sum_le_sum_of_subset (f := m) (show ({x,R,D} : Finset Cell) ⊆ invertibles from
      insert_subset hx (insert_subset hr (singleton_subset_iff.mpr hd)))
    simp [he,he',hne] at ht ⊢
    omega
  push Not at hh
  have he : unitCount m = m D := sum_eq_single_of_mem D hd
    (fun x hx hx' => Nat.eq_zero_of_le_zero (hh x hx hx'))
  refine ⟨D,hd,fun x hx => ?_⟩
  by_cases h : x = D
  · simp [h,← he,hm]
  · simp [h,Nat.eq_zero_of_le_zero (hh x hx h)]

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

def flag {I A : Type} [Fintype I] (g : Grid I) (n : A → I → F₂)
    (u : ShortIndex → A) (q : Axis → I → F₂) (t : Axis) (x : Cell) :=
  firstAt g n u x (q t)

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    (h : OneData g b n q u e β t z k)
include h
variable {R D : Cell} {c f : Wide → F₂}
    (hr : R ∈ invertibles) (hd : D ∈ invertibles) (hne : R ≠ D)
    (hc : c ∈ secondSpace g b q R) (hf : f ∈ secondSpace g b q D)
    (hc' : c (.inr t) = 1) (hf' : f (.inr t) = 1)
include hr hd hne hc hf hc' hf'

theorem OneData.unit_join :
    UnitPair g b n q u R (flag g n u q t R) (labelMap (c+f)) := by
  let B := labelMap (c+f)
  have he : padLabel B = c+f := pad_exact (by
    rw [map_add,h.extra_eq hc,h.extra_eq hf,hc',hf',ZModModule.add_self])
  have hu (v) : beam v c + beam v f = physical (testBeam v B) := by
    rw [physical_test,he,map_add]
  refine ⟨⟨hr,fun v => ?_⟩,⟨.inr t,rfl⟩,?_⟩
  · have hh := h.unique_part (unit_ne hr) (h.tight rfl) (unit_beam hr hc v)
      (other_block (unit_ne hd) hne.symm (unit_beam hd hf v)) (hu v)
    funext i
    change evalCell _ v (firstAt g n u R (inputs b q (.inr t))) B i = _
    rw [← part_at,hh]
    change v i * c (.inr t) = _
    rw [hc',mul_one]
  intro i j l v
  have hh := h.unique_part (tile_ne i j) (h.tight rfl) (Submodule.zero_mem _)
    (Submodule.add_mem _ (other_block (unit_ne hr) (unit_tile_ne hr i j) (unit_beam hr hc v))
      (other_block (unit_ne hd) (unit_tile_ne hd i j) (unit_beam hd hf v)))
    ((zero_add _).trans (hu v))
  have hz : evalCell (tile i j) v (firstAt g n u (tile i j) (inputs b q l)) B = 0 := by
    funext r
    rw [← part_at,hh]
    rfl
  rw [eval_tile,← zero_smul F₂ (dir i)] at hz
  exact scalar_dir hz

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

theorem tile_sum (f : Cell → F₂) (hf : f 0 = 0) :
    ∑ i, ∑ j, f (tile i j) + ∑ x ∈ invertibles, f x = ∑ x, f x := by
  have he : ∑ i, ∑ j, f (tile i j) =
      ∑ x ∈ (univ.erase 0) \ invertibles, f x := by
    rw [← Fintype.sum_prod_type' (fun i j => f (tile i j))]
    apply sum_bij (fun p _ => tile p.1 p.2)
    · exact fun p _ => mem_sdiff.mpr ⟨mem_erase.mpr ⟨tile_ne _ _,mem_univ _⟩,
        mt in_invertibles.mp (tile_not_unit _ _)⟩
    · exact fun _ _ _ _ he => Prod.ext ((tile_distinct _ _ _ _).mp he).1
        ((tile_distinct _ _ _ _).mp he).2
    · intro x hx
      obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
      obtain ⟨i,j,rfl⟩ := (classify_cell (mem_erase.mp hx).1).resolve_left hx'
      exact ⟨(i,j),mem_univ _,rfl⟩
    · intros; rfl
  rw [he, sum_sdiff (show invertibles ⊆ univ.erase 0 from fun _ hx =>
    mem_erase.mpr ⟨unit_ne hx,mem_univ _⟩),sum_erase_eq_sub (mem_univ _),hf,sub_zero]

theorem tri_sum {M : Type} [AddCommMonoid M] (m : Axis → M) {i j k : Axis}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ t, m t = m i + m j + m k := by
  have he : (univ : Finset Axis) = {k,j,i} := by
    ext x; simp
    exact (show ∀ i j k x : Axis, i ≠ j → i ≠ k → j ≠ k → x = k ∨ x = j ∨ x = i by decide)
      i j k x hij hik hjk
  rw [he,sum_insert (by simp [Ne.symm hik,Ne.symm hjk]),sum_pair (Ne.symm hij)]
  ac_rfl

theorem other_axis (i j : Axis) : ∃ k, k ≠ i ∧ k ≠ j := by revert i j; decide

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    (h : OneData g b n q u e β t z k)
include h

omit [Fintype A] in
theorem OneData.flag_entry (r s i j) :
    ∑ x, x r s * flag g n u q t x i j = 0 := by
  let f (l : I) := g s r l * q t l * n (u (i,j)) l
  have he (x : Cell) : x r s * flag g n u q t x i j = ∑ l ∈ slot g x, f l := by
    rw [flag,firstAt,Finset.mul_sum]
    apply sum_congr rfl
    intro l hl
    have hh : g s r l = x r s := congrFun (congrFun (in_patch.mp hl) r) s
    unfold f
    rw [hh]; ring
  simp_rw [he]
  have hh : ∑ l, f l = 0 := h.rel s r t (u (i,j))
  rw [← hh]
  simp only [slot,patch,sum_filter]
  rw [sum_comm]
  simp
omit [Fintype A] in

theorem OneData.flag_sum (d : Axis) (w v : Pair) (f : Vec) :
    let F (x : Cell) := (diagonal x d ⬝ᵥ w) * (applyLabel v (flag g n u q t x) ⬝ᵥ f)
    ∑ i, ∑ j, F (tile i j) + ∑ x ∈ invertibles, F x = 0 := by
  intro F
  rw [tile_sum _ (by simp [F,diagonal,mix,dotProduct])]
  have hh (r s i j) : ∑ x, (x r s * normal d r * w s) *
      (v i * flag g n u q t x i j * f j) = 0 := by
    have he (x : Cell) : (x r s * normal d r * w s) * (v i * flag g n u q t x i j * f j) =
        (x r s * flag g n u q t x i j) * (normal d r * w s * v i * f j) := by ring
    simp_rw [he]
    rw [← Finset.sum_mul,h.flag_entry,zero_mul]
  change ∑ x, (∑ s, (∑ r, x r s * normal d r) * w s) *
    (∑ j, (∑ i, v i * flag g n u q t x i j) * f j) = 0
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [sum_comm]
  apply sum_eq_zero
  intro s _
  rw [sum_comm]
  apply sum_eq_zero
  intro r _
  exact hh r s i j

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

structure Twin {I A : Type} [Fintype I] [DecidableEq I] (g : Grid I)
    (b : PlaneRows F₂ I) (n : A → I → F₂) (q : Axis → I → F₂)
    (u : ShortIndex → A) (e : I → F₂) (β : Vec) (t : Axis) (z : Pair) (k : Axis)
    (R D : Cell) (d : Axis) : Prop extends OneData g b n q u e β t z k where
  unitR : R ∈ invertibles
  unitD : D ∈ invertibles
  hotD : hot g q D
  count : ∀ x ∈ invertibles, sizes g b n x = (if x = D then 1 else 0) +
      (if x = R then 1 else 0)
  four : rowCount (sizes g b n) d = 4
  apart : Disjoint (inRow g d) (lit q)
  two : unitCount (sizes g b n) = 2

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    (h : OneData g b n q u e β t z k)
include h

theorem OneData.twin (hm : unitCount (sizes g b n) = 2) :
    ∃ R D d, Twin g b n q u e β t z k R D d := by
  obtain ⟨D,hd,hh⟩ := h.unit_hot hm
  have hhot := hh
  obtain ⟨i,hi,_⟩ := hh
  obtain ⟨R,hr,hc⟩ := unit_pair_count hm hd (h.slot_ne (unit_ne hd) hi)
  obtain ⟨d,hf,ha⟩ := h.inactive hm
  exact ⟨R,D,d,h,hr,hd,hhot,hc,hf,ha,hm⟩

omit h [Fintype A] [DecidableEq I] in
theorem flag_cold {x : Cell} (hh : ¬hot g q x) :
    flag g n u q t x = 0 := by
  funext i j
  apply sum_eq_zero
  intro l hl
  exact mul_eq_zero_of_right _ (not_not.mp (fun he => hh ⟨_,hl,
    mem_filter.mpr ⟨mem_univ _,t,he⟩⟩))

end Lemmata.MatmulRank23.Binary.Code
