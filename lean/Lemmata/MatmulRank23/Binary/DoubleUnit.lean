module

public import Lemmata.MatmulRank23.Binary.Units

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    {R D : Cell} {d : Axis}
    (h : Twin g b n q u e β t z k R D d)
include h

omit [Fintype A] in
theorem Twin.cold_row (j) : ¬hot g q (tile d j) := by
  rintro ⟨l,hl,hh⟩
  exact disjoint_left.mp h.apart (in_cells.mpr (is_row.mpr ⟨j,in_patch.mp hl⟩)) hh

theorem Twin.phys : 4 ≤ finrank F₂ (physSpace (rowSpace g b q d)) := by
  have hh := row_phys g b q d
  rw [h.row_dim (h.tight rfl),h.four] at hh
  have he : puncture (rows q) (inRow g d) = ⊥ := by
    rw [← rows_onSet]
    apply eq_bot_iff.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change onSet q (inRow g d) i = 0
    funext j
    exact not_not.mp fun ht => disjoint_left.mp h.apart j.property
      (mem_filter.mpr ⟨mem_univ _,i,ht⟩)
  rw [width,he,finrank_bot] at hh
  omega

theorem Twin.common {U V B : Label} (hr : UnitPair g b n q u R U B)
    (hd : UnitPair g b n q u D V B) :
    diagonal R d = diagonal D d := by
  have he : applyLabel (dir d) V = applyLabel (dir d) U := by
    refine Or.resolve_left ?_ (hd.nonzero (dir_ne d))
    apply annih_eq
    intro w hw
    let C : Label := fun _ => w
    have hc : padLabel C ∈ rowSpace g b q d :=
      h.all_row (h.tight rfl) hr h.phys (fun _ => annih_iff.mp hw)
    simpa [C,applyLabel,dotProduct,dir] using h.away_row (h.tight rfl) hd hc (dir 0)
  obtain ⟨j,hj⟩ := dirs _ (mix_unit _ (in_invertibles.mp hr.unit) d)
  change dir j = diagonal R d at hj
  rw [← hj,eq_comm,← hd.toPaired.on_diagonal,he,hr.toPaired.on_diagonal,hj]

theorem Twin.other_cold {x : Cell} (hx : x ∈ invertibles) (hr : x ≠ R) (hd : x ≠ D) :
    ¬hot g q x := by
  rintro ⟨i,hi,_⟩
  have hh := h.slot_ne (unit_ne hx) hi
  simp [h.count x hx,hr,hd] at hh

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

theorem diagonal_tile (i j l : Axis) :
    diagonal (tile i j) l = if l = i then 0 else dir j := by revert i j l; decide

theorem normal_dot (i j : Axis) : dir i ⬝ᵥ normal j = if j = i then 0 else 1 :=
  (dotProduct_comm _ _).trans (unit_dir _ _)

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    {R D : Cell} {d : Axis}
    (h : Twin g b n q u e β t z k R D d)
include h

omit [Fintype A] in
theorem Twin.flag_row {i a : Axis} (hi : i ≠ d) (ha : a ≠ d) (hia : i ≠ a)
    (w v : Pair) (f : Vec) :
    let F (x : Cell) := applyLabel v (flag g n u q t x) ⬝ᵥ f
    ∑ j, (dir j ⬝ᵥ w) * F (tile i j) =
      ∑ x ∈ invertibles, (diagonal x a ⬝ᵥ w) * F x := by
  intro F
  have hh := h.flag_sum a w v f
  dsimp only at hh
  rw [tri_sum _ hi hia ha.symm] at hh
  simpa [diagonal_tile,hia.symm,flag_cold (h.cold_row _),F,show applyLabel v 0 = 0 by
    ext; simp [applyLabel]] using CharTwo.add_eq_zero.mp hh

theorem Twin.isolate {i a : Axis} (hi : i ≠ d) (ha : a ≠ d) (hia : i ≠ a)
    {U B : Label} (hr : UnitPair g b n q u R U B)
    {j s l : Axis} (hjs : j ≠ s) (hjl : j ≠ l) (hsl : s ≠ l) (v : Pair) :
    let F (x : Cell) := applyLabel v (flag g n u q t x) ⬝ᵥ applyLabel (dir l) B
    F (tile i j) = ∑ x ∈ invertibles, (diagonal x a ⬝ᵥ normal s) * F x := by
  intro F
  have hh := h.flag_row hi ha hia (normal s) v (applyLabel (dir l) B)
  dsimp only at hh
  rw [tri_sum _ hjs hjl hsl] at hh
  have he : F (tile i l) = 0 := hr.opposite i l (.inr t) v
  unfold F at he ⊢
  rw [normal_dot,normal_dot,ite_eq_right hjs.symm,ite_eq_left rfl,one_mul,zero_mul,he,mul_zero,add_zero,add_zero] at hh
  exact hh

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

theorem diagonal_detect {R D : Cell} {d a : Axis}
    (_hr : R ∈ invertibles) (_hd : D ∈ invertibles) (ha : a ≠ d)
    (he : diagonal R d = diagonal D d) (he' : diagonal R a = diagonal D a) : R = D := by
  have heq (j : Fin 2) : (fun i => R i j + D i j) = 0 := by
    by_contra hn
    have hh (t) (ht : diagonal R t = diagonal D t) : normal t ⬝ᵥ (fun i => R i j + D i j) = 0 := by
      simpa [dotProduct,diagonal,mix,add_mul,mul_comm,add_add_add_comm] using
        (CharTwo.add_eq_zero.mpr (congrFun ht j))
    have hz : ∀ i, normal i ≠ 0 := by decide
    have hu := normal_unique _ _ _ (hz a) (hz d) hn (hh a he') (hh d he)
    exact ha ((show ∀ i j, normal i = normal j → i = j by decide) a d hu)
  exact funext fun i => funext fun j => CharTwo.add_eq_zero.mp (congrFun (heq j) i)

theorem Paired.some_pair {R : Cell} {U B : Label} (hr : Paired R U B)
    (l : Axis) : ∃ v, applyLabel v U ⬝ᵥ applyLabel (dir l) B ≠ 0 := by
  by_contra! hh
  have he (i) := (hr.on_diagonal i l).mp (hh (dir i))
  exact absurd (diagonal_inj hr.unit ((he 0).trans (he 1).symm)) (by decide)

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    {R D : Cell} {d : Axis}
    (h : Twin g b n q u e β t z k R D d)
include h

theorem Twin.isolate_pair {i a : Axis} (hi : i ≠ d) (ha : a ≠ d) (hia : i ≠ a)
    {U B : Label} (hr : UnitPair g b n q u R U B) (hne : R ≠ D)
    {j s l : Axis} (hjs : j ≠ s) (hjl : j ≠ l) (hsl : s ≠ l) (v : Pair) :
    let F (x : Cell) := applyLabel v (flag g n u q t x) ⬝ᵥ applyLabel (dir l) B
    F (tile i j) = (diagonal R a ⬝ᵥ normal s) * F R + (diagonal D a ⬝ᵥ normal s) * F D := by
  intro F
  refine (h.isolate hi ha hia hr hjs hjl hsl v).trans ?_
  rw [← sum_pair hne (f := fun x => (diagonal x a ⬝ᵥ normal s) * F x)]
  symm
  apply sum_subset (insert_subset h.unitR (singleton_subset_iff.mpr h.unitD))
  intro x hx hh
  simp at hh
  unfold F
  rw [flag_cold (h.other_cold hx hh.1 hh.2)]
  simp [applyLabel,dotProduct]

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    {R D : Cell} {d : Axis}
    (h : Twin g b n q u e β t z k R D d)
include h

theorem Twin.forced {i : Axis} (hi : i ≠ d) (hne : R ≠ D) {B : Label}
    (hr : UnitPair g b n q u R (flag g n u q t R) B)
    (hd : UnitPair g b n q u D (flag g n u q t D) B)
    (j : Axis) : hot g q (tile i j) := by
  obtain ⟨a,ha,ha'⟩ := other_axis i d
  have he : diagonal R a ≠ diagonal D a :=
    fun he => hne (diagonal_detect h.unitR h.unitD ha' (h.common hr hd) he)
  obtain ⟨s,hs⟩ := dirs _ (mix_unit _ (in_invertibles.mp h.unitR) a)
  obtain ⟨l,hl⟩ := dirs _ (mix_unit _ (in_invertibles.mp h.unitD) a)
  change dir s = diagonal R a at hs
  change dir l = diagonal D a at hl
  have hsl : s ≠ l := fun heq => he (hs.symm.trans (heq ▸ hl))
  by_contra hn
  by_cases hj : j = s
  · subst j
    obtain ⟨m,hm,hm'⟩ := other_axis s l
    obtain ⟨v,hv⟩ := hr.toPaired.some_pair m
    have hu := h.isolate_pair hi ha' ha.symm hr hne hsl hm.symm hm'.symm v
    dsimp only at hu
    rw [flag_cold hn,← hs,← hl,normal_dot,normal_dot,ite_eq_right hsl.symm,ite_eq_left rfl,
      one_mul,zero_mul,add_zero] at hu
    exact hv (hu.symm.trans (by simp [applyLabel,dotProduct]))
  obtain ⟨m,hm,hm'⟩ := other_axis j s
  obtain ⟨v,hv⟩ := hd.toPaired.some_pair m
  have hu := h.isolate_pair hi ha' ha.symm hr hne hj hm.symm hm'.symm v
  dsimp only at hu
  rw [flag_cold hn,← hs,← hl,normal_dot,normal_dot,ite_eq_left rfl,ite_eq_right hsl,
    one_mul,zero_mul,zero_add] at hu
  exact hv (hu.symm.trans (by simp [applyLabel,dotProduct]))

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    {R D : Cell} {d : Axis}
    (h : Twin g b n q u e β t z k R D d)
include h

theorem Twin.right_cold (hne : R ≠ D) : ¬hot g q R := by
  intro hh
  obtain ⟨c,hc,he⟩ := h.hot_iff.mp hh
  obtain ⟨f,hf,hf'⟩ := h.hot_iff.mp h.hotD
  have hr := h.unit_join h.unitR h.unitD hne hc hf he hf'
  have hd := h.unit_join h.unitD h.unitR hne.symm hf hc hf' he
  rw [add_comm f] at hd
  let m := sizes g b n
  have hu (i) (hi : i ≠ d) (j) : 0 < m (tile i j) := by
    obtain ⟨l,hl,_⟩ := h.forced hi hne hr hd j
    exact h.slot_ne (tile_ne _ _) hl
  obtain ⟨i,j,hm,hj⟩ := h.hot_mark
  have hi : i ≠ d := by rintro rfl; exact h.cold_row _ hj
  obtain ⟨a,ha,ha'⟩ := other_axis i d
  have hl : 3 ≤ rowCount m a := by
    rw [row_tiles]
    rw [Fin.sum_univ_three]
    have := hu a ha' 0
    have := hu a ha' 1
    have := hu a ha' 2
    omega
  have hl' : 4 ≤ rowCount m i := by
    obtain ⟨u,hu',_⟩ := other_axis j j
    obtain ⟨v,hv,hv'⟩ := other_axis j u
    rw [row_tiles,axis_sum _ hu'.symm hv.symm hv'.symm,show m (tile i j) = 2 from
      h.mark_two (tile_ne _ _) hm]
    have := hu i hi u
    have := hu i hi v
    omega
  have ht := row_total m
  rw [axis_sum _ ha ha' hi,h.two,h.four,h.sizes_valid.size] at ht
  omega

theorem Twin.single_unit :
    ∃ B, padLabel B ∈ secondSpace g b q R ∧ ∃ l, padLabel B l = 1 := by
  have hp : 0 < sizes g b n R := by rw [h.count _ h.unitR]; simp
  obtain ⟨c,hc,hc',hne⟩ : ∃ c ∈ secondSpace g b q R, extraMap c = 0 ∧ c ≠ 0 := by
    by_cases hn : R = D
    · have he : finrank F₂ (secondSpace g b q R) = 2 := by
        rw [h.slot_size (unit_ne h.unitR),h.count _ h.unitR]; simp [hn]
      have hh : (secondSpace g b q R).map extraMap ≤ Submodule.span F₂ {β} := by
        rintro _ ⟨c,hc,rfl⟩
        exact Submodule.mem_span_singleton.mpr ⟨_,(h.extra_eq hc).symm⟩
      have hm := Submodule.finrank_mono hh
      rw [finrank_span_singleton h.bit.ne] at hm
      have := map_dim (secondSpace g b q R) extraMap
      have hl : physSpace (secondSpace g b q R) ≠ ⊥ := by
        intro hl
        unfold physSpace at hl
        rw [hl,finrank_bot] at this
        omega
      obtain ⟨c,hc,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hl
      exact ⟨_,hc.1,hc.2,hne⟩
    exact h.cold_unit h.unitR hp (h.right_cold hn)
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hne
  exact ⟨labelMap c,by rwa [pad_exact hc'],l,by rw [pad_exact hc']; exact (bits _).resolve_left hl⟩

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    {R D : Cell} {d : Axis}
    (h : Twin g b n q u e β t z k R D d)
include h

theorem Twin.kill_unit {B : Label} (hb : padLabel B ∈ secondSpace g b q R) {x : Cell}
    (hx : x ∈ invertibles) (v w : Pair) : applyLabel v (flag g n u q t x) ⬝ᵥ applyLabel w B = 0 := by
  apply eval_unit_zero hx
  change evalCell _ _ (firstAt _ _ _ _ (inputs b q (.inr t))) _ = _
  rw [h.physical_rule (unit_ne hx) (h.tight rfl) (unit_ne h.unitR) (unit_beam h.unitR hb v)]
  split
  · exact zero_smul F₂ _
  · rfl

theorem Twin.kill_flag {B U : Label} (hr : UnitPair g b n q u R U B)
    (hb : padLabel B ∈ secondSpace g b q R) (i j : Axis) (v w : Pair) :
    applyLabel v (flag g n u q t (tile i j)) ⬝ᵥ applyLabel w B = 0 := by
  by_cases hi : i = d
  · subst i; rw [flag_cold (h.cold_row _)]; simp [applyLabel,dotProduct]
  by_cases hw : w = 0
  · simp [hw,applyLabel,dotProduct]
  obtain ⟨l,rfl⟩ := dirs _ hw
  by_cases hl : l = j
  · subst l; exact hr.opposite i j (.inr t) v
  obtain ⟨s,hs,hs'⟩ := other_axis j l
  obtain ⟨a,ha,ha'⟩ := other_axis i d
  exact (h.isolate hi ha' ha.symm hr hs.symm (Ne.symm hl) hs' v).trans
    (sum_eq_zero fun x hx => mul_eq_zero_of_right _ (h.kill_unit hb hx _ _))

theorem Twin.flag_at_d {B U : Label} (hr : UnitPair g b n q u R U B)
    (hb : padLabel B ∈ secondSpace g b q R) (i j : Axis) :
    applyLabel (dir d) (flag g n u q t (tile i j)) = 0 := by
  by_cases hi : i = d
  · subst i; rw [flag_cold (h.cold_row _)]; ext; simp [applyLabel]
  rcases h.rule_R (h.tight rfl) hr h.phys hi j (.inr t) with hz|hz
  · exact hz
  obtain ⟨l,hl⟩ := dirs _ (mix_unit _ (in_invertibles.mp hr.unit) d)
  obtain ⟨s,hs,_⟩ := other_axis l l
  have hh := h.kill_flag hr hb i j (dir d) (dir s)
  change applyLabel (dir d) (flag g n u q t (tile i j)) = _ at hz
  rw [hz,hr.toPaired.on_diagonal] at hh
  exact absurd (dir_inj _ _ (hh.symm.trans hl.symm)) hs

end Lemmata.MatmulRank23.Binary.Code
