module

public import Lemmata.MatmulRank23.Binary.PencilFloor

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {s : Finset I}
    {l : Vec} {p : Axis} (h : Slice a b n q)
include h

omit [DecidableEq I] in
theorem Slice.grid_all (l : Vec) (p : Axis) :
    Square (grid a l p) b n q (dropIndex p) := by
  constructor
  · intro r t i j v
    by_cases hr : r = t <;> simp [grid,crossRow,add_mul,add_dotProduct,smul_dotProduct,h.pairing,hr]
  · intro r i j v
    simp [grid,crossRow,add_mul,add_dotProduct,smul_dotProduct,h.rel]
  · intro i j v
    simp [grid,crossRow,add_mul,add_dotProduct,smul_dotProduct,h.pairing,dropIndex,
      (Fin.succAbove_ne p v.1).symm,Prod.ext_iff]

omit [DecidableEq I] in
theorem Slice.base_all (hp : l p = 1) :
    rows (column n l) ≤ baseCode (grid a l p) b n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  refine ⟨Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (row_mem n (i,j))),?_⟩
  apply LinearMap.mem_ker.mpr
  funext i k
  change (crossRow a l p 0 i * b 0 k) ⬝ᵥ column n l j = 0
  by_cases hj : k = j <;> simp [crossRow,add_mul,add_dotProduct,smul_dotProduct,h.column_pair,
    hp,hj,CharTwo.add_self_eq_zero]

theorem Slice.grid_width (hn : width (rows n) s < 9) :
    ∃ l p, l p = 1 ∧ width (rows (Function.uncurry (grid a l p))) sᶜ + 2 ≤ width (plane a) sᶜ := by
  obtain ⟨c,hc,hz⟩ := absent hn
  obtain ⟨⟨p,j⟩,hp⟩ := Function.ne_iff.mp hc
  let l := fun i => c (i,j)
  have he : l p = 1 := (bits _).resolve_left hp
  let M := fun r => restrict F₂ sᶜ (a r p)
  let f := fun t => restrict F₂ sᶜ (b t j * combine n c)
  have hd (t r) : f t ⬝ᵥ M r = if t = r then 1 else 0 := by
    change c (p,j) = 1 at he
    simp [f,M,h.dual_outside hz,he,eq_comm]
  let g := Function.uncurry (grid a l p)
  let D := rows (onSet g sᶜ)
  have hu (t) : ∀ w ∈ D, f t ⬝ᵥ w = 0 := by
    intro w hw
    refine dot_zero_rows (m := onSet g sᶜ) ?_ hw
    rintro ⟨r,i⟩
    change f t ⬝ᵥ restrict F₂ sᶜ (crossRow a l p r i) = 0
    change c (p,j) = 1 at he
    by_cases hr : r = t <;>
      simp [f,crossRow,h.dual_outside hz,l,hr,he,CharTwo.add_self_eq_zero]
  have hl : rows M ⊔ D ≤ puncture (plane a) sᶜ := by
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨r,rfl⟩
      exact ⟨_,row_mem (flat a) (r,p),rfl⟩
    · rintro _ ⟨⟨r,i⟩,rfl⟩
      exact ⟨_,Submodule.add_mem _ (row_mem (flat a) (r,p.succAbove i))
        (Submodule.smul_mem _ (l (p.succAbove i)) (row_mem (flat a) (r,p))),rfl⟩
  have hh := Submodule.finrank_mono hl
  rw [dual_extra hd hu,Fintype.card_fin,Nat.add_comm] at hh
  exact ⟨l,p,he,by rwa [width,← rows_onSet]⟩

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

theorem through_some (x : Cell) (hx : x ≠ 0) : ∃ i j, x ∈ through i j := by
  rcases classify_cell hx with hu|⟨i,j,rfl⟩
  · obtain ⟨j,hj⟩ := dirs _ (mix_unit _ (in_invertibles.mp hu) 0)
    exact ⟨0,j,through_iff.mpr (.inr ⟨in_invertibles.mp hu,hj.symm⟩)⟩
  exact ⟨i,j,through_iff.mpr (.inl rfl)⟩

theorem grid_one {I : Type} [Fintype I] {g : Grid I} {s : Finset I}
    (hs : width (rows (Function.uncurry g)) s ≤ 1) :
    ∃ x ≠ 0, ∀ i ∈ s, cell g i = 0 ∨ cell g i = x := by
  by_cases he : ∃ i ∈ s, cell g i ≠ 0
  · obtain ⟨i,hi,hn⟩ := he
    let m := Function.uncurry g
    let C := rows (fun j : s => atPos m j.val)
    have hc : finrank F₂ C ≤ 1 := (span_at m s).le.trans hs
    refine ⟨cell g i,hn,fun j hj => or_iff_not_imp_left.mpr fun hj' => ?_⟩
    have hu (j) (hj : j ∈ s) : atPos m j ∈ C := row_mem _ (⟨j,hj⟩ : s)
    have hv (j) (h : cell g j ≠ 0) : atPos m j ≠ 0 :=
      fun he => h (funext fun r => funext fun l => congrFun he (r,l))
    exact funext fun r => funext fun l =>
      congrFun (unique_word hc (hu j hj) (hu i hi) (hv j hj') (hv i hn)) (r,l)
  push Not at he
  exact ⟨1,one_ne_zero,fun i hi => Or.inl (he i hi)⟩

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {s : Finset I}
    {l : Vec} {p : Axis} (h : Slice a b n q)
include h

theorem Slice.triple_jet (hs : width (plane a) sᶜ ≤ 3) (hn : width (rows n) s < 9) :
    ∃ l p, l p = 1 ∧ ∃ v ⊆ s, 9 + width (rows (column n l)) v + width (rows q) v ≤ v.card := by
  obtain ⟨l,p,hp,hh⟩ := h.grid_width hn
  let g := grid a l p
  obtain ⟨x,hx,hg⟩ := grid_one (g := g) (s := sᶜ) (by unfold g; omega)
  obtain ⟨i,j,hij⟩ := through_some x hx
  obtain ⟨_,h1,h2⟩ := in_through.mp hij
  let v := univ.filter (fun k => test g (strike i j) k ≠ 0 ∨ test g (tangentAt i j) k ≠ 0)
  have he (k) : k ∈ v ↔ test g (strike i j) k ≠ 0 ∨ test g (tangentAt i j) k ≠ 0 :=
    mem_filter.trans (and_iff_right (mem_univ _))
  refine ⟨l,p,hp,v,?_,?_⟩
  · intro k hk
    by_contra ht
    have hw := (he k).mp hk
    rw [test_apply,test_apply] at hw
    rcases hg k (mem_compl.mpr ht) with hh|hh
    · simp [hh,pairCell] at hw
    · simp [hh,h1,h2] at hw
  have hh := (h.grid_all l p).jet (jet_at i j) (s := v)
    (fun k hk => not_not.mp fun ht => hk ((he _).mpr (.inr ht)))
    (fun k hk => not_not.mp fun ht => hk ((he _).mpr (.inl ht))) (fun k => (he k).mp)
  have hw : width (rows (column n l)) v ≤ width (baseCode g b n) v :=
    Submodule.finrank_mono (Submodule.map_mono (h.base_all hp))
  exact (Nat.add_le_add_right (Nat.add_le_add_left hw _) _).trans hh

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u v : Vec} {p : Axis} {s : Positions} {T : Space}

theorem Code.Slice.nine {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {s : Finset I}
    (h : Slice a b n q) (hs : width (plane a) sᶜ ≤ 3) : 9 ≤ s.card := by
  by_contra! hh
  have hn := width_le_card (rows n) s
  obtain ⟨_,_,_,v,hv,he⟩ := h.triple_jet hs (hn.trans_lt hh)
  have := card_le_card hv
  omega

theorem Oriented.nine (h : Oriented d a b c) (hp : u p = 1) (hv : v ≠ 0)
    (ht : T ≤ block d (lineMap d u v)) (hd : 3 ≤ dim T) :
    (silent a T).card + 9 ≤ 22 := by
  have := (h.block_support hp hv ht).1
  have hh := (h.slice hp).nine (s := (silent a T)ᶜ) (by rw [compl_compl]; omega)
  have := card_compl_add_card (silent a T)
  rw [Fintype.card_fin] at this
  omega

theorem Decomposes.block_nine (h : Decomposes 3 22 a b c) : BlockFloor a 3 9 := by
  intro d x hx T ht hd
  obtain ⟨u,v,p,hp,hv,he⟩ := block_line d hx
  rw [he] at ht
  cases d
  · exact h.backward.nine hp hv ht hd
  · exact h.orient.nine hp hv ht hd

theorem Decomposes.initial_six (h : Decomposes 3 22 a b c) : Capacity a 6 13 :=
  h.block_nine.capacity (by decide) (by decide)

end Lemmata.MatmulRank23.Binary
