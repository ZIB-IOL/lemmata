module

public import Lemmata.MatmulRank23.Binary.FlagPattern

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    {R : Cell} {U B F : Label} {d : Axis}
    {i j a m : Axis} {P : Cell} (h : Trio g b n q u e β t z k R U B F d i j a m P)
include h
variable {r s : Axis} (hr : r ≠ d) (hc : ¬hot g q (tile r s))
include hr hc

theorem Trio.cold_size : sizes g b n (tile r s) ≤ 1 := by
  have he : physSpace (secondSpace g b q (tile r s)) = secondSpace g b q (tile r s) :=
    inf_eq_left.mpr fun _ hh => LinearMap.mem_ker.mpr (h.cold hh hc)
  have := h.unflag_bound hr s
  rwa [he,h.slot_size (tile_ne _ _)] at this

theorem Trio.cold_nonempty (hs : 0 < sizes g b n (tile r s)) :
    ∃ c ∈ physSpace (secondSpace g b q (tile r s)), c ≠ 0 := by
  have he : secondSpace g b q (tile r s) ≠ ⊥ := by
    intro he
    have := h.slot_size (tile_ne r s)
    rw [he,finrank_bot] at this
    omega
  obtain ⟨c,hc',hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
  exact ⟨_,⟨hc',h.cold hc' hc⟩,hn⟩

theorem Trio.cold_diag (hs : diagonal R r = dir s) : sizes g b n (tile r s) = 0 := by
  by_contra hn
  obtain ⟨_,hh,hne⟩ := h.cold_nonempty hr hc (Nat.pos_of_ne_zero hn)
  exact h.unflag_off hr hh hne hs

omit hc in
theorem Trio.mark_hot (hh : marked g (tile r s)) : hot g q (tile r s) := by
  by_contra hn
  have := h.cold_size hr hn
  rw [h.mark_two (tile_ne _ _) hh] at this
  contradiction

omit hc in
theorem Trio.cold_count (hh : ∀ s, ¬hot g q (tile r s)) :
    rowCount (sizes g b n) r ≤ 2 := by
  obtain ⟨l,hl⟩ := dirs _ (mix_unit _ (in_invertibles.mp h.pair.unit) r)
  obtain ⟨v,hv,_⟩ := other_axis l l
  obtain ⟨u,hu,hu'⟩ := other_axis l v
  rw [row_tiles,axis_sum _ hv.symm hu.symm hu'.symm,h.cold_diag hr (hh l) hl.symm]
  have := h.cold_size hr (hh v)
  have := h.cold_size hr (hh u)
  omega

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    {R : Cell} {U B F : Label} {d : Axis}
    {i j a m : Axis} {P : Cell} (h : Trio g b n q u e β t z k R U B F d i j a m P)
include h
variable {r s : Axis} (ht : Twin g b n q u e β t z k R P d)
include ht

theorem Trio.twin_profile (hh : hot g q (tile r s)) :
    rowCount (sizes g b n) r ≤ 3 ∧
    (3 ≤ rowCount (sizes g b n) r → sizes g b n (tile r s) = 2 ∧
      ∃ l, s ≠ l ∧ diagonal R r ≠ dir l ∧ ¬ hot g q (tile r l) ∧
        0 < sizes g b n (tile r l)) := by
  obtain ⟨l,hl⟩ := dirs _ (mix_unit _ (in_invertibles.mp h.pair.unit) r)
  have he : diagonal R r = dir l := hl.symm
  have hn : s ≠ l := fun he' => h.twin_off ht hh (he'.symm ▸ he)
  obtain ⟨v,hv,hv'⟩ := other_axis s l
  have hr : r ≠ d := by rintro rfl; exact ht.cold_row _ hh
  have hc : ¬hot g q (tile r v) := by
    intro hh'
    have hia := (h.diagonals ht).1
    rcases h.twin_hot ht hh with h1|h1 <;> rcases h.twin_hot ht hh' with h2|h2
    · exact hv (h2.2.trans h1.2.symm)
    · exact hia (h1.1.symm.trans h2.1)
    · exact hia (h2.1.symm.trans h1.1)
    · exact hv (h2.2.trans h1.2.symm)
  have hx : ¬hot g q (tile r l) := fun hv => h.twin_off ht hv he
  rw [row_tiles,axis_sum _ hn hv.symm hv'.symm,h.cold_diag hr hx he]
  have := h.sizes_valid.two (tile_ne r s)
  have := h.cold_size hr hc
  refine ⟨by omega,fun _ => ⟨by omega,v,hv.symm,?_,hc,by omega⟩⟩
  exact fun hv => hv' (dir_inj _ _ (hv.symm.trans he))

theorem Trio.twin_full (hh : hot g q (tile r s)) :
    sizes g b n (tile r s) = 2 ∧
      ∃ l, s ≠ l ∧ diagonal R r ≠ dir l ∧ ¬ hot g q (tile r l) ∧
        0 < sizes g b n (tile r l) := by
  have he := row_total (sizes g b n)
  rw [axis_sum _ (h.diagonals ht).1 h.offI h.offA,ht.four,ht.two,h.sizes_valid.size] at he
  have := (h.twin_profile ht h.hotI).1
  have := (h.twin_profile ht h.hotA).1
  apply (h.twin_profile ht hh).2
  rcases h.twin_hot ht hh with hh|hh <;> rw [hh.1] <;> omega

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    {R : Cell} {U B F : Label} {d : Axis}
    {i j a m : Axis} {P : Cell} (h : Trio g b n q u e β t z k R U B F d i j a m P)
include h
variable {r s : Axis}

theorem Trio.mark_col (hm : marked g (tile r s)) : s ≠ k := by
  obtain ⟨f,hf,hb⟩ := h.spec.member ((h.local_iff (tile_ne _ _)).mpr hm)
  exact fun he => h.avoid (h.tight rfl) h.nz hf hb (he.symm ▸ h.kill)

theorem Trio.mark_double (hm : marked g (tile r s)) {l : Axis} (hl : s ≠ l)
    (hd : sizes g b n (tile r l) = 2) : l = k := by
  obtain ⟨f,hf,hb⟩ := h.spec.member ((h.local_iff (tile_ne _ _)).mpr hm)
  have he := h.double_rule (h.tight rfl) h.pair hd (h.adjust _ _) h.positive hl hb
  rw [simple_apply] at he
  exact dir_inj _ _ (normal_unique _ _ _ (dir_ne l) (dir_ne k) h.nz
    ((smul_eq_zero.mp he).resolve_right hf) h.kill)

theorem Trio.mark_twin (ht : Twin g b n q u e β t z k R P d)
    (hm : marked g (tile r s)) (hh : hot g q (tile r s)) :
    diagonal R r ≠ dir k := by
  have hr : r ≠ d := by rintro rfl; exact ht.cold_row _ hh
  obtain ⟨_,l,hl,he,hc,ht⟩ := h.twin_full ht hh
  obtain ⟨f,hf,hb⟩ := h.spec.member ((h.local_iff (tile_ne _ _) ).mpr hm)
  obtain ⟨c,hc',hn⟩ := h.cold_nonempty hr hc ht
  have hv := h.unflag_kill hr hl hc' hn (f := padLabel (simpleLabel z f)) ⟨hb,rfl⟩
  change applyLabel (dir l) (simpleLabel z f) = 0 at hv
  rw [simple_apply] at hv
  have hkl := dir_inj _ _ (normal_unique _ _ _ (dir_ne l) (dir_ne k) h.nz
    ((smul_eq_zero.mp hv).resolve_right hf) h.kill)
  exact hkl ▸ he

theorem Trio.mark_both (hm : marked g (tile a m)) : P = R := by
  rcases h.form with hs|ht
  · have hh := h.mark_double h.mark h.diffCol (by rw [← hs.1]; exact h.mark_two (tile_ne _ _) hm)
    exact absurd hh (h.mark_col hm)
  have hk := h.mark_twin ht h.mark h.hotI
  have hk' := h.mark_twin ht hm h.hotA
  have hia := (h.diagonals ht).1
  obtain ⟨s,hs⟩ := dirs _ (mix_unit _ (in_invertibles.mp h.pair.unit) i)
  obtain ⟨l,hl⟩ := dirs _ (mix_unit _ (in_invertibles.mp h.pair.unit) a)
  have he : diagonal R i = dir s := hs.symm
  have he' : diagonal R a = dir l := hl.symm
  have hs : s ≠ j := fun hh => h.twin_off ht h.hotI (hh ▸ he)
  have hl : l ≠ m := fun hh => h.twin_off ht h.hotA (hh ▸ he')
  have hu : ∀ i j k l : Axis, i ≠ j → i ≠ k → j ≠ k → l ≠ i → l ≠ k → l = j := by decide
  have hs' := hu _ _ _ _ h.diffCol (h.mark_col h.mark) (h.mark_col hm) hs
    (fun hh => hk (hh ▸ he))
  have hl' := hu _ _ _ _ h.diffCol.symm (h.mark_col hm) (h.mark_col h.mark) hl
    (fun hh => hk' (hh ▸ he'))
  apply diagonal_detect ht.unitD ht.unitR hia
  · rw [(h.diagonals ht).2.2,he',hl']
  · rw [(h.diagonals ht).2.1,he,hs']

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    {R : Cell} {U B F : Label} {d : Axis}
    {i j a m : Axis} {P : Cell} (h : Trio g b n q u e β t z k R U B F d i j a m P)
include h
variable (he : P = R)
include he

theorem Trio.same_twin : Twin g b n q u e β t z k R P d := by
  rcases h.form with hs|ht
  · obtain ⟨l,hl,_⟩ := hs.2.2.2
    exact absurd (he.symm.trans hl) (unit_tile_ne h.pair.unit _ _)
  exact ht

theorem Trio.same_diag : diagonal R d = dir k := by
  have ht := h.same_twin he
  obtain ⟨s,hs⟩ := dirs _ (mix_unit _ (in_invertibles.mp h.pair.unit) d)
  have he' : diagonal R d = dir s := hs.symm
  have hia := (h.diagonals ht).1
  have hk := h.mark_twin ht h.mark h.hotI
  have hl := h.mark_col h.mark
  have hj : diagonal R a = dir j := by rw [← he]; exact (h.diagonals ht).2.2
  obtain ⟨m,hm⟩ := dirs _ (mix_unit _ (in_invertibles.mp h.pair.unit) i)
  have hu : diagonal R i = dir m := hm.symm
  have hn : ∀ s j m k : Axis, s ≠ j → s ≠ m → j ≠ m → j ≠ k → m ≠ k → s = k := by decide
  rw [he',hn s j m k (fun hv => h.offA (diagonal_inj h.pair.unit (by rw [hj,he',hv])))
    (fun hv => h.offI (diagonal_inj h.pair.unit (by rw [hu,he',hv])))
    (fun hv => hia (diagonal_inj h.pair.unit (by rw [hu,hj,hv]))) hl
    (fun hv => hk (by rw [hu,hv]))]

theorem Trio.empty_diag {r s} (hh : diagonal R r = dir s) : sizes g b n (tile r s) = 0 := by
  have ht := h.same_twin he
  have hu : R ∈ through r s := through_iff.mpr (.inr ⟨in_invertibles.mp h.pair.unit,hh⟩)
  have hv : tile r s ∈ through r s := through_iff.mpr (.inl rfl)
  have hl := (sum_le_sum_of_subset (f := sizes g b n)
    (show ({R,tile r s} : Finset Cell) ⊆ through r s from insert_subset hu (singleton_subset_iff.mpr hv))).trans
      (h.sizes_valid.local_bound r s)
  rw [sum_pair (unit_tile_ne h.pair.unit _ _),ht.count _ h.pair.unit,
    ite_eq_left he.symm,ite_eq_left rfl] at hl
  omega

theorem Trio.no_mark_d (l : Axis) : ¬marked g (tile d l) := by
  intro hm
  have hs := h.mark_col hm
  obtain ⟨s,hl,hk⟩ := other_axis l k
  have ht := (h.same_twin he).four
  rw [row_tiles,axis_sum _ hl hk hs,h.empty_diag he (h.same_diag he),
    h.mark_two (tile_ne _ _) hm] at ht
  exact hk (h.mark_double hm hl.symm (by omega))

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

def picked (z : Pair) (d : Axis) : Cell := fun i j => z i * normal d j

theorem picked_eq (z : Pair) (d : Axis) (x : Cell) :
    pairCell (picked z d) (flipCell x) = diagonal x d ⬝ᵥ z := by
  simp [pairCell,picked,flipCell,diagonal,mix,dotProduct]; ring

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    {R : Cell} {U B F : Label} {d : Axis}
    {i j a m : Axis} {P : Cell} (h : Trio g b n q u e β t z k R U B F d i j a m P)
include h
variable (he : P = R)
include he

theorem Trio.same_selected (l : I) (hl : test g (picked z d) l ≠ 0) :
    cell (transposeGrid g) l = tile i j ∨ cell (transposeGrid g) l = tile a m := by
  have ht := h.same_twin he
  let x := cell (transposeGrid g) l
  have hh : diagonal x d ⬝ᵥ z ≠ 0 := by
    rw [← picked_eq]
    rw [test_apply] at hl
    exact hl
  have hx : x ≠ 0 := by intro hx; simp [hx,diagonal,mix,dotProduct] at hh
  have hp := h.slot_ne hx (show l ∈ slot g x from in_patch.mpr rfl)
  rcases classify_cell hx with hu|⟨r,s,hs⟩
  · rw [ht.count _ hu,he] at hp
    have hr : x = R := by by_contra hn; simp [hn] at hp
    exact absurd (by rw [hr,h.same_diag he,h.kill]) hh
  rw [hs,diagonal_tile] at hh
  have hr : r ≠ d := by rintro rfl; simp at hh
  have hk : s ≠ k := fun he => hh (by rw [ite_eq_right hr.symm,he,h.kill])
  have hd : diagonal R r ≠ dir s := by
    intro hd
    rw [hs,h.empty_diag he hd] at hp
    contradiction
  have hh' : diagonal R i = dir m := by rw [← he]; exact (h.diagonals ht).2.1
  have hh'' : diagonal R a = dir j := by rw [← he]; exact (h.diagonals ht).2.2
  have hv : ∀ s j m k : Axis, m ≠ k → j ≠ k → j ≠ m → s ≠ m → s ≠ k → s = j := by decide
  have hm : m ≠ k := fun he => h.mark_twin ht h.mark h.hotI (by rw [hh',he])
  have hia := (h.diagonals ht).1
  have hj := h.mark_col h.mark
  change x = _ ∨ x = _
  rw [hs]
  rcases (show ∀ i a d r : Axis, i ≠ d → a ≠ d → i ≠ a → r ≠ d → r = i ∨ r = a by decide)
    _ _ _ _ h.offI h.offA hia hr with rfl|rfl
  · exact .inl (by rw [hv s j m k hm hj h.diffCol (fun h => hd (by rw [hh',h])) hk])
  · exact .inr (by rw [hv s m j k hj hm h.diffCol.symm (fun h => hd (by rw [hh'',h])) hk])

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {z : Pair} {d : Axis} {V : Code F₂ Wide}
    (h : Square g b n q u) (hv : ∀ l, test g (picked z d) l ≠ 0 → atPos (inputs b q) l ∈ V)
include h hv

theorem Square.picked_span (f : Vec) : padLabel (simpleLabel z f) ∈ V := by
  obtain ⟨r,hr⟩ := Function.ne_iff.mp ((show ∀ d, normal d ≠ 0 by decide) d)
  have hr := (bits _).resolve_left hr
  let T := picked z d
  let w (j) := ∑ l, (test g T l * n (u (r,j)) l) • atPos (inputs b q) l
  have hw (j) : w j ∈ V := by
    apply Submodule.sum_mem
    intro l _
    by_cases hn : test g T l = 0
    · simp [hn]
    exact Submodule.smul_mem _ _ (hv l hn)
  have he (j s t) : w j (.inl (s,t)) = if t = j then z s else 0 := by
    have hh : w j (.inl (s,t)) = (test g T * b s t) ⬝ᵥ n (u (r,j)) := by
      simp [w,dotProduct,atPos,inputs,flat,mul_right_comm]
    have hl := h.test_right T (Pi.single s 1) t (r,j)
    have hp : probe b (Pi.single s 1) t = b s t := by simp [probe,Pi.single_apply,Fin.sum_univ_two]
    have hm : mix T (Pi.single s 1) r = z s := by simp [mix,Pi.single_apply,T,picked,hr,Fin.sum_univ_two]
    rw [hh,← hp,hl,hm]
  have hq (j t) : w j (.inr t) = 0 := by
    have hl := mem_perp.mp (h.test_extra T (row_mem q t)) _ (row_mem n (u (r,j)))
    simpa [dotProduct,w,atPos,inputs,mul_comm,mul_left_comm,mul_assoc] using hl
  have hh : padLabel (simpleLabel z f) = ∑ j, f j • w j := by
    ext (⟨s,t⟩|t)
    · simp [he,padLabel,flattenLabel,simpleLabel,mul_comm]
    · simp [hq,padLabel]
  rw [hh]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hw j))

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

def putSpecial (z : Pair) : Vec →ₗ[F₂] (Wide → F₂) where
  toFun f := padLabel (simpleLabel z f)
  map_add' f g := by
    ext (⟨i,j⟩|j)
    · exact mul_add _ _ _
    · rfl
  map_smul' t f := by
    ext (⟨i,j⟩|j)
    · exact mul_left_comm _ _ _
    · exact (mul_zero _).symm

theorem putSpecial_dim {z : Pair} (hz : z ≠ 0) : finrank F₂ (LinearMap.range (putSpecial z)) = 3 := by
  have he : Function.Injective (putSpecial z) := by
    rw [injective_iff_map_eq_zero]
    intro f he
    by_contra hn
    obtain ⟨l,hl⟩ := pad_ne hz hn
    exact one_ne_zero (hl.symm.trans (congrFun he l))
  rw [LinearMap.finrank_range_of_inj he,finrank_pi,Fintype.card_fin]

theorem picked_loss {V : Code F₂ Wide} {z : Pair} (hz : z ≠ 0) {k : Axis} (hk : dir k ⬝ᵥ z = 0)
    (hv : ∀ f, padLabel (simpleLabel z f) ∈ V) (hd : finrank F₂ V ≤ 4)
    {t : Axis} {c : Wide → F₂} (hc : c ∈ V) (he : c (.inr t) = 1) :
    ∃ μ, ∀ b ∈ V, actBit t (dir k) μ (Pi.single t 1) b = 0 := by
  let v : Vec := Pi.single t 1
  let μ := applyMap (dir k) c ⬝ᵥ v
  let L : (Wide → F₂) →ₗ[F₂] F₂ := LinearMap.proj (.inr t)
  have hl : V ⊓ LinearMap.ker L < V := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro hh
    have hm : c ∈ V ⊓ LinearMap.ker L := hh.symm ▸ hc
    exact one_ne_zero (he.symm.trans hm.2)
  have hh : LinearMap.range (putSpecial z) = V ⊓ LinearMap.ker L := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨f,rfl⟩
      exact ⟨hv _,rfl⟩
    rw [putSpecial_dim hz]
    have := Submodule.finrank_lt_finrank_of_lt hl
    omega
  have hw (b) (hb : b ∈ V) (he : b (.inr t) = 0) : actBit t (dir k) μ v b = 0 := by
    have hm : b ∈ LinearMap.range (putSpecial z) := hh.symm ▸
      (show b ∈ V ⊓ LinearMap.ker L from ⟨hb,he⟩)
    obtain ⟨f,rfl⟩ := hm
    change μ * 0 + applyLabel (dir k) (simpleLabel z f) ⬝ᵥ v = 0
    simp [simple_apply,hk]
  refine ⟨μ,fun b hb => ?_⟩
  rcases bits (b (.inr t)) with h|h
  · exact hw _ hb h
  have hm := hw _ (Submodule.add_mem _ hb hc) (by rw [Pi.add_apply,he,h,CharTwo.add_self_eq_zero])
  have hu : actBit t (dir k) μ v c = 0 := by simp [actBit,he,μ,CharTwo.add_self_eq_zero]
  rwa [map_add,hu,add_zero] at hm

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    {R : Cell} {U B F : Label} {d : Axis}
    {i j a m : Axis} {P : Cell} (h : Trio g b n q u e β t z k R U B F d i j a m P)
include h

theorem Trio.not_transpose : P ≠ R := by
  intro he
  let V := secondSpace g b q (tile i j) ⊔ secondSpace g b q (tile a m)
  have hv : ∀ l, test g (picked z d) l ≠ 0 → atPos (inputs b q) l ∈ V := by
    intro l hl
    rcases h.same_selected he l hl with hh|hh
    · exact Submodule.mem_sup_left (second_mem (in_patch.mpr hh) _ _)
    · exact Submodule.mem_sup_right (second_mem (in_patch.mpr hh) _ _)
  have hd : finrank F₂ V ≤ 4 := by
    refine le_trans (sup_bound _ _) ?_
    rw [h.slot_size (tile_ne _ _),h.slot_size (tile_ne _ _)]
    exact Nat.add_le_add (h.sizes_valid.two (tile_ne _ _)) (h.sizes_valid.two (tile_ne _ _))
  obtain ⟨c,hc,hc'⟩ := h.hot_iff.mp h.hotI
  obtain ⟨μ,hμ⟩ := picked_loss h.nz h.kill (h.picked_span hv) hd (Submodule.mem_sup_left hc) hc'
  have hu : ∀ x ≠ 0, marked g x → secondSpace g b q x ≤ V := by
    intro x hx hm
    obtain ⟨r,s,rfl,_⟩ := h.mark_rule h.nz h.spec (h.tight rfl) hx hm
    have hr : r ≠ d := by rintro rfl; exact h.no_mark_d he _ hm
    rcases h.twin_hot (h.same_twin he) (h.mark_hot hr hm) with hh|hh
    · rw [hh.1,hh.2]; exact le_sup_left
    · rw [hh.1,hh.2]; exact le_sup_right
  have hh := (h.sees μ (Pi.single t 1) (fun x hx hm b hb => hμ b (hu x hx hm hb))).2
  simp [dotProduct,Pi.single_apply,h.bit.pivot] at hh

theorem Trio.unmarked : ¬marked g (tile a m) :=
  fun hm => h.not_transpose (h.mark_both hm)

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    {R : Cell} {U B F : Label} {d : Axis}
    {i j a m : Axis} {P : Cell} (h : Trio g b n q u e β t z k R U B F d i j a m P)
include h

theorem Trio.root_phys : 4 ≤ finrank F₂ (physSpace (rowSpace g b q d)) := by
  rcases h.form with hs|ht
  · obtain ⟨l,hl,hh⟩ := h.full_row hs.2.1
    obtain ⟨_,he⟩ := h.outside_row hh h.hotI
    have := ((tile_distinct _ _ _ _).mp he).1
    subst l
    obtain ⟨r,hr,hr'⟩ := other_axis i d
    have hc := h.cold_count hr' (by
      intro s hx
      obtain ⟨_,he⟩ := h.outside_row hh hx
      exact hr ((tile_distinct _ _ _ _).mp he).1)
    have he := row_total (sizes g b n)
    rw [axis_sum _ hr hr' h.offI,hs.2.1,h.sizes_valid.size,(h.saturated_size hl).1] at he
    have hz : puncture (rows q) (inRow g d) = ⊥ := by
      rw [← rows_onSet]
      apply eq_bot_iff.mpr
      apply Submodule.span_le.mpr
      rintro _ ⟨s,rfl⟩
      change onSet q (inRow g d) s = 0
      funext l
      by_contra hn
      obtain ⟨v,hv⟩ := dyad_row_iff.mp (in_cells.mp l.property)
      obtain ⟨w,hw⟩ := dyad_row_iff.mp (in_cells.mp (hh
        (show l.val ∈ lit q from mem_filter.mpr ⟨mem_univ _,s,hn⟩)))
      exact h.offI ((tile_distinct _ _ _ _).mp (hw.symm.trans hv)).1
    have hp := row_phys g b q d
    rw [width,hz,finrank_bot,h.row_dim (h.tight rfl)] at hp
    omega
  · exact ht.phys

theorem Trio.last_pair :
    ∃ l v, l ≠ v ∧ slot g (tile a m) = {l,v} ∧ l ∈ lit q ∧ v ∈ lit q := by
  obtain ⟨_,hs,hm⟩ := h.five h.not_transpose
  have hh := h.slot_normal (tile_ne a m) h.unmarked
  rw [hs] at hh
  have hu : lit q ∩ slot g (tile a m) = slot g (tile a m) :=
    eq_of_subset_of_card_le inter_subset_right (by rw [hh]; exact hm.ge)
  obtain ⟨l,v,hne,he⟩ := card_eq_two.mp hh
  have hl := inter_eq_right.mp hu
  exact ⟨l,v,hne,he,hl (by rw [he]; simp),hl (by rw [he]; simp)⟩

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

def readPair (C : Label) (β : Vec) : Pair := fun r => C r ⬝ᵥ β

theorem readPair_dot (C : Label) (β : Vec) (v : Pair) :
    applyLabel v C ⬝ᵥ β = v ⬝ᵥ readPair C β := by
  simp [readPair,dotProduct,applyLabel,Finset.mul_sum,add_mul,sum_add_distrib,mul_assoc]

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    {R : Cell} {U B F : Label} {d : Axis}
    {i j a m : Axis} {P : Cell} (h : Trio g b n q u e β t z k R U B F d i j a m P)
include h



end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

def Genuine {I A : Type} [Fintype I] (g : Grid I) (b : PlaneRows F₂ I)
    (n : A → I → F₂) (q : Axis → I → F₂) (u : ShortIndex → A) (β : Vec) : Prop :=
  (lit q).card = 5 → ∀ i ∈ lit q, (∀ w ∈ baseCode g b n, w i = 0) →
    readPair (fun r s => n (u (r,s)) i) β ≠ 0

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {x : Label}
    {l : Vec} {r : Axis} {y : Pair} (h : Optimal d a b c u p x 1 l r y)
    {β : Vec} {t : Axis} (hb : OneBit (onSet (lost d b u) (zone (projected d a u p) x)ᶜ) β t)
include h hb

theorem Optimal.genuine :
    let m := projected d a u p
    let o := (zone m x)ᶜ
    Genuine (remGrid m x l r) (planeOn (shortSide d b p) o) (onSet (table d c) o)
      (onSet (lost d b u) o) (dropIndex r) β := by
  intro m o hc i hi hw he
  let n := table d c
  let q := onSet (lost d b u) o
  let s := lit q
  have ha := h.array first_stage
  have hp := h.cut.scheme.pivot h.cut.pivot
  have hh : rows (onSet (onSet (strand n β) o) s) = puncture (rows (onSet n o)) s := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [rows_onSet]
      apply Submodule.map_mono
      apply Submodule.span_le.mpr
      rintro _ ⟨d,rfl⟩
      rw [onSet_strand]
      exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (row_mem _ _))
    exact (ha.width_lit hc).trans (hp.lit_dim hb h.cut.six).ge
  have hv (d) (hd : d ≠ r) : onSet (strand n β) o d i = 0 := by
    obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hd
    rw [onSet_strand,strand_apply]
    exact congrFun he a
  have hu (D) : onSet (strand n β) o D i = 0 := by
    by_cases hd : D = r
    · subst D
      have hm : Code.restrict F₂ o (baseBit n l β) ∈
          baseCode (remGrid m x l r) (planeOn (shortSide d b p) o) (onSet n o) := by
        rw [← (h.cut.scheme.slice h.cut.pivot).column_base h.axis]
        have hv : baseBit n l β = ∑ j, β j • column n l j := by
          unfold baseBit strand column
          simp only [Finset.smul_sum,smul_smul]
          rw [sum_comm]
          simp [mul_comm]
        rw [hv,rows_onSet]
        exact ⟨_,Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (row_mem _ _)),rfl⟩
      have hz := hw _ hm
      have ht : (∑ d, l d • onSet (strand n β) o d) i = 0 := by
        simpa [baseBit,onSet] using hz
      rw [Fin.sum_univ_succAbove _ r,Pi.add_apply,h.axis.pivot,one_smul] at ht
      have hs (a) := hv _ (Fin.succAbove_ne r a)
      simpa [hs] using ht
    · exact hv _ hd
  obtain ⟨d,hd⟩ := ha.first i
  apply hd
  have hm : Code.restrict F₂ s (onSet n o d) ∈ puncture (rows (onSet n o)) s :=
    ⟨_,row_mem _ _,rfl⟩
  rw [← hh] at hm
  obtain ⟨f,hf⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hm
  have heq := congrFun hf (⟨i,hi⟩ : s)
  have hz (D) : onSet (onSet (strand n β) o) s D ⟨i,hi⟩ = 0 := hu D
  change Code.restrict F₂ s (onSet n o d) ⟨i,hi⟩ = 0
  simpa [hz] using heq.symm

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    {R : Cell} {U B F : Label} {d : Axis}
    {i j a m : Axis} {P : Cell} (h : Trio g b n q u e β t z k R U B F d i j a m P)
include h
variable (hg : Genuine g b n q u β)
include hg

theorem Trio.read_nonzero {l} (hl : l ∈ slot g (tile a m)) (hq : l ∈ lit q) :
    readPair (fun r s => n (u (r,s)) l) β ≠ 0 :=
  hg (h.five h.not_transpose).1 _ hq (fun _ hw =>
    zero_off_slot h.split (mt (h.local_iff (tile_ne _ _)).mp h.unmarked) hl hw)

theorem Trio.read_detect :
    ∃ l, applyLabel (dir d) (firstAt g n u (tile a m) (inputs b q l)) ⬝ᵥ β ≠ 0 := by
  obtain ⟨l,v,hne,he,hl,hv⟩ := h.last_pair
  have hl' : l ∈ slot g (tile a m) := by rw [he]; simp
  have hv' : v ∈ slot g (tile a m) := by rw [he]; simp
  have hz (w) (hw : w ∈ baseCode g b n) (i) (hi : i ∈ slot g (tile a m)) :=
    zero_off_slot h.split (mt (h.local_iff (tile_ne _ _)).mp h.unmarked) hi hw
  let L (i) : Label := fun r s => n (u (r,s)) i
  have hn : readPair (L l) β ≠ readPair (L v) β := by
    intro ht
    exact hne (h.record (h.five h.not_transpose).1 l hl v hv
      (fun w hw => (hz w hw _ hl').trans (hz w hw _ hv').symm) (fun r => congrFun ht r))
  have hd : DistinctOn (inputs b q) (slot g (tile a m)) := by
    rw [slot,flip_patch]
    exact h.diff _ (flip_ne.mpr (tile_ne _ _))
  obtain ⟨s,hs⟩ : ∃ s, inputs b q s l ≠ inputs b q s v := by
    by_contra! hh
    exact hne (hd _ hl' _ hv' hh)
  by_contra! hh
  have hw (s) : inputs b q s l * (dir d ⬝ᵥ readPair (L l) β) +
      inputs b q s v * (dir d ⬝ᵥ readPair (L v) β) = 0 := by
    rw [← readPair_dot,← readPair_dot,← hh s]
    simp [applyLabel,firstAt,he,sum_pair hne,L,dotProduct,Finset.mul_sum,sum_add_distrib,
      mul_add,mul_assoc,mul_comm,mul_left_comm]
  have ha := hw (.inr t)
  change q t l * _ + q t v * _ = 0 at ha
  rw [h.bit.lit_iff.mp hl,h.bit.lit_iff.mp hv,one_mul,one_mul,CharTwo.add_eq_zero] at ha
  have hh' := hw s
  rw [ha,← add_mul] at hh'
  have hu := (mul_eq_zero.mp hh').resolve_left (mt CharTwo.add_eq_zero.mp hs)
  exact hn (normal_unique _ _ _ (h.read_nonzero hg hl' hl) (h.read_nonzero hg hv' hv)
    (dir_ne d) ((dotProduct_comm _ _).trans (ha.trans hu)) ((dotProduct_comm _ _).trans hu))

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    {R : Cell} {U B F : Label} {d : Axis}
    {i j a m : Axis} {P : Cell} (h : Trio g b n q u e β t z k R U B F d i j a m P)
include h
variable (hg : Genuine g b n q u β)
include hg

theorem Trio.read_root : diagonal R d = dir m ∧ applyLabel (dir d) U ⬝ᵥ β ≠ 0 := by
  obtain ⟨l,hl⟩ := h.read_detect hg
  have hn : applyLabel (dir d) (firstAt g n u (tile a m) (inputs b q l)) ≠ 0 :=
    fun he => hl (by rw [he,zero_dotProduct])
  have he := (h.rule_R (h.tight rfl) h.pair h.root_phys h.offA m l).resolve_left hn
  exact ⟨not_not.mp (fun hh => hn (h.rule_zero (h.tight rfl) h.pair h.root_phys h.offA hh l)),
    by rwa [← he]⟩

omit hg in
theorem Trio.mark_else {r s} (hne : tile r s ≠ tile i j) (hm : marked g (tile r s)) :
    ¬hot g q (tile r s) ∧ r = d := by
  have hh : ¬hot g q (tile r s) := by
    intro hh
    rcases h.listing _ (tile_ne _ _) hh with hx|hx|hx
    · exact hne hx
    · exact h.unmarked (hx ▸ hm)
    have := h.mark_two (tile_ne _ _) hm
    rw [hx,h.massP h.not_transpose] at this
    contradiction
  exact ⟨hh,not_not.mp fun hr => hh (h.mark_hot hr hm)⟩

theorem Trio.impossible : False := by
  have hv := (h.read_root hg).2
  obtain ⟨r,s,hn,hm,hc⟩ := h.other_mark (tile_ne _ _) h.mark h.hotI
    (v := applyLabel (dir d) U) (by rwa [dotProduct_comm])
  obtain ⟨hp,rfl⟩ := h.mark_else hn hm
  obtain ⟨c,hc,he⟩ := hc.resolve_left hp
  have hh : padLabel (labelMap c) ∈ secondSpace g b q (tile r s) :=
    by rwa [pad_exact (h.cold hc hp)]
  exact he ((dotProduct_comm _ _).trans (h.away_row (h.tight rfl) h.pair
    (second_le_row _ _ _ _ _ hh) _))

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {x : Label}

theorem PointCut.no_one (h : PointCut d a b c u p x 1) : False := by
  obtain ⟨_,_,_,_,_,_,ho⟩ := h.optimize first_stage
  obtain ⟨_,_,_,hh⟩ := ho.one
  obtain ⟨_,_,_,_,_,hf⟩ := hh.framed
  obtain ⟨_,_,_,_,_,ht⟩ := hf.trio
  exact ht.impossible (ho.genuine hh.bit)

theorem Decomposes.four_six (h : Decomposes 3 22 a b c) : Capacity a 4 6 :=
  capacity_of_no_cut (k := 1) (fun hc => hc.no_one) h

end Lemmata.MatmulRank23.Binary
