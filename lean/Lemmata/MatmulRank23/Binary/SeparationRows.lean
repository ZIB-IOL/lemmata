module

public import Lemmata.MatmulRank23.Binary.CellDual
public import Lemmata.MatmulRank23.Binary.ToArray

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {x : Label} {k : ℕ}
    {l : Vec} {r : Axis} {y : Pair} (h : Optimal d a b c u p x k l r y) (hs : Stage k)

theorem moving_le {i j : Fin 22} (hi : i ∈ movingSet d b u) :
    movingSet d (addAt b i j) u ⊆ movingSet d b u := by
  intro t ht
  by_cases hh : t = i
  · exact hh.symm ▸ hi
  rwa [mem_movingSet,lost_other hh,← mem_movingSet] at ht

include h in
theorem Optimal.change {i j : Fin 22} (hi : i ∈ topSet d a u p l r) (hj : j ∈ movingSet d b u)
    (hij : i ≠ j) (he : c i = c j) :
    Optimal d (addAt a i j) (addAt b j i) c u p x k l r y := by
  have hh := h.cut.flipped (h.outside hi) (h.cut.scheme.flip hij he)
  refine ⟨hh,h.axis,fun a' b' c' ha => le_trans ?_ (h.least a' b' c' ha)⟩
  unfold score
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (card_le_card (top_add hi j)))
    (card_le_card (moving_le hj))

theorem toggle_word {s : Finset (Fin 22)} (i j : s) {w : s → F₂}
    (hw : w ∈ rows (onSet (lost d b u) s)) (hi : w i ≠ 0) (hj : w j ≠ 0) :
    (fun z => if z = j then 0 else w z) ∈ rows (onSet (lost d (addAt b j i) u) s) := by
  obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hw
  apply (Submodule.mem_span_range_iff_exists_fun F₂).mpr
  refine ⟨f,?_⟩
  funext z
  have hh (t : s) (a : Labels) :
      (∑ l, f l • onSet (lost d a u) s l) t = f ⬝ᵥ point (lost d a u) t.val := by
    simp [Finset.sum_apply,onSet,Code.restrict,dotProduct,point]
  rw [hh]
  by_cases hz : z = j
  · subst z
    rw [ite_eq_left rfl,lost_add,dotProduct_add]
    rw [hh] at hi hj
    rw [(bits _).resolve_left hi,(bits _).resolve_left hj,CharTwo.add_self_eq_zero]
  · rw [ite_eq_right hz,hh,lost_other (mt Subtype.ext hz)]

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

theorem Code.ArrayData.card_five {I A : Type} [Fintype I] [Fintype A] [DecidableEq I]
    {g : Grid I} {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
    {w : I → F₂} (hw : w ∈ rows q) (hn : w ≠ 0)
    (hd : DistinctOn n (support w)) : 5 ≤ (support w).card := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hi : i ∈ support w := mem_support.mpr hi
  have hh := support_width (h.five_orth hw)
  have he : 2 ≤ width (rows (five g e)) (support w) := by
    by_contra! hz
    apply hn
    apply h.spread (x := cell g i) hw
    intro j hj
    exact in_patch.mpr (funext fun r => funext fun t =>
      narrow_constant h.covers (by omega) hj hi (some (r,t)))
  have hu := distinct_bound hd (fun j _ => h.first j)
  have := h.four_flags hw hn
  by_contra! he'
  have := hu.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show width (rows n) (support w) ≤ 2 by omega))
  omega

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {x : Label} {k : ℕ}
    {l : Vec} {r : Axis} {y : Pair} (h : Optimal d a b c u p x k l r y) (hs : Stage k)

include h hs

theorem Optimal.four :
    let o := (zone (projected d a u p) x)ᶜ
    ∀ w ∈ rows (onSet (lost d b u) o), w ≠ 0 → 4 ≤ (support w).card :=
  fun _ hw hn => (h.array hs).four_flags hw hn

theorem Optimal.five :
    let o := (zone (projected d a u p) x)ᶜ
    ∀ w ∈ rows (onSet (lost d b u) o), w ≠ 0 → 5 ≤ (support w).card := by
  intro o w hw hn
  by_contra! hl
  have ha := h.array hs
  apply not_le_of_gt hl (ha.card_five hw hn _)
  intro i hi j hj he
  by_contra hij
  have ht : i.val ∈ topSet d a u p l r := mem_topSet.mpr
    (mem_grid.mp (ha.lit_grid (support_lit hw hi)))
  have hm : j.val ∈ movingSet d b u := by
    obtain ⟨s,hs⟩ := (mem_filter.mp (support_lit hw hj)).2
    exact mem_movingSet.mpr fun h => hs (congrFun h s)
  have hd := mt Subtype.ext hij
  have hc : c i.val = c j.val := table_eq d he
  have hf := (h.change ht hm hd hc).four hs
  dsimp only at hf
  rw [← h.cut.same_zone hs (h.outside ht) (h.cut.scheme.flip hd hc)] at hf
  have hv := hf _ (toggle_word i j hw (mem_support.mp hi) (mem_support.mp hj))
    (fun h => mem_support.mp hi (by simpa [hij] using congrFun h i))
  have hs' : support (fun z => if z = j then 0 else w z) = (support w).erase j := by
    ext z
    by_cases hz : z = j <;> simp [hz]
  rw [hs',card_erase_of_mem hj] at hv
  omega

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

def beamEval (f : Vec) : (Fin 2 × Axis → F₂) →ₗ[F₂] Pair where
  toFun w i := f ⬝ᵥ (fun j => w (i,j))
  map_add' _ _ := by ext; simp [dotProduct,mul_add,sum_add_distrib]
  map_smul' t _ := by ext; simp [dotProduct,Finset.mul_sum,mul_left_comm t]

theorem beamEval_apply (f : Vec) (v : Pair) (x : Vec) :
    beamEval f (beam v x) = (f ⬝ᵥ x) • v := by
  ext i
  simp [beamEval,beam,dotProduct,Finset.mul_sum,mul_comm,mul_left_comm]

def along (x : Vec) : Pair →ₗ[F₂] (Fin 2 × Axis → F₂) where
  toFun v := beam v x
  map_add' _ _ := by ext; simp [beam,add_mul]
  map_smul' _ _ := by ext; simp [beam,mul_assoc]

variable {I : Type} [Fintype I] {g : Grid I} {q : Axis → I → F₂} {s : Finset I}

omit [Fintype I] in
theorem unit_along {j : I} (hu : cell g j ∈ invertibles) (hj : j ∈ s) (v : Pair) :
    beam v (atPos q j) ∈ beams g q s := by
  have he : ∀ a : Cell, kind a = .unit → ∀ w : Pair, w = 0 ∨ w = ray a 0 ∨
      w = ray a 1 ∨ w = ray a 0 + ray a 1 := by decide
  rcases he _ (in_invertibles.mp hu) v with h|h|h|h
  · rw [h,beam_zero]; exact Submodule.zero_mem _
  · rw [h]; exact beam_mem _ _ hj _
  · rw [h]; exact beam_mem _ _ hj _
  rw [show beam v (atPos q j) = along (atPos q j) v by rfl,h,map_add]
  exact Submodule.add_mem _ (beam_mem _ _ hj _) (beam_mem _ _ hj _)

theorem unit_kernel {j : I} (hu : cell g j ∈ invertibles) (hj : j ∈ lit q)
    {f : Vec} (hf : f ⬝ᵥ atPos q j = 0) :
    2 ≤ finrank F₂ (beams g q univ ⊓ LinearMap.ker (beamEval f) : Code F₂ (Fin 2 × Axis)) := by
  let L := along (atPos q j)
  have he : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact Classical.byContradiction fun hn => beam_ne hn (lit_iff.mp hj) hv
  have hd : finrank F₂ (LinearMap.range L) = 2 := by
    rw [LinearMap.finrank_range_of_inj he,finrank_pi,Fintype.card_fin]
  refine hd.ge.trans ?_
  apply Submodule.finrank_mono
  rintro _ ⟨v,rfl⟩
  refine ⟨unit_along hu (mem_univ _) _,LinearMap.mem_ker.mpr ?_⟩
  change beamEval f (beam v (atPos q j)) = 0
  rw [beamEval_apply,hf,zero_smul]

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

def FiveFlags {I : Type} [Fintype I] (q : Axis → I → F₂) :=
  ∀ w ∈ rows q, w ≠ 0 → 5 ≤ (support w).card

variable {I : Type} [Fintype I] {g : Grid I} {q : Axis → I → F₂}

omit [Fintype I] in
theorem word_eval {w : I → F₂} (hw : w ∈ rows q) :
    ∃ f : Vec, ∀ i, f ⬝ᵥ atPos q i = w i := by
  obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hw
  exact ⟨f,fun i => by simp [dotProduct,atPos,Finset.sum_apply]⟩

theorem word_single_row {w : I → F₂} (hc : ∀ i ∈ support w, cell g i ≠ 0) (hn : w ≠ 0)
    {f : Vec} (hf : ∀ i, f ⬝ᵥ atPos q i = w i)
    (hd : finrank F₂ ((beams g q univ).map (beamEval f)) ≤ 1) :
    ∃ d, ∀ i ∈ support w, kind (cell g i) = rowKind d := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  have hj : j ∈ support w := mem_support.mpr hj
  obtain ⟨t,ht⟩ := ray_exists (hc j hj)
  obtain ⟨d,hd'⟩ := dirs _ ht
  have hm (i) (hi : i ∈ support w) (t) :
      ray (cell g i) t ∈ (beams g q univ).map (beamEval f) :=
    ⟨_,beam_mem _ _ (mem_univ i) t,by rw [beamEval_apply,hf,
      (bits _).resolve_left (mem_support.mp hi),one_smul]⟩
  refine ⟨d,fun i hi => kind_of_rays _ _ (hc _ hi) ?_⟩
  intro l hl
  rw [hd']
  exact unique_word hd (hm i hi l) (hm j hj t) hl ht

theorem word_vanish (hk : finrank F₂ (rows q) = 2) (j : I) :
    ∃ w ∈ rows q, w ≠ 0 ∧ w j = 0 := by
  classical
  by_contra! h
  have he : width (rows q) {j} = finrank F₂ (rows q) :=
    width_exact fun w hw hz => Classical.byContradiction fun hn => h _ hw hn (hz j (by simp))
  have := width_le_card (rows q) {j}
  rw [he,hk,card_singleton] at this
  omega

variable {A : Type} [Fintype A] [DecidableEq I]
    {b : PlaneRows F₂ I} {n : A → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
variable (hk : k = 2) (hf : FiveFlags q)
include h hk hf


theorem ArrayData.passive_unit {j : I} (hj : j ∈ lit q) :
    cell (transposeGrid g) j ∉ invertibles := by
  intro hu
  obtain ⟨w,hw,hn,hz⟩ := word_vanish (h.extra.trans hk) j
  obtain ⟨f,he⟩ := word_eval hw
  have hh := unit_kernel hu hj ((he j).trans hz)
  have := map_dim (beams (transposeGrid g) q univ) (beamEval f)
  have := h.at_most_two
  have := h.split_count
  obtain ⟨d,hd⟩ := word_single_row (g := transposeGrid g)
    (fun _ hi => h.active_cell (support_lit hw hi)) hn he (by omega)
  have := h.row_mass hw hd
  have := hf w hw hn
  have := h.unit_range.1
  have hp : 0 < finrank F₂ ((beams (transposeGrid g) q univ).map (beamEval f)) := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    obtain ⟨t,ht⟩ := ray_exists (h.active_cell (support_lit hw (mem_support.mpr hi)))
    have hm : ray (cell (transposeGrid g) i) t ∈
        (beams (transposeGrid g) q univ).map (beamEval f) :=
      ⟨_,beam_mem _ _ (mem_univ i) t,by rw [beamEval_apply,he,(bits _).resolve_left hi,one_smul]⟩
    by_contra! h0
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h0),Submodule.mem_bot] at hm
    exact ht hm
  omega

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

def alongEval (v : Pair) : (Fin 2 × Axis → F₂) →ₗ[F₂] Vec where
  toFun w j := v ⬝ᵥ (fun i => w (i,j))
  map_add' _ _ := by ext; simp [dotProduct,mul_add,sum_add_distrib]
  map_smul' t _ := by ext; simp [dotProduct,mul_add,mul_left_comm]

theorem alongEval_apply (v w : Pair) (x : Vec) :
    alongEval v (beam w x) = (v ⬝ᵥ w) • x := by
  ext i
  simp [alongEval,beam,dotProduct,add_mul,mul_assoc]

theorem unit_dir : ∀ i j, normal i ⬝ᵥ dir j = if i = j then 0 else 1 := by decide

variable {I : Type} [Fintype I] {g : Grid I} {q : Axis → I → F₂}

theorem lit_class {x : Cell} (hx : x ≠ 0) : ∀ d, x ∈ dyadRow d ↔ kind x = rowKind d := by
  simp [dyadRow,hx]

theorem ray_dir (d : Axis) {i : I} (hi : i ∈ inRow g d) :
    ∃ t, ray (cell (transposeGrid g) i) t = dir d := by
  obtain ⟨j,hj⟩ := is_row.mp (in_cells.mp hi : flipCell (cell g i) ∈ dyadRow d)
  obtain ⟨t,ht⟩ := ray_exists (tile_ne d j)
  exact ⟨t,by rw [show cell (transposeGrid g) i = tile d j from hj]; exact (tile_ray _ _ _).resolve_left ht⟩

theorem beam_row_width [DecidableEq I] (g : Grid I) (q : Axis → I → F₂) (d : Axis)
    (hc : ∀ i ∈ lit q, ∃ l, i ∈ inRow g l) :
    width (rows q) (inRow g d) + width (rows q) (inRow g d)ᶜ ≤
      finrank F₂ (beams (transposeGrid g) q univ) := by
  let D := beams (transposeGrid g) q univ
  let L := alongEval (normal d)
  have he : width (rows q) (inRow g d)ᶜ ≤ finrank F₂ (D.map L) := by
    apply width_by_columns
    intro i hi
    by_cases hj : i ∈ lit q
    · obtain ⟨l,hl⟩ := hc i hj
      have hn : d ≠ l := fun he => mem_compl.mp hi (he.symm ▸ hl)
      obtain ⟨t,ht⟩ := ray_dir l hl
      refine ⟨_,beam_mem _ _ (mem_univ i) t,?_⟩
      rw [ht,show L = alongEval _ from rfl,alongEval_apply,unit_dir,ite_eq_right hn,one_smul]
      rfl
    · change atPos q i ∈ D.map L
      rw [not_not.mp (mt lit_iff.mpr hj)]
      exact Submodule.zero_mem _
  let M := rows (fun i : inRow g d => atPos q i.val)
  have hm : M.map (beam (dir d)) ≤ D ⊓ LinearMap.ker L := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨t,ht⟩ := ray_dir d i.property
    constructor
    · rw [← ht]
      exact beam_mem _ _ (mem_univ i.val) _
    · apply LinearMap.mem_ker.mpr
      rw [show L = alongEval _ from rfl,alongEval_apply,unit_dir,ite_eq_left rfl,zero_smul]
  have hi : Function.Injective (beam (dir d) (A := Axis)) := by
    rw [injective_iff_map_eq_zero]
    exact fun _ hh => Classical.byContradiction fun hn => beam_ne (dir_ne d) hn hh
  have ha := map_dim M (beam (dir d))
  rw [LinearMap.ker_eq_bot.mpr hi,inf_bot_eq,finrank_bot,Nat.add_zero] at ha
  have hh : finrank F₂ M = width (rows q) (inRow g d) := span_at _ _
  have := map_dim D L
  have := Submodule.finrank_mono hm
  change _ ≤ finrank F₂ D
  omega

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

theorem row_distinct : ∀ i j, rowKind i = rowKind j → i = j := by decide

theorem row_kind {I : Type} [Fintype I] {g : Grid I} {d : Axis} {j} (hj : j ∈ inRow g d) :
    kind (cell (transposeGrid g) j) = rowKind d := (mem_filter.mp (in_cells.mp hj)).2.2

theorem row_unique {I : Type} [Fintype I] {g : Grid I} {d r : Axis} {j} (hj : j ∈ inRow g d)
    (hr : j ∈ inRow g r) : d = r := row_distinct _ _ ((row_kind hj).symm.trans (row_kind hr))

theorem lost_word {I : Type} [Fintype I] {C : Code F₂ I} {s : Finset I}
    (h : width C s < finrank F₂ C) : ∃ w ∈ C, w ≠ 0 ∧ ∀ i ∈ s, w i = 0 := by
  by_contra! hh
  exact h.ne (width_exact fun w hw hz => Classical.byContradiction fun hn => by
    obtain ⟨i,hi,he⟩ := hh _ hw hn
    exact he (hz i hi))

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
variable (hk : k = 2) (hf : FiveFlags q)
include h hk hf


theorem ArrayData.all_rows (i) (hi : i ∈ lit q) : ∃ d, i ∈ inRow g d := by
  obtain ⟨d,j,he⟩ := (classify_cell (h.active_cell hi)).resolve_left (h.passive_unit hk hf hi)
  exact ⟨d,in_cells.mpr (is_row.mpr ⟨j,he⟩)⟩

theorem ArrayData.row_word {d : Axis} (hd : width (rows q) (inRow g d)ᶜ < 2) :
    unitCount (sizes g b n) = 1 ∧ ∃ w ∈ rows q, w ≠ 0 ∧ support w ⊆ inRow g d ∧
      (support w).card = 5 := by
  obtain ⟨w,hw,hn,hz⟩ := lost_word (hd.trans_eq (h.extra.trans hk).symm)
  have he : support w ⊆ inRow g d := by
    intro i hi
    by_contra hh
    exact mem_support.mp hi (hz i (mem_compl.mpr hh))
  have := h.row_mass (r := d) hw (fun i hi => row_kind (he hi))
  have := h.unit_range.1
  have := hf w hw hn
  exact ⟨by omega,w,hw,hn,he,by omega⟩

theorem ArrayData.one_unit : unitCount (sizes g b n) = 1 := by
  by_contra hn
  have := h.unit_range.1
  have := h.at_most_two
  obtain ⟨d,_,hd⟩ := h.inactive (by omega)
  have hl (r) : width (rows q) (inRow g r) ≤ 1 := by
    have := beam_row_width g q r (h.all_rows hk hf)
    have := h.split_count
    have hh : 2 ≤ width (rows q) (inRow g r)ᶜ :=
      le_of_not_gt fun h' => hn (h.row_word hk hf h').1
    omega
  obtain ⟨r,t,he⟩ : ∃ r t : Axis, ∀ j, j = d ∨ j = r ∨ j = t :=
    (show ∀ d : Axis, ∃ r t : Axis, ∀ j, j = d ∨ j = r ∨ j = t by decide) d
  obtain ⟨w,hw,hw',hz⟩ := lost_word ((hl r).trans_lt (by rw [h.extra,hk]; decide))
  have hx : support w ⊆ inRow g t := by
    intro i hi
    have hi' := support_lit hw hi
    obtain ⟨a,ha⟩ := h.all_rows hk hf i hi'
    rcases he a with rfl|rfl|rfl
    · exact absurd hi' (disjoint_left.mp hd ha)
    · exact absurd (hz i ha) (mem_support.mp hi)
    · exact ha
  have := h.row_mass (r := t) hw (fun i hi => row_kind (hx hi))
  have := hf w hw hw'
  omega

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
include h

variable {z : Pair} (hz : z ≠ 0) (hs : SpecialAxis b q e (baseCode g b n) z)
include hz hs

theorem ArrayData.slot_lit {x : Cell} (hx : x ≠ 0) :
    (lit q ∩ slot g x).card ≤ sizes g b n x := by
  by_cases hm : marked g x
  · rw [h.mark_two hx hm,inter_comm]
    exact h.mark_lit hz hs hx hm
  have he : width (baseCode g b n) (slot g x) = 0 := by
    have hh : puncture (baseCode g b n) (slot g x) = ⊥ := by
      apply eq_bot_iff.mpr
      rintro _ ⟨w,hw,rfl⟩
      have hl : mask (slot g x) w ∈ baseCode g b n := by
        rw [slot,flip_patch]
        exact h.split _ _ hw
      have hn : mask (slot g x) w = 0 := by
        by_contra hn
        exact hm ((h.local_iff hx).mp ⟨_,hl,hn,fun j hj => by
          by_contra he
          exact mem_support.mp hj (by simp only [mask,ite_eq_right he])⟩)
      rw [Submodule.mem_bot]
      funext i
      change w i.val = 0
      simpa only [mask,ite_eq_left i.property,Pi.zero_apply] using congrFun hn i.val
    rw [width,hh,finrank_bot]
  change _ ≤ (slot g x).card - width (baseCode g b n) (slot g x)
  rw [he,Nat.sub_zero]
  exact card_le_card inter_subset_right

theorem ArrayData.lit_mass (d : Axis) :
    (lit q ∩ inRow g d).card ≤ rowCount (sizes g b n) d := by
  have hh : lit q ∩ inRow g d ⊆ cells (transposeGrid g) (dyadRow d) := inter_subset_right
  rw [sub_count hh]
  apply sum_le_sum
  intro x hx
  refine le_trans (card_le_card ?_) (h.slot_lit hz hs (mem_filter.mp hx).2.1)
  intro i hi
  exact mem_inter.mpr ⟨(mem_inter.mp (mem_filter.mp hi).1).1,in_patch.mpr (mem_filter.mp hi).2⟩

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
variable (hk : k = 2) (hf : FiveFlags q)
include h hk hf
variable {z : Pair} (hz : z ≠ 0) (hsa : SpecialAxis b q e (baseCode g b n) z)
include hz hsa


theorem ArrayData.active_row {i} (hi : i ∈ lit q) {d : Axis} (hd : i ∈ inRow g d) :
    ∃ w ∈ rows q, support w = lit q ∩ inRow g d ∧ (support w).card = 5 ∧
      ∀ j ∈ support w, atPos q j = atPos q i := by
  have ha := beam_row_width g q d (h.all_rows hk hf)
  have := h.one_unit hk hf
  have hb := h.split_count
  have hp : 0 < width (rows q) (inRow g d) := by
    obtain ⟨l,hl⟩ := (mem_filter.mp hi).2
    by_contra! h0
    have hm : restrict F₂ (inRow g d) (q l) ∈ puncture (rows q) (inRow g d) :=
      ⟨_,row_mem q l,rfl⟩
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h0),Submodule.mem_bot] at hm
    exact hl (congrFun hm ⟨i,hd⟩)
  obtain ⟨_,w,hw,hn,hs,hc⟩ := h.row_word hk hf (d := d) (by omega)
  have hh : width (rows q) (inRow g d) ≤ 1 := by
    by_contra! hh
    have he := Submodule.finrank_eq_zero.mp
      (show width (rows q) (inRow g d)ᶜ = 0 by omega)
    have hm : lit q ⊆ inRow g d := by
      intro j hj
      by_contra hj'
      obtain ⟨l,hl⟩ := (mem_filter.mp hj).2
      have hv : restrict F₂ (inRow g d)ᶜ (q l) ∈ puncture (rows q) (inRow g d)ᶜ :=
        ⟨_,row_mem q l,rfl⟩
      rw [he,Submodule.mem_bot] at hv
      exact hl (congrFun hv ⟨j,mem_compl.mpr hj'⟩)
    have := width_exact (C := rows q) (s := inRow g d) (fun z hz h0 => by
      by_contra hn
      obtain ⟨l,hl⟩ := Function.ne_iff.mp hn
      exact hl (h0 l (hm (support_lit hz (mem_support.mpr hl)))))
    rw [h.extra,hk] at this
    have hl := h.lit_mass hz hsa d
    rw [inter_eq_left.mpr hm] at hl
    have := h.sizes_valid.row d
    have := h.many
    omega
  have hm (j) (hj : j ∈ lit q) (hr : j ∈ inRow g d) :
      ∃ v ∈ puncture (rows q) (inRow g d), v ⟨j,hr⟩ ≠ 0 := by
    obtain ⟨l,hl⟩ := (mem_filter.mp hj).2
    exact ⟨_,⟨_,row_mem q l,rfl⟩,hl⟩
  refine ⟨w,hw,Subset.antisymm (subset_inter (support_lit hw) hs) ?_,hc,?_⟩
  · intro j hj
    obtain ⟨l,hl⟩ := Function.ne_iff.mp hn
    have hl : l ∈ support w := mem_support.mpr hl
    have hv : w j = w l := constant_entry hh (hm _ (mem_inter.mp hj).1 (mem_inter.mp hj).2)
      (hm l (support_lit hw hl) (hs hl)) ⟨_,hw,rfl⟩
    exact mem_support.mpr (hv.trans_ne (mem_support.mp hl))
  · intro j hj
    exact funext fun l => constant_entry hh (hm j (support_lit hw hj) (hs hj)) (hm i hi hd)
      ⟨_,row_mem q l,rfl⟩

end Lemmata.MatmulRank23.Binary.Code
