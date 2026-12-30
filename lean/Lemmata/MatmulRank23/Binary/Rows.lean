module

public import Lemmata.MatmulRank23.Binary.SeparationRows

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

theorem apply_simple_right (a : Label) (i j : Axis) (r : Fin 2) :
    applyLabel (tile i j r) a = dir i r • applyLabel (dir j) a := by
  ext l
  simp [applyLabel,tile,mul_add,mul_assoc]

theorem eval_tile (i j : Axis) (v : Pair) (a b : Label) :
    evalCell (tile i j) v a b =
      (applyLabel v a ⬝ᵥ applyLabel (dir j) b) • dir i := by
  ext r
  change _ ⬝ᵥ applyLabel (tile _ _ _) b = _
  rw [apply_simple_right, dotProduct_smul]
  exact mul_comm _ _

theorem scalar_dir {i : Axis} {x y : F₂} (he : x • dir i = y • dir i) : x = y := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (dir_ne i)
  exact mul_right_cancel₀ hj (congrFun he j)

theorem apply_add (v w : Pair) (B : Label) :
    applyLabel (v+w) B = applyLabel v B + applyLabel w B := by
  ext; simp [applyLabel,add_mul]; ring

theorem apply_label_add (v : Pair) (A B : Label) :
    applyLabel v (A+B) = applyLabel v A + applyLabel v B := by
  ext; simp [applyLabel,mul_add]; ring

def pull (B : Label) (v : Vec) : Pair := fun i => v ⬝ᵥ B i

theorem apply_pair (B : Label) (v : Vec) (z : Pair) :
    v ⬝ᵥ applyLabel z B = z ⬝ᵥ pull B v := by
  simp [applyLabel,pull,dotProduct,Finset.mul_sum,mul_add,sum_add_distrib,mul_left_comm]

theorem eval_pull (x : Cell) (v : Pair) (a b : Label) (r) :
    evalCell x v a b r = x r ⬝ᵥ pull b (applyLabel v a) := apply_pair _ _ _

theorem nonsingular : ∀ x : Cell, kind x = .unit → ∀ v : Pair, (∀ r, x r ⬝ᵥ v = 0) → v = 0 := by
  decide

theorem eval_unit_zero {x : Cell} (hu : x ∈ invertibles) {v : Pair} {a b : Label}
    (he : evalCell x v a b = 0) (z : Pair) :
    applyLabel v a ⬝ᵥ applyLabel z b = 0 := by
  rw [apply_pair]
  have hh : pull b (applyLabel v a) = 0 := nonsingular x (in_invertibles.mp hu) _
    (fun r => (eval_pull x v a b r).symm.trans (congrFun he r))
  rw [hh,dotProduct_zero]

structure Paired (x : Cell) (U B : Label) : Prop where
  unit : x ∈ invertibles
  dual : ∀ v, evalCell x v U B = v

theorem Paired.nonzero {x : Cell} {U B : Label} (h : Paired x U B) {v : Pair} (hv : v ≠ 0) :
    applyLabel v U ≠ 0 := by
  intro hn
  apply hv
  rw [← h.dual v]
  funext i
  simp [evalCell,hn]

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

def annih (v : Vec) : Code F₂ Axis := perp (Submodule.span F₂ {v})

theorem annih_iff {v w : Vec} : w ∈ annih v ↔ v ⬝ᵥ w = 0 := by
  constructor
  · intro h
    exact h _ (Submodule.subset_span (by simp))
  · intro h
    change Submodule.span F₂ {v} ≤ LinearMap.ker ((dotProductBilin F₂ F₂).flip w)
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h)

theorem annih_dim {v : Vec} (hv : v ≠ 0) : finrank F₂ (annih v) = 2 := by
  have hh := perp_dim (Submodule.span F₂ {v})
  rw [finrank_span_singleton hv,show Fintype.card Axis = 3 by rfl] at hh
  unfold annih
  exact Nat.add_right_cancel (show _ + 1 = 2 + 1 from hh)

theorem annih_eq {v w : Vec} (h : ∀ c ∈ annih v, w ⬝ᵥ c = 0) :
    w = 0 ∨ w = v := by
  have hh : w ∈ perp (annih v) := fun c hc => (dotProduct_comm _ _).trans (h c hc)
  rw [annih,perp_perp,Submodule.mem_span_singleton] at hh
  obtain ⟨t,rfl⟩ := hh
  rcases bits t with he|he <;> simp [he]



end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

def extraMap : (Wide → F₂) →ₗ[F₂] Vec where
  toFun c j := c (.inr j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def labelMap : (Wide → F₂) →ₗ[F₂] Label where
  toFun c i j := c (.inl (i,j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def applyMap (v : Pair) : (Wide → F₂) →ₗ[F₂] Vec where
  toFun c := applyLabel v (labelMap c)
  map_add' _ _ := apply_label_add _ _ _
  map_smul' t _ := by rcases bits t with h|h <;> (ext; simp [h,applyLabel])

theorem pad_exact {c : Wide → F₂} (hc : extraMap c = 0) : padLabel (labelMap c) = c := by
  ext (⟨i,j⟩|j)
  · rfl
  · exact (congrFun hc j).symm

theorem pad_apply (B : Label) : labelMap (padLabel B) = B := rfl

def physSpace (V : Code F₂ Wide) := V ⊓ LinearMap.ker extraMap

theorem labels_dim (V : Code F₂ Wide) :
    finrank F₂ ((physSpace V).map labelMap) = finrank F₂ (physSpace V) := by
  have he : physSpace V ⊓ LinearMap.ker labelMap = ⊥ := by
    apply eq_bot_iff.mpr
    intro w hw
    rw [Submodule.mem_bot,← pad_exact hw.1.2,show labelMap w = 0 from hw.2]
    ext (⟨i,j⟩|j) <;> rfl
  have hh := map_dim (physSpace V) labelMap
  rwa [he,finrank_bot,Nat.add_zero] at hh

theorem all_killing {v : Vec} (hv : v ≠ 0) {V : Code F₂ Wide}
    (hd : 4 ≤ finrank F₂ (physSpace V))
    (h : ∀ c ∈ physSpace V, ∀ z, v ⬝ᵥ applyLabel z (labelMap c) = 0)
    {C : Label} (hc : ∀ i, v ⬝ᵥ C i = 0) : padLabel C ∈ V := by
  have he : (physSpace V).map labelMap = copies (Fin 2) (annih v) := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨c,hc,rfl⟩
      apply mem_copies.mpr
      intro i
      rw [annih_iff]
      simpa [applyLabel,dotProduct,Pi.single_apply,Fin.sum_univ_two] using h c hc (Pi.single i 1)
    · rw [labels_dim,copies_dim,annih_dim hv,Fintype.card_fin]; exact hd
  have hm : C ∈ (physSpace V).map labelMap := he.symm ▸
    (show C ∈ copies (Fin 2) (annih v) from mem_copies.mpr fun i => annih_iff.mpr (hc i))
  obtain ⟨c,hc',rfl⟩ := hm
  rw [pad_exact hc'.2]
  exact hc'.1

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] {g : Grid I} {b : PlaneRows F₂ I} {q : Axis → I → F₂}

def rowSpace (g : Grid I) (b : PlaneRows F₂ I) (q : Axis → I → F₂) (d : Axis) :=
  rows (fun i : inRow g d => atPos (inputs b q) i.val)

theorem row_phys (g : Grid I) (b : PlaneRows F₂ I) (q : Axis → I → F₂) (d : Axis) :
    width (rows q) (inRow g d) + finrank F₂ (physSpace (rowSpace g b q d)) =
      finrank F₂ (rowSpace g b q d) := by
  have he : (rowSpace g b q d).map extraMap = rows (fun i : inRow g d => atPos q i.val) := by
    rw [rowSpace,rows,Submodule.map_span,← Set.range_comp]
    rfl
  have hh := map_dim (rowSpace g b q d) extraMap
  rw [he,span_at] at hh
  exact hh

theorem row_in_beams {d : Axis} {c : Wide → F₂} (hc : c ∈ rowSpace g b q d) :
    beam (dir d) c ∈ beams (transposeGrid g) (inputs b q) (inRow g d) := by
  suffices hh : rowSpace g b q d ≤ (beams (transposeGrid g) (inputs b q) (inRow g d)).comap
      (beam (dir d)) from hh hc
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨t,ht⟩ := ray_dir d i.property
  rw [← ht]
  exact beam_mem _ _ i.property t

theorem beams_in_row (d : Axis) :
    beams (transposeGrid g) (inputs b q) (inRow g d) ≤ (rowSpace g b q d).map (beam (dir d)) := by
  apply beams_le
  intro i hi t
  obtain ⟨j,hj⟩ := is_row.mp (in_cells.mp hi : flipCell (cell g i) ∈ dyadRow d)
  rw [show cell (transposeGrid g) i = tile d j from hj]
  rcases tile_ray d j t with hh|hh
  · rw [hh,beam_zero]; exact Submodule.zero_mem _
  · rw [hh]
    exact ⟨_,row_mem _ (⟨i,hi⟩ : inRow g d),rfl⟩

theorem second_le_row (g : Grid I) (b : PlaneRows F₂ I) (q : Axis → I → F₂) (d j : Axis) :
    secondSpace g b q (tile d j) ≤ rowSpace g b q d := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have hi : i.val ∈ inRow g d := in_cells.mpr (is_row.mpr ⟨j,in_patch.mp i.property⟩)
  exact row_mem _ (⟨i,hi⟩ : inRow g d)

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
    {x : Cell} (hx : x ≠ 0) (he : 12 + finrank F₂ (beams (transposeGrid g) q univ) =
      11 + k + unitCount (sizes g b n))
include h he

theorem ArrayData.row_dim (d : Axis) :
    finrank F₂ (rowSpace g b q d) = rowCount (sizes g b n) d := by
  let s := univ.erase (0 : Cell)
  let r := dyadRow d
  let t := s \ r
  let m := sizes g b n
  let G := transposeGrid g
  let M := inputs b q
  have hs : r ⊆ s := fun i hi => mem_erase.mpr ⟨(mem_filter.mp hi).2.1,mem_univ _⟩
  have hh : finrank F₂ (beams G M (cells G s)) = ∑ x ∈ s, bill m x := by
    rw [beam_erase,bill_sum,h.sizes_valid.size,h.split_dim,he]
  have hr : ∑ x ∈ r, bill m x = rowCount m d := by
    apply sum_congr rfl
    intro x hx
    have hu : kind x ≠ .unit := by
      rw [(mem_filter.mp hx).2.2]
      exact (show ∀ i, rowKind i ≠ .unit by decide) d
    simp [bill,hu]
  have hu : cells G s = inRow g d ∪ cells G t := by
    ext i
    rw [in_cells,mem_union,inRow,in_cells,in_cells,mem_sdiff]
    exact ⟨fun h => or_iff_not_imp_left.mpr fun hn => ⟨h,hn⟩,
      fun h => h.elim (@hs _) And.left⟩
  have hb : finrank F₂ (beams G M (inRow g d)) ≤ finrank F₂ (rowSpace g b q d) :=
    (Submodule.finrank_mono (beams_in_row d)).trans (Submodule.finrank_map_le _ _)
  have hc : finrank F₂ (beams G M (cells G t)) ≤ ∑ x ∈ t, bill m x :=
    h.upper t (fun h => notMem_erase _ _ (mem_sdiff.mp h).1)
  have hd : rowCount m d + ∑ x ∈ t, bill m x = ∑ x ∈ s, bill m x := by
    rw [← hr,add_comm]
    exact sum_sdiff hs
  rw [hu,beams_union] at hh
  have ht := sup_bound (beams G M (inRow g d)) (beams G M (cells G t))
  refine le_antisymm ?_ (show rowCount m d ≤ _ by omega)
  rw [rowSpace,span_at]
  exact h.input_bound _

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I]

structure UnitPair (g : Grid I) (b : PlaneRows F₂ I) (n : A → I → F₂) (q : Axis → I → F₂)
    (u : ShortIndex → A) (R : Cell) (U B : Label) : Prop extends Paired R U B where
  chosen : ∃ l, U = firstAt g n u R (inputs b q l)
  opposite : ∀ i j l v, applyLabel v (firstAt g n u (tile i j) (inputs b q l)) ⬝ᵥ
    applyLabel (dir j) B = 0

theorem unit_ne {R : Cell} (hr : R ∈ invertibles) : R ≠ 0 := by
  intro he; simp [he,kind] at hr

theorem unit_tile_ne {R : Cell} (hr : R ∈ invertibles) (i j : Axis) : R ≠ tile i j :=
  fun he => tile_not_unit i j (he ▸ in_invertibles.mp hr)

variable [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
    {x : Cell} (hx : x ≠ 0) (he : 12 + finrank F₂ (beams (transposeGrid g) q univ) =
      11 + k + unitCount (sizes g b n))
include h he

theorem ArrayData.physical_unit {R : Cell} (hr : R ∈ invertibles) {B : Label}
    (hb : padLabel B ∈ secondSpace g b q R) {l} (hl : padLabel B l = 1) :
    UnitPair g b n q u R (firstAt g n u R (inputs b q l)) B := by
  refine ⟨⟨hr,fun v => ?_⟩,⟨l,rfl⟩,?_⟩
  · rw [h.physical_rule (unit_ne hr) he (unit_ne hr) (unit_beam hr hb v),
        ite_eq_left rfl,hl,one_smul]
  intro i j m v
  have hh := h.physical_rule (tile_ne i j) he (unit_ne hr) (unit_beam hr hb v) m
  rw [eval_tile,ite_eq_right (Ne.symm (unit_tile_ne hr i j)),← zero_smul F₂ (dir i)] at hh
  exact scalar_dir hh

theorem ArrayData.away_row {R : Cell} {U B : Label} (hr : UnitPair g b n q u R U B)
    {d : Axis} {C : Label} (hc : padLabel C ∈ rowSpace g b q d) (v : Pair) :
    applyLabel (dir d) U ⬝ᵥ applyLabel v C = 0 := by
  have hl : inRow g d ⊆ rest g R := by
    intro i hi
    obtain ⟨j,hj⟩ := is_row.mp (in_cells.mp hi : flipCell (cell g i) ∈ dyadRow d)
    apply in_cells.mpr
    rw [show cell (transposeGrid g) i = tile d j from hj]
    exact mem_erase.mpr ⟨Ne.symm (unit_tile_ne hr.unit _ _),mem_erase.mpr ⟨tile_ne _ _,mem_univ _⟩⟩
  have ha := beams_mono _ _ hl (row_in_beams hc)
  rw [← physical_test] at ha
  have hh := h.unique_part (unit_ne hr.unit) he (Submodule.zero_mem _) ha (zero_add _)
  obtain ⟨l,rfl⟩ := hr.chosen
  apply eval_unit_zero hr.unit _ v
  exact funext fun i => (part_at R _ _ i l).symm.trans (congrFun hh (i,l))

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

theorem apply_simple_surj {v : Pair} (hv : v ≠ 0) : ∃ z, v ⬝ᵥ z = 1 := by revert hv v; decide

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
    {x : Cell} (hx : x ≠ 0) (he : 12 + finrank F₂ (beams (transposeGrid g) q univ) =
      11 + k + unitCount (sizes g b n))
variable {R : Cell} {U B : Label} (hr : UnitPair g b n q u R U B)
include h he hr

theorem ArrayData.all_row {d : Axis} (hd : 4 ≤ finrank F₂ (physSpace (rowSpace g b q d)))
    {C : Label} (hc : ∀ i, applyLabel (dir d) U ⬝ᵥ C i = 0) :
    padLabel C ∈ rowSpace g b q d := by
  apply all_killing (hr.nonzero (dir_ne d)) hd _ hc
  intro c hc z
  exact h.away_row he hr (by rw [pad_exact hc.2]; exact hc.1) z

omit hr in
theorem ArrayData.remote_row {i j d : Axis} (hi : i ≠ d)
    {C : Label} (hc : padLabel C ∈ rowSpace g b q d) (l : Wide) :
    applyLabel (dir d) (firstAt g n u (tile i j) (inputs b q l)) ⬝ᵥ
      applyLabel (dir j) C = 0 := by
  have hl : inRow g d ⊆ rest g (tile i j) := by
    intro a ha
    obtain ⟨t,ht⟩ := is_row.mp (in_cells.mp ha : flipCell (cell g a) ∈ dyadRow d)
    apply in_cells.mpr
    rw [show cell (transposeGrid g) a = tile d t from ht]
    exact mem_erase.mpr ⟨fun h => hi ((tile_distinct _ _ _ _).mp h).1.symm,
      mem_erase.mpr ⟨tile_ne _ _,mem_univ _⟩⟩
  have ha := beams_mono _ _ hl (row_in_beams hc)
  rw [← physical_test] at ha
  have hh := h.unique_part (tile_ne i j) he (Submodule.zero_mem _) ha (zero_add _)
  have hz : evalCell (tile i j) (dir d) (firstAt g n u (tile i j) (inputs b q l)) C = 0 :=
    funext fun r => (part_at _ _ _ r l).symm.trans (congrFun hh (r,l))
  rw [eval_tile,← zero_smul F₂ (dir i)] at hz
  exact scalar_dir hz

theorem ArrayData.rule_R {d : Axis} (hd : 4 ≤ finrank F₂ (physSpace (rowSpace g b q d)))
    {i : Axis} (hi : i ≠ d) (j : Axis) (l : Wide) :
    let v := applyLabel (dir d) (firstAt g n u (tile i j) (inputs b q l))
    v = 0 ∨ v = applyLabel (dir d) U := by
  apply annih_eq
  intro c hc
  obtain ⟨z,hz⟩ := apply_simple_surj (dir_ne j)
  have ha : padLabel (simpleLabel z c) ∈ rowSpace g b q d := by
    apply h.all_row he hr hd
    intro i
    change _ ⬝ᵥ (z i • c) = 0
    rw [dotProduct_smul,annih_iff.mp hc,smul_zero]
  have hh := h.remote_row he (j := j) hi ha l
  rwa [simple_apply,hz,one_smul] at hh

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I]

def produce (g : Grid I) (b : PlaneRows F₂ I) (n : A → I → F₂) (q : Axis → I → F₂)
    (u : ShortIndex → A) (x : Cell) (v : Pair) : Vec →ₗ[F₂] (Wide → F₂) where
  toFun f l := applyLabel v (firstAt g n u x (inputs b q l)) ⬝ᵥ f
  map_add' _ _ := funext fun _ => dotProduct_add _ _ _
  map_smul' _ _ := funext fun _ => dotProduct_smul _ _ _

variable [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
    {x : Cell} (hx : x ≠ 0) (he : 12 + finrank F₂ (beams (transposeGrid g) q univ) =
      11 + k + unitCount (sizes g b n))
variable {R : Cell} {U B : Label} (hr : UnitPair g b n q u R U B)
include h he hr

omit hr in
theorem ArrayData.adjusted {i j : Axis} {c : Wide → F₂} (hc : c ∈ secondSpace g b q (tile i j))
    {C : Label} (ha : beam (dir i) (padLabel C - c) ∈
      beams (transposeGrid g) (inputs b q) (rest g (tile i j))) :
    produce g b n q u (tile i j) (dir i) (applyLabel (dir j) C) = c := by
  have hh : beam (dir i) c + beam (dir i) (padLabel C - c) = physical (testBeam (dir i) C) := by
    rw [physical_test,map_sub,add_sub_cancel]
  have hu := h.unique_part (tile_ne i j) he (dyad_beam hc) ha hh
  funext l
  have hl : evalCell (tile i j) (dir i) (firstAt g n u (tile i j) (inputs b q l)) C =
      c l • dir i := by
    funext r
    rw [← part_at,hu]
    exact mul_comm _ _
  rw [eval_tile] at hl
  exact scalar_dir hl

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

def diagonal (R : Cell) (d : Axis) := mix R (normal d)

theorem mixed_dot (x : Cell) (v w : Pair) : mix x v ⬝ᵥ w = v ⬝ᵥ (fun r => x r ⬝ᵥ w) := by
  simp [mix,dotProduct,add_mul,mul_add]; ring

theorem normal_unique : ∀ v w z : Pair, v ≠ 0 → w ≠ 0 → z ≠ 0 →
    v ⬝ᵥ z = 0 → w ⬝ᵥ z = 0 → v = w := by
  intro v w z hv hw hz
  obtain ⟨i,rfl⟩ := dirs _ hv
  obtain ⟨j,rfl⟩ := dirs _ hw
  obtain ⟨l,rfl⟩ := dirs _ hz
  exact (show ∀ i j l, dir i ⬝ᵥ dir l = 0 → dir j ⬝ᵥ dir l = 0 → dir i = dir j by decide) i j l

theorem diagonal_inj {R : Cell} (hr : R ∈ invertibles) {i j : Axis}
    (h : diagonal R i = diagonal R j) : i = j := by
  rw [in_invertibles] at hr
  revert h hr i j R
  decide

theorem Paired.on_diagonal {R : Cell} {U B : Label} (hr : Paired R U B)
    (d j : Axis) :
    applyLabel (dir d) U ⬝ᵥ applyLabel (dir j) B = 0 ↔ diagonal R d = dir j := by
  let w := pull B (applyLabel (dir d) U)
  have he : (fun r => R r ⬝ᵥ w) = dir d :=
    (funext fun r => (eval_pull R _ U B r).symm).trans (hr.dual _)
  have hz : w ≠ 0 := by
    intro hh
    apply dir_ne d
    rw [← he,hh]; ext; simp
  have hh : diagonal R d ⬝ᵥ w = 0 := by
    rw [diagonal,mixed_dot,he,unit_dir,ite_eq_left rfl]
  rw [apply_pair]
  exact ⟨fun h => normal_unique _ _ _ (mix_unit _ (in_invertibles.mp hr.unit) d) (dir_ne j)
    hz hh h,fun h => h ▸ hh⟩

theorem ArrayCounts.off_diag {m : Cell → ℕ} {k} (h : ArrayCounts m k)
    {R : Cell} (hr : R ∈ invertibles) (hn : 0 < m R)
    {i j : Axis} (hd : m (tile i j) = 2) : diagonal R i ≠ dir j := by
  intro he
  have hu : R ∈ through i j := through_iff.mpr (Or.inr ⟨in_invertibles.mp hr,he⟩)
  have ht : tile i j ∈ through i j := through_iff.mpr (Or.inl rfl)
  have hh : ({R,tile i j} : Finset Cell) ⊆ through i j := insert_subset hu (singleton_subset_iff.mpr ht)
  have hl := (sum_le_sum_of_subset hh (f := m)).trans (h.local_bound i j)
  rw [sum_pair (unit_tile_ne hr i j)] at hl
  omega

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

def adjustable {I : Type} [Fintype I] (g : Grid I) (b : PlaneRows F₂ I) (q : Axis → I → F₂)
    (i j : Axis) := ∀ c ∈ secondSpace g b q (tile i j), ∃ C : Label,
      beam (dir i) (padLabel C - c) ∈ beams (transposeGrid g) (inputs b q) (rest g (tile i j))

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
    {x : Cell} (hx : x ≠ 0) (he : 12 + finrank F₂ (beams (transposeGrid g) q univ) =
      11 + k + unitCount (sizes g b n))
variable {R : Cell} {U B : Label} (hr : UnitPair g b n q u R U B)
include h he hr
variable {i j : Axis} (hd : sizes g b n (tile i j) = 2) (ha : adjustable g b q i j)
    (hn : 0 < sizes g b n R)
include hd ha hn

theorem ArrayData.double_kernel {v : Vec} (hv : applyLabel (dir i) U ⬝ᵥ v = 0)
    (hk : produce g b n q u (tile i j) (dir i) v = 0) : v = 0 := by
  let L := produce g b n q u (tile i j) (dir i)
  let V := annih (applyLabel (dir i) U)
  have hed : finrank F₂ V = 2 := annih_dim (hr.nonzero (dir_ne _))
  have hl : secondSpace g b q (tile i j) ≤ V.map L := by
    intro c hc
    obtain ⟨C,hC⟩ := ha c hc
    let y := applyLabel (dir j) C
    let z := applyLabel (dir j) B
    have hz : L z = 0 := funext fun l => hr.opposite i j l (dir i)
    have hy : L y = c := h.adjusted he hc hC
    by_cases hw : applyLabel (dir i) U ⬝ᵥ y = 0
    · exact ⟨y,annih_iff.mpr hw,hy⟩
    have h1 : applyLabel (dir i) U ⬝ᵥ z ≠ 0 :=
      mt (hr.toPaired.on_diagonal i j).mp (h.sizes_valid.off_diag hr.unit hn hd)
    exact ⟨y+z,annih_iff.mpr (by rw [dotProduct_add,(bits _).resolve_left hw,
        (bits _).resolve_left h1,CharTwo.add_self_eq_zero]),by rw [map_add,hy,hz,add_zero]⟩
  have hh := Submodule.finrank_mono hl
  rw [h.slot_size (tile_ne _ _),hd] at hh
  have hm := map_dim V L
  rw [hed] at hm
  have hz := Submodule.finrank_eq_zero.mp
    ((show ∀ x y : ℕ, 2 ≤ x → x + y = 2 → y = 0 by omega) _ _ hh hm)
  have hv' : v ∈ V ⊓ LinearMap.ker L := ⟨annih_iff.mpr hv,hk⟩
  rwa [hz,Submodule.mem_bot] at hv'

theorem ArrayData.double_rule {t : Axis} (ht : t ≠ j) {C : Label}
    (hc : padLabel C ∈ secondSpace g b q (tile i t)) : applyLabel (dir j) C = 0 := by
  apply h.double_kernel he hr hd ha hn
  · exact h.away_row he hr (second_le_row _ _ _ _ _ hc) _
  funext l
  have hh := h.physical_rule (tile_ne i j) he (tile_ne i t) (dyad_beam hc) l
  rw [eval_tile,ite_eq_right (fun he => ht ((tile_distinct _ _ _ _).mp he).2.symm),
    ← zero_smul F₂ (dir i)] at hh
  exact scalar_dir hh

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

theorem dir_inj : ∀ i j, dir i = dir j → i = j := by decide

theorem dyad_row_iff {x : Cell} {d : Axis} : x ∈ dyadRow d ↔ ∃ j, x = tile d j := by
  exact is_row (x := flipCell x)

theorem row_tiles (m : Cell → ℕ) (d : Axis) :
    rowCount m d = ∑ j : Axis, m (tile d j) := by
  symm
  apply sum_bij (fun j _ => tile d j)
  · exact fun j _ => dyad_row_iff.mpr ⟨j,rfl⟩
  · exact fun i _ j _ he => ((tile_distinct _ _ _ _).mp he).2
  · intro x hx
    obtain ⟨j,rfl⟩ := dyad_row_iff.mp hx
    exact ⟨j,mem_univ _,rfl⟩
  · intros; rfl

theorem row_total (m : Cell → ℕ) :
    ∑ d, rowCount m d + unitCount m = ∑ x ∈ univ.erase 0, m x := by
  have he (d : Axis) : rowCount m d + unitCount m = ∑ j, ∑ x ∈ through d j, m x := by
    rw [sum_through,rowCount,unitCount,invertibles,sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    have hn : rowKind d ≠ .unit := (show ∀ j, rowKind j ≠ .unit by decide) d
    rw [multiplicity_eq]
    by_cases hx : x = 0
    · simp [hx,kind]
    by_cases hu : kind x = .unit
    · simp [hx,hu,Ne.symm hn]
    by_cases hi : kind x = rowKind d <;> simp [hx,hu,hi,hn]
  have hh := total_through m
  simp_rw [← he] at hh
  rw [sum_add_distrib,sum_const,card_univ,show Fintype.card Axis = 3 by rfl,smul_eq_mul] at hh
  unfold unitCount at *
  omega

theorem unit_exists {m : Cell → ℕ} (h : 0 < unitCount m) :
    ∃ R ∈ invertibles, 0 < m R := by
  by_contra! hh
  exact h.ne (sum_eq_zero (fun x hx => Nat.eq_zero_of_le_zero (hh x hx))).symm

theorem axis_sum (m : Axis → ℕ) {i j k} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ t, m t = m i + m j + m k := by
  have he : (univ : Finset Axis) = {k,j,i} := by
    ext x; simp
    exact (show ∀ i j k x : Axis, i ≠ j → i ≠ k → j ≠ k → x = k ∨ x = j ∨ x = i by decide)
      i j k x hij hik hjk
  rw [he,sum_insert (by simp [Ne.symm hik,Ne.symm hjk]),sum_pair (Ne.symm hij)]
  omega

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

theorem third {i j : Axis} (h : i ≠ j) : ∃ t, i ≠ t ∧ j ≠ t := by revert h i j; decide

theorem unit_single {m : Cell → ℕ} (hm : unitCount m = 1) {R : Cell} (hr : R ∈ invertibles)
    (hn : 0 < m R) : m R = 1 ∧ ∀ x ∈ invertibles, x ≠ R → m x = 0 := by
  have hh : m R ≤ unitCount m := single_le_sum (fun _ _ => Nat.zero_le _) hr
  refine ⟨by omega,?_⟩
  intro x hx hne
  have he : ({x,R} : Finset Cell) ⊆ invertibles := insert_subset hx (singleton_subset_iff.mpr hr)
  have := sum_le_sum_of_subset he (f := m)
  rw [sum_pair hne] at this
  unfold unitCount at *
  omega

variable {m : Cell → ℕ} {k} (h : ArrayCounts m k)
    {R : Cell} (hr : R ∈ invertibles) (hn : 0 < m R) {d : Axis} (hd : rowCount m d = 5)
include h hr hn hd

theorem ArrayCounts.full_tile (j : Axis) : m (tile d j) =
    if diagonal R d = dir j then 1 else 2 := by
  obtain ⟨s,hs⟩ := dirs _ (mix_unit _ (in_invertibles.mp hr) d)
  have he : diagonal R d = dir s := hs.symm
  have hl : m (tile d s) ≠ 2 := fun hh => h.off_diag hr hn hh he
  rw [row_tiles] at hd
  have hb (t) := h.two (tile_ne d t)
  have hp (t) (ht : s ≠ t) : m (tile d s) = 1 ∧ m (tile d t) = 2 := by
    obtain ⟨r,h1,h2⟩ := third ht
    rw [axis_sum _ ht h1 h2] at hd
    have := hb s
    have := hb t
    have := hb r
    omega
  by_cases hj : s = j
  · subst j
    obtain ⟨t,ht⟩ : ∃ t, s ≠ t := (show ∀ s : Axis, ∃ t, s ≠ t by decide) s
    rw [ite_eq_left he]
    exact (hp t ht).1
  · rw [he,ite_eq_right (mt (dir_inj _ _) hj)]
    exact (hp j hj).2

theorem ArrayCounts.other_double {j : Axis} (hj : m (tile d j) = 2) :
    ∃ t, t ≠ j ∧ m (tile d t) = 2 := by
  obtain ⟨s,hs⟩ := dirs _ (mix_unit _ (in_invertibles.mp hr) d)
  have he : diagonal R d = dir s := hs.symm
  have hne : s ≠ j := by intro hh; subst s; exact h.off_diag hr hn hj he
  obtain ⟨t,h1,h2⟩ := third hne
  exact ⟨t,Ne.symm h2,by rw [h.full_tile hr hn hd,he,ite_eq_right (mt (dir_inj _ _) h1)]⟩

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

def saturatedRow {I : Type} [Fintype I] [DecidableEq I] (g : Grid I) (q : Axis → I → F₂)
    (d : Axis) := ∃ w ∈ rows q, support w = lit q ∩ inRow g d ∧ (support w).card = 5 ∧
      ∀ i ∈ support w, ∀ j ∈ support w, atPos q i = atPos q j

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
variable (hk : k = 2) (hf : FiveFlags q)
include h hk hf

variable {z : Pair} (hz : z ≠ 0) (hs : SpecialAxis b q e (baseCode g b n) z)
include hz hs

theorem ArrayData.two_rows :
    ∃ i j, i ≠ j ∧ saturatedRow g q i ∧ saturatedRow g q j ∧ lit q ⊆ inRow g i ∪ inRow g j := by
  obtain ⟨a,ha⟩ := h.lit_nonempty
  obtain ⟨i,hi⟩ := h.all_rows hk hf a ha
  obtain ⟨w,hw,he,hc,hw'⟩ := h.active_row hk hf hz hs ha hi
  obtain ⟨c,hc',hn⟩ : ∃ c ∈ lit q, c ∉ inRow g i := by
    by_contra! h'
    rw [inter_eq_left.mpr (show lit q ⊆ inRow g i from fun _ hi => h' _ hi)] at he
    have := h.many
    rw [he] at hc
    omega
  obtain ⟨j,hj⟩ := h.all_rows hk hf c hc'
  have hij : i ≠ j := by intro hh; subst j; contradiction
  obtain ⟨v,hv,he',hc'',hv'⟩ := h.active_row hk hf hz hs hc' hj
  refine ⟨i,j,hij,⟨w,hw,he,hc,fun a ha b hb => (hw' a ha).trans (hw' b hb).symm⟩,
    ⟨v,hv,he',hc'',fun a ha b hb => (hv' a ha).trans (hv' b hb).symm⟩,?_⟩
  have hwv : w ≠ v := by
    intro heq
    have ha' : a ∈ support w := he.symm ▸ mem_inter.mpr ⟨ha,hi⟩
    rw [heq,he'] at ha'
    exact hij (row_unique hi (mem_inter.mp ha').2)
  intro t ht
  by_contra hne
  have hm : w t = 0 := by
    by_contra hz
    exact hne (mem_union_left _ (mem_inter.mp (he ▸ mem_support.mpr hz)).2)
  have hn' : v t = 0 := by
    by_contra hz
    exact hne (mem_union_right _ (mem_inter.mp (he' ▸ mem_support.mpr hz)).2)
  let D := shorten (rows q) {t}
  have hd : finrank F₂ D ≤ 1 := by
    obtain ⟨l,hl⟩ := (mem_filter.mp ht).2
    have hu : 0 < width (rows q) {t} := by
      by_contra! h0
      have hh : restrict F₂ {t} (q l) ∈ puncture (rows q) {t} := ⟨_,row_mem q l,rfl⟩
      rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h0),Submodule.mem_bot] at hh
      exact hl (congrFun hh ⟨t,by simp⟩)
    have hh : width (rows q) {t} + finrank F₂ D = k := (map_dim _ _).trans h.extra
    omega
  exact hwv (unique_word hd (mem_shorten.mpr ⟨hw,by simpa using hm⟩)
    (mem_shorten.mpr ⟨hv,by simpa using hn'⟩) (by intro h; simp [h,support] at hc)
    (by intro h; simp [h,support] at hc''))

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
variable {d : Axis} (hd : saturatedRow g q d)
include h hd


omit h [Fintype A] in
theorem saturatedRow.width_q : width (rows q) (inRow g d) ≤ 1 := by
  obtain ⟨w,_,he,hc,hw⟩ := hd
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (support w).card by omega)
  let m := fun _ : Unit => atPos q i
  have hh := rows_card m
  refine le_trans (width_by_columns q (inRow g d) (D := rows m) ?_) (hh.trans (by simp))
  intro j hj
  change atPos q j ∈ rows m
  by_cases hn : j ∈ lit q
  · rw [hw j (he.symm ▸ mem_inter.mpr ⟨hn,hj⟩) i hi]
    exact row_mem m ()
  · rw [not_not.mp (mt lit_iff.mpr hn)]
    exact Submodule.zero_mem _

theorem ArrayData.saturated_size : rowCount (sizes g b n) d = 5 ∧ unitCount (sizes g b n) = 1 := by
  obtain ⟨w,hw,he,hc,_⟩ := hd
  have hl := h.sizes_valid.row d
  have ht := h.unit_range.1
  have hr : 5 ≤ rowCount (sizes g b n) d := by
    have hh : support w ⊆ cells (transposeGrid g) (dyadRow d) := by
      rw [he]; exact inter_subset_right
    rw [← hc,sub_count hh]
    exact sum_le_sum (fun x hx => h.slot_bound hw (mem_filter.mp hx).2.1)
  omega

theorem ArrayData.saturated_slot (j : Axis) :
    (lit q ∩ slot g (tile d j)).card = sizes g b n (tile d j) := by
  have hr := (h.saturated_size hd).1
  obtain ⟨w,hw,he,hc,_⟩ := hd
  have hh : support w ⊆ cells (transposeGrid g) (dyadRow d) := by
    rw [he]; exact inter_subset_right
  have hx : tile d j ∈ dyadRow d := dyad_row_iff.mpr ⟨j,rfl⟩
  let f := fun x => ((support w).filter (fun i => cell (transposeGrid g) i = x)).card
  have ht : f (tile d j) = sizes g b n (tile d j) := by
    apply (sum_eq_sum_iff_of_le (s := dyadRow d) (f := f) (g := sizes g b n)
      (fun x hx => h.slot_bound hw (mem_filter.mp hx).2.1)).mp _ _ hx
    exact (sub_count hh).symm.trans (hc.trans hr.symm)
  rw [← ht]
  apply congrArg Finset.card
  ext i
  simp only [mem_inter,slot,in_patch,mem_filter,he,inRow,in_cells]
  exact ⟨fun h => ⟨⟨h.1,h.2.symm ▸ hx⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

theorem can_adjust {I : Type} [Fintype I] {g : Grid I} {b : PlaneRows F₂ I} {q : Axis → I → F₂}
    {d j} {v : Vec} (hv : ∀ i ∈ slot g (tile d j), i ∈ lit q → atPos q i = v)
    {c : Wide → F₂} (hc : extraMap c = v)
    (hp : beam (dir d) c ∈ beams (transposeGrid g) (inputs b q) (rest g (tile d j))) :
    adjustable g b q d j := by
  intro a ha
  have he : extraMap a = 0 ∨ extraMap a = v := by
    have hh : secondSpace g b q (tile d j) ≤ (Submodule.span F₂ {v}).comap extraMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change atPos q i.val ∈ Submodule.span F₂ {v}
      by_cases hi : i.val ∈ lit q
      · rw [hv i i.property hi]
        exact Submodule.subset_span (by simp)
      rw [not_not.mp (mt lit_iff.mpr hi)]
      exact Submodule.zero_mem _
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (show extraMap a ∈ Submodule.span F₂ {v} from hh ha)
    rcases bits t with he|he <;> simp [← ht,he]
  rcases he with he|he
  · exact ⟨labelMap a,by rw [pad_exact he,sub_self,map_zero]; exact Submodule.zero_mem _⟩
  refine ⟨labelMap (c+a),?_⟩
  rw [pad_exact (by rw [map_add,he,hc,ZModModule.add_self]),add_sub_cancel_right]
  exact hp

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
variable {d : Axis} (hd : saturatedRow g q d)
include h hd

variable {R : Cell} (hr : R ∈ invertibles) (hn : 0 < sizes g b n R)
include hr hn

theorem ArrayData.all_live (j : Axis) : ∃ t ∈ slot g (tile d j), t ∈ lit q := by
  have he := h.saturated_slot hd j
  rw [h.sizes_valid.full_tile hr hn (h.saturated_size hd).1] at he
  have hh : 0 < (lit q ∩ slot g (tile d j)).card := by split at he <;> omega
  obtain ⟨t,ht⟩ := card_pos.mp hh
  exact ⟨t,(mem_inter.mp ht).2,(mem_inter.mp ht).1⟩

theorem ArrayData.full_adjust (j : Axis) : adjustable g b q d j := by
  obtain ⟨l,hl⟩ := (show ∀ j : Axis, ∃ l, l ≠ j by decide) j
  obtain ⟨t,ht,ht'⟩ := h.all_live hd hr hn l
  have hi (j) (i) (hi : i ∈ slot g (tile d j)) : i ∈ inRow g d :=
    in_cells.mpr (is_row.mpr ⟨j,in_patch.mp hi⟩)
  apply can_adjust (v := atPos q t) _ (c := atPos (inputs b q) t) rfl
  · apply other_block (tile_ne d l) (fun he => hl ((tile_distinct _ _ _ _).mp he).2)
    exact dyad_beam (second_mem ht _ _)
  · obtain ⟨w,_,he,_,hw⟩ := hd
    exact fun i ha hb => hw i (he.symm ▸ mem_inter.mpr ⟨hb,hi _ _ ha⟩)
      t (he.symm ▸ mem_inter.mpr ⟨ht',hi _ _ ht⟩)

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

theorem dir_add : ∀ i j t : Axis, i ≠ j → i ≠ t → j ≠ t → dir t = dir i + dir j := by decide

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
    {x : Cell} (hx : x ≠ 0) (he : 12 + finrank F₂ (beams (transposeGrid g) q univ) =
      11 + k + unitCount (sizes g b n))
variable {R : Cell} {U B : Label} (hr : UnitPair g b n q u R U B)
include h he hr

theorem ArrayData.rule_zero {d : Axis} (hd : 4 ≤ finrank F₂ (physSpace (rowSpace g b q d)))
    {i j : Axis} (hi : i ≠ d) (hj : diagonal R d ≠ dir j) (l : Wide) :
    applyLabel (dir d) (firstAt g n u (tile i j) (inputs b q l)) = 0 := by
  apply (h.rule_R he hr hd hi j l).resolve_right
  intro hh
  exact hj ((hr.toPaired.on_diagonal d j).mp (hh ▸ hr.opposite i j l (dir d)))

omit hr in
theorem ArrayData.full_physical {i} (hi : saturatedRow g q i) :
    4 ≤ finrank F₂ (physSpace (rowSpace g b q i)) := by
  have hh := row_phys g b q i
  rw [h.row_dim he,(h.saturated_size hi).1] at hh
  have := hi.width_q
  omega

variable {i j t : Axis} (hi : saturatedRow g q i) (hj : saturatedRow g q j)
    (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t)
include hi hj hij hit hjt

theorem ArrayData.third_column {s : Axis} (hs : diagonal R j ≠ dir s)
    (hn : ∀ c ∈ secondSpace g b q (tile t s), extraMap c = 0)
    {c : Wide → F₂} (hc : c ∈ secondSpace g b q (tile t s)) (hc' : c ≠ 0) :
    diagonal R i = dir s ∧
    ∀ l, c l = 1 ↔ applyLabel (dir i) (firstAt g n u (tile t s) (inputs b q l)) =
        applyLabel (dir i) U := by
  have he' := h.adjusted he hc (C := labelMap c)
    (by rw [pad_exact (hn _ hc),sub_self,map_zero]; exact Submodule.zero_mem _)
  have heq (l) : applyLabel (dir i) (firstAt g n u (tile t s) (inputs b q l)) ⬝ᵥ
      applyLabel (dir s) (labelMap c) = c l := by
    have hh := congrFun he' l
    change applyLabel (dir t) _ ⬝ᵥ _ = _ at hh
    rw [dir_add i j t hij hit hjt,apply_add,
      h.rule_zero he hr (h.full_physical he hj) (Ne.symm hjt) hs,add_zero] at hh
    exact hh
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hc'
  have hu (l) := h.rule_R he hr (h.full_physical he hi) (Ne.symm hit) s l
  have hv := (hu l).resolve_left (fun hh => hl ((heq l).symm.trans (by simp [hh])))
  have ha := hr.opposite t s l (dir i)
  rw [hv] at ha
  have hv' := heq l
  rw [hv,(bits _).resolve_left hl] at hv'
  refine ⟨(hr.toPaired.on_diagonal i s).mp ha,?_⟩
  intro r
  rw [← heq r]
  rcases hu r with hh|hh
  · rw [hh,zero_dotProduct]
    simp [Ne.symm (hr.nonzero (dir_ne i))]
  · rw [hh,hv']; simp

end Lemmata.MatmulRank23.Binary.Code
