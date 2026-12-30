module

public import Lemmata.MatmulRank23.Binary.CentralNine
public import Lemmata.MatmulRank23.Binary.PlaneSymmetry

@[expose] public section

/-!
# Masks and changes of basis

Vanishing of the output rows on the wings is used after a cyclic permutation. Dual changes
of basis keep the contractions intact.
-/

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {x y : Fin 2 → I → F₂}
    {b n : ShortIndex → I → F₂} {l : Axis → I → F₂} {q : I → F₂}

namespace Central

variable (h : Central x y b l n q) (hv : Diverse x y q)
include h hv

theorem tail_ineq {s : Finset I} (hs : centre x ⊆ s)
    {t r : Fin 2} (ht : SupportedOn s (y t)) (hr : t ≠ r) :
    10 + width (rows (fun j => n (r,j))) s ≤ s.card := by
  let D := perp (rows n)
  have he : width D s = 7 := by
    refine le_antisymm ((width_le _ _).trans h.six.le) (le_trans ?_ (width_mono _ hs))
    unfold D width
    rw [← h.coincide hv]
    exact (h.body_full hv).ge
  have hh : width D s + width (rows n) s ≤ s.card := by
    apply width_orthogonal
    intro w hw z hz
    rw [sum_subset (subset_univ s) (by intro i _ hi; rw [h.outer_zero hv hw i (mt (@hs i) hi),mul_zero])]
    exact mem_perp.mp hw _ hz
  let f (j : Axis) := restrict F₂ s (y t * b (t,j))
  let m (j : Axis) := restrict F₂ s (n (t,j))
  have hd (i j) : f i ⬝ᵥ m j = if i = j then 1 else 0 := by
    change (restrict F₂ s (y t) * restrict F₂ s (b (t,i))) ⬝ᵥ restrict F₂ s (n (t,j)) = _
    rw [restricted_triple ht,h.last]
    simp [eq_comm]
  let R := rows (fun j => n (r,j))
  have hu (i) : ∀ w ∈ puncture R s, f i ⬝ᵥ w = 0 := by
    rw [← rows_onSet]
    apply dot_zero_rows
    intro j
    change (restrict F₂ s (y t) * restrict F₂ s (b (t,i))) ⬝ᵥ restrict F₂ s (n (r,j)) = _
    rw [restricted_triple ht,h.silent _ _ _ hr]
  have hl : rows m ⊔ puncture R s ≤ puncture (rows n) s := by
    apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact ⟨_,row_mem n _,rfl⟩
    apply Submodule.map_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact row_mem n _
  have hx : 3 + width R s ≤ width (rows n) s := by
    simpa only [dual_extra hd hu,Fintype.card_fin] using Submodule.finrank_mono hl
  change 10 + width R s ≤ _
  omega

omit h hv in
theorem away_tip {r t : Fin 2} (ht : t ≠ r) (h : Central x y b l n q) :
    SupportedOn (tip x y r)ᶜ (y t) := by
  intro i hi
  obtain ⟨_,hn,hr⟩ := mem_filter.mp (notMem_compl.mp hi)
  exact not_not.mp fun he => ht ((h.hits i hn).unique he hr)

theorem tail_bound (r) :
    (tip x y r).card + width (rows (fun j => n (r,j))) (tip x y r)ᶜ ≤ 3 := by
  obtain ⟨t,ht⟩ : ∃ t : Fin 2, t ≠ r := by fin_cases r <;> decide
  have hh := h.tail_ineq hv (s := (tip x y r)ᶜ)
    (fun _ hi => mem_compl.mpr fun hj => (mem_filter.mp hj).2.1 hi) (h.away_tip ht) ht
  rw [card_compl,h.size] at hh
  omega

theorem row_upper (r) :
    width (rows (fun j => n (r,j))) (centre x) ≤ 1 := by
  have hh := h.tail_bound hv r
  have := h.tip_lower hv r
  exact (width_mono _ (show centre x ⊆ (tip x y r)ᶜ from
    fun _ hi => mem_compl.mpr fun hj => (mem_filter.mp hj).2.1 hi)).trans (by omega)

theorem wing_mask (r) {w} (hw : w ∈ perp (rows n)) : mask (wing x r) w ∈ perp (rows n) := by
  obtain ⟨t,ht⟩ : ∃ t : Fin 2, t ≠ r := by fin_cases r <;> decide
  have he : mask (wing x r) w = x r * w + x t * (x r * w) := by
    funext i
    by_cases hr : x r i = 0
    · simp [mask,wing,hr]
    have hr := (bits _).resolve_left hr
    by_cases hu : x t i = 0
    · have h1 : i ∈ wing x r := by
        apply mem_filter.mpr
        exact ⟨mem_univ _,hr.trans_ne one_ne_zero,fun j hj => by rw [show j = t by omega,hu]⟩
      simp [mask,h1,hr,hu]
    have h1 : i ∉ wing x r := fun hk => hu ((mem_filter.mp hk).2.2 t ht)
    simp [mask,h1,(bits _).resolve_left hu,CharTwo.add_self_eq_zero]
  rw [he]
  exact Submodule.add_mem _ (h.stable_centre hv r hw) (h.stable_centre hv t (h.stable_centre hv r hw))

theorem wing_quiet (r t) {w} (hw : w ∈ body b q) :
    mask (wing x r) (y t * w) ∈ perp (rows n) := by
  by_cases ht : t = r
  · subst t
    obtain ⟨v,hv',he⟩ := h.match_joint hv r (reading (x r) l w)
    have hh := h.wing_mask hv r (h.same_tail r hw hv'.1 (fun j => (he j).symm))
    convert hh using 1
    funext i
    by_cases hi : i ∈ wing x r
    · obtain ⟨t,ht⟩ : ∃ t : Fin 2, t ≠ r := by fin_cases r <;> decide
      have hn : i ∉ joint x := fun hj => (mem_filter.mp hj).2 t ((mem_filter.mp hi).2.2 t ht)
      have hz := (mem_shorten.mp hv').2 i (mem_sdiff.mpr ⟨wing_centre x r hi,hn⟩)
      simp [mask,hi,hz]
    simp [mask,hi]
  convert (perp (rows n)).zero_mem using 1
  funext i
  by_cases hi : i ∈ wing x r
  · simp [mask,hi,h.side_zero r i hi t ht]
  simp [mask,hi]

omit h hv in
theorem mask_dot (s : Finset I) (w z : I → F₂) :
    mask s w ⬝ᵥ z = w ⬝ᵥ mask s z := by
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [mask,hi]

theorem vanish (r) (i) (hi : i ∈ wing x r) (p) : n p i = 0 := by
  have hd (p t : ShortIndex) :
      (y p.1 * b p) ⬝ᵥ n t = if p = t then 1 else 0 := by
    by_cases he : p.1 = t.1
    · obtain ⟨r,j⟩ := t
      change p.1 = r at he
      subst r
      simp only [h.last,eq_comm]
    rw [h.silent _ _ _ he,ite_eq_right (mt (congrArg Prod.fst) he)]
  have he : mask (wing x r) (n p) ∈ rows n := by
    rw [← perp_perp (rows n),mem_perp]
    intro w hw
    rw [← mask_dot,dotProduct_comm]
    exact h.wing_mask hv r hw _ (row_mem n p)
  have hz : mask (wing x r) (n p) = 0 := by
    apply dual_zero hd he
    intro t
    rw [← mask_dot,dotProduct_comm]
    exact h.wing_quiet hv r t.1 (show b t ∈ body b q from (show rows b ≤ body b q from le_sup_left) (row_mem b t)) _ (row_mem n p)
  simpa [mask,hi] using congrFun hz i

end Central

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}

def makeLabel (d : Bool) (f : Axis → Axis → Word) : Labels :=
  fun i j => f ((axes d).symm j).1 ((axes d).symm j).2 i

@[simp] theorem coord_make (d : Bool) (f : Axis → Axis → Word) (i j) :
    coord d (makeLabel d f) i j = f i j := by
  ext
  simp [coord,makeLabel,view]

noncomputable def rowChange (d : Bool) (M : Axis → Vec) (a : Labels) : Labels :=
  makeLabel d fun i j => ∑ r, M i r • coord d a r j

noncomputable def colChange (d : Bool) (M : Axis → Vec) (a : Labels) : Labels :=
  makeLabel d fun i j => ∑ r, M j r • coord d a i r

theorem Oriented.change (h : Oriented d a b c) {M N : Axis → Vec}
    (hd : ∀ i j, M i ⬝ᵥ N j = if i = j then 1 else 0) :
    Oriented d (rowChange d M a) (colChange d N b) c := by
  intro r t i j p
  simp only [rowChange,colChange,coord_make,Finset.sum_mul,Finset.mul_sum,
    smul_mul_assoc,mul_smul_comm,sum_dotProduct,smul_dotProduct,h _ _ _ _ _]
  by_cases he : (i,j) = p
  · simpa [he,dotProduct,mul_comm] using hd r t
  simp [he]

theorem Oriented.turn (h : Oriented d a b c) (e : Frame) :
    Oriented d (colChange d (covec e) a) b (rowChange d e c) :=
  (h.cycle.change (M := e) (N := covec e) (fun i j => by
    rw [dotProduct_comm,covec_pair];simp [eq_comm])).cycle.cycle

def basisVec (i : Axis) : Vec := Pi.single i 1

@[simp] theorem basisVec_apply (i j : Axis) : basisVec i j = if j = i then 1 else 0 := by
  simp [basisVec,Pi.single_apply]

theorem basisVec_pivot (i) : basisVec i i = 1 := by simp

def firstBasis (u : Vec) (p : Axis) : Axis → Vec :=
  Fin.cons (basisVec p) (fun i => basisVec (p.succAbove i) +
    u (p.succAbove i) • basisVec p)

def secondBasis (u : Vec) (p : Axis) : Axis → Vec :=
  Fin.cons u (fun i => basisVec (p.succAbove i))

theorem dual_base (hp : u p = 1) (i j) :
    firstBasis u p i ⬝ᵥ secondBasis u p j = if i = j then 1 else 0 := by
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [firstBasis,secondBasis,basisVec,add_dotProduct,smul_dotProduct,hp,
      Pi.single_apply,(Fin.succAbove_ne _ _).symm,CharTwo.add_self_eq_zero,eq_comm]

abbrev trim (d : Bool) (a : Labels) : PlaneRows F₂ (Fin 22) :=
  fun i j => coord d a i.succ j

abbrev sideRows (d : Bool) (b : Labels) : PlaneRows F₂ (Fin 22) :=
  fun i j => coord d b j i.succ

abbrev zeroColumn (d : Bool) (b : Labels) := fun j => coord d b j 0

theorem trim_base (d a u p) :
    trim d (rowChange d (firstBasis u p) a) = projected d a u p := by
  funext i j
  simp [trim,rowChange,firstBasis,projected,basisVec,Pi.single_apply,add_smul,
    sum_add_distrib,ite_smul,mul_ite]

theorem zero_base (d b u p) :
    zeroColumn d (colChange d (secondBasis u p) b) = lost d b u := by
  funext i
  simp [zeroColumn,colChange,secondBasis,lost]

theorem trim_eq (d a) : projected d a (basisVec 0) 0 = trim d a := by
  funext r i
  simp [projected,trim]

theorem zero_eq (d b) : lost d b (basisVec 0) = zeroColumn d b := by
  funext i
  simp [zeroColumn,lost,ite_smul]

theorem sideRows_eq (d b) : shortSide d b 0 = sideRows d b := by
  funext i j
  simp [shortSide,sideRows]

def liftShort (M : Cell) : Axis → Vec :=
  Fin.cons (basisVec 0) fun i => Fin.cons 0 (M i)

theorem liftShort_dual {M N : Cell} (hd : ∀ i j, M i ⬝ᵥ N j = if i = j then 1 else 0)
    (i j) : liftShort M i ⬝ᵥ liftShort N j = if i = j then 1 else 0 := by
  induction i using Fin.cases with
  | zero => induction j using Fin.cases <;> simp [liftShort,basisVec,(Fin.succ_ne_zero _).symm]
  | succ i =>
    induction j using Fin.cases with
    | zero => simp [liftShort,basisVec]
    | succ j =>
      simp only [liftShort,Fin.cons_succ,dotProduct,Fin.sum_univ_succ (n := 2),Fin.cons_zero,
        zero_mul,zero_add,Fin.succ_inj]
      exact hd i j

theorem trim_liftShort (d a M) :
    trim d (rowChange d (liftShort M) a) = shortRows M (trim d a) := by
  funext i j
  simp [trim,rowChange,liftShort,Fin.sum_univ_succ,shortRows,probe]; rfl

theorem zero_liftShort (d b M) :
    zeroColumn d (colChange d (liftShort M) b) = zeroColumn d b := by
  funext i
  simp [zeroColumn,colChange,liftShort,ite_smul]

theorem trim_change (d a e) :
    trim d (colChange d (covec e) a) = reframe e (trim d a) := by
  funext i j
  simp [trim,colChange,reframe]

theorem Oriented.priced_zero (h : Oriented d a b c) :
    Priced (trim d a) (sideRows d b) (table d c) (zeroColumn d b) := by
  simpa only [trim_eq,sideRows_eq,zero_eq] using h.priced (basisVec_pivot 0)

end Lemmata.MatmulRank23.Binary
