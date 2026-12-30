module

public import Lemmata.MatmulRank23.Binary.TraceNine

@[expose] public section

/-!
# Three dyadic tests

Full output width gives three prescribed dyads after a change of basis. Their exterior
coordinates form an independent family with explicit support bounds.
-/

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}

theorem Inside.nine_full (h : Inside d a b c s) (hc : s.card = 9)
    (hw : width (plane (trim d a)) sᶜ = 3) : 9 ≤ width (rows (table d c)) s := by
  by_contra! hlt
  obtain ⟨a,b,c,hp|hp⟩ := h.square_case hw hlt
  · have := hp.trace_ten
    omega
  have := hp.triangular_ten
  omega

/-- The prescribed dyad with short direction `dir i` and long direction `basisVec i`. -/
def leg (i : Axis) := simpleLabel (dir i) (basisVec i)

/-- A second test in column `i`, independent of the prescribed dyad there. -/
def liftTest (i : Axis) := simpleLabel (dir (i+1)) (basisVec i)
def atomWord (d : Bool) (a : Labels) (i : Axis) := shade (trim d a) (leg i)
def atomSet (d : Bool) (a : Labels) (i : Axis) := support (atomWord d a i)

/-- Exterior word of the second test in column `i`. -/
def digit (d : Bool) (a : Labels) (s : Positions) (i : Axis) :=
  restrict F₂ sᶜ (shade (trim d a) (liftTest i))

theorem shade_basis {I : Type} (a : PlaneRows F₂ I) (i : Axis) (y : Pair) (k) :
    shade a (simpleLabel y (basisVec i)) k = ∑ r, y r * a r i k := by
  simp [shade,flat,simpleLabel,Fintype.sum_prod_type,mul_ite]

theorem shade_change (d a) (f : Axis → Vec) (i : Axis) :
    atomWord d (colChange d f a) i = shade (trim d a) (simpleLabel (dir i) (f i)) := by
  funext k
  rw [atomWord,leg,shade_basis]
  simp [trim,colChange,shade,simpleLabel,flat,Fintype.sum_prod_type,Finset.sum_apply,
    Finset.mul_sum,mul_assoc]

/-- All three prescribed dyads are supported on the silent positions. The arguments
below derive the size ten and the full output width from this condition. -/
structure Tripod (d : Bool) (a b c : Labels) (s : Positions) : Prop
    extends Inside d a b c s where
  sub : ∀ i, atomSet d a i ⊆ s

theorem Inside.tripod (h : Inside d a b c s) (hw : width (plane (trim d a)) sᶜ = 3)
    (hn : 9 ≤ width (rows (table d c)) s) :
    ∃ a c, Tripod d a b c s := by
  have H := h.scheme.priced_zero.slice
  have hd : 3 ≤ finrank F₂ (shorten (plane (trim d a)) sᶜ) := by
    have hh : width (plane (trim d a)) sᶜ + finrank F₂ (shorten (plane (trim d a)) sᶜ) = 6 :=
      (map_dim _ _).trans H.dim
    omega
  have he := h.scheme.dyad_basis (basisVec_pivot 0) h.small hn
  rw [trim_eq] at he
  obtain ⟨f,hf⟩ := he hd
  obtain ⟨g,hg⟩ := dual_axis (H.triple_frame h.small hn hd hf)
  have hg' (i j) : g i ⬝ᵥ f j = if i = j then 1 else 0 := by
    rw [dotProduct_comm,hg];simp [eq_comm]
  refine ⟨_,_,h.change_long hg',?_⟩
  intro i k hk
  by_contra ht
  apply mem_support.mp hk
  rw [shade_change]
  have hm := row_mem (fun i => shade (trim d a) (simpleLabel (dir i) (f i))) i
  rw [hf] at hm
  exact (mem_shorten.mp hm).2 k (mem_compl.mpr ht)

def alignedCols (Z : Label) := ∀ i, ∑ r, dir i r * Z r i = 0

noncomputable def coordBit (X : Label) (i : Axis) := ∑ r, normal i r * X r i

theorem col_bits (i : Axis) (v : Pair) (hv : ∑ r, dir i r * v r = 0) (r) :
    v r = normal i r * ∑ t, dir (i+1) t * v t := by
  revert i v r
  decide

theorem coord_lift (i j) : coordBit (liftTest i) j = if i = j then 1 else 0 := by
  revert i j
  decide

namespace Tripod

variable (h : Tripod d a b c s)
include h

theorem outside (k) (hk : k ∉ s) : alignedCols (label (trim d a) k) := by
  intro i
  have hh : atomWord d a i k = 0 := not_not.mp fun ht => hk (h.sub i (mem_support.mpr ht))
  rw [atomWord,leg,shade_basis] at hh
  exact hh

theorem col (i : Axis) (r) (k : ↥(sᶜ : Positions)) :
    trim d a r i k.val = normal i r * digit d a s i k := by
  have he : digit d a s i k = ∑ t, dir (i+1) t * trim d a t i k.val :=
    shade_basis (trim d a) i (dir (i+1)) k.val
  rw [he]
  exact col_bits i (fun r => trim d a r i k.val) (h.outside _ (mem_compl.mp k.property) i) r

theorem expand (X : Label) : restrict F₂ sᶜ (shade (trim d a) X) =
    ∑ i, coordBit X i • digit d a s i := by
  funext k
  change shade (trim d a) X k.val = _
  simp only [shade,LinearMap.coe_mk,AddHom.coe_mk,flat,Fintype.sum_prod_type,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,coordBit,Finset.sum_mul,h.col]
  rw [sum_comm]
  simp [mul_comm,mul_left_comm]

theorem digits : outerD d a s = rows (digit d a s) := by
  apply le_antisymm
  · rintro _ ⟨w,hw,rfl⟩
    rw [← shade_range] at hw
    obtain ⟨X,rfl⟩ := hw
    rw [h.expand]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (row_mem _ i))
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨_,shade_range ▸ LinearMap.mem_range_self _ (liftTest i),rfl⟩

theorem width_eq : width (plane (trim d a)) sᶜ = 3 :=
  le_antisymm (by change finrank F₂ (outerD d a s) ≤ _;rw [h.digits];exact rows_card _) h.lower

theorem mem (i) : digit d a s i ∈ outerD d a s := by rw [h.digits];exact row_mem _ _

theorem full : 9 ≤ width (rows (table d c)) s := by
  let t := tripleSet (trim d a) (leg 0) (leg 1) (leg 2)
  have he : t ⊆ s := union_subset (union_subset (h.sub _) (h.sub _)) (h.sub _)
  have hf : FullTriple (leg 0) (leg 1) (leg 2) := by unfold FullTriple;decide
  exact (h.scheme.priced_zero.slice.long_nine hf).trans (width_mono _ he)

end Tripod

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D R : Code F₂ I} {n : Axis × Axis → I → F₂} {b : PlaneRows F₂ I}
    {s : Finset I} {w : I → F₂} {x : Vec}

theorem supported_zero {A : Type} {m : A → I → F₂}
    (hw : w ∈ perp (rows m)) (hs : SupportedOn s w)
    (hu : s.card ≤ width (rows m) s) : w = 0 := by
  have he := perp_dim (puncture (rows m) s)
  rw [Fintype.card_coe] at he
  have hh : finrank F₂ (perp (puncture (rows m) s)) = 0 := by unfold width at hu;omega
  have ht : restrict F₂ s w ∈ perp (puncture (rows m) s) := by
    rintro _ ⟨v,hv,rfl⟩
    change restrict F₂ s v ⬝ᵥ restrict F₂ s w = 0
    rw [restricted_dot,sum_subset (subset_univ s) (by intro i _ hi; simp [hs i hi])]
    exact mem_perp.mp hw v hv
  rw [Submodule.finrank_eq_zero] at hh
  rw [hh,Submodule.mem_bot] at ht
  funext i
  by_cases hi : i ∈ s
  · exact congrFun ht ⟨i,hi⟩
  exact hs i hi

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {s : Positions}

namespace Tripod

variable (h : Tripod d a b c s)
include h

theorem on_atom (i) : SupportedOn s (atomWord d a i) :=
  fun _k hk => not_not.mp fun ht => hk (h.sub i (mem_support.mpr ht))

theorem all_tight (hc : s.card = 9) (i) :
    Tight (sideRows d b) (zeroColumn d b) i (atomWord d a i) := by
  intro k hk r
  have hm := h.scheme.priced_zero.slice.transverse (i := i) (f := basisVec i) r
  have he := supported_zero hm (s := s) (fun j hj => mul_eq_zero_of_left (h.on_atom i _ hj) _)
    (hc.le.trans h.full)
  exact (mul_eq_zero.mp (show atomWord d a i k * _ = 0 from congrFun he k)).resolve_left hk

theorem atom_min (i) : 3 ≤ (atomSet d a i).card :=
  h.scheme.priced_zero.three ((by decide : ∀ i, leg i ≠ 0) i)

theorem atom_size (hc : s.card = 9) (i) : (atomSet d a i).card = 3 := by
  have hd : ∀ i j, basisVec i ⬝ᵥ basisVec j = if i = j then 1 else 0 := by decide
  have he := h.scheme.priced_zero.slice.remove_tight hd h.sub (h.all_tight hc i)
  dsimp only at he
  change 6 + _ ≤ (s \ atomSet d a i).card at he
  rw [card_sdiff_of_subset (h.sub _)] at he
  have := h.atom_min i
  omega

theorem atom_cover (hc : s.card = 9) {k} (hk : k ∈ s) : ∃ i, k ∈ atomSet d a i := by
  let t := tripleSet (trim d a) (leg 0) (leg 1) (leg 2)
  have he : t ⊆ s := union_subset (union_subset (h.sub _) (h.sub _)) (h.sub _)
  have hf : FullTriple (leg 0) (leg 1) (leg 2) := by unfold FullTriple;decide
  have ht := eq_of_subset_of_card_le he (hc.le.trans
    ((h.scheme.priced_zero.slice.long_nine hf).trans (width_le_card _ _)))
  rw [← ht] at hk
  rcases mem_union.mp hk with h1|h1
  · rcases mem_union.mp h1 with h2|h2
    · exact ⟨0,h2⟩
    exact ⟨1,h2⟩
  exact ⟨2,h1⟩

theorem clean (hc : s.card = 9) {k} (hk : k ∈ s) (i j l) :
    probe (sideRows d b) (normal i) j k * table d c (i,l) k = 0 := by
  obtain ⟨t,ht⟩ := h.atom_cover hc hk
  by_cases he : t = i
  · subst t
    exact mul_eq_zero_of_left (h.all_tight hc i _ (mem_support.mp ht) (.inl j)) _
  obtain ⟨r,hr⟩ := Function.ne_iff.mp (dir_ne t)
  have H := h.scheme.priced_zero.slice.atom (v := dir t) (f := basisVec t) rfl
    (h.atom_size hc t) ((bits _).resolve_left hr) (basisVec_pivot t) (mem_support.mp ht)
  rw [H.2 i l,basisVec_apply,ite_eq_right (Ne.symm he),zero_mul,mul_zero]

end Tripod

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D R : Code F₂ I} {n : Axis × Axis → I → F₂} {b : PlaneRows F₂ I}
    {s : Finset I} {w : I → F₂} {x : Vec}
variable {i : Axis}

def rowOut (n : Axis × Axis → I → F₂) (i : Axis) := fun j => n (i,j)

noncomputable def answer (b : PlaneRows F₂ I) (n : Axis × Axis → I → F₂)
    (w : I → F₂) (r i j k : Axis) := (w * probe b (normal r) j) ⬝ᵥ n (i,k)

def Responds (b : PlaneRows F₂ I) (n : Axis × Axis → I → F₂) (w : I → F₂) (i : Axis) :=
  ∀ j k, answer b n w i i j k = if j = k then 1 else 0

omit [DecidableEq I] in
theorem Responds.dim (hr : Responds b n w i) :
    width (rows (rowOut n i)) (support w) = 3 := by
  let f := fun j => restrict F₂ (support w) (w * probe b (normal i) j)
  have he (j k) : f j ⬝ᵥ onSet (rowOut n i) (support w) k = if j = k then 1 else 0 := by
    unfold f onSet
    rw [Function.comp_apply,restricted_dot,sum_subset (subset_univ _) (by
      intro t _ ht; simp [show w t = 0 by simpa using ht])]
    exact hr j k
  rw [width,← rows_onSet,dual_dim he,Fintype.card_fin]

omit [DecidableEq I] in
theorem Responds.detect (hr : Responds b n w i) (hx : x ≠ 0) :
    ∃ r j l, (w * b r j) ⬝ᵥ rectangle n l x ≠ 0 := by
  by_contra! hh
  apply hx
  funext j
  have he : (w * probe b (normal i) j) ⬝ᵥ rectangle n (basisVec i) x = 0 := by
    simp [probe,mul_add,add_dotProduct,smul_dotProduct,hh]
  unfold Responds answer at hr
  simpa [rectangle,column,ite_smul,dotProduct_sum,dotProduct_smul,hr] using he

omit [DecidableEq I] in
theorem Responds.read (hr : Responds b n w i)
    (hl : ∀ l : Vec, l ≠ 0 → width (rows (column n l)) (support w) < 3) : False := by
  have he : column n (basisVec i) = rowOut n i := by
    funext j
    simp [column,rowOut,ite_smul]
  have := hl _ (basisVec_ne i)
  rw [he,hr.dim] at this
  omega
variable {a : PlaneRows F₂ I}
theorem Slice.clean_answer (h : Slice a b n q) (X : Label) (i j k : Axis)
    (hc : ∀ t ∈ s, probe b (normal i) j t * n (i,k) t = 0) :
    answer (fun r => onSet (b r) sᶜ) (onSet n sᶜ) (restrict F₂ sᶜ (shade a X)) i i j k =
    if j = k then coordBit X i else 0 := by
  have he : probe (fun r => onSet (b r) sᶜ) (normal i) j = restrict F₂ sᶜ (probe b (normal i) j) := by
    simp [probe,onSet]
  rw [answer,he]
  change restrict F₂ sᶜ (shade a X * probe b (normal i) j) ⬝ᵥ restrict F₂ sᶜ _ = _
  rw [restricted_dot,sum_subset (subset_univ _) (by
    intro t _ ht
    simp [mul_assoc,hc t (notMem_compl.mp ht)])]
  exact h.probe_read X (normal i) j i k

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}

namespace Tripod

variable (h : Tripod d a b c s)
include h

theorem respond (hc : s.card = 9) {X : Label} {i} (hi : coordBit X i = 1) :
    Responds (outerB d b s) (outerN d c s)
      (restrict F₂ sᶜ (shade (trim d a) X)) i := by
  intro j k
  rw [h.scheme.priced_zero.slice.clean_answer X i j k (fun _ hk => h.clean hc hk _ _ _),hi]

theorem some_response (hc : s.card = 9) {w} (hw : w ∈ outerD d a s) (hn : w ≠ 0) :
    ∃ i, Responds (outerB d b s) (outerN d c s) w i := by
  obtain ⟨v,hv,rfl⟩ := hw
  rw [← shade_range] at hv
  obtain ⟨X,rfl⟩ := hv
  by_contra! hh
  have he (i) : coordBit X i = 0 := (bits _).resolve_right fun he => hh i (h.respond hc he)
  exact hn (by rw [h.expand];simp [he])

theorem nine (hc : s.card = 9) :
    ExteriorNine (outerQ d b s) (onSet (coord d a 0) sᶜ) (outerD d a s)
      (outerB d b s) (outerN d c s) := by
  apply h.toInside.outside_nine hc h.width_eq.le
  · intro w hw hn x hx
    obtain ⟨_,hr⟩ := h.some_response hc hw hn
    exact hr.detect hx
  intro w hw hn hl
  obtain ⟨_,hr⟩ := h.some_response hc hw hn
  exact (hr.read hl).elim

theorem independent : LinearIndependent F₂ (digit d a s) :=
  linearIndependent_iff_card_eq_finrank_span.mpr (by
    change Fintype.card Axis = finrank F₂ (rows (digit d a s))
    rw [← h.digits];exact h.width_eq.symm)

theorem min_digit (i) : (support (digit d a s i)).card + s.card ≥ 13 := by
  have hh := h.scheme.exterior_min (basisVec_pivot 0) (h.scheme.global (fun h => h.block_thirteen))
    (s := sᶜ) (by rw [trim_eq];exact h.width_eq.le) (w := digit d a s i)
    (by rw [trim_eq];exact h.mem _) (h.independent.ne_zero i)
  rw [card_compl,Fintype.card_fin] at hh
  omega

end Tripod

theorem aligned_dyads (y z : Pair) (l m : Vec)
    (hy : alignedCols (simpleLabel y l)) (hz : alignedCols (simpleLabel z m)) :
    ∃ i, ∀ r, simpleLabel y l r i = 0 ∧ simpleLabel z m r i = 0 := by
  obtain ⟨i,hi,hj⟩ := (by decide : ∀ y z : Pair, ∃ i, (y = 0 ∨ dir i ⬝ᵥ y = 1) ∧
    (z = 0 ∨ dir i ⬝ᵥ z = 1)) y z
  have hh (y : Pair) (l : Vec) (hy : alignedCols (simpleLabel y l))
      (hi : y = 0 ∨ dir i ⬝ᵥ y = 1) (r) : simpleLabel y l r i = 0 := by
    rcases hi with rfl|hi
    · simp [simpleLabel]
    have he := hy i
    simp only [simpleLabel,← mul_assoc,← Finset.sum_mul] at he
    change (dir i ⬝ᵥ y) * l i = 0 at he
    rw [hi,one_mul] at he
    simp [simpleLabel,he]
  exact ⟨i,fun r => ⟨hh y l hy hi r,hh z m hz hj r⟩⟩

namespace Tripod

variable (h : Tripod d a b c s)
include h

theorem unit_word {w} (he : w ∈ outerD d a s) (ht : (support w).card + s.card = 13) :
    ∃ i, w = digit d a s i := by
  obtain ⟨y,z,l,m,hy,hz,hf⟩ := h.toInside.drop_weight h.width_eq.le he ht (P := alignedCols)
    (by intro X Y hx hy i;simp only [Pi.add_apply,mul_add,sum_add_distrib,hx i,hy i,add_zero])
    h.outside (by unfold alignedCols;decide)
  obtain ⟨i,hi⟩ := aligned_dyads _ _ _ _ hy hz
  have hh : support (digit d a s i) ⊆ support w := by
    intro k hk
    by_contra ht
    have hz' : w k = 0 := by simpa using ht
    have hu (r) : trim d a r i k.val = 0 := by
      change label (trim d a) k.val r i = 0
      rcases hf k hz' with H|H|H|H <;> simp [H,(hi r).1,(hi r).2]
    apply mem_support.mp hk
    change shade (trim d a) (liftTest i) k.val = 0
    simp [liftTest,shade_basis,hu]
  have hs := eq_of_subset_of_card_le hh (by have := h.min_digit i;omega)
  refine ⟨i,funext fun k => ?_⟩
  have hh' : digit d a s i k ≠ 0 ↔ w k ≠ 0 := by rw [← mem_support,hs,mem_support]
  exact (by decide : ∀ a b : F₂, (b ≠ 0 ↔ a ≠ 0) → a = b) _ _ hh'

end Tripod

end Lemmata.MatmulRank23.Binary
