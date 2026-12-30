module

public import Lemmata.MatmulRank23.Binary.InnerSpike
public import Lemmata.MatmulRank23.Binary.TraceClose

@[expose] public section

/-!
# One distinguished position

Compare the projections of private exterior words to isolate a unique position on the third
corner. The two input columns then satisfy a pointwise identity.
-/

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D R : Code F₂ I} {n : Axis × Axis → I → F₂} {b : PlaneRows F₂ I}
    {s : Finset I} {w : I → F₂} {x : Vec}
variable {i j k : Axis} {v u : I → F₂}
variable {y : Vec}
variable {a : PlaneRows F₂ I}

/-- Project the linear combination of output matrices with coefficients `w` at the vector `x`. -/
def scan (n : Axis × Axis → I → F₂) (w : I → F₂) (x : Vec) : Vec :=
  fun i => w ⬝ᵥ rectangle n (basisVec i) x

omit [DecidableEq I] in
theorem scan_eval (n : Axis × Axis → I → F₂) (w : I → F₂) (x l : Vec) :
    l ⬝ᵥ scan n w x = w ⬝ᵥ rectangle n l x := by
  change (∑ i, l i * scan n w x i) = _
  simp [scan,rectangle,column,dotProduct_sum,dotProduct_smul,basisVec,Pi.single_apply,ite_smul,Finset.mul_sum]
  rw [sum_comm]
  simp [mul_left_comm]

omit [DecidableEq I] in
theorem scan_add (n : Axis × Axis → I → F₂) (w v : I → F₂) (x : Vec) :
    scan n (w+v) x = scan n w x + scan n v x := by
  funext i;exact add_dotProduct _ _ _

omit [DecidableEq I] in
theorem scan_basis (n : Axis × Axis → I → F₂) (w : I → F₂) (j i : Axis) :
    scan n w (basisVec j) i = w ⬝ᵥ n (i,j) := by
  simp [scan,rectangle,column,basisVec,Pi.single_apply,ite_smul]

omit [DecidableEq I] in
theorem scan_project (n : Axis × Axis → I → F₂) (w : I → F₂) (x : Vec) (i : Axis) :
    scan n w x i = x ⬝ᵥ (fun j => w ⬝ᵥ n (i,j)) := by
  simp [scan,rectangle,column,basisVec,Pi.single_apply,ite_smul,dotProduct_sum,dotProduct_smul]
  rfl

namespace ExteriorTen

variable (h : ExteriorTen q z D n)
include h

theorem own_zero (hw : SupportedOn (group q x) w) (hz : scan n w x = 0) (y : Vec) :
    scan n w y = 0 := by
  funext i
  let f := mask (group q x) (rectangle n (basisVec i) y)
  have he : scan n w y i = w ⬝ᵥ f := by
    apply sum_congr rfl
    intro k _
    by_cases hk : k ∈ group q x
    · simp [f,mask,hk]
    simp [hw _ hk]
  have hf : f = rectangle n (fun j => z j ⬝ᵥ f) x := by
    apply h.pivot.reconstruct (h.stable_out.localize x (rectangle_mem _ _))
    intro k hk;simp [mask,hk]
  rw [he,hf,← scan_eval,hz,dotProduct_zero];rfl

theorem separate (hw : SupportedOn (group q x) w) (hv : ∀ i ∈ group q x, v i = 0)
    (he : scan n w x = scan n v x) : scan n w x = 0 := by
  funext i
  let f := mask (group q x) (rectangle n (basisVec i) x)
  have hf : f = rectangle n (fun j => z j ⬝ᵥ f) x := by
    apply h.pivot.reconstruct (h.stable_out.localize x (rectangle_mem _ _))
    intro k hk;simp [mask,hk]
  have hh : scan n w x i = w ⬝ᵥ f := by
    apply sum_congr rfl
    intro k _
    by_cases hk : k ∈ group q x
    · simp [f,mask,hk]
    simp [hw _ hk]
  rw [hh,hf,← scan_eval,he,scan_eval,← hf]
  apply sum_eq_zero
  intro k _
  by_cases hk : k ∈ group q x
  · simp [hv _ hk]
  simp [f,mask,hk]

theorem remote_line (hu : LocalWord q D x u)
    (hw : ∀ i ∈ group q x, w i = 0) (hv : ∀ i ∈ group q x, v i = 0)
    (hn : scan n w x ≠ 0) (hm : scan n v x ≠ 0) : scan n w x = scan n v x := by
  let g := group q x
  let f (j : Axis) := restrict F₂ gᶜ (rectangle n (basisVec j) x)
  have he {t} (ht : ∀ i ∈ group q x, t i = (0 : F₂)) (j : Axis) :
      scan n t x j = restrict F₂ gᶜ t ⬝ᵥ f j := by
    unfold f
    rw [restricted_dot,sum_subset (subset_univ _) (by
      intro i _ hi
      simp [ht i (notMem_compl.mp hi)])]
    rfl
  have hh : width (rightSpace n x) gᶜ ≤ 1 := by
    have := h.remote_width hu
    have := (h.big _ hu.mem hu.nz).trans (card_le_card hu.sub)
    unfold g;omega
  have hf (j) : f j ∈ puncture (rightSpace n x) gᶜ := ⟨_,rectangle_in _ _,rfl⟩
  have eq {t} (ht : ∀ i ∈ group q x, t i = (0 : F₂)) (hn : scan n t x ≠ 0)
      {j} (hj : f j ≠ 0) : scan n t x j = 1 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    rw [he ht] at hi ⊢
    have hi' : f i ≠ 0 := by intro e;rw [e,dotProduct_zero] at hi;exact hi rfl
    rw [unique_word hh (hf j) (hf i) hj hi']
    exact (bits _).resolve_left hi
  funext j
  by_cases hj : f j = 0
  · rw [he hw,he hv,hj,dotProduct_zero,dotProduct_zero]
  rw [eq hw hn hj,eq hv hm hj]

omit h [DecidableEq I] in
theorem LocalWord.home (hu : LocalWord q D x u) (v) : SupportedOn (group q x) (u * v) :=
  fun _ hi => mul_eq_zero_of_left (not_not.mp fun ht => hi (hu.sub (mem_support.mpr ht))) _

omit h [DecidableEq I] in
theorem LocalWord.away (hu : LocalWord q D x u) (hy : y ≠ x) (v) :
    ∀ i ∈ group q y, (u * v) i = 0 :=
  fun i hi => LocalWord.home hu v i (fun ht => hy ((mem_group.mp hi).symm.trans (mem_group.mp ht)))

end ExteriorTen

omit [DecidableEq I] in
theorem Slice.scan_read (h : Slice a b n q) (X : Label) (r) (t x : Vec) :
    scan n (shade a X * readRow (b r) t) x = (t ⬝ᵥ x) • X r := by
  funext i
  have he (j) := h.read_rect (show shade a X ∈ plane a from shade_range ▸ LinearMap.mem_range_self _ _)
    (basisVec i) x r j
  simp only [h.paint_shade,basisVec,dotProduct_single,mul_one] at he
  simp only [scan,readRow,Finset.mul_sum,mul_smul_comm,sum_dotProduct,smul_dotProduct,
    smul_eq_mul,Pi.smul_apply,basisVec,he]
  simp [dotProduct,Finset.sum_mul,mul_assoc]

omit [Fintype I] [DecidableEq I] in
theorem read_restrict (s : Finset I) (l : Axis → I → F₂) (t : Vec) :
    readRow (onSet l s) t = restrict F₂ s (readRow l t) := by
  simp [readRow,onSet,map_sum]

theorem scan_split (n : Axis × Axis → I → F₂) (w : I → F₂) (s : Finset I) (x : Vec) :
    scan (onSet n sᶜ) (restrict F₂ sᶜ w) x + scan (onSet n s) (restrict F₂ s w) x = scan n w x := by
  funext i
  simp only [Pi.add_apply,scan,rect_restrict,restricted_dot]
  rw [add_comm,sum_add_sum_compl]
  rfl

theorem Slice.scan_pair (h : Slice a b n q) (X : Label) (r) (t x : Vec) (s : Finset I) :
    scan (onSet n sᶜ) (restrict F₂ sᶜ (shade a X) * readRow (onSet (b r) sᶜ) t) x =
      (t ⬝ᵥ x) • X r +
      scan (onSet n s) (restrict F₂ s (shade a X) * readRow (onSet (b r) s) t) x := by
  have hv (u : Finset I) : restrict F₂ u (shade a X) * restrict F₂ u (readRow (b r) t) = restrict F₂ u (shade a X * readRow (b r) t) := rfl
  rw [read_restrict,read_restrict,hv,hv,← h.scan_read,← scan_split n _ s,add_assoc,ZModModule.add_self,add_zero]

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}
variable {i j : ↥s} {X Y : Label} {x y : Vec}
variable {v : ↥s}
abbrev spire (d c) (s : Positions) (i : ↥s) := vectorAt (localRow d c s 1) i
abbrev ray (d : Bool) (a : Labels) {s : Positions} (i : ↥s) (X : Label) : Vec :=
  X 1 + shade (trim d a) X i.val • basisVec 1

namespace Patch

variable (h : Patch d a b c s (tile 1 1))
include h

theorem spire_dual (hi : i ∈ edgeV d a s) (j : ↥s) :
    spire d c s i ⬝ᵥ vectorAt (localSide d b s 1) j = (Pi.single i 1 : ↥s → F₂) j := by
  simpa [dotProduct,readRow,Finset.sum_apply,vectorAt,spire] using congrFun (h.local_spike hi) j

theorem spire_ne (hi : i ∈ edgeV d a s) : spire d c s i ≠ 0 := by
  intro he
  have hh := h.spire_dual hi i
  simp [he] at hh

theorem spire_inj (hi : i ∈ edgeV d a s) (hj : j ∈ edgeV d a s)
    (he : spire d c s i = spire d c s j) : i = j := by
  by_contra ht
  have hh := h.spire_dual hi i
  rw [he,h.spire_dual hj] at hh
  simp [ht] at hh

theorem spire_out (hi : i ∈ edgeV d a s) (r k : Axis) :
    localRow d c s r k i = basisVec 1 r * spire d c s i k := by
  have he := h.edge_spike hi
  have hz {t} (ht : t ∈ rows (localRow d c s 2) ⊔ rows (localRow d c s 0)) : t i = 0 := by
    simpa using mem_perp.mp he t ht
  fin_cases r
  · exact (hz (Submodule.mem_sup_right (row_mem _ _))).trans (by simp [basisVec])
  · simp [basisVec,spire,vectorAt]
  exact (hz (Submodule.mem_sup_left (row_mem _ _))).trans (by simp [basisVec])

theorem spire_scan (hi : i ∈ edgeV d a s) (X : Label) (x : Vec) :
    scan (outerN d c s) (shadow d a s X * readRow (outerB d b s 1) (spire d c s i)) x =
      (spire d c s i ⬝ᵥ x) • ray d a i X := by
  have he := h.scheme.priced_zero.slice.scan_pair X 1 (spire d c s i) x s
  rw [show onSet (sideRows d b 1) s = localSide d b s 1 from rfl,h.local_spike hi] at he
  refine he.trans ?_
  unfold ray
  rw [smul_add]
  congr 1
  funext r
  rw [scan,dotProduct,sum_eq_single i]
  · rw [rect_basis]
    simp only [Pi.mul_apply,Pi.single_eq_same,mul_one,Pi.smul_apply,smul_eq_mul]
    change shade (trim d a) X i.val * (∑ j, x j * localRow d c s r j i) = _
    simp only [h.spire_out hi r,dotProduct,Finset.sum_mul,Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    ring
  · intro j _ hj;simp [hj]
  simp

end Patch

/-- The exterior word of `X` is nonzero and private to the group with lost vector `x`. -/
abbrev PrivateAt (d a b s x X) := AtPoint d a b s x (shadow d a s X)

theorem shadow_add (d a s) (X Y : Label) : shadow d a s (X+Y) = shadow d a s X + shadow d a s Y := by
  simp [shadow]

theorem lift_shadow {w} (hw : w ∈ outerD d a s) : ∃ X, shadow d a s X = w := by
  obtain ⟨v,hv,rfl⟩ := hw
  rw [← shade_range] at hv
  obtain ⟨X,rfl⟩ := hv
  exact ⟨X,rfl⟩

theorem Inside.private_span (h : Inside d a b c s) (hc : s.card = 10) {P : Label → Prop}
    (h0 : ∀ X, shadow d a s X = 0 → P X) (ha : ∀ X Y, P X → P Y → P (X+Y))
    (he : ∀ x X, PrivateAt d a b s x X → P X) (X) : P X := by
  let w := shadow d a s X
  let q := outerQ d b s
  let f (x : Vec) := mask (group q x) w
  have hf (x) : f x ∈ outerD d a s := (h.twelve hc).stable.localize x (shadow_mem _ _ _ _)
  choose Y hy using fun x => lift_shadow (hf x)
  have ht (x) : P (Y x) := by
    by_cases hz : f x = 0
    · exact h0 _ ((hy x).trans hz)
    apply he x
    unfold PrivateAt
    rw [hy]
    exact ⟨hf x,hz,by unfold f;rw [mask_support];exact inter_subset_right⟩
  have hs : P (∑ x, Y x) := by
    suffices ∀ t : Finset Vec, P (∑ x ∈ t, Y x) from this _
    intro t
    induction t using Finset.induction_on with
    | empty => simp only [sum_empty];apply h0;simp [shadow]
    | @insert x t hx ih => rw [sum_insert hx];exact ha _ _ (ht x) ih
  have hu : shadow d a s (∑ x, Y x) = w := by
    have hh : shadow d a s (∑ x, Y x) = ∑ x, shadow d a s (Y x) := by simp [shadow,map_sum]
    rw [hh]
    simp only [hy]
    funext i
    simp [Finset.sum_apply,f,mask]
  have hv := ha _ _ (h0 (X + ∑ x, Y x) (by rw [shadow_add,hu];exact ZModModule.add_self _)) hs
  rwa [add_assoc,ZModModule.add_self,add_zero] at hv

def sidePair (X : Label) : Pair := ![X 1 0, X 1 2]

theorem ray_pair (d a) (i : ↥s) (X : Label) :
    ![ray d a i X 0, ray d a i X 2] = sidePair X := by
  simp [sidePair,ray,basisVec]

theorem hit_vector {v : Vec} (hv : v ≠ 0) : ∃ t, v ⬝ᵥ t = 1 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  exact ⟨basisVec j,by simpa [basisVec] using (bits _).resolve_left hj⟩

namespace Patch

variable (h : Patch d a b c s (tile 1 1))
include h

theorem has_edge : (edgeV d a s).Nonempty := by
  obtain ⟨_,ha,hb⟩ := h.edge_size
  exact card_pos.mp (by omega)

theorem side_zero (hz : shadow d a s X = 0) : sidePair X = 0 := by
  obtain ⟨i,hi⟩ := h.has_edge
  obtain ⟨t,ht⟩ := hit_vector (h.spire_ne hi)
  have he := h.spire_scan hi X t
  rw [hz,zero_mul,ht,one_smul] at he
  rw [← ray_pair d a i,← he]
  ext k
  fin_cases k <;> simp [scan]

theorem side_witness : ∃ x X, PrivateAt d a b s x X ∧ sidePair X ≠ 0 := by
  by_contra! hh
  have he := h.private_span h.triangular_ten (P := fun X => sidePair X = 0)
    (fun _ hz => h.side_zero hz) (by intro X Y hx hy;exact (show sidePair (X+Y) = sidePair X + sidePair Y by
      ext k;fin_cases k <;> rfl).trans (by rw [hx,hy,zero_add])) hh (fun _ => fun _ => 1)
  exact absurd he (by decide)

theorem side_one (hx : PrivateAt d a b s x X) (hn : sidePair X ≠ 0)
    (hi : i ∈ edgeV d a s) : spire d c s i ⬝ᵥ x = 1 := by
  apply (bits _).resolve_left
  intro hz
  obtain ⟨t,ht⟩ := hit_vector (h.spire_ne hi)
  have he := (h.twelve h.triangular_ten).own_zero
    (ExteriorTen.LocalWord.home hx (readRow (outerB d b s 1) (spire d c s i)))
    (by rw [h.spire_scan hi,hz,zero_smul]) t
  rw [h.spire_scan hi,ht,one_smul] at he
  apply hn
  rw [← ray_pair d a i,he]
  ext k;fin_cases k <;> rfl

theorem side_other (X : Label) : ∃ y Y, PrivateAt d a b s y Y ∧ sidePair Y ≠ 0 ∧ sidePair Y ≠ sidePair X := by
  by_contra! hh
  have he := h.private_span h.triangular_ten (P := fun Y => sidePair Y = 0 ∨ sidePair Y = sidePair X)
    (fun _ hz => .inl (h.side_zero hz)) (by
      intro A B ha hb
      rw [show sidePair (A+B) = sidePair A + sidePair B by ext k;fin_cases k <;> rfl]
      rcases ha with ha|ha <;> rcases hb with hb|hb <;> simp [ha,hb,ZModModule.add_self])
    (fun y Y hy => or_iff_not_imp_left.mpr (hh y Y hy))
  have ht := (he (fun _ => basisVec 0)).resolve_left (by decide)
  have hu := (he (fun _ => basisVec 2)).resolve_left (by decide)
  exact absurd (ht.trans hu.symm) (by decide)

theorem side_diff (hx : PrivateAt d a b s x X) (hy : PrivateAt d a b s y Y)
    (hn : sidePair X ≠ sidePair Y) : x ≠ y := by
  rintro rfl
  have he := (h.twelve h.triangular_ten).single hx hy
  have hz := h.side_zero (X := X+Y) (by rw [shadow_add,he,ZModModule.add_self])
  rw [show sidePair (X+Y) = sidePair X + sidePair Y by ext k;fin_cases k <;> rfl] at hz
  exact hn (add_right_cancel (hz.trans (ZModModule.add_self _).symm))

theorem side_three (hx : PrivateAt d a b s x X) (hn : sidePair X ≠ 0) :
    (support (shadow d a s X)).card = 3 := by
  obtain ⟨y,Y,hy,hm,hd⟩ := h.side_other X
  have H := h.twelve h.triangular_ten
  have hl := H.big _ hx.mem hx.nz
  by_contra hh
  obtain ⟨i,hi⟩ := h.has_edge
  have he := h.spire_scan hi Y x
  rw [h.side_one hx hn hi,one_smul] at he
  apply hm
  rw [← ray_pair d a i,← he]
  have hz (r) : scan (outerN d c s) (shadow d a s Y * readRow (outerB d b s 1) (spire d c s i)) x r = 0 := by
    apply sum_eq_zero
    intro k _
    by_cases hk : k ∈ group (outerQ d b s) x
    · exact mul_eq_zero_of_left (ExteriorTen.LocalWord.away hy (h.side_diff hy hx hd).symm _ k hk) _
    exact mul_eq_zero_of_right _ (H.point_kills hx (by omega) _ _ hk)
  rw [hz,hz];ext k;fin_cases k <;> rfl

omit h in
theorem ray_ne (hn : sidePair X ≠ 0) (d a) (i : ↥s) : ray d a i X ≠ 0 := by
  intro he
  apply hn
  rw [← ray_pair d a i,he]
  ext k;fin_cases k <;> rfl

theorem edge_unique (hi : i ∈ edgeV d a s) (hj : j ∈ edgeV d a s) : i = j := by
  obtain ⟨x,X,hx,hn⟩ := h.side_witness
  obtain ⟨y,Y,hy,hm,hd⟩ := h.side_other X
  have H := h.twelve h.triangular_ten
  let f (k : ↥s) := shadow d a s X * readRow (outerB d b s 1) (spire d c s k)
  let n := outerN d c s
  have hr {k} (hk : k ∈ edgeV d a s) (t : Vec) :
      scan n (f k) t = (spire d c s k ⬝ᵥ t) • ray d a k X := h.spire_scan hk X t
  have eq := H.remote_line hy (ExteriorTen.LocalWord.away hx (h.side_diff hy hx hd)
    (readRow (outerB d b s 1) (spire d c s i))) (ExteriorTen.LocalWord.away hx (h.side_diff hy hx hd)
    (readRow (outerB d b s 1) (spire d c s j)))
  have he : scan n (f i) y = scan n (f j) y := by
    apply eq <;> rw [h.spire_scan (by assumption),h.side_one hy hm (by assumption),one_smul] <;>
      exact ray_ne hn _ _ _
  rw [hr hi,hr hj,h.side_one hy hm hi,h.side_one hy hm hj,one_smul,one_smul] at he
  have ht (t : Vec) : scan n (f i + f j) t = 0 := by
    apply H.own_zero (x := x)
    · intro k hk
      simp only [Pi.add_apply,f,ExteriorTen.LocalWord.home hx _ k hk,add_zero]
    rw [scan_add,hr hi,hr hj,h.side_one hx hn hi,h.side_one hx hn hj,he,ZModModule.add_self]
  apply h.spire_inj hi hj
  funext k
  have hu := ht (basisVec k)
  rw [scan_add,hr hi,hr hj,he,basisVec,dotProduct_single,dotProduct_single,mul_one,mul_one,
    ← add_smul] at hu
  exact add_right_cancel (((smul_eq_zero.mp hu).resolve_right (ray_ne hn _ _ _)).trans
    (ZModModule.add_self _).symm)

theorem sizes : (edgeV d a s).card = 1 ∧ (edgeU d a s).card = 2 := by
  obtain ⟨_,ha,hb⟩ := h.edge_size
  have he : (edgeV d a s).card ≤ 1 := card_le_one.mpr (fun _ hi _ hj => h.edge_unique hi hj)
  omega

end Patch

abbrev firstAt (d b) {s : Positions} (i : ↥s) := vectorAt (localSide d b s 0) i
abbrev secondAt (d b) {s : Positions} (i : ↥s) := vectorAt (localSide d b s 1) i
abbrev ridge (d b c) {s : Positions} (v i : ↥s) := spire d c s v ⬝ᵥ firstAt d b i

namespace Patch

variable (h : Patch d a b c s (tile 1 1))
include h

theorem unique_mask (hv : v ∈ edgeV d a s) :
    cornerX d a s * cornerZ d a s = cornerZ d a s + Pi.single v 1 := by
  funext k
  by_cases hk : k = v
  · subst k
    obtain ⟨hx,_,hz⟩ := h.edge_bits hv
    simp [hx,hz,CharTwo.add_self_eq_zero]
  by_cases hx : cornerX d a s k = 0
  · have hz : cornerZ d a s k = 0 := by
      rcases h.off_x k hx with hh|hh
      · exact absurd (h.edge_unique (i := k) (by simp [edgeV,arc,hx,hh]) hv) hk
      exact hh.2
    simp [hz,hk]
  simp [(bits _).resolve_left hx,hk]

theorem split_read (hv : v ∈ edgeV d a s) (j k : Axis) :
    (cornerX d a s * localRow d c s 1 k) ⬝ᵥ (cornerZ d a s * localSide d b s 1 j) =
      (if j = k then 1 else 0) + spire d c s v k * secondAt d b v j := by
  let z := cornerZ d a s
  let x := cornerX d a s
  let l := localRow d c s 1 k
  let t := localSide d b s 1 j
  have he : (x * l) ⬝ᵥ (z * t) = ((x * z) * t) ⬝ᵥ l := by
    simp [dotProduct,mul_left_comm,mul_comm]
  rw [he,h.unique_mask hv,add_mul,add_dotProduct,h.angle.readZ]
  simp [l,t,dotProduct,Pi.single_apply,ite_mul,spire,secondAt,vectorAt,mul_comm]

theorem split_side (hv : v ∈ edgeV d a s) (hi : i ∈ arc (cornerX d a s) (cornerZ d a s)) :
    firstAt d b i = ridge d b c v i • secondAt d b v +
      (1 + cornerZ d a s i) • secondAt d b i := by
  funext j
  have hz : cornerZ d a s * localSide d b s 1 j ∈
      leftover (localRow d c s 2) (rows (localRow d c s 0)) :=
    h.angle.mixed (Submodule.mul_mem_mul (row_mem _ 1) (row_mem (flat (localSide d b s)) (1,j)))
  have he := h.angle.recover hz i
  have hh (k) : (cornerZ d a s * localRow d c s 1 k) ⬝ᵥ (cornerZ d a s * localSide d b s 1 j) =
      if j = k then 1 else 0 := by
    have hu := h.angle.readZ 1 j k
    simp only [true_and,eq_self] at hu
    rw [← hu]
    apply sum_congr rfl
    intro t _
    rcases bits (cornerZ d a s t) with ht|ht <;> simp [ht,mul_comm]
  have hi' : ¬ (cornerX d a s i = 0 ∧ cornerZ d a s i = 0) := by
    rintro ⟨ha,hb⟩;simp [arc,ha,hb] at hi
  simp only [ite_eq_right hi',h.split_read hv,hh,add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,mem_univ,ite_true,Pi.mul_apply] at he
  simp only [ridge,firstAt,secondAt,vectorAt,Pi.add_apply,Pi.smul_apply,smul_eq_mul,dotProduct,
    Finset.sum_mul,add_mul,one_mul]
  simp only [secondAt,vectorAt,mul_right_comm (spire d c s v _) (localSide d b s 1 j v)] at he
  exact (show ∀ a b c d : F₂, d = a+b+c → a = b+(c+d) by decide) _ _ _ _ he

end Patch

end Lemmata.MatmulRank23.Binary
