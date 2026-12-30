module

public import Lemmata.MatmulRank23.Binary.PrivateColumn

@[expose] public section

/-!
# Cost of a triple of tests

The tangent and cyclic pencil inequalities extend to three tests when their long rows span
the full three-dimensional space.
-/

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂}
    {s : Finset I} {X Y : Label}

/-- The tangent or cyclic row identities that give the extra dimension estimate for a pencil. -/
def Costly (X Y : Label) : Prop :=
  ∃ v w : Pair, applyLabel v Y ≠ 0 ∧ applyLabel w X = applyLabel v Y ∧
    (applyLabel v X = 0 ∨
      (applyLabel v X = applyLabel w X + applyLabel w Y ∧
       applyLabel v X ≠ 0 ∧ applyLabel v X ≠ applyLabel w X))

variable (h : Slice a b n q)

include h in
theorem Slice.probe_read (X : Label) (v : Pair) (j i k : Axis) :
    (shade a X * probe b v j) ⬝ᵥ n (i,k) =
      if j = k then applyLabel v X i else 0 := by
  have hw : shade a X ∈ plane a := shade_range ▸ LinearMap.mem_range_self _ _
  have he := h.probe_column hw v (Pi.single i 1) j k
  simpa [column,Pi.single_apply,ite_smul,h.paint_shade] using he

def reply (b : PlaneRows F₂ I) (s : Finset I) (v : Pair) (f : Vec) (z : s → F₂) :=
  (∑ j, f j • onSet (probe b v) s j) + z

include h in
theorem Slice.reply_read (hx : SupportedOn s (shade a X)) (v : Pair) (f : Vec)
    {z} (hz : z ∈ puncture (rows q) s) (i j : Axis) :
    (restrict F₂ s (shade a X) * reply b s v f z) ⬝ᵥ onSet n s (i,j) =
      f j * applyLabel v X i := by
  obtain ⟨z,hz,rfl⟩ := hz
  have hw : shade a X ∈ plane a := shade_range ▸ LinearMap.mem_range_self _ _
  have he : (shade a X * z) ⬝ᵥ n (i,j) = 0 := (dotProduct_comm _ _).trans
    (h.orthogonal (Submodule.mul_mem_mul hw hz) _ (row_mem n _))
  simp [reply,mul_add,add_dotProduct,Finset.mul_sum,sum_dotProduct,
    smul_dotProduct,onSet,restricted_triple hx,h.probe_read,he,mul_ite]

omit [Fintype I] in
theorem perp_on {f : s → F₂} (h : ∀ i j, f ⬝ᵥ onSet n s (i,j) = 0) :
    f ∈ perp (puncture (rows n) s) := by
  rw [← rows_onSet]
  intro z hz
  exact (dotProduct_comm _ _).trans (dot_zero_rows (fun ⟨i,j⟩ => h i j) hz)

include h in
theorem Slice.tangent_price (hx : SupportedOn s (shade a X)) (hy : SupportedOn s (shade a Y))
    (hc : ∀ i ∈ s, shade a X i ≠ 0 ∨ shade a Y i ≠ 0)
    {v w : Pair} (hv : applyLabel v Y ≠ 0) (he : applyLabel w X = applyLabel v Y)
    (hz : applyLabel v X = 0) :
    width (rows n) s + 3 + width (rows q) s ≤ s.card := by
  let D := rows (onSet (probe b v) s) ⊔ puncture (rows q) s
  have hr (u) (hu : u ∈ D) :
      ∃ (f : Vec), ∃ z, z ∈ puncture (rows q) s ∧ u = reply b s v f z := by
    obtain ⟨t,ht,z,hz,rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp ht
    exact ⟨f,z,hz,rfl⟩
  have hd : finrank F₂ D = 3 + width (rows q) s := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    have hi := (bits _).resolve_left hi
    let L (j : Axis) := restrict F₂ s (shade a Y * n (i,j))
    have hh (j) (f : s → F₂) : L j ⬝ᵥ f =
        (restrict F₂ s (shade a Y) * f) ⬝ᵥ onSet n s (i,j) := by
      change (restrict F₂ s (shade a Y) * onSet n s (i,j)) ⬝ᵥ f = _
      simp [dotProduct,mul_right_comm]
    have h1 (j k) : L j ⬝ᵥ onSet (probe b v) s k = if j = k then 1 else 0 := by
      rw [hh,onSet,Function.comp_apply,onSet,Function.comp_apply,restricted_triple hy,h.probe_read,hi];simp [eq_comm]
    have h2 (j) : ∀ z ∈ puncture (rows q) s, L j ⬝ᵥ z = 0 := by
      intro z hzz
      rw [hh]
      simpa [reply] using h.reply_read hy v 0 hzz i j
    rw [show D = _ from rfl,dual_extra h1 h2,Fintype.card_fin]
  rw [add_assoc,← hd,← Fintype.card_coe]
  apply jet_cost (x := restrict F₂ s (shade a X)) (y := restrict F₂ s (shade a Y)) (fun i => hc i i.property)
  · intro u hu
    obtain ⟨f,z,hz',rfl⟩ := hr u hu
    exact perp_on fun i j => by rw [h.reply_read hx v f hz',hz];simp
  intro u hu
  obtain ⟨f,z,hz',rfl⟩ := hr u hu
  refine ⟨reply b s w f z,perp_on fun i j => ?_⟩
  rw [add_dotProduct,h.reply_read hy v f hz',h.reply_read hx w f hz',he,CharTwo.add_self_eq_zero]

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂}
    {s : Finset I} {X Y : Label}

omit [Fintype I] in
theorem cyclic_inj {x y : I → F₂} (hc : ∀ i, x i ≠ 0 ∨ y i ≠ 0)
    {u t U T : I → F₂} (h : x*t + y*u = x*T + y*U)
    (h' : y*t + (x+y)*u = y*T + (x+y)*U) : u = U ∧ t = T := by
  have aux : ∀ a b c d e f : F₂, (a ≠ 0 ∨ b ≠ 0) →
      a*d + b*c = a*f + b*e → b*d + (a+b)*c = b*f + (a+b)*e → c = e ∧ d = f := by decide
  have he (i) := aux (x i) (y i) (u i) (t i) (U i) (T i) (hc i) (congrFun h i) (congrFun h' i)
  exact ⟨funext fun i => (he i).1,funext fun i => (he i).2⟩

theorem pair_coords {x y : Vec} (hx : x ≠ 0) (hy : y ≠ 0) (he : x ≠ y)
    {a b c d : F₂} (h : ∀ i, a*x i + b*y i = c*x i + d*y i) : a = c ∧ b = d := by
  let f : Label := ![x,y]
  have hi := Fintype.linearIndependent_iff.mp
    (Planar.independent (x := f) ⟨hx,hy,he⟩) ![a-c,b-d] (by
      funext i
      simp only [Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply,smul_eq_mul,f,
        Matrix.cons_val_zero,Matrix.cons_val_one,Pi.zero_apply]
      linear_combination h i)
  exact ⟨sub_eq_zero.mp (hi 0),sub_eq_zero.mp (hi 1)⟩

variable (h : Slice a b n q)

include h in
theorem Slice.cyclic_price (hx : SupportedOn s (shade a X)) (hy : SupportedOn s (shade a Y))
    (hc : ∀ i ∈ s, shade a X i ≠ 0 ∨ shade a Y i ≠ 0)
    {v w : Pair} (hv : applyLabel v Y ≠ 0) (he : applyLabel w X = applyLabel v Y)
    (hz : applyLabel v X = applyLabel w X + applyLabel w Y)
    (h1 : applyLabel v X ≠ 0) (h2 : applyLabel v X ≠ applyLabel w X) :
    width (rows n) s + 3 + width (rows q) s ≤ s.card := by
  classical
  let x := restrict F₂ s (shade a X)
  let y := restrict F₂ s (shade a Y)
  let Q := puncture (rows q) s
  let R := perp (puncture (rows n) s)
  let A := Vec × Vec × Q × Q
  let u := fun z : A => reply b s v z.1 z.2.2.1 + reply b s w z.2.1 0
  let t := fun z : A => reply b s v z.2.1 z.2.2.2 + reply b s w (z.1+z.2.1) 0
  have hz' : applyLabel w Y = applyLabel v X + applyLabel w X := by
    rw [hz,add_comm (applyLabel w X),add_assoc,ZModModule.add_self,add_zero]
  have hu (z : A) (i j) : (x * u z) ⬝ᵥ onSet n s (i,j) =
      z.1 j * applyLabel v X i + z.2.1 j * applyLabel w X i := by
    unfold x u
    rw [mul_add,add_dotProduct,h.reply_read hx v _ z.2.2.1.property,h.reply_read hx w _ Q.zero_mem]
  have hu' (z : A) (i j) : (y * u z) ⬝ᵥ onSet n s (i,j) =
      z.1 j * applyLabel v Y i + z.2.1 j * applyLabel w Y i := by
    unfold y u
    rw [mul_add,add_dotProduct,h.reply_read hy v _ z.2.2.1.property,h.reply_read hy w _ Q.zero_mem]
  have ht (z : A) (i j) : (x * t z) ⬝ᵥ onSet n s (i,j) =
      z.2.1 j * applyLabel v X i + (z.1 j + z.2.1 j) * applyLabel w X i := by
    unfold x t
    rw [mul_add,add_dotProduct,h.reply_read hx v _ z.2.2.2.property,h.reply_read hx w _ Q.zero_mem];rfl
  have ht' (z : A) (i j) : (y * t z) ⬝ᵥ onSet n s (i,j) =
      z.2.1 j * applyLabel v Y i + (z.1 j + z.2.1 j) * applyLabel w Y i := by
    unfold y t
    rw [mul_add,add_dotProduct,h.reply_read hy v _ z.2.2.2.property,h.reply_read hy w _ Q.zero_mem];rfl
  have hr (z : A) : x*t z + y*u z ∈ R := by
    refine perp_on fun i j => ?_
    rw [add_dotProduct,ht,hu',hz',he,CharTwo.add_eq_zero];simp only [Pi.add_apply];ring
  have hr' (z : A) : y*t z + (x+y)*u z ∈ R := by
    refine perp_on fun i j => ?_
    rw [add_mul,add_dotProduct,add_dotProduct,ht',hu,hu',hz',he,CharTwo.add_eq_zero]
    simp only [Pi.add_apply];ring
  let F : A → R × R := fun z => (⟨_,hr z⟩,⟨_,hr' z⟩)
  have hi : Function.Injective F := by
    rintro ⟨f,g,a₁,b₁⟩ ⟨f',g',a₂,b₂⟩ hh
    have hc' (i : s) : x i ≠ 0 ∨ y i ≠ 0 := hc i i.property
    obtain ⟨h3,h4⟩ := cyclic_inj hc' (u := u (f,g,a₁,b₁)) (t := t (f,g,a₁,b₁))
      (U := u (f',g',a₂,b₂)) (T := t (f',g',a₂,b₂))
      (congrArg (fun z : R × R => z.1.val) hh) (congrArg (fun z : R × R => z.2.val) hh)
    have h5 (j) : f j = f' j ∧ g j = g' j := by
      apply pair_coords h1 (he.symm ▸ hv) h2
      intro i
      exact (hu (f,g,a₁,b₁) i j).symm.trans (by rw [h3,hu])
    obtain rfl : f = f' := funext fun j => (h5 j).1
    obtain rfl : g = g' := funext fun j => (h5 j).2
    have ha : a₁ = a₂ := Subtype.ext (add_left_cancel (add_right_cancel h3))
    have hb : b₁ = b₂ := Subtype.ext (add_left_cancel (add_right_cancel h4))
    rw [ha,hb]
  have hh := Fintype.card_le_of_injective _ hi
  unfold A at hh
  simp only [Fintype.card_prod] at hh
  simp only [binary_size,← pow_add] at hh
  have hd : finrank F₂ Vec = 3 := by rw [finrank_pi,Fintype.card_fin]
  have hh := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh
  have hp : finrank F₂ R + width (rows n) s = s.card :=
    (perp_dim _).trans (Fintype.card_coe _)
  change _ + _ + finrank F₂ Q ≤ _
  omega

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂}
    {s : Finset I} {X Y Z : Label}

def FullTriple (X Y Z : Label) : Prop :=
  ∀ l : Vec, (∀ r, X r ⬝ᵥ l = 0) → (∀ r, Y r ⬝ᵥ l = 0) → (∀ r, Z r ⬝ᵥ l = 0) → l = 0

def tripleSet (a : PlaneRows F₂ I) (X Y Z : Label) :=
  support (shade a X) ∪ support (shade a Y) ∪ support (shade a Z)

variable (h : Slice a b n q)
include h

omit [DecidableEq I] in
theorem Slice.shade_combine (X : Label) (r j) (c : Axis × Axis → F₂) :
    (shade a X * b r j) ⬝ᵥ combine n c = X r ⬝ᵥ (fun i => c (i,j)) := by
  have hw : shade a X ∈ plane a := shade_range ▸ LinearMap.mem_range_self _ _
  simp [combine,Fintype.sum_prod_type,dotProduct_sum,dotProduct_smul,
    h.paint_apply hw,h.paint_shade,smul_eq_mul,dotProduct_comm (X r)]
  rfl

theorem Slice.long_nine (hf : FullTriple X Y Z) :
    9 ≤ width (rows n) (tripleSet a X Y Z) := by
  by_contra! hlt
  obtain ⟨c,hc,hz⟩ := absent hlt
  have he (T : Label) (ht : support (shade a T) ⊆ tripleSet a X Y Z) (j r) :
      T r ⬝ᵥ (fun i => c (i,j)) = 0 := by
    rw [← h.shade_combine]
    apply sum_eq_zero
    intro k _
    by_cases hk : shade a T k = 0
    · simp [hk]
    rw [hz k (ht (mem_support.mpr hk)),mul_zero]
  apply hc
  funext p
  exact congrFun (hf (fun i => c (i,p.2)) (he X (subset_union_left.trans subset_union_left) _)
    (he Y (subset_union_right.trans subset_union_left) _) (he Z subset_union_right _)) p.1

theorem Slice.costly_price (hc : Costly X Y) :
    let t := support (shade a X) ∪ support (shade a Y)
    width (rows n) t + 3 + width (rows q) t ≤ t.card := by
  intro t
  have hx : SupportedOn t (shade a X) := fun i hi =>
    not_not.mp fun ht => hi (mem_union_left _ (mem_support.mpr ht))
  have hy : SupportedOn t (shade a Y) := fun i hi =>
    not_not.mp fun ht => hi (mem_union_right _ (mem_support.mpr ht))
  have hcov (i) (hi : i ∈ t) : shade a X i ≠ 0 ∨ shade a Y i ≠ 0 :=
    (mem_union.mp hi).imp mem_support.mp mem_support.mp
  obtain ⟨v,w,hv,he,hz|⟨hz,h1,h2⟩⟩ := hc
  · exact h.tangent_price hx hy hcov hv he hz
  exact h.cyclic_price hx hy hcov hv he hz h1 h2

theorem Slice.triple_price (hc : Costly X Y) (hf : FullTriple X Y Z)
    (hq : ∀ s : Finset I, 10 < s.card → 0 < width (rows q) s) :
    13 ≤ (tripleSet a X Y Z).card := by
  let t := tripleSet a X Y Z
  have ht : Covered (plane a) t := by
    intro i hi
    have hu (W : Label) (hs : support (shade a W) ⊆ t) (hi : i ∈ support (shade a W)) :
        ∃ w ∈ shorten (plane a) tᶜ, w i ≠ 0 := by
      exact ⟨_,mem_shorten.mpr ⟨shade_range ▸ LinearMap.mem_range_self _ W,fun j hj =>
        not_not.mp fun hn => mem_compl.mp hj (hs (mem_support.mpr hn))⟩,mem_support.mp hi⟩
    rcases mem_union.mp hi with h|h
    · exact (mem_union.mp h).elim (hu X (subset_union_left.trans subset_union_left))
        (hu Y (subset_union_right.trans subset_union_left))
    exact hu Z subset_union_right h
  have hh := h.local_cost (k := 3) ht ⟨_,subset_union_left,h.costly_price hc⟩
  have hn : 9 ≤ width (rows n) t := h.long_nine hf
  have := hq t (by omega)
  change 13 ≤ t.card
  omega

end Lemmata.MatmulRank23.Binary.Code
