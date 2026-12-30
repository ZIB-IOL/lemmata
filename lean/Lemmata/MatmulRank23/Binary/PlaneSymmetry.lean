module

public import Lemmata.MatmulRank23.Binary.PlaneBits

@[expose] public section

/-!
# Changing coordinates in the two equations

Fix the first generator with rows 100 and 010. The transformations of the second generator
preserve feasibility and fix this first generator.
-/

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂}
    {s : Finset I} {A B : Label}

def dualTwo (y z : Pair) : Cell := ![![z 1,z 0],![y 1,y 0]]

def shortRows (M : Cell) (a : PlaneRows F₂ I) : PlaneRows F₂ I := fun i => probe a (M i)

theorem dual_rule {y z : Pair} (hy : y ≠ 0) (hz : z ≠ 0) (hd : y ≠ z) (i j : Fin 2) :
    dualTwo y z i ⬝ᵥ (![y,z] : Cell) j = if i = j then 1 else 0 := by
  have he : detPair y z = 1 := (bits _).resolve_left fun h => hd (detPair_zero _ _ hy hz h)
  unfold detPair at he
  fin_cases i <;> fin_cases j <;> simp [dualTwo,dotProduct,mul_comm,add_comm,CharTwo.add_self_eq_zero] <;>
    simpa [add_comm,mul_comm] using he

omit [DecidableEq I] in
theorem Slice.short_move (h : Slice a b n q) {M N : Cell}
    (hd : ∀ i j, M i ⬝ᵥ N j = if i = j then 1 else 0) :
    Slice (shortRows M a) (shortRows N b) n q := by
  constructor
  · intro r s i j k
    by_cases he : (i,j) = k
    · simp [shortRows,probe,add_mul,mul_add,add_dotProduct,
        smul_dotProduct,h.pairing,he]
      simpa [dotProduct,mul_comm] using hd r s
    simp [shortRows,probe,add_mul,mul_add,add_dotProduct,
      smul_dotProduct,h.pairing,he]
  intro r i j k
  simp [shortRows,probe,add_mul,add_dotProduct,smul_dotProduct,h.rel]

omit [DecidableEq I] [Fintype I] in
theorem shade_simple_short (a : PlaneRows F₂ I) (M : Cell) (z : Pair) (f : Vec) :
    shade (shortRows M a) (simpleLabel z f) = shade a (simpleLabel (mix M z) f) := by
  simp only [shade,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_prod_type,flat,
    simpleLabel,shortRows,probe,smul_sum,mix,sum_mul,sum_smul,smul_smul]
  rw [show (∑ r, ∑ i, ∑ l, (z r * f i * M r l) • a l i) =
    ∑ l, ∑ i, ∑ r, (z r * f i * M r l) • a l i by
      conv_lhs => arg 2; ext; rw [sum_comm]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm]
  simp [mul_comm,mul_left_comm]

theorem Priced.short_move (h : Priced a b n q) {M N : Cell}
    (hd : ∀ i j, M i ⬝ᵥ N j = if i = j then 1 else 0) :
    Priced (shortRows M a) (shortRows N b) n q := by
  refine ⟨h.slice.short_move hd,h.physical,?_⟩
  intro z hz f g hf hg hfg
  rw [shade_simple_short,shade_simple_short]
  apply h.pencil _ _ _ _ hf hg hfg
  intro he
  have hh : mix M z = ∑ r, z r • M r := by ext; simp [mix,Finset.sum_apply,mul_comm]
  apply hz
  funext i
  have hr := congrArg (· ⬝ᵥ N i) (hh.symm.trans he)
  fin_cases i <;> simpa [sum_dotProduct,smul_dotProduct,hd] using hr

def shear3 (t u : F₂) (v : Vec) : Vec := ![v 0 + t*v 2, v 1 + u*v 2, v 2]

def sheared (t u : F₂) (B : Label) : Label := fun i => shear3 t u (B i)

noncomputable def inFrame (e : Frame) (X : Label) : Label := fun i => e.equivFun (X i)

theorem inFrame_zero (e : Frame) : inFrame e 0 = 0 := by ext; simp [inFrame]

theorem inFrame_add (e : Frame) (A B : Label) :
    inFrame e (A + B) = inFrame e A + inFrame e B := by ext; simp [inFrame]

theorem inFrame_inj (e : Frame) : Function.Injective (inFrame e) :=
  fun _ _ h => funext fun i => e.equivFun.injective (congrFun h i)

theorem inFrame_planar (e : Frame) (A : Label) : Planar (inFrame e A) ↔ Planar A := by
  simp [Planar,inFrame]

theorem Planar.normalize (h : Planar A) : ∃ e : Frame, inFrame e A = bitLabel 17 := by
  obtain ⟨e,he,hf⟩ := Planar.frame (x := ![A 1,A 0]) ⟨h.2.1,h.1,h.2.2.symm⟩
  change e 0 = A 0 at he
  change e 1 = A 1 at hf
  refine ⟨e,?_⟩
  funext i j
  fin_cases i <;> simp only [inFrame,Fin.zero_eta,Fin.mk_one,← he,← hf,Basis.equivFun_self]
  all_goals fin_cases j <;> decide

omit [DecidableEq I] [Fintype I] in
theorem EquationsOn.frame (h : EquationsOn a s A B) (e : Frame) :
    EquationsOn (reframe e a) s (inFrame e A) (inFrame e B) := by
  intro i hi
  have he : label (reframe e a) i = inFrame e (label a i) := by
    funext j k
    exact reframe_entry e a j k i
  rw [he]
  rcases h i hi with hh|hh|hh|hh <;> simp [inTwo,hh,inFrame_zero,inFrame_add]

noncomputable def shearEquiv (t u : F₂) : Vec ≃ₗ[F₂] Vec :=
  let hi : Function.Involutive (shear3 t u) := by
    intro x
    funext i
    fin_cases i <;> simp [shear3,add_assoc,CharTwo.add_self_eq_zero]
  { toFun := shear3 t u
    invFun := shear3 t u
    left_inv := hi
    right_inv := hi
    map_add' := by
      intro x y
      funext i
      fin_cases i <;> simp [shear3,mul_add,add_add_add_comm]
    map_smul' := by
      intro r x
      funext i
      fin_cases i <;> simp [shear3,mul_add,mul_left_comm] }

theorem shear_frame (t u : F₂) : ∃ e : Frame, ∀ X, inFrame e X = sheared t u X := by
  refine ⟨(Pi.basisFun F₂ Axis).map (shearEquiv t u).symm,?_⟩
  intro X
  funext i j
  simp [inFrame,sheared,shearEquiv]; rfl

def rowAct (M : Cell) (A : Label) : Label := fun i => applyLabel (M i) A

omit [DecidableEq I] [Fintype I] in
theorem EquationsOn.acted (h : EquationsOn a s A B) (M : Cell) :
    EquationsOn (shortRows M a) s (rowAct M A) (rowAct M B) := by
  intro i hi
  have he : label (shortRows M a) i = rowAct M (label a i) := by
    funext j k
    simp [label,shortRows,probe,rowAct,applyLabel]
  have h0 : rowAct M 0 = 0 := by ext; simp [rowAct,applyLabel]
  have h1 : rowAct M (A+B) = rowAct M A + rowAct M B := by
    ext; simp [rowAct,applyLabel,mul_add,add_add_add_comm]
  rw [he]
  rcases h i hi with hh|hh|hh|hh <;> simp [inTwo,hh,h0,h1]

theorem rowAct_simple (M : Cell) (z : Pair) (l : Vec) :
    rowAct M (simpleLabel z l) = simpleLabel (fun i => M i ⬝ᵥ z) l := by
  ext; simp [rowAct,applyLabel,simpleLabel,dotProduct,add_mul,mul_assoc]

theorem inFrame_simple (e : Frame) (z : Pair) (l : Vec) :
    inFrame e (simpleLabel z l) = simpleLabel z (e.equivFun l) := by
  funext i
  change e.equivFun (z i • l) = z i • e.equivFun l
  exact map_smul _ _ _

theorem long_basis {l m : Vec} (hl : l ≠ 0) (hm : m ≠ 0) (hd : l ≠ m) :
    ∃ e : Frame, e 2 = l ∧ e 1 = m := by
  obtain ⟨e,h1,h2⟩ := Planar.frame (x := ![m,l]) ⟨hm,hl,hd.symm⟩
  refine ⟨e.reindex (Equiv.swap 0 2),?_,?_⟩
  · simpa using h1
  · simpa [Equiv.swap_apply_def] using h2

omit [DecidableEq I] [Fintype I] in
theorem EquationsOn.normal {l m : Vec} {y z : Pair}
    (h : EquationsOn a s (simpleLabel y l) (simpleLabel z m))
    (hy : y ≠ 0) (hz : z ≠ 0) (hd : y ≠ z)
    {e : Frame} (hl : e 2 = l) (hm : e 1 = m) :
    EquationsOn (reframe e (shortRows (dualTwo y z) a)) s (bitLabel 4) (bitLabel 16) := by
  have H := (h.acted (dualTwo y z)).frame e
  have h1 (i) : dualTwo y z i ⬝ᵥ y = if i = 0 then 1 else 0 := dual_rule hy hz hd i 0
  have h2 (i) : dualTwo y z i ⬝ᵥ z = if i = 1 then 1 else 0 := dual_rule hy hz hd i 1
  rw [rowAct_simple,rowAct_simple,inFrame_simple,inFrame_simple,← hl,← hm,
    funext h1,funext h2] at H
  convert H using 1
  all_goals funext i j; simp only [simpleLabel,Basis.equivFun_self]; fin_cases i <;> fin_cases j <;> decide

omit [DecidableEq I] [Fintype I] in
theorem EquationsOn.flip (h : EquationsOn a s A B) : EquationsOn a s B A := by
  intro i hi
  rcases h i hi with hh|hh|hh|hh <;> simp [inTwo,hh,add_comm]

omit [DecidableEq I] [Fintype I] in
theorem EquationsOn.shift (h : EquationsOn a s A B) : EquationsOn a s A (A+B) := by
  intro i hi
  have he : A + (A+B) = B := by rw [← add_assoc,ZModModule.add_self,zero_add]
  unfold inTwo
  rw [he]
  rcases h i hi with hh|hh|hh|hh <;> simp [hh]

/-- The two row operations used here are involutions. Act on the
first two columns on the right by the same matrix to preserve [I|0]. -/
def rightTwo (M : Cell) (v : Vec) : Vec :=
  ![v 0 * M 0 0 + v 1 * M 1 0, v 0 * M 0 1 + v 1 * M 1 1, v 2]

def conjugate (M : Cell) (B : Label) : Label := fun i => rightTwo M (rowAct M B i)

def swapRows : Cell := ![![0,1],![1,0]]
def addRows : Cell := ![![1,0],![1,1]]

theorem right_frame (M : Cell) (hi : Function.Involutive (rightTwo M)) :
    ∃ e : Frame, ∀ B, inFrame e (rowAct M B) = conjugate M B := by
  let L : Vec ≃ₗ[F₂] Vec :=
    { toFun := rightTwo M
      invFun := rightTwo M
      left_inv := hi
      right_inv := hi
      map_add' := by
        intro x y;funext i
        fin_cases i <;> simp [rightTwo,add_mul,add_add_add_comm]
      map_smul' := by
        intro r x;funext i
        fin_cases i <;> simp [rightTwo,mul_add,mul_assoc] }
  refine ⟨(Pi.basisFun F₂ Axis).map L.symm,?_⟩
  intro X
  funext i j
  simp [inFrame,conjugate,L,rightTwo]; rfl

def Possible (I : Type) [Fintype I] [DecidableEq I] (B : Label) :=
  ∃ a b n q s, Priced a b n q ∧ (s : Finset I).card = 13 ∧
    EquationsOn a s (bitLabel 17) B

namespace Possible

variable (h : Possible I B)
include h

theorem shift : Possible I (bitLabel 17+B) := by
  obtain ⟨_,_,_,_,_,hp,hs,he⟩ := h
  exact ⟨_,_,_,_,_,hp,hs,he.shift⟩

theorem shear (t u : F₂) : Possible I (sheared t u B) := by
  obtain ⟨_,_,_,_,_,hp,hs,he⟩ := h
  obtain ⟨e,heq⟩ := shear_frame t u
  have H := he.frame e
  have hz : ∀ t u, sheared t u (bitLabel 17) = bitLabel 17 := by decide
  rw [heq,heq,hz] at H
  exact ⟨_,_,_,_,_,hp.reframe e,hs,H⟩

theorem change {M N : Cell} (hd : ∀ i j, M i ⬝ᵥ N j = if i = j then 1 else 0)
    (hi : Function.Involutive (rightTwo M)) (hz : conjugate M (bitLabel 17) = bitLabel 17) :
    Possible I (conjugate M B) := by
  obtain ⟨_,_,_,_,_,hp,hs,he⟩ := h
  obtain ⟨e,heq⟩ := right_frame M hi
  have H := (he.acted M).frame e
  rw [heq,heq,hz] at H
  exact ⟨_,_,_,_,_,(hp.short_move hd).reframe e,hs,H⟩

theorem swap : Possible I (conjugate swapRows B) :=
  h.change (N := swapRows) (by decide)
    (by intro v; funext i; fin_cases i <;> simp [rightTwo,swapRows]) (by decide)

theorem add : Possible I (conjugate addRows B) :=
  h.change (N := ![![1,1],![0,1]]) (by decide)
    (by intro v; funext i; fin_cases i <;> simp [rightTwo,addRows,add_assoc,CharTwo.add_self_eq_zero]) (by decide)

end Possible

end Lemmata.MatmulRank23.Binary.Code
