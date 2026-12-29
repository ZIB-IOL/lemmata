module

public import Lemmata.PolyhedralPPAD.Size.KBound

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The field program as one table

The clip program `progA m` is compiled from a fixed calculation, so it is
the same table at every array length `m > 0`: the slot, average and scalar coefficients do not
depend on `m` (`compile3_shape`), and every constant array is the constant function at its
average, which also does not depend on `m` (`compile3_CC`, `compile3_cAvg`). This file reads
the coefficients of `progA m` off the table at `m = 1` (`inp_pt`, …, `out_cst`). That table is
an absolute constant, which a program may hardwire.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.ProgE

open Logical Field Asm

attribute [local irreducible] compile3 fieldOut logN

/-- The calculation of the field program. -/
noncomputable abbrev eA : Fin 3 → Calc NIN NSC := fieldOut (sgOf 6) (tauOf 6) (hOf 6)

/-- The instruction list of the field program at array length `m`. -/
noncomputable abbrev insA (m : ℕ) : List (Form m NSC) := (compile3 (m := m) (nIn := NIN) logN eA).1
/-- The output forms of the field program at array length `m`. -/
noncomputable abbrev outsA (m : ℕ) : Fin 3 → Form m NSC := (compile3 (m := m) (nIn := NIN) logN eA).2

lemma progA_inp (m : ℕ) (j : Fin (progA m).nF) :
    (progA m).inp j = ((insA m).get j).toAff (NIN + j) := rfl
lemma progA_out (m : ℕ) (k : Fin 3) :
    (progA m).out k = (outsA m k).toAff (NIN + (insA m).length) := rfl
lemma progA_nF (m : ℕ) : (progA m).nF = (insA m).length := rfl

/-! ### The table at `m = 1` -/

/-- The shape and the constant of instruction `j`. -/
noncomputable def iT (m j : ℕ) : Shape NSC × ℚ :=
  ((insA m)[j]?.map fun F => (F.shape, F.cAvg)).getD ((fun _ => 0, fun _ => 0, fun _ => 0), 0)

/-- The shape and the constant of output `k`. -/
noncomputable def oT (m : ℕ) (k : Fin 3) : Shape NSC × ℚ := ((outsA m k).shape, (outsA m k).cAvg)

variable {m : ℕ}

lemma length_insA (hm : 0 < m) : (insA m).length = (insA 1).length := by
  have := congrArg List.length (compile3_shape (nIn := NIN) logN eA (m := m) (m' := 1)).1
  simpa [insA] using this

theorem nF_eq (hm : 0 < m) : (progA m).nF = (progA 1).nF := by
  rw [progA_nF, progA_nF, length_insA hm]

theorem iT_eq (hm : 0 < m) (j : ℕ) : iT m j = iT 1 j := by
  have hs : (insA m).map Form.shape = (insA 1).map Form.shape :=
    (compile3_shape (nIn := NIN) logN eA (m := m) (m' := 1)).1
  have hc : (insA m).map Form.cAvg = (insA 1).map Form.cAvg :=
    (compile3_cAvg (nIn := NIN) logN eA hm Nat.one_pos).1
  have a : (insA m)[j]?.map Form.shape = (insA 1)[j]?.map Form.shape := by
    rw [← List.getElem?_map, ← List.getElem?_map, hs]
  have b : (insA m)[j]?.map Form.cAvg = (insA 1)[j]?.map Form.cAvg := by
    rw [← List.getElem?_map, ← List.getElem?_map, hc]
  unfold iT
  rcases h1 : (insA m)[j]? with _ | F <;> rcases h2 : (insA 1)[j]? with _ | G <;>
    simp only [h1, h2, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
      Option.getD_none, Option.getD_some] at a b ⊢
  rw [a, b]

theorem oT_eq (hm : 0 < m) (k : Fin 3) : oT m k = oT 1 k := by
  have hs : (outsA m k).shape = (outsA 1 k).shape :=
    (compile3_shape (nIn := NIN) logN eA (m := m) (m' := 1)).2 k
  have hc : (outsA m k).cAvg = (outsA 1 k).cAvg :=
    (compile3_cAvg (nIn := NIN) logN eA hm Nat.one_pos).2 k
  unfold oT
  rw [hs, hc]

lemma iT_get (j : ℕ) (hj : j < (insA m).length) :
    iT m j = (((insA m)[j]).shape, ((insA m)[j]).cAvg) := by
  unfold iT
  rw [List.getElem?_eq_getElem hj]
  rfl

/-! ### The coefficients of `progA m` -/

variable (hm : 0 < m)
include hm

theorem inp_pt (j : Fin (progA m).nF) (s : Fin (NIN + j)) :
    ((progA m).inp j).pt s = (iT 1 j).1.1 s := by
  have hj : j.val < (insA m).length := lt_of_lt_of_eq j.isLt (progA_nF m)
  have h : iT 1 j = (((insA m)[j.val]).shape, ((insA m)[j.val]).cAvg) :=
    (iT_eq hm j).symm.trans (iT_get j.val hj)
  rw [h]
  rfl

theorem inp_av (j : Fin (progA m).nF) (s : Fin (NIN + j)) :
    ((progA m).inp j).av s = (iT 1 j).1.2.1 s := by
  have hj : j.val < (insA m).length := lt_of_lt_of_eq j.isLt (progA_nF m)
  have h : iT 1 j = (((insA m)[j.val]).shape, ((insA m)[j.val]).cAvg) :=
    (iT_eq hm j).symm.trans (iT_get j.val hj)
  rw [h]
  rfl

theorem inp_sc (j : Fin (progA m).nF) (k : Fin NSC) :
    ((progA m).inp j).sc k = (iT 1 j).1.2.2 k := by
  have hj : j.val < (insA m).length := lt_of_lt_of_eq j.isLt (progA_nF m)
  have h : iT 1 j = (((insA m)[j.val]).shape, ((insA m)[j.val]).cAvg) :=
    (iT_eq hm j).symm.trans (iT_get j.val hj)
  rw [h]
  rfl

theorem inp_cst (j : Fin (progA m).nF) (i : Fin m) : ((progA m).inp j).cst i = (iT 1 j).2 := by
  have hj : j.val < (insA m).length := lt_of_lt_of_eq j.isLt (progA_nF m)
  have h : iT 1 j = (((insA m)[j.val]).shape, ((insA m)[j.val]).cAvg) :=
    (iT_eq hm j).symm.trans (iT_get j.val hj)
  rw [h]
  exact Form.cst_eq_cAvg hm ((compile3_CC (m := m) (nIn := NIN) logN eA).1 _
    (List.get_mem _ _)) i

theorem out_pt (k : Fin 3) (s : Fin (NIN + (progA m).nF)) :
    ((progA m).out k).pt s = (oT 1 k).1.1 s := by
  rw [← oT_eq hm]; rfl

theorem out_av (k : Fin 3) (s : Fin (NIN + (progA m).nF)) :
    ((progA m).out k).av s = (oT 1 k).1.2.1 s := by
  rw [← oT_eq hm]; rfl

theorem out_sc (k : Fin 3) (l : Fin NSC) : ((progA m).out k).sc l = (oT 1 k).1.2.2 l := by
  rw [← oT_eq hm]; rfl

theorem out_cst (k : Fin 3) (i : Fin m) : ((progA m).out k).cst i = (oT 1 k).2 := by
  rw [← oT_eq hm]
  exact Form.cst_eq_cAvg hm ((compile3_CC (m := m) (nIn := NIN) logN eA).2 k) i

end Lemmata.PolyhedralPPAD.ProgE
