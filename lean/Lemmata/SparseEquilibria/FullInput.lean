module

public import Lemmata.SparseEquilibria.FinNumber
public import Lemmata.SparseEquilibria.FullCode

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Class (2) input from a supplied code or a compiled source

List the two box constraints per encoded coordinate and the two signed rows per
encoded set. Pulling coefficients back by the coordinate order yields the original
list up to permutation, including multiplicities. This supplies a common order
for the primal inequalities and their dual multipliers.
-/

open Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax
open Asm Size
open Superstring.BitCode Superstring.BitCode.Poly Ranked Enum NumE
open Complexity PaperMembership
open OutF

/-- Set row flag, negative sign flag and support. -/
abbrev SignedRow := Bool × Bool × List ℕ

def inputRows (c : FCode) : List SignedRow :=
  ((List.range c.1).map fun i => [(false, true, [i]), (false, false, [i])]).flatten ++
  (c.2.1.map fun s => [(true, false, s), (true, true, s)]).flatten

theorem poly_inputRows : Poly inputRows := by
  unfold inputRows
  have hb : Poly (fun c : FCode => ((List.range c.1).map fun i =>
      [(false, true, [i]), (false, false, [i])]).flatten) :=
    Poly.flatten.comp (mapFn (f := fun p : FCode × ℕ =>
      [(false, true, [p.2]), (false, false, [p.2])]) (by fun_prop) (Poly.range.comp fst))
  have hs : Poly (fun c : FCode => (c.2.1.map fun s =>
      [(true, false, s), (true, true, s)]).flatten) :=
    Poly.flatten.comp (mapFn (f := fun p : FCode × List ℕ =>
      [(true, false, p.2), (true, true, p.2)]) (by fun_prop) (fst.comp snd))
  exact Poly.append.comp (hb.pair hs)

def rowAlpha (s : SignedRow) (i : ℕ) : ℝ :=
  if i ∈ s.2.2 then (if s.2.1 then -1 else 1) else 0

def rowBeta (ζ : ℝ) (s : SignedRow) : ℝ :=
  if s.1 then (if s.2.1 then ζ - 1 else 1 + ζ) else (if s.2.1 then 0 else 1)

variable {n : ℕ}

def pullRow (π : Equiv.Perm (Fin n)) (ζ : ℝ) (s : SignedRow) : ARow (Fin n) :=
  ⟨fun i => rowAlpha s (π i).val, rowBeta ζ s⟩

lemma pulled_boxes (π : Equiv.Perm (Fin n)) (ζ : ℝ) :
    ((((List.range n).map fun i => [(false, true, [i]), (false, false, [i])]).flatten).map
      (pullRow π ζ)).Perm boxRows := by
  have he : (List.range n).Perm ((univ : Finset (Fin n)).toList.map fun i => (π i).val) := by
    refine (List.perm_ext_iff_of_nodup List.nodup_range
      ((nodup_toList _).map (fun _ _ h => π.injective (Fin.ext h)))).mpr ?_
    intro i
    simp only [List.mem_range, List.mem_map, mem_toList, mem_univ, true_and]
    exact ⟨fun h => ⟨π.symm ⟨i,h⟩, by simp⟩, fun ⟨k,h⟩ => h ▸ (π k).isLt⟩
  rw [← List.flatMap_def, List.map_flatMap, boxRows]
  refine (he.flatMap_right _).trans ?_
  rw [List.flatMap_map]
  apply List.Perm.of_eq
  congr 1
  funext i
  have h (b : Bool) : (fun k => rowAlpha (false,b,[(π i).val]) (π k).val) =
      (if b then -Pi.single i (1 : ℝ) else Pi.single i 1) := by
    funext k
    by_cases hk : k = i <;> cases b <;> simp [rowAlpha, Fin.val_inj, hk]
  simp only [List.map_cons, List.map_nil, pullRow, h, rowBeta, ↓reduceIte, Bool.false_eq_true]

def setPair (π : Equiv.Perm (Fin n)) (ζ : ℝ) (s : Finset ℕ) : List (ARow (Fin n)) :=
  let v : Fin n → ℝ := fun i => if (π i).val ∈ s then 1 else 0
  [⟨v, 1 + ζ⟩, ⟨-v, ζ - 1⟩]

lemma pulled_set (π : Equiv.Perm (Fin n)) (ζ : ℝ) (s : List ℕ) :
    [(true, false, s), (true, true, s)].map (pullRow π ζ) = setPair π ζ s.toFinset := by
  have h (b : Bool) : (fun i => rowAlpha (true,b,s) (π i).val) =
      (if b then -(fun i => if (π i).val ∈ s.toFinset then (1:ℝ) else 0)
      else fun i => if (π i).val ∈ s.toFinset then 1 else 0) := by
    funext i
    by_cases hi : (π i).val ∈ s <;> cases b <;> simp [rowAlpha, hi]
  simp only [List.map_cons, List.map_nil, pullRow, rowBeta, h, setPair, Bool.false_eq_true,
    ↓reduceIte]

lemma setPair_map (π : Equiv.Perm (Fin n)) (ζ : ℝ) (S : Finset (Fin n)) :
    setPair π ζ ((S.map π.toEmbedding).map Fin.valEmbedding) =
      [⟨MinMax.ind S, 1+ζ⟩, ⟨-MinMax.ind S, ζ-1⟩] := by
  have h : (fun i => if (π i).val ∈ (S.map π.toEmbedding).map Fin.valEmbedding then (1:ℝ)
      else 0) = MinMax.ind S := by
    funext i
    simp [MinMax.ind, Finset.mem_map, Fin.val_inj]
  unfold setPair
  rw [h]

theorem inputRows_perm (A : FullInstance) (π : Equiv.Perm (Fin A.n)) (c : FCode)
    (hn : c.1 = A.n) (hs : (c.2.1.map List.toFinset).Perm
      ((A.sets.map (Finset.map π.toEmbedding)).map (Finset.map Fin.valEmbedding))) :
    ((inputRows c).map (pullRow π A.ζ)).Perm (fullRows A) := by
  rw [inputRows, hn, List.map_append, fullRows]
  refine (pulled_boxes π A.ζ).append ?_
  rw [← List.flatMap_def, List.map_flatMap]
  simp only [pulled_set]
  have hp := hs.flatMap_right (setPair π A.ζ)
  simp only [List.flatMap_map, setPair_map] at hp
  exact hp

def sourceNo {n : ℕ} (π : Equiv.Perm (Fin n)) (o : Option (Fin n)) : ℕ :=
  (o.map fun j => (π j).val + 1).getD 0

structure InputAgreement (c : FCode) (A : FullInstance) (π : Equiv.Perm (Fin A.n)) : Prop where
  rows : ((inputRows c).map (pullRow π A.ζ)).Perm (fullRows A)
  ζ : qv c.2.2.1 = A.ζ
  src : ∀ i, c.2.2.2.1.getD (π i).val 0 = sourceNo π (A.M.src i)
  x0 : ∀ i, qv (c.2.2.2.2.getD (π i).val (0,1)) = A.x0 i

theorem order_agree_gen (I : Compiler.QuadInput) (ζ : ℚ) (hz : 0 < ζ ∧ ζ ≤ 1)
    (u : I.TP.EH ≃ Fin (I.full ζ hz).n) (v : I.TP.VH ≃ Fin I.HP.toH3.nv)
    (c : FCode) (h : Agree2 c (outGF I ζ hz u v)) :
    InputAgreement c (I.full ζ hz) ((eEZ I ζ hz).symm.trans u) := by
  let A := I.full ζ hz
  let π := (eEZ I ζ hz).symm.trans u
  refine ⟨inputRows_perm _ _ _ h.n ?_, h.ζ, fun i => ?_, fun i => ?_⟩
  · rw [h.sets]
    exact (setsG_perm I ζ hz u v).map _
  · have hi := h.src (π i)
    change _ = (((A.M.src (π.symm (π i))).map π).map (fun j => j.val+1)).getD 0 at hi
    rw [Equiv.symm_apply_apply, Option.map_map] at hi
    exact hi
  · have hi := h.x0 (π i)
    change _ = A.x0 (π.symm (π i)) at hi
    rwa [Equiv.symm_apply_apply] at hi

variable (E : EndOfLine)

theorem inputAgreement : InputAgreement (build2 E.encode) (instF E) (πF E) :=
  order_agree_gen (QE E) (zetaE E) (zetaE_ok E) (numE2 E) (numV2 E) _ (build2_agree E)

/-- Semantic inputs to a single compiler. Only the bit string is passed to the
programs. The permutation and agreement are proof data. -/
structure FullInput where
  encode : List Bool
  instanceData : FullInstance
  order : Equiv.Perm (Fin instanceData.n)
  pos : 0 < instanceData.n
  dim : (inputCode encode).1 = instanceData.n
  agree : InputAgreement (PDBin.expand (inputCode encode)) instanceData order

abbrev fullA (F : FullInput) := F.instanceData
abbrev fullπ (F : FullInput) : Equiv.Perm (Fin (fullA F).n) := F.order
lemma fullPos (F : FullInput) : 0 < (fullA F).n := F.pos

abbrev FullInput.compiled (F : EndOfLine) : FullInput where
  encode := F.encode
  instanceData := instF F
  order := πF F
  pos := instF_pos F
  dim := by
    simp only [inputCode_compiled,PDBin.hardB,PDBin.pack,b2_n]
    exact length_ordE2 F
  agree := by rw [inputCode_compiled,PDBin.hardB,PDBin.expand_pack]; exact inputAgreement F

scoped instance compiledInput : Coe EndOfLine FullInput := ⟨FullInput.compiled⟩

def FullInput.given {A : FullInstance} {c : PDBin.BCode} (hc : PDBin.BAgree c A)
    (hn : 0 < A.n) : FullInput where
  encode := standalone c
  instanceData := A
  order := Equiv.refl _
  pos := hn
  dim := by rw [inputCode_standalone]; exact hc.n
  agree := by
    rw [inputCode_standalone]
    refine ⟨inputRows_perm _ _ _ hc.n ?_,hc.ζ,hc.src,hc.x0⟩
    have he : Finset.map (Equiv.refl (Fin A.n)).toEmbedding = id := by
      funext x; ext i; simp
    rw [he,List.map_id,hc.sets]

/-- Row enumeration never expands a binary fraction. -/
theorem poly_binaryRows : Poly (fun l => inputRows (PDBin.expand (inputCode l))) := by
  let trim : PDBin.BCode → FCode := fun c => (c.1,c.2.1,(0,1),[],[])
  have ht : Poly trim := by unfold trim; fun_prop
  have h := poly_inputRows.comp (ht.comp poly_inputCode)
  exact h

end Lemmata.SparseEquilibria.Exchange
