module

public import Lemmata.PolyhedralPPAD.Complexity.CodedSys

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The three-colour hypergraph on codes

For a coded row system `A : CodedSys enc S` that covers its variables,
the occurrence system `T i = (S i).toOcc (h i)` and its hypergraph `(T i).H`
(`Compiler/ThreeColour.lean`) are computed on rank codes:

* `enumOcc`: the occurrences `Σ v, Fin (d v)`, with `d` counted from the listing of `O`
  (`CodedSys.degC_rk`). `occC`: the occurrence of `O` behind `(v, i)`, the `i`-th one in rank
  order (`RowSys.occEquiv`), by rank selection `kthC` (`occC_rk`). `rowOfC`: its row.
* `enumVH`, `enumEH`: the vertices `(R × 3) ⊕ (Occ × 2 × 3 × ℤ/3)` and edges
  `(Occ × 3) ⊕ (Occ × 2 × Inner)`.
* `edgeC`: the three vertex codes of an edge (`edgeC_rk`, `mem_edgeC`); the cyclic predecessor
  `nxt⁻¹` of the second family is `(v, i) ↦ (v, i − 1 mod d v)` (`nxtSC_rk`). `partC`: the class
  of a vertex (`partC_rk`).

Both builders use this, on different systems: class (1) on `CodedSys.padPortsC` (the system of
`Compilable.T`), class (2) on `CodedSys.portsC` unpadded (the system of `QuadInput.TP`).
-/

namespace Lemmata.PolyhedralPPAD.ThreeE

open Finset Ranked Enum TermE AllowE GraphData Compiler Superstring.BitCode
  Superstring.BitCode.Poly

/-- The rank code of `ℤ/3`: that of `Fin 3` (the same type). -/
instance instRkZ3 : Ranked (ZMod 3) := inferInstanceAs (Ranked (Fin 3))

lemma rk_z3 (a : ZMod 3) : rk a = [a.val] := rfl

variable {ι : Type} {enc : ι → List Bool} {S : ι → RowSys} (A : CodedSys enc S)
  (h : ∀ i, (S i).Covers)

/-! ### Enumerations -/

/-- `ℤ/3`, uniformly. -/
def enumZ3 : UEnum enc (fun _ => ZMod 3) :=
  Enum.transport (CodedSys.finC (enc := enc) 3) (fun _ _ => Iff.rfl)

/-- **The occurrences `Σ v, Fin (d v)`, uniformly.** -/
noncomputable def enumOcc : UEnum enc (fun i => ((S i).toOcc (h i)).Occ) :=
  Enum.sigma A.eV (RowsE.finF (fun i v => ((S i).toOcc (h i)).d v) A.degC A.poly_degC
    (fun i v => A.degC_rk i v))

/-- The internal edge labels `(i, j) ≠ (0, 0)`, uniformly. -/
def enumInner : UEnum enc (fun _ => OccSystem.Inner) :=
  Enum.filter (Enum.prod enumZ3 enumZ3) (fun _ ij => ij ≠ (0, 0))
    (fun p => decide (p.2 ≠ Enum.pc [0] [0]))
    (by
      have := Poly.not.comp (eqFn (snd : Poly (fun p : List Bool × List ℕ => p.2))
        (const (Enum.pc [0] [0])))
      convert this using 2 with p
      simp)
    (fun _ ij => decide_eq_decide.2 (not_congr ⟨fun e => Ranked.inj e, fun e => e ▸ rfl⟩))

/-- **The vertices of the three-colour hypergraph, uniformly.** -/
noncomputable def enumVH : UEnum enc (fun i => ((S i).toOcc (h i)).VH) :=
  Enum.sum (Enum.prod A.eR (CodedSys.finC 3))
    (Enum.prod (enumOcc A h) (Enum.prod (CodedSys.finC 2) (Enum.prod (CodedSys.finC 3) enumZ3)))

/-- **The edges of the three-colour hypergraph, uniformly.** -/
noncomputable def enumEH : UEnum enc (fun i => ((S i).toOcc (h i)).EH) :=
  Enum.sum (Enum.prod (enumOcc A h) (CodedSys.finC 3))
    (Enum.prod (enumOcc A h) (Enum.prod (CodedSys.finC 2) enumInner))

/-! ### Occurrences on codes -/

/-- The code of the occurrence of `O` behind the occurrence `(v, i)` with code `p.2`. -/
def occC (p : List Bool × List ℕ) : List ℕ :=
  kthC ((A.eO.f p.1).filter fun c => decide (A.varC (p.1, c) = pfst p.2)) (AllowE.entry (psnd p.2) 0)

/-- The row of an occurrence. -/
def rowOfC (p : List Bool × List ℕ) : List ℕ := A.rowC (p.1, occC A p)

/-- The cyclic predecessor `nxt⁻¹ (v, i) = (v, i − 1 mod d v)`. -/
def nxtSC (p : List Bool × List ℕ) : List ℕ :=
  Enum.pc (pfst p.2) [if AllowE.entry (psnd p.2) 0 = 0 then A.degC (p.1, pfst p.2) - 1
    else AllowE.entry (psnd p.2) 0 - 1]

variable {A h}

lemma fibreEquiv_val (i : ι) (v : (S i).V) (k : Fin ((S i).d v)) :
    ((S i).fibreEquiv v k).1 = ordGet (univ.filter fun o => (S i).var o = v)
      ⟨k.val, by rw [← Fintype.card_subtype]; exact k.isLt⟩ := rfl

theorem occC_rk (i : ι) (o : ((S i).toOcc (h i)).Occ) :
    occC A (enc i, rk o) = rk ((S i).occEquiv o) := by
  obtain ⟨v, k⟩ := o
  show kthC ((A.eO.f (enc i)).filter fun c => decide (A.varC (enc i, c) = pfst (Enum.pc (rk v) [k.val])))
    (AllowE.entry (psnd (Enum.pc (rk v) [k.val])) 0) = _
  rw [pfst_pc, psnd_pc]
  have hL := (lists_univ A.eO i).filter (fun o => (S i).var o = v)
    (fun oc => decide (A.varC (enc i, oc) = rk v)) (fun o _ => by
      rw [A.var_rk]; exact decide_eq_decide.2 ⟨fun h => Ranked.inj h, fun h => h ▸ rfl⟩)
  have := kthC_eq _ _ hL.1 hL.2 ⟨k.val, by rw [← Fintype.card_subtype]; exact k.isLt⟩
  exact this

theorem rowOfC_rk (i : ι) (o : ((S i).toOcc (h i)).Occ) :
    rowOfC A (enc i, rk o) = rk (((S i).toOcc (h i)).rowOf o) := by
  rw [rowOfC, occC_rk, A.row_rk]; rfl

lemma finRotate_symm_val {d : ℕ} (hd : 0 < d) (k : Fin d) :
    ((finRotate d).symm k).val = if k.val = 0 then d - 1 else k.val - 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  set j := (finRotate (n + 1)).symm k with hj
  have hk : k = finRotate (n + 1) j := by rw [hj, Equiv.apply_symm_apply]
  have hv := coe_finRotate j
  rw [← hk] at hv
  have hjl := j.isLt
  split_ifs at hv with hl
  · rw [if_pos hv, hl]; simp
  · have : j.val ≠ n := fun e => hl (Fin.ext e)
    rw [hv]; simp

theorem nxtSC_rk (i : ι) (o : ((S i).toOcc (h i)).Occ) :
    nxtSC A (enc i, rk o) = rk (((S i).toOcc (h i)).nxt.symm o) := by
  obtain ⟨v, k⟩ := o
  show Enum.pc (pfst (Enum.pc (rk v) [k.val])) [if AllowE.entry (psnd (Enum.pc (rk v) [k.val])) 0 = 0
    then A.degC (enc i, pfst (Enum.pc (rk v) [k.val])) - 1
    else AllowE.entry (psnd (Enum.pc (rk v) [k.val])) 0 - 1] = _
  rw [pfst_pc, psnd_pc, A.degC_rk]
  simp only [OccSystem.nxt, Equiv.sigmaCongrRight_symm, Equiv.sigmaCongrRight_apply]
  show _ = Enum.pc (rk v) [((finRotate (((S i).toOcc (h i)).d v)).symm k).val]
  rw [finRotate_symm_val (((S i).toOcc (h i)).d_pos v)]
  rfl

/-! ### Edges and classes on codes -/

/-- Fields of an edge code: occurrence, colour, family, internal label. -/
def eOcc (ec : List ℕ) : List ℕ := pfst (ec.drop 1)
def eCol (ec : List ℕ) : ℕ := AllowE.entry (psnd (ec.drop 1)) 0
def eFam (ec : List ℕ) : ℕ := AllowE.entry (pfst (psnd (ec.drop 1))) 0
def eI (ec : List ℕ) : ℕ := AllowE.entry (pfst (psnd (psnd (ec.drop 1)))) 0
def eJ (ec : List ℕ) : ℕ := AllowE.entry (psnd (psnd (psnd (ec.drop 1)))) 0

/-- The code of the gadget vertex `(o, f, c, z)`. -/
def gvC (oc : List ℕ) (f c z : ℕ) : List ℕ := 1 :: Enum.pc oc (Enum.pc [f] (Enum.pc [c] [z]))

variable (A)

/-- The occurrence `g₂ o c` of the second family. -/
def g2C (l : List Bool) (oc : List ℕ) (c : ℕ) : List ℕ := if c = 1 then nxtSC A (l, oc) else oc

/-- **The three vertex codes of the edge with code `p.2`.** -/
def edgeC (p : List Bool × List ℕ) : List (List ℕ) :=
  if AllowE.entry p.2 0 = 0 then
    [0 :: Enum.pc (rowOfC A (p.1, eOcc p.2)) [eCol p.2],
      gvC (eOcc p.2) 0 ((eCol p.2 + 1) % 3) 0,
      gvC (g2C A p.1 (eOcc p.2) (eCol p.2)) 1 ((eCol p.2 + 2) % 3) 0]
  else
    [gvC (eOcc p.2) (eFam p.2) 0 (eI p.2), gvC (eOcc p.2) (eFam p.2) 1 (eJ p.2),
      gvC (eOcc p.2) (eFam p.2) 2 ((eI p.2 + eJ p.2) % 3)]

/-- **The class of the vertex with code `vc`.** -/
def partC (vc : List ℕ) : ℕ :=
  if AllowE.entry vc 0 = 0 then AllowE.entry (psnd (vc.drop 1)) 0
  else AllowE.entry (pfst (psnd (psnd (vc.drop 1)))) 0

variable {A}

section Agree

variable (i : ι)

/-- The three vertices of an edge, as a list. -/
noncomputable def edgeL (e : ((S i).toOcc (h i)).EH) : List ((S i).toOcc (h i)).VH :=
  match e with
  | .inl (o, c) => [.inl (((S i).toOcc (h i)).rowOf o, c), .inr (o, 0, c + 1, 0),
      .inr (((S i).toOcc (h i)).g₂ o c, 1, c + 2, 0)]
  | .inr (o, f, ij) => [.inr (o, f, 0, ij.1.1), .inr (o, f, 1, ij.1.2),
      .inr (o, f, 2, ij.1.1 + ij.1.2)]

lemma edge_eq (e : ((S i).toOcc (h i)).EH) :
    ((S i).toOcc (h i)).edge e = (edgeL i e).toFinset := by
  rcases e with ⟨o, c⟩ | ⟨o, f, ij⟩
  · simp [edgeL, OccSystem.edge]
  · simp [edgeL, OccSystem.edge]

lemma fin3_add1 (c : Fin 3) : (c + 1).val = (c.val + 1) % 3 := by fin_cases c <;> rfl
lemma fin3_add2 (c : Fin 3) : (c + 2).val = (c.val + 2) % 3 := by fin_cases c <;> rfl
lemma z3_add (a b : ZMod 3) : (a + b).val = (a.val + b.val) % 3 := ZMod.val_add a b

theorem edgeC_rk (e : ((S i).toOcc (h i)).EH) :
    edgeC A (enc i, rk e) = (edgeL i e).map rk := by
  rcases e with ⟨o, c⟩ | ⟨o, f, ⟨⟨a, b⟩, hab⟩⟩
  · show edgeC A (enc i, 0 :: Enum.pc (rk o) [c.val]) = _
    simp only [edgeC, eOcc, eCol, CodedSys.entry_cons_zero, ↓reduceIte, List.drop_succ_cons,
      List.drop_zero, pfst_pc, psnd_pc, edgeL, List.map_cons, List.map_nil, rowOfC_rk]
    refine congrArg₂ _ rfl (congrArg₂ _ ?_ (congrArg₂ _ ?_ rfl))
    · show gvC (rk o) 0 ((c.val + 1) % 3) 0 = gvC (rk o) 0 (c + 1).val 0
      rw [fin3_add1]
    · show gvC (g2C A (enc i) (rk o) c.val) 1 ((c.val + 2) % 3) 0 =
        gvC (rk (((S i).toOcc (h i)).g₂ o c)) 1 (c + 2).val 0
      rw [fin3_add2]
      congr 1
      unfold g2C OccSystem.g₂
      by_cases hc : c = 1
      · subst hc; simp only [Fin.isValue, Fin.val_one, ↓reduceIte]; exact nxtSC_rk i o
      · have : c.val ≠ 1 := fun e => hc (Fin.ext e)
        simp only [this, hc, ↓reduceIte]
  · show edgeC A (enc i, 1 :: Enum.pc (rk o) (Enum.pc [f.val] (Enum.pc [a.val] [b.val]))) = _
    simp only [edgeC, eOcc, eFam, eI, eJ, CodedSys.entry_cons_zero, one_ne_zero, ↓reduceIte,
      List.drop_succ_cons, List.drop_zero, pfst_pc, psnd_pc, edgeL, List.map_cons, List.map_nil,
      CodedSys.entry_cons_zero]
    refine congrArg₂ _ rfl (congrArg₂ _ rfl (congrArg₂ _ ?_ rfl))
    show gvC (rk o) f.val 2 ((a.val + b.val) % 3) = gvC (rk o) f.val 2 (a + b).val
    rw [z3_add]

/-- **Membership in an edge, on codes.** -/
theorem mem_edgeC (e : ((S i).toOcc (h i)).EH) (v : ((S i).toOcc (h i)).VH) :
    v ∈ ((S i).toOcc (h i)).edge e ↔ rk v ∈ edgeC A (enc i, rk e) := by
  rw [edge_eq, edgeC_rk, List.mem_toFinset, List.mem_map]
  exact ⟨fun hv => ⟨v, hv, rfl⟩, fun ⟨w, hw, he⟩ => Ranked.inj he ▸ hw⟩

theorem partC_rk (v : ((S i).toOcc (h i)).VH) :
    partC (rk v) = (((S i).toOcc (h i)).part v).val := by
  rcases v with ⟨r, c⟩ | ⟨o, f, c, z⟩
  · show partC (0 :: Enum.pc (rk r) [c.val]) = _
    simp [partC, psnd_pc, AllowE.entry]
  · show partC (1 :: Enum.pc (rk o) (Enum.pc [f.val] (Enum.pc [c.val] [z.val]))) = _
    simp [partC, psnd_pc, pfst_pc, AllowE.entry]

end Agree

/-! ### Cost -/

section Cost

variable (A)

theorem poly_occC : Poly (occC A) := by
  unfold occC
  exact Poly.comp (g := fun q : List (List ℕ) × ℕ => kthC q.1 q.2) poly_kthC
    ((filterFn (p := fun q : (List Bool × List ℕ) × List ℕ => decide (A.varC (q.1.1, q.2) = pfst q.1.2))
      (eqFn (A.poly_var.comp ((fst.comp fst).pair snd)) (pfstFn (snd.comp fst)))
      (A.eO.poly.comp fst)).pair (LenE.entryFn (psndFn snd) (const 0)))

theorem poly_rowOfC : Poly (rowOfC A) := A.poly_row.comp (fst.pair (poly_occC A))

attribute [local irreducible] AllowE.entry pfst psnd in
theorem poly_nxtSC : Poly (nxtSC A) := by
  unfold nxtSC
  exact pcFn (pfstFn snd) (TermE.consFn' (iteP (eqFn (LenE.entryFn (psndFn snd) (const 0)) (const 0))
    (Poly.sub.comp ((A.poly_degC.comp (fst.pair (pfstFn snd))).pair (const 1)))
    (Poly.sub.comp ((LenE.entryFn (psndFn snd) (const 0)).pair (const 1)))) (const []))

@[fun_prop] theorem gvCFn {α : Type} [Coded α] {o : α → List ℕ} {f c z : α → ℕ} (ho : Poly o)
    (hf : Poly f) (hc : Poly c) (hz : Poly z) : Poly (fun a => gvC (o a) (f a) (c a) (z a)) := by
  unfold gvC
  exact TermE.consFn' (const 1) (pcFn ho (pcFn (TermE.consFn' hf (const []))
    (pcFn (TermE.consFn' hc (const [])) (TermE.consFn' hz (const [])))))

attribute [local irreducible] AllowE.entry pfst psnd nxtSC rowOfC in
theorem poly_edgeC : Poly (edgeC A) := by
  unfold edgeC eOcc eCol eFam eI eJ g2C
  have hd : Poly (fun p : List Bool × List ℕ => p.2.drop 1) := Poly.drop.comp ((const 1).pair snd)
  have ho := pfstFn hd
  have hc := LenE.entryFn (psndFn hd) (const 0)
  have hf := LenE.entryFn (pfstFn (psndFn hd)) (const 0)
  have hi := LenE.entryFn (pfstFn (psndFn (psndFn hd))) (const 0)
  have hj := LenE.entryFn (psndFn (psndFn (psndFn hd))) (const 0)
  have hm : ∀ k, Poly (fun p : List Bool × List ℕ => (AllowE.entry (psnd (p.2.drop 1)) 0 + k) % 3) :=
    fun k => Poly.mod.comp ((Poly.add.comp (hc.pair (const k))).pair (const 3))
  have hr : Poly (fun p : List Bool × List ℕ => rowOfC A (p.1, pfst (p.2.drop 1))) :=
    (poly_rowOfC A).comp (fst.pair ho)
  have hn : Poly (fun p : List Bool × List ℕ => nxtSC A (p.1, pfst (p.2.drop 1))) :=
    (poly_nxtSC A).comp (fst.pair ho)
  refine iteP (eqFn (LenE.entryFn snd (const 0)) (const 0)) ?_ ?_
  · exact TermE.consFn' (TermE.consFn' (const 0) (pcFn hr (TermE.consFn' hc (const []))))
      (TermE.consFn' (gvCFn ho (const 0) (hm 1) (const 0))
        (TermE.consFn' (gvCFn (iteP (eqFn hc (const 1)) hn ho) (const 1) (hm 2) (const 0))
          (const [])))
  · exact TermE.consFn' (gvCFn ho hf (const 0) hi) (TermE.consFn' (gvCFn ho hf (const 1) hj)
      (TermE.consFn' (gvCFn ho hf (const 2)
        (Poly.mod.comp ((Poly.add.comp (hi.pair hj)).pair (const 3)))) (const [])))

attribute [local irreducible] AllowE.entry pfst psnd in
theorem poly_partC : Poly partC := by
  unfold partC
  have hd : Poly (fun c : List ℕ => c.drop 1) := Poly.drop.comp ((const 1).pair Poly.id)
  exact iteP (eqFn (LenE.entryFn Poly.id (const 0)) (const 0))
    (LenE.entryFn (psndFn hd) (const 0)) (LenE.entryFn (pfstFn (psndFn (psndFn hd))) (const 0))

end Cost

/-! ### The two instances, kept distinct -/

section Instances

open PortsE

/-- **Class (1)**: the occurrence system of `pad (portSys S k)`, which is `Compilable.T` of the
class (1) builder. -/
lemma T1_eq (E : EndOfLine) : (Asm.QE E).toCompilerInput.toCompilable.T =
    (Pad.pad (Ports.portSys (SA E) (kA E))).toOcc Pad.covers := rfl

/-- **Class (2)**: the occurrence system of the unpadded `portSys S k`, which is
`QuadInput.TP`. -/
lemma T2_eq (E : EndOfLine) : (Asm.QE E).TP =
    (Ports.portSys (SA E) (kA E)).toOcc (Asm.QE E).ports_covers := rfl

/-- The coverage proofs of the two systems. -/
lemma covers1 (E : EndOfLine) : (Pad.pad (Ports.portSys (SA E) (kA E))).Covers := Pad.covers
lemma covers2 (E : EndOfLine) : (Ports.portSys (SA E) (kA E)).Covers := (Asm.QE E).ports_covers

/-- Class (1): the vertices and edges of `Compilable.G`, uniformly. -/
noncomputable def enumVH1 := enumVH CodedSys.padPortsC covers1
noncomputable def enumEH1 := enumEH CodedSys.padPortsC covers1

/-- Class (2): the vertices and edges of `QuadInput.HP`, uniformly. -/
noncomputable def enumVH2 := enumVH CodedSys.portsC covers2
noncomputable def enumEH2 := enumEH CodedSys.portsC covers2

end Instances

end Lemmata.PolyhedralPPAD.ThreeE
