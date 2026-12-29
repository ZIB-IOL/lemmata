module

public import Lemmata.PolyhedralPPAD.Complexity.NumE

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Output serialization of the class (1) instance

The renumbered class (1) instance `(instE E).perm (πE1 E) (πV1 E)` is
written out as plain index data (`MICode`): the numbers of vertices and edges, each edge as the
list of the indices of its three vertices, the class of each vertex, the matching source of each
edge (`0` for none, `j + 1` for edge `j`), and the supplied perfect matching. Edge `k` is the
code at position `k` of `ordE1`, vertex `v` the code at position `v` of `ordV1`; indices of codes
are `posOf` in these listings.

* `build1 l`: the serialization, from the code maps `ThreeE.edgeC`, `ThreeE.partC`,
  `MatchE.liftC mC1`, `PointE.extC (padPC l)`.
* `Agree1 c A`: `c` lists exactly `A` (lengths, incidence, classes, sources, matching).
* **`build1_agree`**: `Agree1 (build1 E.encode) ((instE E).perm (πE1 E) (πV1 E))`.
-/

namespace Lemmata.PolyhedralPPAD.OutE

open Lookup Coding LG Asm Ranked EnumLk Complexity AllowE Enum TermE ParseEOL Params GraphData
open Compiler ThreeE NQE PortsE NumE PointE MatchE
open Superstring.BitCode Superstring.BitCode.Poly

/-- An encoded matching instance: `(nv, ne, edges, parts, sources, pm)`. -/
abbrev MICode := ℕ × ℕ × List (List ℕ) × List ℕ × List ℕ × List Bool

/-- **`c` lists the matching instance `A` exactly.** -/
structure Agree1 (c : MICode) (A : MatchingInstance) : Prop where
  nv : c.1 = A.H.nv
  ne : c.2.1 = A.H.ne
  len_edge : c.2.2.1.length = A.H.ne
  len_part : c.2.2.2.1.length = A.H.nv
  len_src : c.2.2.2.2.1.length = A.H.ne
  len_pm : c.2.2.2.2.2.length = A.H.ne
  edge : ∀ (k : Fin A.H.ne) (v : Fin A.H.nv), v ∈ A.H.edge k ↔ v.val ∈ c.2.2.1.getD k.val []
  edge_len : ∀ k : Fin A.H.ne, (c.2.2.1.getD k.val []).length = 3
  part : ∀ v : Fin A.H.nv, c.2.2.2.1.getD v.val 0 = (A.H.part v).val
  src : ∀ k : Fin A.H.ne, c.2.2.2.2.1.getD k.val 0 = ((A.M.src k).map (fun j => j.val + 1)).getD 0
  pm : ∀ k : Fin A.H.ne, c.2.2.2.2.2.getD k.val false = A.pm k

/-! ### The serialization -/

/-- The vertex indices of the edge with code `c`. -/
noncomputable def edgeO1 (l : List Bool) (c : List ℕ) : List ℕ :=
  (edgeC CodedSys.padPortsC (l, c)).map (Number.posOf (ordV1 l))

/-- The matching source of the edge with code `c`: `0`, or `1 +` the index of the source. -/
noncomputable def srcO1 (l : List Bool) (c : List ℕ) : ℕ :=
  if AllowE.entry (liftC mC1 c) 0 = 0 then 0
  else Number.posOf (ordE1 l) ((liftC mC1 c).drop 1) + 1

/-- **The serialized class (1) instance.** -/
noncomputable def build1 (l : List Bool) : MICode :=
  ((ordV1 l).length, (ordE1 l).length, (ordE1 l).map (edgeO1 l), (ordV1 l).map partC,
    (ordE1 l).map (srcO1 l), (ordE1 l).map (extC (padPC l)))

/-! ### Exactness of the edge lists -/

lemma card_edge_of_tripartite {H : Hypergraph3} (h : H.Tripartite) (k : Fin H.ne) :
    (H.edge k).card = 3 := by
  have : (H.edge k).card = ∑ c : Fin 3, ((H.edge k).filter fun v => H.part v = c).card :=
    Finset.card_eq_sum_card_fiberwise (fun v _ => Finset.mem_univ (H.part v))
  rw [this]; simp [h k]

/-- **The edge lists are exact**: for a tripartite instance, the list of edge `k` has no repeats
and its entries are exactly the indices of the vertices of `k`. -/
theorem Agree1.edge_exact {c : MICode} {A : MatchingInstance} (h : Agree1 c A) (k : Fin A.H.ne) :
    (c.2.2.1.getD k.val []).Nodup ∧
      (c.2.2.1.getD k.val []).toFinset = (A.H.edge k).map Fin.valEmbedding := by
  set L := c.2.2.1.getD k.val []
  have hsub : (A.H.edge k).map Fin.valEmbedding ⊆ L.toFinset := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 ha
    exact List.mem_toFinset.2 ((h.edge k v).1 hv)
  have hc : ((A.H.edge k).map Fin.valEmbedding).card = 3 := by
    rw [Finset.card_map, card_edge_of_tripartite A.tripartite]
  have hle : L.toFinset.card ≤ 3 := (List.toFinset_card_le L).trans (h.edge_len k).le
  have heq : L.toFinset = (A.H.edge k).map Fin.valEmbedding :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  refine ⟨?_, heq⟩
  have hd : L.dedup.length = L.length := by
    rw [← List.card_toFinset, heq, hc, h.edge_len k]
  have := (List.dedup_sublist L).eq_of_length hd
  rw [← this]; exact List.nodup_dedup L

/-! ### Transfer through a renumbering

Stated for an arbitrary instance: elaborating `Fin ((instE E).perm …).H.ne` against
`Fin (instE E).H.ne` at the concrete instance tries to unify the two instances and times out. -/

/-- **Agreement with a renumbered instance** from data on the original indices. -/
theorem agree1_perm (A : MatchingInstance) (πE : Fin A.H.ne ≃ Fin A.H.ne)
    (πV : Fin A.H.nv ≃ Fin A.H.nv) (c : MICode)
    (hnv : c.1 = A.H.nv) (hne : c.2.1 = A.H.ne) (le : c.2.2.1.length = A.H.ne)
    (lp : c.2.2.2.1.length = A.H.nv) (ls : c.2.2.2.2.1.length = A.H.ne)
    (lm : c.2.2.2.2.2.length = A.H.ne)
    (hedge : ∀ e w, w ∈ A.H.edge e ↔ (πV w).val ∈ c.2.2.1.getD (πE e).val [])
    (hlen : ∀ e, (c.2.2.1.getD (πE e).val []).length = 3)
    (hpart : ∀ w, c.2.2.2.1.getD (πV w).val 0 = (A.H.part w).val)
    (hsrc : ∀ e, c.2.2.2.2.1.getD (πE e).val 0 = ((A.M.src e).map (fun j => (πE j).val + 1)).getD 0)
    (hpm : ∀ e, c.2.2.2.2.2.getD (πE e).val false = A.pm e) :
    Agree1 c (A.perm πE πV) where
  nv := hnv
  ne := hne
  len_edge := le
  len_part := lp
  len_src := ls
  len_pm := lm
  edge k v := by
    rw [Hypergraph3.perm_mem, hedge, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  edge_len k := by have := hlen (πE.symm k); rwa [Equiv.apply_symm_apply] at this
  part v := by have := hpart (πV.symm v); rwa [Equiv.apply_symm_apply] at this
  src k := by
    have := hsrc (πE.symm k)
    rw [Equiv.apply_symm_apply] at this
    rw [this]
    show _ = (((A.M.src (πE.symm k)).map πE).map (fun j => j.val + 1)).getD 0
    rw [Option.map_map]; rfl
  pm k := by have := hpm (πE.symm k); rwa [Equiv.apply_symm_apply] at this

/-! ### Components (by `rfl` for a variable input: at `E.encode` the kernel of `rfl` would
unfold the listings) -/

lemma b1_nv (l : List Bool) : (build1 l).1 = (ordV1 l).length := by
  simp only [build1]
lemma b1_ne (l : List Bool) : (build1 l).2.1 = (ordE1 l).length := by
  simp only [build1]
lemma b1_edges (l : List Bool) : (build1 l).2.2.1 = (ordE1 l).map (edgeO1 l) := by
  simp only [build1]
lemma b1_parts (l : List Bool) : (build1 l).2.2.2.1 = (ordV1 l).map partC := by
  simp only [build1]
lemma b1_srcs (l : List Bool) : (build1 l).2.2.2.2.1 = (ordE1 l).map (srcO1 l) := by
  simp only [build1]
lemma b1_pm (l : List Bool) : (build1 l).2.2.2.2.2 = (ordE1 l).map (extC (padPC l)) := by
  simp only [build1]

/-! ### Agreement -/

variable (E : EndOfLine)

lemma πE1_symm (k : Fin (instE E).H.ne) : (πE1 E).symm k = eE1 E ((numE1 E).symm k) := rfl
lemma πV1_symm (v : Fin (instE E).H.nv) : (πV1 E).symm v = eV1 E ((numV1 E).symm v) := rfl

/-- The edge at position `k` of the listing. -/
lemma getD_ordE1 (k : Fin (instE E).H.ne) :
    letI := MatchE.rkEH (Pad.pad (Ports.portSys (SA E) (kA E))) Pad.covers
    (ordE1 E.encode).getD k.val [] = rk ((numE1 E).symm k) := by
  rw [List.getD_eq_getElem?_getD, numE1_symm_code, Option.getD_some]

lemma getD_ordV1 (v : Fin (instE E).H.nv) :
    letI := rkVH (Pad.pad (Ports.portSys (SA E) (kA E))) Pad.covers
    (ordV1 E.encode).getD v.val [] = rk ((numV1 E).symm v) := by
  rw [List.getD_eq_getElem?_getD, numV1_symm_code, Option.getD_some]

/-- Incidence of a compiled instance (generic, to avoid unifying instances through `SA E`). -/
lemma compile_mem (C : Compilable) (x : C.T.EH) (y : C.T.VH) :
    C.G.eV y ∈ C.compile.H.edge (C.G.eE x) ↔ y ∈ C.T.edge x := by
  have h := HG.toH3_mem (H := C.G) (C.G.eV y) (C.G.eE x)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  exact h

/-- The compiled instance of `E` as a compilation. -/
noncomputable abbrev CE : Compilable := (Asm.QE E).toCompilerInput.toCompilable

/-- Incidence of `instE E` on the structural types. -/
lemma inc1 (x : EH1 E) (y : VH1 E) :
    eV1 E y ∈ (instE E).H.edge (eE1 E x) ↔ y ∈ ((CE E).T.edge x : Finset (VH1 E)) := by
  exact compile_mem (CE E) x y

/-- The three vertices of a class (1) edge. -/
noncomputable abbrev eL1 (x : EH1 E) : List (VH1 E) :=
  edgeL (S := fun E => Pad.pad (Ports.portSys (SA E) (kA E))) (h := covers1) E x

lemma length_eL1 (x : EH1 E) : (eL1 E x).length = 3 := by
  rcases x with ⟨o, c⟩ | ⟨o, f, ij⟩ <;> rfl

lemma edge_eL1 (x : EH1 E) (y : VH1 E) :
    y ∈ ((CE E).T.edge x : Finset (VH1 E)) ↔ y ∈ eL1 E x := by
  have h := edge_eq (S := fun E => Pad.pad (Ports.portSys (SA E) (kA E))) (h := covers1) E x
  exact (Iff.of_eq (congrArg (y ∈ ·) h)).trans List.mem_toFinset

lemma getD_map_of {α β : Type} {l : List α} {k : ℕ} {a : α} (h : l[k]? = some a) (f : α → β)
    (d : β) : (l.map f).getD k d = f a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, h]; rfl

/-- Vertex indices of an edge on codes, for any coded system (generic instances). -/
theorem edgeO_gen {ι : Type} {enc : ι → List Bool} {S : ι → RowSys} (A : CodedSys enc S)
    (h : ∀ i, (S i).Covers) (i : ι) (L : List (List ℕ)) (e : ((S i).toOcc (h i)).EH)
    (num : ((S i).toOcc (h i)).VH → ℕ) (hn : ∀ y, Number.posOf L (rk y) = num y) :
    (edgeC A (enc i, rk e)).map (Number.posOf L) = (edgeL (h := h) i e).map num := by
  rw [edgeC_rk, List.map_map]
  exact List.map_congr_left fun y _ => hn y

/-- **The vertex indices of an edge on codes.** -/
lemma edgeO1_rk (x : EH1 E) :
    letI := MatchE.rkEH (Pad.pad (Ports.portSys (SA E) (kA E))) Pad.covers
    edgeO1 E.encode (rk x) = (eL1 E x).map (fun y => (numV1 E y).val) :=
  edgeO_gen CodedSys.padPortsC covers1 E (ordV1 E.encode) x (fun y => (numV1 E y).val)
    (fun y => (numV1_code E y).symm)

lemma numE1_eq (e : Fin (instE E).H.ne) : (πE1 E e) = numE1 E ((eE1 E).symm e) := rfl
lemma numV1_eq (w : Fin (instE E).H.nv) : (πV1 E w) = numV1 E ((eV1 E).symm w) := rfl

lemma getD_edges1 (x : EH1 E) :
    ((ordE1 E.encode).map (edgeO1 E.encode)).getD (numE1 E x).val [] =
      (eL1 E x).map (fun y => (numV1 E y).val) := by
  let _ := MatchE.rkEH (Pad.pad (Ports.portSys (SA E) (kA E))) Pad.covers
  have h := numE1_symm_code E (numE1 E x)
  rw [Equiv.symm_apply_apply] at h
  rw [getD_map_of h, edgeO1_rk]

/-! ### Parts, sources and the matching -/

lemma compile_part (C : Compilable) (y : C.T.VH) : C.compile.H.part (C.G.eV y) = C.T.part y := by
  show C.G.part ((Fintype.equivFin _).symm (Fintype.equivFin _ y)) = _
  rw [Equiv.symm_apply_apply]; rfl

lemma compile_src (C : Compilable) (x : C.T.EH) :
    C.compile.M.src (C.G.eE x) = ((C.T.lift C.Mv).src x).map C.G.eE := by
  show ((C.T.lift C.Mv).src (C.G.eE.symm (C.G.eE x))).map C.G.eE = _
  rw [Equiv.symm_apply_apply]

lemma compile_pm (C : Compilable) (x : C.T.EH) : C.compile.pm (C.G.eE x) = decide (C.x0 x = 1) := by
  show decide (C.x0 (C.G.eE.symm (C.G.eE x)) = 1) = _
  rw [Equiv.symm_apply_apply]

lemma part1 (y : VH1 E) : (instE E).H.part (eV1 E y) = (CE E).T.part y := compile_part (CE E) y

lemma partC1 (y : VH1 E) :
    letI := rkVH (Pad.pad (Ports.portSys (SA E) (kA E))) Pad.covers
    partC (rk y) = ((CE E).T.part y).val :=
  partC_rk (S := fun E => Pad.pad (Ports.portSys (SA E) (kA E))) (h := covers1) E y

lemma getD_parts1 (y : VH1 E) :
    ((ordV1 E.encode).map partC).getD (numV1 E y).val 0 = ((instE E).H.part (eV1 E y)).val := by
  let _ := rkVH (Pad.pad (Ports.portSys (SA E) (kA E))) Pad.covers
  have h := numV1_symm_code E (numV1 E y)
  rw [Equiv.symm_apply_apply] at h
  rw [getD_map_of h, partC1, part1]

lemma src1 (x : EH1 E) : (instE E).M.src (eE1 E x) =
    ((((Pad.pad (Ports.portSys (SA E) (kA E))).toOcc Pad.covers).lift
      (Reindex.push (inlE (SA E) (kA E)) (Ports.M (SA E) (kA E)))).src x).map (eE1 E) :=
  compile_src (CE E) x

lemma srcO1_rk (x : EH1 E) :
    letI := MatchE.rkEH (Pad.pad (Ports.portSys (SA E) (kA E))) Pad.covers
    srcO1 E.encode (rk x) = (((((Pad.pad (Ports.portSys (SA E) (kA E))).toOcc Pad.covers).lift
      (Reindex.push (inlE (SA E) (kA E)) (Ports.M (SA E) (kA E)))).src x).map
        (fun z => (numE1 E z).val + 1)).getD 0 := by
  let _ := MatchE.rkEH (Pad.pad (Ports.portSys (SA E) (kA E))) Pad.covers
  unfold srcO1
  rw [src1_rk E x]
  rcases (((Pad.pad (Ports.portSys (SA E) (kA E))).toOcc Pad.covers).lift
      (Reindex.push (inlE (SA E) (kA E)) (Ports.M (SA E) (kA E)))).src x with _ | z
  · rfl
  · show (if AllowE.entry (1 :: rk z) 0 = 0 then 0 else Number.posOf (ordE1 E.encode)
      ((1 :: rk z).drop 1) + 1) = _
    simp only [AllowE.entry, List.getElem?_cons_zero, Option.getD_some, one_ne_zero, ↓reduceIte,
      List.drop_succ_cons, List.drop_zero, Option.map_some, Option.getD_some]
    rw [numE1_code]

lemma pm1 (x : EH1 E) : (instE E).pm (eE1 E x) = decide ((CE E).x0 x = 1) := compile_pm (CE E) x

/-! ### The agreement theorem -/

/-- **The serialization lists the canonically renumbered class (1) instance exactly.** -/
theorem build1_agree : Agree1 (build1 E.encode) ((instE E).perm (πE1 E) (πV1 E)) := by
  let _ := MatchE.rkEH (Pad.pad (Ports.portSys (SA E) (kA E))) Pad.covers
  refine agree1_perm (instE E) (πE1 E) (πV1 E) (build1 E.encode)
    ((b1_nv _).trans (length_ordV1 E)) ((b1_ne _).trans (length_ordE1 E))
    (by rw [b1_edges, List.length_map, length_ordE1]) (by rw [b1_parts, List.length_map, length_ordV1])
    (by rw [b1_srcs, List.length_map, length_ordE1]) (by rw [b1_pm, List.length_map, length_ordE1])
    ?_ ?_ ?_ ?_ ?_
  · intro e w
    obtain ⟨x, rfl⟩ := (eE1 E).surjective e
    obtain ⟨y, rfl⟩ := (eV1 E).surjective w
    rw [b1_edges, inc1, πE1_eE1, πV1_eV1, getD_edges1, edge_eL1, List.mem_map]
    exact ⟨fun h => ⟨y, h, rfl⟩, fun ⟨z, hz, he⟩ => (numV1 E).injective (Fin.ext he) ▸ hz⟩
  · intro e
    obtain ⟨x, rfl⟩ := (eE1 E).surjective e
    rw [b1_edges, πE1_eE1, getD_edges1, List.length_map, length_eL1]
  · intro w
    obtain ⟨y, rfl⟩ := (eV1 E).surjective w
    rw [b1_parts, πV1_eV1, getD_parts1]
  · intro e
    obtain ⟨x, rfl⟩ := (eE1 E).surjective e
    rw [b1_srcs]
    have h := numE1_symm_code E (numE1 E x)
    rw [Equiv.symm_apply_apply] at h
    rw [πE1_eE1, getD_map_of h, srcO1_rk, src1, Option.map_map]
    simp only [Function.comp_def, πE1_eE1]
  · intro e
    obtain ⟨x, rfl⟩ := (eE1 E).surjective e
    rw [b1_pm]
    have h := numE1_symm_code E (numE1 E x)
    rw [Equiv.symm_apply_apply] at h
    rw [πE1_eE1, getD_map_of h, x01_rk, pm1]

/-! ### Cost -/

section Cost

attribute [local irreducible] ordV1 edgeC in
theorem poly_edgeO1 : Poly (fun p : List Bool × List ℕ => edgeO1 p.1 p.2) := by
  unfold edgeO1
  have h := mapFn (f := fun q : (List Bool × List ℕ) × List ℕ => Number.posOf (ordV1 q.1.1) q.2)
    (Poly.comp (g := fun p : List (List ℕ) × List ℕ => Number.posOf p.1 p.2) (poly_posOf [])
      ((poly_ordV1.comp (fst.comp fst)).pair snd)) (poly_edgeC CodedSys.padPortsC)
  exact h

attribute [local irreducible] ordE1 liftC mC1 AllowE.entry in
theorem poly_srcO1 : Poly (fun p : List Bool × List ℕ => srcO1 p.1 p.2) := by
  unfold srcO1
  have hs : Poly (fun p : List Bool × List ℕ => liftC mC1 p.2) := MatchE.poly_src1.comp snd
  have hp : Poly (fun p : List Bool × List ℕ =>
      Number.posOf (ordE1 p.1) ((liftC mC1 p.2).drop 1)) :=
    Poly.comp (g := fun p : List (List ℕ) × List ℕ => Number.posOf p.1 p.2) (poly_posOf [])
      ((poly_ordE1.comp fst).pair (Poly.drop.comp ((const 1).pair hs)))
  exact iteP (eqFn (LenE.entryFn hs (const 0)) (const 0)) (const 0) (Poly.succ.comp hp)

attribute [local irreducible] ordV1 ordE1 edgeO1 srcO1 partC extC padPC in
/-- **The class (1) serialization is `Poly`.** -/
theorem poly_build1 : Poly build1 := by
  unfold build1
  have hE : Poly (fun l : List Bool => (ordE1 l).map (edgeO1 l)) :=
    mapFn (f := fun q : List Bool × List ℕ => edgeO1 q.1 q.2) poly_edgeO1 poly_ordE1
  have hP : Poly (fun l : List Bool => (ordV1 l).map partC) :=
    mapFn (f := fun q : List Bool × List ℕ => partC q.2) (poly_partC.comp snd) poly_ordV1
  have hS : Poly (fun l : List Bool => (ordE1 l).map (srcO1 l)) :=
    mapFn (f := fun q : List Bool × List ℕ => srcO1 q.1 q.2) poly_srcO1 poly_ordE1
  have hM : Poly (fun l : List Bool => (ordE1 l).map (extC (padPC l))) :=
    mapFn (f := fun q : List Bool × List ℕ => extC (padPC q.1) q.2) poly_x01 poly_ordE1
  exact (Poly.length.comp poly_ordV1).pair ((Poly.length.comp poly_ordE1).pair
    (hE.pair (hP.pair (hS.pair hM))))

end Cost

/-! ### End to end -/

/-- **Class (1), uniform and end to end.** One `Poly` program `build1` maps `E.encode` to the
serialized instance, which lists exactly a renumbering `(instE E).perm πE πV` with canonical
query prefix; one `Poly` decoder `uDecE` and one gap `ρ > 0`, the same for every `E`, turn every
rational witness of that instance at gap `≤ ρ` into an End-of-Line solution. -/
theorem class1_uniform : Poly build1 ∧ Poly uDecE ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ E : EndOfLine,
    ∃ (πE : Fin (instE E).H.ne ≃ Fin (instE E).H.ne) (πV : Fin (instE E).H.nv ≃ Fin (instE E).H.nv),
      PrefixE E πE ∧ Agree1 (build1 E.encode) ((instE E).perm πE πV) ∧
      ∀ xs : List QEnt, GoodE E πE πV xs ρ →
        ∃ s : Fin E.n → Bool, E.IsSolution s ∧ uDecE (E.encode, xs) = List.ofFn s := by
  obtain ⟨ρ, hρ, h⟩ := decE_sound
  exact ⟨poly_build1, poly_uDecE, ρ, hρ, fun E =>
    ⟨πE1 E, πV1 E, prefixE_num E, build1_agree E, h E _ _ (prefixE_num E)⟩⟩

end Lemmata.PolyhedralPPAD.OutE
