module

public import Lemmata.PolyhedralPPAD.Complexity.OutE
public import Lemmata.PolyhedralPPAD.Complexity.KQE

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Output serialization of the class (2) instance

The class (2) instance `(instF E).perm (πF E)` is written out as plain data
(`FCode`): the number of coordinates, the row sets as lists of coordinate indices, `ζ` and the
strict point as pairs `(numerator, denominator)`, and the matching sources.

* `DzOf l`: the denominator `Dz E` of `ζ(E) = c₀ / Dz(E)` on codes (`DzOf_encode`), from
  `κ`, `|Branch|·|F|`, `|XV|` (`enumXVA`) and `|O'|` (`enumPO`). The constant `c₀` is
  instance-independent and hardwired.
* Row sets are listed in the vertex order `ordV2`, not the classical order of `HG.sets`. A
  reordering of the rows does not change the polytope, the gap or the matching
  (`FullInstance.reorder`, `reorder_polytope`), so the decoder stays sound (`class2_uniform`).
-/

namespace Lemmata.PolyhedralPPAD.OutF

open Lookup Coding LG Asm Ranked EnumLk Complexity AllowE Enum TermE ParseEOL Params GraphData
open Compiler ThreeE NQE PortsE NumE PointE MatchE OutE
open Superstring.BitCode Superstring.BitCode.Poly

/-! ### Cardinalities from uniform enumerations -/

theorem uenum_card {ι : Type} {enc : ι → List Bool} {X : ι → Type} [∀ i, Ranked (X i)]
    [∀ i, Fintype (X i)] (e : UEnum enc X) (i : ι) : (e.f (enc i)).length = Fintype.card (X i) :=
  (Number.Spec.card (c := rk) (pre := []) ⟨Ranked.inj, e.nodup i, e.mem i, List.nodup_nil,
    fun _ h => absurd h List.not_mem_nil⟩).symm

/-! ### The relaxation `ζ` on codes -/

/-- `Dz` on codes. -/
noncomputable def DzOf (l : List Bool) : ℕ :=
  (kOf l + 1) * (NumE.nBOf l * qOf l) *
    (2 * ((KQE.enumXVA.f l).length + 1) * (1 + 36 * (enumPO.f l).length))

variable (E : EndOfLine)

theorem DzOf_encode : DzOf E.encode = Dz E := by
  unfold DzOf Dz zFn Lookup.Enc.Dlk
  rw [kOf_encode, NumE.nBOf_encode, qOf_encode, uenum_card KQE.enumXVA E, uenum_card enumPO E,
    Fintype.card_congr (brE E), Fintype.card_fin, Fintype.card_congr (fE E), Fintype.card_fin]
  rfl

/-! ### Reordering the rows -/

/-- The instance `A` with its row sets listed in another order. -/
def reorder (A : FullInstance) (s : List (Finset (Fin A.n))) (h : s.Perm A.sets) : FullInstance where
  n := A.n
  sets := s
  ζ := A.ζ
  M := A.M
  x0 := A.x0
  card_le S hS := A.card_le S (h.mem_iff.1 hS)
  occ_le i := by rw [(h.filter _).length_eq]; exact A.occ_le i
  ζ_pos := A.ζ_pos
  strict_box := A.strict_box
  strict_rows S hS := A.strict_rows S (h.mem_iff.1 hS)

/-- **A reordering of the rows has the same polytope** (it depends on membership only). -/
theorem reorder_polytope (A : FullInstance) (s : List (Finset (Fin A.n))) (h : s.Perm A.sets) :
    (reorder A s h).polytope = A.polytope := by
  ext x
  exact and_congr Iff.rfl ⟨fun H S hS => H S (h.mem_iff.2 hS), fun H S hS => H S (h.mem_iff.1 hS)⟩

/-- **Membership and gap transfer** through a reordering. -/
theorem reorder_good (A : FullInstance) (s : List (Finset (Fin A.n))) (h : s.Perm A.sets)
    (x : Fin A.n → ℝ) (ρ : ℝ) :
    (x ∈ (reorder A s h).polytope ∧ GapLE (reorder A s h).polytope (reorder A s h).M x ρ) ↔
      (x ∈ A.polytope ∧ GapLE A.polytope A.M x ρ) := by
  show (x ∈ (reorder A s h).polytope ∧ GapLE (reorder A s h).polytope A.M x ρ) ↔ _
  rw [reorder_polytope]
  exact Iff.rfl

/-! ### Encoded full instances -/

/-- An encoded full instance: `(n, sets, ζ, sources, x0)`, rationals as `(num, den)`. -/
abbrev FCode := ℕ × List (List ℕ) × (ℕ × ℕ) × List ℕ × List (ℕ × ℕ)

/-- The value of an encoded rational. -/
def qv (p : ℕ × ℕ) : ℚ := (p.1 : ℚ) / p.2

/-- **`c` lists the full instance `A` exactly**: every row as a duplicate-free list with exactly
the indices of its set, in the order of `A.sets` (so all entries and multiplicities are
accounted for), `ζ` and the point with positive denominators, and the matching sources. -/
structure Agree2 (c : FCode) (A : FullInstance) : Prop where
  n : c.1 = A.n
  sets : c.2.1.map List.toFinset = A.sets.map (Finset.map Fin.valEmbedding)
  sets_nodup : ∀ L ∈ c.2.1, L.Nodup
  ζ_den : 0 < c.2.2.1.2
  ζ : qv c.2.2.1 = A.ζ
  len_src : c.2.2.2.1.length = A.n
  src : ∀ i : Fin A.n, c.2.2.2.1.getD i.val 0 = ((A.M.src i).map (fun j => j.val + 1)).getD 0
  len_x0 : c.2.2.2.2.length = A.n
  x0_den : ∀ i : Fin A.n, 0 < (c.2.2.2.2.getD i.val (0, 1)).2
  x0 : ∀ i : Fin A.n, qv (c.2.2.2.2.getD i.val (0, 1)) = A.x0 i

/-- Every encoded row lists a row set exactly, and its entries are coordinates. -/
theorem Agree2.row_exact {c : FCode} {A : FullInstance} (h : Agree2 c A) {L : List ℕ}
    (hL : L ∈ c.2.1) : L.Nodup ∧ ∃ S ∈ A.sets, L.toFinset = S.map Fin.valEmbedding := by
  refine ⟨h.sets_nodup L hL, ?_⟩
  have : L.toFinset ∈ A.sets.map (Finset.map Fin.valEmbedding) := h.sets ▸ List.mem_map_of_mem hL
  obtain ⟨S, hS, e⟩ := List.mem_map.1 this
  exact ⟨S, hS, e.symm⟩

/-! ### Generic agreement for a compiled full instance

For any `QuadInput` `I`, relaxation `ζ`, and numberings `σE` of the coordinates and `σV` of the
rows, the renumbered instance `(I.full ζ hζ).perm π`, `π = eE⁻¹ ≫ σE`, with rows listed in the
order `σV`. -/

section Gen

variable (I : QuadInput) (ζ : ℚ) (hζ : 0 < ζ ∧ ζ ≤ 1)
  (σE : I.TP.EH ≃ Fin I.HP.toH3.ne) (σV : I.TP.VH ≃ Fin I.HP.toH3.nv)

/-- The coordinate renumbering. -/
noncomputable def πG : Fin I.HP.toH3.ne ≃ Fin I.HP.toH3.ne := I.HP.eE.symm.trans σE

/-- The rows in the order `σV`. -/
noncomputable def setsG : List (Finset (Fin I.HP.toH3.ne)) :=
  (List.finRange I.HP.toH3.nv).map fun j => (I.HP.inc (I.HP.eV (σV.symm j))).map (πG I σE).toEmbedding

lemma finRange_map_perm {n : ℕ} (τ : Fin n ≃ Fin n) : ((List.finRange n).map τ).Perm (List.finRange n) :=
  (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map τ.injective) (List.nodup_finRange n)).2
    fun a => by simp only [List.mem_map, List.mem_finRange, true_and]; exact ⟨fun _ => trivial,
      fun _ => ⟨τ.symm a, τ.apply_symm_apply a⟩⟩

theorem setsG_perm : (setsG I σE σV).Perm ((I.full ζ hζ).perm (πG I σE)).sets := by
  have h := (finRange_map_perm (σV.symm.trans I.HP.eV)).map
    (fun v => (I.HP.inc v).map (πG I σE).toEmbedding)
  rw [List.map_map] at h
  refine h.trans (List.Perm.of_eq ?_)
  show _ = (((List.finRange I.HP.toH3.nv).map I.HP.inc).map _)
  exact (List.map_map (f := I.HP.inc) (g := Finset.map (πG I σE).toEmbedding)
    (l := List.finRange I.HP.toH3.nv)).symm

/-- The output instance. -/
noncomputable def outG : FullInstance :=
  reorder ((I.full ζ hζ).perm (πG I σE)) (setsG I σE σV) (setsG_perm I ζ hζ σE σV)

lemma mem_setsG (j : Fin I.HP.toH3.nv) (i : Fin I.HP.toH3.ne) :
    i ∈ (I.HP.inc (I.HP.eV (σV.symm j))).map (πG I σE).toEmbedding ↔
      σV.symm j ∈ I.TP.edge (σE.symm i) := by
  simp only [Finset.mem_map_equiv, HG.inc, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [HG.toH3_mem]
  simp only [Equiv.symm_apply_apply, πG, Equiv.symm_trans_apply, Equiv.symm_symm]
  rfl

lemma πG_symm (x : I.TP.EH) : (πG I σE).symm (σE x) = I.HP.eE x := by
  simp only [πG, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]

/-- **Agreement of a code with the output instance** from data on the structural types. -/
theorem agree2_gen (c : FCode) (hn : c.1 = I.HP.toH3.ne) (hsl : c.2.1.length = I.HP.toH3.nv)
    (hrow : ∀ j : Fin I.HP.toH3.nv, (c.2.1.getD j.val []).Nodup ∧
      (∀ a ∈ c.2.1.getD j.val [], a < I.HP.toH3.ne) ∧
      ∀ i : Fin I.HP.toH3.ne, i.val ∈ c.2.1.getD j.val [] ↔ σV.symm j ∈ I.TP.edge (σE.symm i))
    (hz1 : 0 < c.2.2.1.2) (hz2 : qv c.2.2.1 = ζ)
    (hls : c.2.2.2.1.length = I.HP.toH3.ne)
    (hsrc : ∀ x, c.2.2.2.1.getD (σE x).val 0 =
      (((I.TP.lift (Ports.M I.S I.k)).src x).map (fun z => (σE z).val + 1)).getD 0)
    (hlx : c.2.2.2.2.length = I.HP.toH3.ne)
    (hx0 : ∀ x, 0 < (c.2.2.2.2.getD (σE x).val (0, 1)).2 ∧ qv (c.2.2.2.2.getD (σE x).val (0, 1)) =
      (1 - ζ / 2) * (if I.TP.ext I.pInt x = 1 then 1 else 0) + ζ / 4) :
    Agree2 c (outG I ζ hζ σE σV) where
  n := hn
  sets := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_map]; show _ = (setsG I σE σV).length
      rw [setsG, List.length_map, List.length_finRange, hsl]
    · intro m h1 h2
      rw [List.getElem_map, List.getElem_map]
      have hm : m < I.HP.toH3.nv := by rw [List.length_map] at h1; omega
      have hj := hrow ⟨m, hm⟩
      have hL : c.2.1.getD m [] = c.2.1[m] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
      rw [hL] at hj
      show _ = Finset.map Fin.valEmbedding ((setsG I σE σV)[m]'_)
      simp only [setsG, List.getElem_map, List.getElem_finRange]
      ext a
      rw [List.mem_toFinset, Finset.mem_map]
      constructor
      · intro ha
        refine ⟨⟨a, hj.2.1 a ha⟩, ?_, rfl⟩
        rw [mem_setsG]; exact (hj.2.2 ⟨a, hj.2.1 a ha⟩).1 ha
      · rintro ⟨i, hi, rfl⟩
        rw [mem_setsG] at hi
        exact (hj.2.2 i).2 (by simpa using hi)
  sets_nodup L hL := by
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hL
    have hj := (hrow ⟨m, by omega⟩).1
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm] at hj
  ζ_den := hz1
  ζ := hz2
  len_src := hls
  src i := by
    obtain ⟨x, rfl⟩ := σE.surjective i
    rw [hsrc]
    show _ = (((((I.TP.lift (Ports.M I.S I.k)).src (I.HP.eE.symm ((πG I σE).symm (σE x)))).map
      I.HP.eE).map (πG I σE)).map (fun j => j.val + 1)).getD 0
    rw [πG_symm, Equiv.symm_apply_apply, Option.map_map, Option.map_map]
    congr 2
    funext z
    simp [πG]
  len_x0 := hlx
  x0_den i := by obtain ⟨x, rfl⟩ := σE.surjective i; exact (hx0 x).1
  x0 i := by
    obtain ⟨x, rfl⟩ := σE.surjective i
    rw [(hx0 x).2]
    show _ = (1 - ζ / 2) * I.xInt ((πG I σE).symm (σE x)) + ζ / 4
    rw [πG_symm]
    unfold QuadInput.xInt
    rw [Equiv.symm_apply_apply]

end Gen

/-! The same, with the coordinates typed at `Fin (I.full ζ hζ).n` (which unifies cheaply with
`Fin (instF E).n`; `Fin (instF E).n =?= Fin (QE E).HP.toH3.ne` at the concrete instance does
not). -/

section GenF

variable (I : QuadInput) (ζ : ℚ) (hζ : 0 < ζ ∧ ζ ≤ 1)
  (σE : I.TP.EH ≃ Fin (I.full ζ hζ).n) (σV : I.TP.VH ≃ Fin I.HP.toH3.nv)

/-- The output instance. -/
noncomputable def outGF : FullInstance := outG I ζ hζ σE σV

theorem outGF_good (xs : List QEnt) (ρ : ℝ) :
    (ptOf xs (outGF I ζ hζ σE σV).n ∈ (outGF I ζ hζ σE σV).polytope ∧
      GapLE (outGF I ζ hζ σE σV).polytope (outGF I ζ hζ σE σV).M (ptOf xs (outGF I ζ hζ σE σV).n) ρ) ↔
    (ptOf xs (I.full ζ hζ).n ∈ ((I.full ζ hζ).perm ((eEZ I ζ hζ).symm.trans σE)).polytope ∧
      GapLE ((I.full ζ hζ).perm ((eEZ I ζ hζ).symm.trans σE)).polytope
        ((I.full ζ hζ).perm ((eEZ I ζ hζ).symm.trans σE)).M (ptOf xs (I.full ζ hζ).n) ρ) :=
  reorder_good _ _ (setsG_perm I ζ hζ σE σV) _ _

theorem agree2F (c : FCode) (hn : c.1 = (I.full ζ hζ).n) (hsl : c.2.1.length = I.HP.toH3.nv)
    (hrow : ∀ j : Fin I.HP.toH3.nv, (c.2.1.getD j.val []).Nodup ∧
      (∀ a ∈ c.2.1.getD j.val [], a < (I.full ζ hζ).n) ∧
      ∀ i : Fin (I.full ζ hζ).n, i.val ∈ c.2.1.getD j.val [] ↔ σV.symm j ∈ I.TP.edge (σE.symm i))
    (hz1 : 0 < c.2.2.1.2) (hz2 : qv c.2.2.1 = ζ)
    (hls : c.2.2.2.1.length = (I.full ζ hζ).n)
    (hsrc : ∀ x, c.2.2.2.1.getD (σE x).val 0 =
      (((I.TP.lift (Ports.M I.S I.k)).src x).map (fun z => (σE z).val + 1)).getD 0)
    (hlx : c.2.2.2.2.length = (I.full ζ hζ).n)
    (hx0 : ∀ x, 0 < (c.2.2.2.2.getD (σE x).val (0, 1)).2 ∧ qv (c.2.2.2.2.getD (σE x).val (0, 1)) =
      (1 - ζ / 2) * (if I.TP.ext I.pInt x = 1 then 1 else 0) + ζ / 4) :
    Agree2 c (outGF I ζ hζ σE σV) :=
  agree2_gen I ζ hζ σE σV c hn hsl hrow hz1 hz2 hls hsrc hlx hx0

end GenF

/-! ### The class (2) serialization -/

/-- The coordinates (edge indices) in the row of the vertex with code `vc`. -/
noncomputable def rowO2 (l : List Bool) (vc : List ℕ) : List ℕ :=
  (List.range (ordE2 l).length).filter fun i => decide (vc ∈ edgeC CodedSys.portsC (l, (ordE2 l).getD i []))

/-- `ζ = c₀ / Dz` as `(numerator, denominator)`; `c₀` is a fixed constant. -/
noncomputable def zC (l : List Bool) : ℕ × ℕ := (c0.num.toNat, c0.den * DzOf l)

/-- The matching source of the coordinate with code `c`. -/
noncomputable def srcO2 (l : List Bool) (c : List ℕ) : ℕ :=
  if AllowE.entry (liftC mC2 c) 0 = 0 then 0
  else Number.posOf (ordE2 l) ((liftC mC2 c).drop 1) + 1

/-- The strict point at the coordinate with code `c`: `1 − ζ/4` or `ζ/4`. -/
noncomputable def x0O2 (l : List Bool) (c : List ℕ) : ℕ × ℕ :=
  if extC (pPC l) c then (4 * (zC l).2 - (zC l).1, 4 * (zC l).2) else ((zC l).1, 4 * (zC l).2)

/-- **The serialized class (2) instance.** -/
noncomputable def build2 (l : List Bool) : FCode :=
  ((ordE2 l).length, (ordV2 l).map (rowO2 l), zC l, (ordE2 l).map (srcO2 l), (ordE2 l).map (x0O2 l))

lemma b2_n (l : List Bool) : (build2 l).1 = (ordE2 l).length := by simp only [build2]
lemma b2_sets (l : List Bool) : (build2 l).2.1 = (ordV2 l).map (rowO2 l) := by simp only [build2]
lemma b2_z (l : List Bool) : (build2 l).2.2.1 = zC l := by simp only [build2]
lemma b2_srcs (l : List Bool) : (build2 l).2.2.2.1 = (ordE2 l).map (srcO2 l) := by simp only [build2]
lemma b2_x0 (l : List Bool) : (build2 l).2.2.2.2 = (ordE2 l).map (x0O2 l) := by simp only [build2]

/-! ### Agreement -/

lemma c0_num_pos : 0 < c0.num := Rat.num_pos.2 c0_pos

lemma zC_den : 0 < (zC E.encode).2 := by
  rw [zC, DzOf_encode]; exact Nat.mul_pos c0.den_pos (Dz_pos E)

lemma qv_zC : qv (zC E.encode) = zetaE E := by
  rw [qv, zC, DzOf_encode, zetaE_eq]
  have h : ((c0.num.toNat : ℕ) : ℚ) = (c0.num : ℚ) := by
    have := Int.toNat_of_nonneg c0_num_pos.le
    exact_mod_cast this
  push_cast
  rw [h, ← div_div, Rat.num_div_den]

lemma zC_le : (zC E.encode).1 ≤ (zC E.encode).2 := by
  have h1 := (zetaE_ok E).2
  rw [← qv_zC, qv, div_le_one (by exact_mod_cast zC_den E)] at h1
  exact_mod_cast h1

/-- Membership in an edge, read off a listing of edge codes (generic instances). -/
theorem rowMem_gen {ι : Type} {enc : ι → List Bool} {S : ι → RowSys} (A : CodedSys enc S)
    (h : ∀ i, (S i).Covers) (i : ι) (L : List ℕ) (e : ((S i).toOcc (h i)).EH)
    (hk : L = rk e) (y : ((S i).toOcc (h i)).VH) :
    rk y ∈ edgeC A (enc i, L) ↔ y ∈ ((S i).toOcc (h i)).edge e := by
  rw [hk]; exact (mem_edgeC (A := A) i e y).symm

variable (E : EndOfLine)

/-- The output class (2) instance: `(instF E).perm (πF E)` with rows in the order `numV2`. -/
noncomputable abbrev outF : FullInstance := outGF (Asm.QE E) (zetaE E) (zetaE_ok E) (numE2 E) (numV2 E)

lemma getD_ordE2 (i : Fin (instF E).n) :
    letI := MatchE.rkEH (Ports.portSys (SA E) (kA E)) (covers2 E)
    (ordE2 E.encode).getD i.val [] = rk ((numE2 E).symm i) := by
  rw [List.getD_eq_getElem?_getD, numE2_symm_code, Option.getD_some]

lemma getD_rows2 (j : Fin (Asm.QE E).HP.toH3.nv) :
    ((ordV2 E.encode).map (rowO2 E.encode)).getD j.val [] =
      letI := rkVH (Ports.portSys (SA E) (kA E)) (covers2 E)
      rowO2 E.encode (rk ((numV2 E).symm j)) := by
  let _ := rkVH (Ports.portSys (SA E) (kA E)) (covers2 E)
  exact getD_map_of (numV2_symm_code E j) _ _

lemma row2 (j : Fin (Asm.QE E).HP.toH3.nv) :
    (((ordV2 E.encode).map (rowO2 E.encode)).getD j.val []).Nodup ∧
      (∀ a ∈ ((ordV2 E.encode).map (rowO2 E.encode)).getD j.val [], a < (instF E).n) ∧
      ∀ i : Fin (instF E).n, i.val ∈ ((ordV2 E.encode).map (rowO2 E.encode)).getD j.val [] ↔
        (numV2 E).symm j ∈ (Asm.QE E).TP.edge ((numE2 E).symm i) := by
  let _ := rkVH (Ports.portSys (SA E) (kA E)) (covers2 E)
  let _ := MatchE.rkEH (Ports.portSys (SA E) (kA E)) (covers2 E)
  rw [getD_rows2]
  refine ⟨List.nodup_range.filter _, fun a ha => ?_, fun i => ?_⟩
  · have := (List.mem_filter.1 ha).1
    rw [List.mem_range, length_ordE2] at this; exact this
  · rw [rowO2, List.mem_filter, List.mem_range, length_ordE2, decide_eq_true_iff]
    rw [rowMem_gen CodedSys.portsC covers2 E _ ((numE2 E).symm i) (getD_ordE2 E i)]
    exact ⟨fun h => h.2, fun h => ⟨i.isLt, h⟩⟩

lemma srcO2_rk (x : EH2 E) :
    letI := MatchE.rkEH (Ports.portSys (SA E) (kA E)) (covers2 E)
    srcO2 E.encode (rk x) = (((((Ports.portSys (SA E) (kA E)).toOcc (covers2 E)).lift
      (Ports.M (SA E) (kA E))).src x).map (fun z => (numE2 E z).val + 1)).getD 0 := by
  let _ := MatchE.rkEH (Ports.portSys (SA E) (kA E)) (covers2 E)
  unfold srcO2
  rw [src2_rk E x]
  rcases (((Ports.portSys (SA E) (kA E)).toOcc (covers2 E)).lift (Ports.M (SA E) (kA E))).src x
    with _ | z
  · rfl
  · show (if AllowE.entry (1 :: rk z) 0 = 0 then 0 else Number.posOf (ordE2 E.encode)
      ((1 :: rk z).drop 1) + 1) = _
    simp only [AllowE.entry, List.getElem?_cons_zero, Option.getD_some, one_ne_zero, ↓reduceIte,
      List.drop_succ_cons, List.drop_zero, Option.map_some, Option.getD_some]
    rw [numE2_code]

lemma x0O2_val (b : Bool) :
    0 < (if b then (4 * (zC E.encode).2 - (zC E.encode).1, 4 * (zC E.encode).2)
      else ((zC E.encode).1, 4 * (zC E.encode).2)).2 ∧
    qv (if b then (4 * (zC E.encode).2 - (zC E.encode).1, 4 * (zC E.encode).2)
      else ((zC E.encode).1, 4 * (zC E.encode).2)) =
      (1 - zetaE E / 2) * (if b then 1 else 0) + zetaE E / 4 := by
  have hd := zC_den E
  have hle := zC_le E
  have hz := qv_zC E
  rw [qv] at hz
  have hD : (0 : ℚ) < (zC E.encode).2 := by exact_mod_cast hd
  cases b
  · refine ⟨by simp only [Bool.false_eq_true, ↓reduceIte]; omega, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, qv, mul_zero, zero_add]
    rw [← hz]; push_cast; field_simp
  · refine ⟨by simp only [↓reduceIte]; omega, ?_⟩
    simp only [↓reduceIte, qv, mul_one]
    rw [← hz, Nat.cast_sub (by omega)]; push_cast; field_simp; ring

lemma x0O2_rk (x : EH2 E) :
    letI := MatchE.rkEH (Ports.portSys (SA E) (kA E)) (covers2 E)
    0 < (x0O2 E.encode (rk x)).2 ∧ qv (x0O2 E.encode (rk x)) =
      (1 - zetaE E / 2) * (if (Asm.QE E).TP.ext (Asm.QE E).pInt x = 1 then 1 else 0) + zetaE E / 4 := by
  let _ := MatchE.rkEH (Ports.portSys (SA E) (kA E)) (covers2 E)
  have h := x0O2_val E (extC (pPC E.encode) (rk x))
  unfold x0O2
  rw [x02_rk] at h ⊢
  simpa only [decide_eq_true_eq] using h

lemma ordE2_at (x : EH2 E) :
    letI := MatchE.rkEH (Ports.portSys (SA E) (kA E)) (covers2 E)
    (ordE2 E.encode)[(numE2 E x).val]? = some (rk x) := by
  have h := numE2_symm_code E (numE2 E x)
  rwa [Equiv.symm_apply_apply] at h

lemma src_at (x : EH2 E) : ((ordE2 E.encode).map (srcO2 E.encode)).getD (numE2 E x).val 0 =
    (((((Ports.portSys (SA E) (kA E)).toOcc (covers2 E)).lift
      (Ports.M (SA E) (kA E))).src x).map (fun z => (numE2 E z).val + 1)).getD 0 := by
  let _ := MatchE.rkEH (Ports.portSys (SA E) (kA E)) (covers2 E)
  rw [getD_map_of (ordE2_at E x), srcO2_rk]

lemma x0_at (x : EH2 E) :
    0 < (((ordE2 E.encode).map (x0O2 E.encode)).getD (numE2 E x).val (0, 1)).2 ∧
    qv (((ordE2 E.encode).map (x0O2 E.encode)).getD (numE2 E x).val (0, 1)) =
      (1 - zetaE E / 2) * (if (Asm.QE E).TP.ext (Asm.QE E).pInt x = 1 then 1 else 0) + zetaE E / 4 := by
  let _ := MatchE.rkEH (Ports.portSys (SA E) (kA E)) (covers2 E)
  rw [getD_map_of (ordE2_at E x)]; exact x0O2_rk E x

/-- **The serialization lists the output class (2) instance exactly.** -/
theorem build2_agree : Agree2 (build2 E.encode) (outF E) := by
  let _ := MatchE.rkEH (Ports.portSys (SA E) (kA E)) (covers2 E)
  refine agree2F (Asm.QE E) (zetaE E) (zetaE_ok E) (numE2 E) (numV2 E) (build2 E.encode)
    ((b2_n _).trans (length_ordE2 E))
    (by rw [b2_sets, List.length_map, length_ordV2])
    (fun j => by rw [b2_sets]; exact row2 E j)
    (by rw [b2_z]; exact zC_den E) (by rw [b2_z]; exact qv_zC E)
    (by rw [b2_srcs, List.length_map]; exact length_ordE2 E)
    (fun x => by rw [b2_srcs]; exact src_at E x)
    (by rw [b2_x0, List.length_map]; exact length_ordE2 E)
    (fun x => by rw [b2_x0]; exact x0_at E x)

/-! ### Cost -/

section Cost

attribute [local irreducible] kOf NumE.nBOf qOf KQE.enumXVA enumPO in
theorem poly_DzOf : Poly DzOf := by
  unfold DzOf
  have hX : Poly (fun l : List Bool => (KQE.enumXVA.f l).length) := Poly.length.comp KQE.enumXVA.poly
  have hO : Poly (fun l : List Bool => (enumPO.f l).length) := Poly.length.comp enumPO.poly
  have hk : Poly (fun l : List Bool => kOf l + 1) := Poly.add.comp (poly_kOf.pair (const 1))
  have hb : Poly (fun l : List Bool => NumE.nBOf l * qOf l) := Poly.mul.comp (poly_nBOf.pair poly_qOf)
  have hz : Poly (fun l : List Bool =>
      2 * ((KQE.enumXVA.f l).length + 1) * (1 + 36 * (enumPO.f l).length)) :=
    Poly.mul.comp ((Poly.mul.comp ((const 2).pair (Poly.add.comp (hX.pair (const 1))))).pair
      (Poly.add.comp ((const 1).pair (Poly.mul.comp ((const 36).pair hO)))))
  exact Poly.mul.comp ((Poly.mul.comp (hk.pair hb)).pair hz)

attribute [local irreducible] DzOf in
theorem poly_zC : Poly zC := by
  unfold zC
  exact (const _).pair (Poly.mul.comp ((const _).pair poly_DzOf))

attribute [local irreducible] ordE2 edgeC in
theorem poly_rowO2 : Poly (fun p : List Bool × List ℕ => rowO2 p.1 p.2) := by
  unfold rowO2
  simp only [List.getD_eq_getElem?_getD]
  have hm : Poly (fun q : (List Bool × List ℕ) × ℕ =>
      decide (q.1.2 ∈ edgeC CodedSys.portsC (q.1.1, (ordE2 q.1.1)[q.2]?.getD []))) := by
    convert memFn (snd.comp fst) ((poly_edgeC CodedSys.portsC).comp ((fst.comp fst).pair
      (getDFn [] (poly_ordE2.comp (fst.comp fst)) snd))) using 2
    simp only [Function.comp_apply]
    exact decide_eq_decide.2 Iff.rfl
  exact filterFn (p := fun q : (List Bool × List ℕ) × ℕ =>
      decide (q.1.2 ∈ edgeC CodedSys.portsC (q.1.1, (ordE2 q.1.1)[q.2]?.getD []))) hm
    (Poly.range.comp (Poly.length.comp (poly_ordE2.comp fst)))

attribute [local irreducible] ordE2 liftC mC2 AllowE.entry in
theorem poly_srcO2 : Poly (fun p : List Bool × List ℕ => srcO2 p.1 p.2) := by
  unfold srcO2
  have hs : Poly (fun p : List Bool × List ℕ => liftC mC2 p.2) := MatchE.poly_src2.comp snd
  have hp : Poly (fun p : List Bool × List ℕ =>
      Number.posOf (ordE2 p.1) ((liftC mC2 p.2).drop 1)) :=
    Poly.comp (g := fun p : List (List ℕ) × List ℕ => Number.posOf p.1 p.2) (poly_posOf [])
      ((poly_ordE2.comp fst).pair (Poly.drop.comp ((const 1).pair hs)))
  exact iteP (eqFn (LenE.entryFn hs (const 0)) (const 0)) (const 0) (Poly.succ.comp hp)

attribute [local irreducible] zC extC pPC in
theorem poly_x0O2 : Poly (fun p : List Bool × List ℕ => x0O2 p.1 p.2) := by
  unfold x0O2
  have hz : Poly (fun p : List Bool × List ℕ => zC p.1) := poly_zC.comp fst
  have h4 : Poly (fun p : List Bool × List ℕ => 4 * (zC p.1).2) := Poly.mul.comp ((const 4).pair (snd.comp hz))
  have hb : Poly (fun p : List Bool × List ℕ => extC (pPC p.1) p.2) := poly_x02
  exact Poly.ite hb ((Poly.sub.comp (h4.pair (fst.comp hz))).pair h4) ((fst.comp hz).pair h4)

attribute [local irreducible] ordV2 ordE2 rowO2 srcO2 x0O2 zC in
/-- **The class (2) serialization is `Poly`.** -/
theorem poly_build2 : Poly build2 := by
  unfold build2
  have hR : Poly (fun l : List Bool => (ordV2 l).map (rowO2 l)) :=
    mapFn (f := fun q : List Bool × List ℕ => rowO2 q.1 q.2) poly_rowO2 poly_ordV2
  have hS : Poly (fun l : List Bool => (ordE2 l).map (srcO2 l)) :=
    mapFn (f := fun q : List Bool × List ℕ => srcO2 q.1 q.2) poly_srcO2 poly_ordE2
  have hX : Poly (fun l : List Bool => (ordE2 l).map (x0O2 l)) :=
    mapFn (f := fun q : List Bool × List ℕ => x0O2 q.1 q.2) poly_x0O2 poly_ordE2
  exact (Poly.length.comp poly_ordE2).pair (hR.pair (poly_zC.pair (hS.pair hX)))

end Cost

/-! ### End to end -/

/-- A witness `xs` is good for a full instance at gap `ρ`. -/
def GoodA (A : FullInstance) (xs : List QEnt) (ρ : ℝ) : Prop :=
  ptOf xs A.n ∈ A.polytope ∧ GapLE A.polytope A.M (ptOf xs A.n) ρ

lemma GoodA.mono {A : FullInstance} {xs : List QEnt} {ρ ρ' : ℝ} (h : GoodA A xs ρ) (hρ : ρ ≤ ρ') :
    GoodA A xs ρ' := ⟨h.1, h.2.mono hρ⟩

lemma goodF_of (E : EndOfLine) (xs : List QEnt) (ρ : ℝ) (h : GoodA (outF E) xs ρ) :
    GoodF E (πF E) xs ρ := by
  have := (outGF_good (Asm.QE E) (zetaE E) (zetaE_ok E) (numE2 E) (numV2 E) xs ρ).1 h
  unfold GoodF πF eE2 instF
  exact this

/-- Class (2) soundness at one gap, for the serialized instances. -/
theorem class2_sound : ∃ ρ : ℝ, 0 < ρ ∧ ∀ E : EndOfLine,
    PrefixF E (πF E) ∧ Agree2 (build2 E.encode) (outF E) ∧
      ∀ xs : List QEnt, GoodA (outF E) xs ρ →
        ∃ s : Fin E.n → Bool, E.IsSolution s ∧ uDecF (E.encode, xs) = List.ofFn s := by
  obtain ⟨ρ, hρ, h⟩ := decF_sound
  refine ⟨ρ, hρ, fun E => ⟨prefixF_num E, build2_agree E, fun xs hx => ?_⟩⟩
  have := h E (πF E) (prefixF_num E) xs (goodF_of E xs ρ hx)
  exact this

/-- **Class (2), uniform and end to end.** One `Poly` program `build2` maps `E.encode` to the
serialized instance, which lists exactly `outF E`: the canonical renumbering
`(instF E).perm (πF E)` with its rows reordered (same polytope and matching); one `Poly` decoder
`uDecF` and one gap `ρ > 0` turn every witness good for `outF E` into an End-of-Line solution. -/
theorem class2_uniform : Poly build2 ∧ Poly uDecF ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ E : EndOfLine,
    PrefixF E (πF E) ∧ Agree2 (build2 E.encode) (outF E) ∧
      ∀ xs : List QEnt, GoodA (outF E) xs ρ →
        ∃ s : Fin E.n → Bool, E.IsSolution s ∧ uDecF (E.encode, xs) = List.ofFn s :=
  ⟨poly_build2, poly_uDecF, class2_sound⟩

/-- The class (1) conclusion for `E` at gap `ρ`. -/
def Class1At (E : EndOfLine) (ρ : ℝ) : Prop :=
  ∃ (πE : Fin (instE E).H.ne ≃ Fin (instE E).H.ne) (πV : Fin (instE E).H.nv ≃ Fin (instE E).H.nv),
    PrefixE E πE ∧ Agree1 (build1 E.encode) ((instE E).perm πE πV) ∧
    ∀ xs : List QEnt, GoodE E πE πV xs ρ →
      ∃ s : Fin E.n → Bool, E.IsSolution s ∧ uDecE (E.encode, xs) = List.ofFn s

/-- The class (2) conclusion for `E` at gap `ρ`. -/
def Class2At (E : EndOfLine) (ρ : ℝ) : Prop :=
  PrefixF E (πF E) ∧ Agree2 (build2 E.encode) (outF E) ∧
    ∀ xs : List QEnt, GoodA (outF E) xs ρ →
      ∃ s : Fin E.n → Bool, E.IsSolution s ∧ uDecF (E.encode, xs) = List.ofFn s

lemma Class1At.mono {E : EndOfLine} {ρ1 ρ : ℝ} (h : Class1At E ρ1) (hle : ρ ≤ ρ1) : Class1At E ρ := by
  obtain ⟨πE, πV, hp, ha, hd⟩ := h
  refine ⟨πE, πV, hp, ha, fun xs hx => hd xs ⟨hx.1, fun z hz => le_trans (hx.2 z hz) hle⟩⟩

lemma Class2At.mono {E : EndOfLine} {ρ2 ρ : ℝ} (h : Class2At E ρ2) (hle : ρ ≤ ρ2) : Class2At E ρ := by
  obtain ⟨hp, ha, hd⟩ := h
  exact ⟨hp, ha, fun xs hx => hd xs (hx.mono hle)⟩

lemma class1At : ∃ ρ : ℝ, 0 < ρ ∧ ∀ E, Class1At E ρ := by
  obtain ⟨-, -, ρ, hρ, h⟩ := class1_uniform
  exact ⟨ρ, hρ, h⟩

lemma class2At : ∃ ρ : ℝ, 0 < ρ ∧ ∀ E, Class2At E ρ := class2_sound

/-- **Both classes at one rational gap** (the soundness part). -/
theorem core_sound_rat : ∃ ρ : ℚ, 0 < ρ ∧ ∀ E : EndOfLine, Class1At E ρ ∧ Class2At E ρ := by
  obtain ⟨ρ1, hρ1, h1⟩ := class1At
  obtain ⟨ρ2, hρ2, h2⟩ := class2At
  obtain ⟨ρ, hρ0, hρ⟩ := exists_rat_btwn (lt_min hρ1 hρ2)
  exact ⟨ρ, by exact_mod_cast hρ0, fun E =>
    ⟨(h1 E).mono (hρ.le.trans (min_le_left _ _)), (h2 E).mono (hρ.le.trans (min_le_right _ _))⟩⟩

/-- **Uniform hardness for both classes of `thm:core`, at one rational gap.** There are `Poly`
builders `build1`, `build2`, `Poly` decoders `uDecE`, `uDecF`, and one rational `ρ > 0`, fixed
before the instance, such that for every End-of-Line instance `E` (`Class1At`, `Class2At`): the
builders' outputs list exactly a class (1) instance with canonical query prefix and a class (2)
instance, and every rational witness of either at gap `≤ ρ` decodes to an End-of-Line solution.
PPAD membership is a separate statement. -/
theorem core_uniform_hardness : Poly build1 ∧ Poly build2 ∧ Poly uDecE ∧ Poly uDecF ∧
    ∃ ρ : ℚ, 0 < ρ ∧ ∀ E : EndOfLine, Class1At E ρ ∧ Class2At E ρ :=
  ⟨poly_build1, poly_build2, poly_uDecE, poly_uDecF, core_sound_rat⟩

end Lemmata.PolyhedralPPAD.OutF
