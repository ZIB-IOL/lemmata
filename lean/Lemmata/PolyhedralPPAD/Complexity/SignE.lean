module

public import Lemmata.PolyhedralPPAD.Complexity.NQE

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The signs of the source code words from `E.encode`

The slot constants of the field program include the signs of the code words
of the source `v_*` and of its successor `w_*` (`sq (cvs i)`, `sq (cws i)`). This file computes
them from `E.encode`, with no advice:

* `srcB l`: the bits of `v_* = (s₀, d_v)` as a list in the order of `numE`: the stage bits of
  `s₀ = L − k₀` with `k₀ = cc_P + (n + g_S + j₀)`, the register (zero), the cells of `S` (its
  transcript on input `0` below the output cell of `j₀`, zero above it), and the transcript of
  `P` on input `0` (`srcB_spec`). Here `j₀` is the first index with `S(0)_j = 1`, read off the
  evaluation of the decoded circuit, and `P(0) = 0`.
* `sucB l`: the bits of `w_*`, the source bits plus the edit of the step forward at `s₀`, with
  the addressed values read from `srcB l` (`sucB_spec`).
* `sgC l bits i`: the sign at position `i` of the code word of the bit list `bits`:
  `χ(wd(bits)(site_i), v_i)`, with `wd` evaluated by `wdB` (`sgC_eq`).

`sgL l (srcB l)` and `sgL l (sucB l)` satisfy the hypotheses `h₁`, `h₂` of `nqM_rk`
(`sg1_spec`, `sg2_spec`).
-/

open Finset

namespace Lemmata.PolyhedralPPAD.SignE

open Lookup Coding LG Asm Ranked EnumLk Complexity ParseEOL Params GraphData AllowE Enum
open EnumLkE LenE ShiftE TermE ParseGates

/-! ### Transcripts from decoded circuits -/

/-- The transcript of a decoded circuit: all wires, then the outputs. -/
def tvL (gs : List (ℕ × ℕ × ℕ)) (os : List ℕ) (x : List Bool) : List Bool :=
  wiresD gs x ++ evalD gs os x

lemma length_tvL (gs : List (ℕ × ℕ × ℕ)) (os : List ℕ) (x : List Bool) :
    (tvL gs os x).length = x.length + gs.length + os.length := by
  simp [tvL, wiresD, evalD, length_foldl_wStep]

theorem tvL_eq {n : ℕ} (C : BooleanCircuit n) (x : Fin n → Bool) (c : Fin (cc C)) :
    (tvL (gcodes C) (outs C) (List.ofFn x)).getD c false = LG.tv C x c := by
  have hw : (wiresD (gcodes C) (List.ofFn x)).length = n + C.gateCount := by
    simp [wiresD, length_foldl_wStep, length_gcodes]
  unfold tvL LG.tv
  by_cases h : c.val < n + C.gateCount
  · rw [dif_pos h, List.getD_append _ _ _ _ (by omega), wiresD_eq C x _ h]
  · rw [dif_neg h, List.getD_append_right _ _ _ _ (by omega), hw, evalD_eq,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    have hc := c.isLt
    unfold cc at hc
    rw [dif_pos (by omega), Option.getD_some]
    congr 1; ext; simp only; omega

/-! ### The source -/

/-- The decoded data: `n`, gate codes and outputs of `S` and of `P`. -/
def nD (l : List Bool) : ℕ := (decE l).1.1
def gSD (l : List Bool) : List (ℕ × ℕ × ℕ) := (decE l).1.2.1
def oSD (l : List Bool) : List ℕ := (decE l).1.2.2.1
def gPD (l : List Bool) : List (ℕ × ℕ × ℕ) := (decE l).2.2.1
def oPD (l : List Bool) : List ℕ := (decE l).2.2.2.1

/-- `j₀`: the first index with `S(0)_j = 1`. -/
def j0D (l : List Bool) : ℕ := (evalD (gSD l) (oSD l) (List.replicate (nD l) false)).findIdx id
/-- The output cell of `j₀` in `S`. -/
def ocD (l : List Bool) : ℕ := nD l + (gSD l).length + j0D l
/-- The stage `s₀ = L − k₀` of the source. -/
def s0D (l : List Bool) : ℕ := lOf l - ((nD l + (gPD l).length + nD l) + ocD l)

/-- **The bits of the source, in the order of `numE`.** -/
def srcB (l : List Bool) : List Bool :=
  (List.range (lOf l - 1)).map (fun k => decide (k + 1 ≤ s0D l)) ++
    List.replicate (nD l) false ++
    (List.range (nD l + (gSD l).length + nD l)).map (fun c =>
      if c < ocD l then (tvL (gSD l) (oSD l) (List.replicate (nD l) false)).getD c false
      else false) ++
    tvL (gPD l) (oPD l) (List.replicate (nD l) false)

variable (E : EndOfLine)

lemma decE_E : decE E.encode = ((E.n, gcodes E.S, outs E.S, E.P.encode), (E.n, gcodes E.P, outs E.P, [])) :=
  decE_encode E

lemma nD_E : nD E.encode = E.n := by simp [nD, decE_E]
lemma gSD_E : gSD E.encode = gcodes E.S := by simp [gSD, decE_E]
lemma oSD_E : oSD E.encode = outs E.S := by simp [oSD, decE_E]
lemma gPD_E : gPD E.encode = gcodes E.P := by simp [gPD, decE_E]
lemma oPD_E : oPD E.encode = outs E.P := by simp [oPD, decE_E]

lemma zero_list : List.replicate E.n false = List.ofFn (zero E) := by
  rw [show zero E = fun _ => false from rfl, List.ofFn_const]

lemma j0D_E : j0D E.encode = (j0 E).val := by
  rw [j0D, nD_E, gSD_E, oSD_E, zero_list, evalD_eq]
  have hl : (j0 E).val < (List.ofFn (E.S.eval (zero E))).length := by simp
  rw [List.findIdx_eq hl]
  refine ⟨by simpa using j0_spec E, fun i hi => ?_⟩
  have := j0_min E ⟨i, by omega⟩ hi
  simp [this]

lemma ocD_E : ocD E.encode = (ocC E.S (j0 E)).val := by
  rw [ocD, nD_E, gSD_E, j0D_E, length_gcodes]; rfl

lemma s0D_E : s0D E.encode = (s0 E).val := by
  rw [s0D, ocD_E, nD_E, gPD_E, length_gcodes, lOf_encode]; rfl

lemma getD_mapRange {β : Type} (n k : ℕ) (f : ℕ → β) (d : β) (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]; rfl

/-- The four parts of `srcB` for `E`. -/
lemma srcB_E : srcB E.encode =
    (List.range ((graph E).L - 1)).map (fun k => decide (k + 1 ≤ (s0 E).val)) ++
    (List.replicate E.n false ++
    ((List.range (LG.cc E.S)).map (fun c =>
      if c < (ocC E.S (j0 E)).val then (tvL (gcodes E.S) (outs E.S) (List.ofFn (zero E))).getD c false
      else false) ++
    tvL (gcodes E.P) (outs E.P) (List.ofFn (zero E)))) := by
  rw [srcB, s0D_E, ocD_E, nD_E, gSD_E, oSD_E, gPD_E, oPD_E, lOf_encode, length_gcodes, zero_list]
  simp only [List.append_assoc]
  rfl

lemma length_srcB : (srcB E.encode).length = Fintype.card (Bits (graph E)) := by
  rw [ShiftE.card_bitsE, srcB_E]
  simp only [List.length_append, List.length_map, List.length_range, List.length_replicate,
    length_tvL, List.length_ofFn, length_gcodes, length_outs]
  unfold LG.cc; omega

/-- **`srcB` lists the bits of the source.** -/
theorem srcB_spec (b : Bits (graph E)) :
    (srcB E.encode).getD (numE E b).val false = Enc.bitsOf (vs E) b := by
  rw [srcB_E]
  set A := (List.range ((graph E).L - 1)).map (fun k => decide (k + 1 ≤ (s0 E).val))
  have hA : A.length = (graph E).L - 1 := by simp [A]
  rcases b with j | p
  · rw [numE_val]
    simp only
    rw [List.getD_append _ _ _ _ (by rw [hA]; exact j.isLt), getD_mapRange _ _ _ _ j.isLt]
    rfl
  · erw [numE_pnE]
    rw [List.getD_append_right _ _ _ _ (by omega), hA, Nat.add_sub_cancel_left]
    rcases p with i | c | c
    · show (List.replicate E.n false ++ _).getD i.val false = false
      rw [List.getD_append _ _ _ _ (by simp), List.getD_replicate _ i.isLt]
    · show (List.replicate E.n false ++ _).getD (E.n + c.val) false = dv E (Sum.inr (Sum.inl c))
      rw [List.getD_append_right _ _ _ _ (by simp), List.length_replicate, Nat.add_sub_cancel_left,
        List.getD_append _ _ _ _ (by simp), getD_mapRange _ _ _ _ c.isLt]
      simp only [dv, P_zero]
      split_ifs
      · exact tvL_eq E.S (zero E) c
      · rfl
    · show (List.replicate E.n false ++ _).getD (E.n + (LG.cc E.S + c.val)) false =
        dv E (Sum.inr (Sum.inr c))
      rw [List.getD_append_right _ _ _ _ (by simp), List.length_replicate, Nat.add_sub_cancel_left,
        List.getD_append_right _ _ _ _ (by simp), List.length_map, List.length_range,
        Nat.add_sub_cancel_left]
      exact tvL_eq E.P (zero E) c

/-! ### The successor of the source -/

/-- The pattern index of the values at three positions of a bit list. -/
def rhoIdx (src : List Bool) (L : ℕ) (a : ℕ × ℕ × ℕ) : ℕ :=
  (if src.getD (L - 1 + a.1) false then 1 else 0) +
    2 * (if src.getD (L - 1 + a.2.1) false then 1 else 0) +
    4 * (if src.getD (L - 1 + a.2.2) false then 1 else 0)

/-- **The bits of the successor of the source**: the source bits plus the edit of the step
forward at `s₀`. -/
def sucB (l : List Bool) : List Bool :=
  (List.range (nBOf l)).map fun k => xor ((srcB l).getD k false)
    (editB (lOf l) (s0D l) true (rsE l (s0D l)).2.1
      ((rsE l (s0D l)).2.2.1.getD (rhoIdx (srcB l) (lOf l) (rsE l (s0D l)).1) false) k)

lemma length_sucB : (sucB E.encode).length = Fintype.card (Bits (graph E)) := by
  simp [sucB, nBOf_encode]

lemma succ_ws : (graph E).succ (vs E) = some (Field.ws (LocalGraph.toGraph (recip E))).1 := by
  have h1 : (LocalGraph.toGraph (recip E)).succ (LocalGraph.toGraph (recip E)).vs =
      some (Field.ws (LocalGraph.toGraph (recip E))) := Option.eq_some_of_isSome _
  cases hs : (graph E).succ (vs E) with
  | none => have := (recip E).vs_succ; rw [hs] at this; simp at this
  | some w =>
      have h2 : (LocalGraph.toGraph (recip E)).succ (LocalGraph.toGraph (recip E)).vs =
          some ⟨w, ((recip E).succ_valid _ _ (recip E).vs_valid hs).1⟩ := by
        simp only [LocalGraph.toGraph, hs, Option.pmap_some]
      rw [h1] at h2
      rw [Option.some.inj h2]

lemma rhoIdx_E : rhoIdx (srcB E.encode) (graph E).L (rsE E.encode (s0 E).val).1 =
    patIdx ((vs E).2 ∘ ((graph E).rs (s0 E)).a) := by
  rw [← rsE_eq E (s0 E)]
  have h : ∀ k : Fin 3, (srcB E.encode).getD ((graph E).L - 1 + pnE E (((graph E).rs (s0 E)).a k))
      false = (vs E).2 (((graph E).rs (s0 E)).a k) := by
    intro k
    have := srcB_spec E (Sum.inr (((graph E).rs (s0 E)).a k))
    rw [numE_pnE E (((graph E).rs (s0 E)).a k)] at this
    exact this
  show rhoIdx (srcB E.encode) (graph E).L (pnE E (((graph E).rs (s0 E)).a 0),
    pnE E (((graph E).rs (s0 E)).a 1), pnE E (((graph E).rs (s0 E)).a 2)) = _
  unfold rhoIdx patIdx
  dsimp only
  rw [h 0, h 1, h 2]; rfl

/-- **`sucB` lists the bits of the successor of the source.** -/
theorem sucB_spec (b : Bits (graph E)) :
    (sucB E.encode).getD (numE E b).val false =
      Enc.bitsOf (Field.ws (LocalGraph.toGraph (recip E))).1 b := by
  rw [Enc.succ_bits (succ_ws E)]
  rw [sucB, getD_mapRange _ _ _ _ (by rw [nBOf_encode]; exact (numE E b).isLt)]
  rw [srcB_spec E b, s0D_E, lOf_encode]
  rw [rhoIdx_E E, ← rsE_eq E (s0 E)]
  show xor _ (editB (graph E).L (s0 E).val true (pnE E ((graph E).rs (s0 E)).pos)
    ((tbl ((graph E).rs (s0 E)).val).getD (patIdx ((vs E).2 ∘ ((graph E).rs (s0 E)).a)) false)
    (numE E b).val) = _
  rw [List.getD_eq_getElem?_getD, tbl_get, editB_S E (s0 E) _ b]
  rfl

/-! ### The signs -/

/-- **The sign at position `i` of the code word of the bit list `bits`.** -/
def sgC (l bits : List Bool) (i : ℕ) : ℤ :=
  if sgnB (tOf l) (idxL (tOf l) (qOf l) (wdB (cOf l) (tOf l) (kOf l) bits
      ((siteD l i).map (GF2.enumL (tOf l))))) (i % qOf l) then 1 else -1

/-- The signs of the code word of `bits` at all positions. -/
def sgL (l bits : List Bool) : List ℤ := (List.range (mOf l)).map (sgC l bits)

theorem sgC_eq (x : Bits (graph E) → Bool) (bits : List Bool)
    (hlen : bits.length = Fintype.card (Bits (graph E)))
    (hbit : ∀ b, bits[(numE E b).val]?.getD false = x b) (i : Fin (encE E).m) :
    (sgC E.encode bits i : ℚ) = Asm.sq ((encE E).sgn x i) := by
  have hc : (encE E).sgn x i =
      (encE E).χ ((encE E).wd x ((encE E).eK i).1) ((encE E).eK i).2 := rfl
  rw [hc, chi_sgn, fE_idx, vIx_eK, vl_wd E x _ bits hlen hbit, coordsF_eK]
  unfold sgC
  rw [tOf_encode, qOf_encode, cOf_encode, kOf_encode]
  split_ifs <;> simp [Asm.sq]
  norm_num

lemma sgL_getD (l bits : List Bool) (i : ℕ) (hi : i < mOf l) : (sgL l bits).getD i 0 = sgC l bits i :=
  getD_mapRange _ _ _ _ hi

/-- **The first sign list is the sign of the source code word** (hypothesis `h₁` of `nqM_rk`). -/
theorem sg1_spec (i : Fin (encE E).m) :
    ((sgL E.encode (srcB E.encode)).getD i 0 : ℚ) = Asm.sq (cvs (recip E) i) := by
  rw [sgL_getD _ _ _ (by rw [mOf_encode]; exact i.isLt)]
  exact sgC_eq E _ _ (length_srcB E) (fun b => by
    rw [← List.getD_eq_getElem?_getD]; exact srcB_spec E b) i

/-- **The second sign list is the sign of the successor's code word** (hypothesis `h₂`). -/
theorem sg2_spec (i : Fin (encE E).m) :
    ((sgL E.encode (sucB E.encode)).getD i 0 : ℚ) = Asm.sq (cws (recip E) i) := by
  rw [sgL_getD _ _ _ (by rw [mOf_encode]; exact i.isLt)]
  exact sgC_eq E _ _ (length_sucB E) (fun b => by
    rw [← List.getD_eq_getElem?_getD]; exact sucB_spec E b) i

/-! ### `N(r,x)` from `E.encode` alone -/

/-- **`N(r,x)` from `E.encode` and the codes of `r` and `x`.** -/
noncomputable def nqE (l : List Bool) (rc xc : List ℕ) : ℤ :=
  NQE.nqM (mOf l) (sgL l (srcB l)) (sgL l (sucB l)) rc xc

/-- **`N(r,x)` is computed from `E.encode`**, with the code-word signs derived, not assumed. -/
theorem nqE_rk (r x : XV (encE E) (progA (encE E).m).nF) :
    nqE E.encode (rk r) (rk x) = NQ (encE E) (progA (encE E).m) (recip E) dA r x := by
  rw [nqE, mOf_encode]
  exact NQE.nqM_rk E _ _ (sg1_spec E) (sg2_spec E) r x

end Lemmata.PolyhedralPPAD.SignE
