module

public import Lemmata.PolyhedralPPAD.Complexity.PointE
public import Lemmata.PolyhedralPPAD.Complexity.Number
public import Lemmata.PolyhedralPPAD.Complexity.NQCost
public import Lemmata.PolyhedralPPAD.Complexity.ShiftE

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The canonical numbering of the edges and vertices on codes

The compiled instances number edges and vertices by `Fintype.equivFin`.
The builder renumbers them explicitly: the edges by `Number.numOf` of the uniform edge listing
(`ThreeE.enumEH1`, `enumEH2`) with the query locations first, the vertices by `numOf` of the
vertex listing without a prefix.

* `brC b`: the code of the branch with index `b` (`brC_rk`). `regSC l j`: the code of the site of
  register bit `j` (`regSC_rk`).
* Class (1): `edgeC1 l k`, the code of the query edge `qEdge1 j β a` (the edge of `locE j β a`)
  at its canonical position `k = canE j β a` (`edgeC1_rk`); `preE l` lists them (`spec1`).
  `numE1 = numOf`, `πE1 = eE⁻¹ ≫ numE1`; **`prefixE_num`**: `PrefixE E (πE1 E)`. Vertices:
  `numV1`, `πV1` (no prefix).
* Class (2): `edgeC2 l k` (`oIx`: the index of `eK⁻¹ (site (reg j), w)`), `qEdge2`, `preF`,
  `spec2`, `numE2`, `πF`; **`prefixF_num`**: `PrefixF E (πF E)`. Vertices: `numV2` (it orders the
  row sets of the output).
* On codes: `ordE1`, `ordV1`, `ordE2`, `ordV2` are `Poly` listings (`poly_ord*`, from
  `poly_preE`, `poly_preF`), and every numbering is the position in its listing (`num*_code`),
  its inverse the entry (`num*_symm_code`).
-/

namespace Lemmata.PolyhedralPPAD.NumE

open Lookup Coding LG Asm Ranked EnumLk Complexity AllowE Enum TermE ParseEOL Params GraphData
open Compiler ThreeE NQE PortsE
open Superstring.BitCode Superstring.BitCode.Poly

/-! ### Branches and register sites on codes -/

/-- The code of the pattern with index `i < 8` (`e8.symm i`). -/
def patCode (i : ℕ) : List ℕ := [1, i % 2, 1, i / 2 % 2, 1, i / 4 % 2]

lemma rk_e8 (i : Fin (2 ^ 3)) : rk (e8.symm i) = patCode i.val := by
  fin_cases i <;> rfl

/-- **The code of the branch with index `b`** (`brE` is mixed radix `(s, u, v)`). -/
def brC (b : ℕ) : List ℕ := Enum.pc [b / 64] (Enum.pc (patCode (b % 64 / 8)) (patCode (b % 8)))

variable (E : EndOfLine)

theorem brC_rk (β : Branch (graph E)) : brC (brE E β).val = rk β := by
  obtain ⟨s, u, v⟩ := β
  have hu := rk_e8 (e8 u)
  have hv := rk_e8 (e8 v)
  rw [Equiv.symm_apply_apply] at hu hv
  have hb : (brE E (s, u, v)).val = (e8 v).val + 8 * (e8 u).val + 64 * s.val := by
    show (finProdFinEquiv (s, finProdFinEquiv (e8 u, e8 v))).val = _
    simp only [finProdFinEquiv_apply_val]; ring
  have h1 := (e8 u).isLt
  have h2 := (e8 v).isLt
  have hr : rk ((s, u, v) : Branch (graph E)) = Enum.pc [s.val] (Enum.pc (rk u) (rk v)) := rfl
  rw [hr, hu, hv, brC, hb]
  norm_num at h1 h2
  congr 3 <;> omega

/-- **The code of the site of register bit `j`.** -/
def regSC (l : List Bool) (j : ℕ) : List ℕ := siteCode (digitsL (kOf l) (kOf l) (lOf l - 1 + j))

theorem regSC_rk (j : Fin E.n) : regSC E.encode j.val = rk ((encE E).site (reg E j)) := by
  rw [regSC, kOf_encode, lOf_encode, rk_site, Enc.site, coordsF_emb]
  have hs := siteL_info (graph E) (numE E) (reg E j)
  rw [show (numE E (reg E j)).val = (graph E).L - 1 + j.val from numE_inr E (Sum.inl j)] at hs
  exact (congrArg siteCode hs).symm

/-! ### Class (1): the query edges at their canonical positions -/

/-- The number of branches, read off the encoded instance. -/
def nBOf (l : List Bool) : ℕ := lOf l * (2 ^ 3 * 2 ^ 3)

lemma nBOf_encode : nBOf E.encode = nB E := by rw [nBOf, lOf_encode]; rfl

/-- The edge code at canonical position `k = j·(P q) + (a + q b)`: `port` of the padded port
variable of the lookup variable `vT (β_b, site (reg j), a)` of lookup `false`. -/
def edgeC1 (l : List Bool) (k : ℕ) : List ℕ :=
  MatchE.portC (0 :: 0 :: 0 :: lkC false (vTC (brC (k % (nBOf l * qOf l) / qOf l))
    (regSC l (k / (nBOf l * qOf l))) (k % qOf l)))

/-- The query edge of `(j, β, a)` in the class (1) occurrence system. -/
noncomputable def qEdge1 (j : Fin E.n) (β : Branch (graph E)) (a : (encE E).F) :
    ((Pad.pad (Ports.portSys (SA E) (kA E))).toOcc Pad.covers).EH :=
  ((Pad.pad (Ports.portSys (SA E) (kA E))).toOcc Pad.covers).repIx
    (Sum.inl (Ports.orig (lkVar E (yT E β ((encE E).site (reg E j)) a))))

lemma canE_val (j : Fin E.n) (β : Branch (graph E)) (a : (encE E).F) :
    (canE E j β a).val = j.val * (nB E * qV E) + ((fE E a).val + qV E * (brE E β).val) := by
  simp [canE, finProdFinEquiv_apply_val]

lemma canE_div (j : Fin E.n) (β : Branch (graph E)) (a : (encE E).F) :
    (canE E j β a).val / (nB E * qV E) = j.val ∧
    (canE E j β a).val % (nB E * qV E) / qV E = (brE E β).val ∧
    (canE E j β a).val % qV E = (fE E a).val := by
  rw [canE_val]
  have ha := (fE E a).isLt
  have hb := (brE E β).isLt
  have hq : 0 < qV E := by positivity
  have hw : (fE E a).val + qV E * (brE E β).val < nB E * qV E := by
    have : (brE E β).val + 1 ≤ nB E := hb
    nlinarith
  have hP : 0 < nB E * qV E := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hw, zero_add]
  · have e1 : ((fE E a).val + qV E * (brE E β).val) / qV E = (brE E β).val := by
      rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt ha, zero_add]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw, e1]
  · rw [show j.val * (nB E * qV E) + ((fE E a).val + qV E * (brE E β).val) =
      (fE E a).val + qV E * (j.val * nB E + (brE E β).val) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

/-- **The query edge of `(j, β, a)` has code `edgeC1` at its canonical position.** -/
theorem edgeC1_rk (j : Fin E.n) (β : Branch (graph E)) (a : (encE E).F) :
    letI := MatchE.rkEH (Pad.pad (Ports.portSys (SA E) (kA E))) Pad.covers
    edgeC1 E.encode (canE E j β a).val = rk (qEdge1 E j β a) := by
  obtain ⟨h1, h2, h3⟩ := canE_div E j β a
  rw [edgeC1, nBOf_encode, qOf_encode, h1, h2, h3, brC_rk, regSC_rk]
  rfl

/-- Every position below `n·(P q)` is canonical. -/
lemma canE_surj (k : ℕ) (hk : k < E.n * (nB E * qV E)) :
    ∃ j β a, (canE E j β a).val = k := by
  have hq : 0 < qV E := by positivity
  have hP : 0 < nB E * qV E := by
    rcases Nat.eq_zero_or_pos (nB E * qV E) with h | h
    · rw [h] at hk; simp at hk
    · exact h
  have hj : k / (nB E * qV E) < E.n := by rw [Nat.div_lt_iff_lt_mul hP]; exact hk
  have hb : k % (nB E * qV E) / qV E < nB E := by
    rw [Nat.div_lt_iff_lt_mul hq]; exact Nat.mod_lt _ hP
  refine ⟨⟨_, hj⟩, (brE E).symm ⟨_, hb⟩, (fE E).symm ⟨k % qV E, Nat.mod_lt _ hq⟩, ?_⟩
  rw [canE_val]
  simp only [Equiv.apply_symm_apply]
  have h1 : k % (nB E * qV E) % qV E = k % qV E :=
    Nat.mod_mod_of_dvd _ (Dvd.intro_left _ rfl)
  have h2 := Nat.mod_add_div (k % (nB E * qV E)) (qV E)
  have h3 := Nat.div_add_mod k (nB E * qV E)
  rw [h1] at h2
  rw [h2, Nat.mul_comm]; exact h3

lemma qEdge1_inj {j j' : Fin E.n} {β β' : Branch (graph E)} {a a' : (encE E).F}
    (h : qEdge1 E j β a = qEdge1 E j' β' a') : j = j' ∧ β = β' ∧ a = a' := by
  have h1 := congrArg (fun p => p.1.1) (Sum.inl.inj h)
  have h2 : lkVar E (yT E β ((encE E).site (reg E j)) a) =
      lkVar E (yT E β' ((encE E).site (reg E j')) a') := Sum.inl.inj (Sum.inl.inj h1)
  have h3 := (lk (encE E) (progA (encE E).m).nF false).injective (Sum.inl.inj h2)
  obtain ⟨h4, h5⟩ := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h3))
  obtain ⟨h6, h7⟩ := Prod.mk.inj h5
  have h8 : reg E j = reg E j' := site_inj E h6
  exact ⟨Sum.inl.inj (Sum.inr.inj h8), h4, h7⟩

/-- **The prefix of class (1)**: the query edge codes in canonical order. -/
def preE (l : List Bool) : List (List ℕ) :=
  (List.range (nOf l * (nBOf l * qOf l))).map (edgeC1 l)

lemma length_preE : (preE E.encode).length = E.n * (nB E * qV E) := by
  rw [preE, List.length_map, List.length_range, nOf_encode, nBOf_encode, qOf_encode]

lemma preE_get (j : Fin E.n) (β : Branch (graph E)) (a : (encE E).F)
    (h : (canE E j β a).val < (preE E.encode).length) :
    letI := MatchE.rkEH (Pad.pad (Ports.portSys (SA E) (kA E))) Pad.covers
    (preE E.encode)[(canE E j β a).val] = rk (qEdge1 E j β a) := by
  rw [← edgeC1_rk]
  simp [preE]

lemma preE_get' (k : ℕ) (hk : k < (preE E.encode).length) (j : Fin E.n) (β : Branch (graph E))
    (a : (encE E).F) (hx : (canE E j β a).val = k) :
    letI := MatchE.rkEH (Pad.pad (Ports.portSys (SA E) (kA E))) Pad.covers
    (preE E.encode)[k] = rk (qEdge1 E j β a) := by
  subst hx; exact preE_get E j β a hk

lemma canE_lt (j : Fin E.n) (β : Branch (graph E)) (a : (encE E).F) :
    (canE E j β a).val < (preE E.encode).length := by
  rw [length_preE, canE_val]
  have ha := (fE E a).isLt
  have hb := (brE E β).isLt
  have hj := j.isLt
  have hw : (fE E a).val + qV E * (brE E β).val < nB E * qV E := by
    have : (brE E β).val + 1 ≤ nB E := hb
    nlinarith
  have : (j.val + 1) * (nB E * qV E) ≤ E.n * (nB E * qV E) := Nat.mul_le_mul_right _ hj
  nlinarith

/-- The edge type of the class (1) instance. -/
abbrev EH1 := ((Pad.pad (Ports.portSys (SA E) (kA E))).toOcc Pad.covers).EH

/-- **The numbering hypotheses of class (1).** -/
theorem spec1 :
    letI := MatchE.rkEH (Pad.pad (Ports.portSys (SA E) (kA E))) Pad.covers
    Number.Spec (X := EH1 E) rk (preE E.encode) (enumEH1.f E.encode) := by
  let _ := MatchE.rkEH (Pad.pad (Ports.portSys (SA E) (kA E))) Pad.covers
  have hdec : ∀ k (hk : k < (preE E.encode).length), ∃ j β a, (canE E j β a).val = k := by
    intro k hk; rw [length_preE] at hk; exact canE_surj E k hk
  refine ⟨Ranked.inj, enumEH1.nodup E, fun c => MatchE.enumEH1_mem E c, ?_, ?_⟩
  · rw [List.nodup_iff_injective_get]
    intro x y hxy
    obtain ⟨j, β, a, hx⟩ := hdec x.val x.isLt
    obtain ⟨j', β', a', hy⟩ := hdec y.val y.isLt
    have ex : (preE E.encode).get x = rk (qEdge1 E j β a) := preE_get' E _ x.isLt j β a hx
    have ey : (preE E.encode).get y = rk (qEdge1 E j' β' a') := preE_get' E _ y.isLt j' β' a' hy
    rw [ex, ey] at hxy
    obtain ⟨r1, r2, r3⟩ := qEdge1_inj E (Ranked.inj hxy)
    subst r1 r2 r3
    exact Fin.ext (hx.symm.trans hy)
  · intro c hc
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨j, β, a, hx⟩ := hdec k hk
    rw [preE_get' E k hk j β a hx]
    exact (MatchE.enumEH1_mem E _).2 ⟨_, rfl⟩

/-- Named instances (synthesis through `SA E` otherwise fails); they are the structure fields. -/
noncomputable instance instFV1 : Fintype (Pad.pad (Ports.portSys (SA E) (kA E))).V :=
  (Pad.pad (Ports.portSys (SA E) (kA E))).fV
noncomputable instance instFR1 : Fintype (Pad.pad (Ports.portSys (SA E) (kA E))).R :=
  (Pad.pad (Ports.portSys (SA E) (kA E))).fR
noncomputable instance instFEH1 : Fintype (EH1 E) := inferInstance

/-- The edge numbering `eE` of the compiled instance, typed at `EH1 E`. -/
noncomputable def eE1 : EH1 E ≃ Fin (instE E).H.ne := (Asm.QE E).toCompilerInput.toCompilable.G.eE

/-- The edge listing has the size of the instance. -/
lemma card1 : (enumEH1.f E.encode).length = (instE E).H.ne :=
  (spec1 E).card.symm.trans ((Fintype.card_congr (eE1 E)).trans (Fintype.card_fin _))

/-- The numbering of the class (1) edge type by the prefix listing. -/
noncomputable def numE1 : EH1 E ≃ Fin (instE E).H.ne :=
  (Number.numOf (spec1 E)).trans (finCongr (card1 E))

/-- **The canonical edge numbering of class (1)**, as a renumbering of `instE E`. -/
noncomputable def πE1 : Fin (instE E).H.ne ≃ Fin (instE E).H.ne := (eE1 E).symm.trans (numE1 E)

lemma locE_eq (j : Fin E.n) (β : Branch (graph E)) (a : (encE E).F) :
    locE E j β a = eE1 E (qEdge1 E j β a) := rfl

lemma πE1_locE (j : Fin E.n) (β : Branch (graph E)) (a : (encE E).F) :
    πE1 E (locE E j β a) = numE1 E (qEdge1 E j β a) := by
  show numE1 E ((eE1 E).symm (eE1 E (qEdge1 E j β a))) = _
  rw [Equiv.symm_apply_apply]

lemma numE1_val (e : EH1 E) : (numE1 E e).val = (Number.numOf (spec1 E) e).val := by
  rw [numE1, Equiv.trans_apply, finCongr_apply, Fin.val_cast]

/-- **The canonical numbering of class (1) satisfies the prefix specification.** -/
theorem prefixE_num : PrefixE E (πE1 E) := by
  intro j β a
  rw [πE1_locE]
  apply Fin.ext
  rw [numE1_val]
  exact Number.numOf_pre (spec1 E) _ _ (canE_lt E j β a) (preE_get E j β a (canE_lt E j β a)).symm

/-! ### Class (1): the vertices -/

/-- The vertex type of the class (1) instance. -/
abbrev VH1 := ((Pad.pad (Ports.portSys (SA E) (kA E))).toOcc Pad.covers).VH

/-- The structural rank code of the vertices of an occurrence system of a row system. -/
@[instance_reducible] noncomputable def rkVH (S : RowSys) (h : S.Covers) : Ranked (S.toOcc h).VH :=
  inferInstance

noncomputable instance instRkVH1 (E : EndOfLine) : Ranked (VH1 E) := rkVH _ _

noncomputable instance instFVH1 : Fintype (VH1 E) := inferInstance

/-- The vertex numbering hypotheses (no prefix). -/
theorem specV1 :
    letI := rkVH (Pad.pad (Ports.portSys (SA E) (kA E))) Pad.covers
    Number.Spec (X := VH1 E) rk [] (enumVH1.f E.encode) :=
  ⟨Ranked.inj, enumVH1.nodup E, fun c => enumVH1.mem E c, List.nodup_nil, fun _ h => absurd h
    List.not_mem_nil⟩

/-- The vertex numbering `eV` of the compiled instance, typed at `VH1 E`. -/
noncomputable def eV1 : VH1 E ≃ Fin (instE E).H.nv := (Asm.QE E).toCompilerInput.toCompilable.G.eV

lemma cardV1 : (enumVH1.f E.encode).length = (instE E).H.nv :=
  (specV1 E).card.symm.trans ((Fintype.card_congr (eV1 E)).trans (Fintype.card_fin _))

/-- The numbering of the class (1) vertex type by the vertex listing. -/
noncomputable def numV1 : VH1 E ≃ Fin (instE E).H.nv :=
  (Number.numOf (specV1 E)).trans (finCongr (cardV1 E))

/-- **The canonical vertex numbering of class (1).** -/
noncomputable def πV1 : Fin (instE E).H.nv ≃ Fin (instE E).H.nv := (eV1 E).symm.trans (numV1 E)

lemma numV1_val (v : VH1 E) : (numV1 E v).val = (Number.numOf (specV1 E) v).val := by
  rw [numV1, Equiv.trans_apply, finCongr_apply, Fin.val_cast]

/-! ### Class (2): the query edges at their canonical positions -/

/-- The index of `eK⁻¹ (site (reg j), w)` from `j` and `index w`. -/
def oIx (l : List Bool) (j r : ℕ) : ℕ :=
  r + qOf l * valC (mcap l) (qOf l) (digitsL (kOf l) (kOf l) (lOf l - 1 + j))

lemma nSites_le (l : List Bool) : nSites l ≤ mcap l := by
  show capPow (mcap l) (qOf l) (kOf l) ≤ mcap l
  rw [capPow_eq]; exact min_le_right _ _

/-- The edge code at canonical position `k = j·2ᵗ + index w`: `port` of the port variable of
the output variable `vO (inl (0, eK⁻¹ (site (reg j), w))) true` of lookup `false`. -/
def edgeC2 (l : List Bool) (k : ℕ) : List ℕ :=
  MatchE.portC (0 :: 0 :: lkC false (oC 0 (oIx l (k / qOf l) (k % qOf l))))

/-- The edge type of the class (2) instance. -/
abbrev EH2 := ((Ports.portSys (SA E) (kA E)).toOcc (covers2 E)).EH

/-- The query edge of `(j, w)` in the class (2) occurrence system. -/
noncomputable def qEdge2 (j : Fin E.n) (w : (encE E).V) : EH2 E :=
  ((Ports.portSys (SA E) (kA E)).toOcc (covers2 E)).repIx
    (Ports.orig (lkVar E (yO E ((encE E).eK.symm ((encE E).site (reg E j), w)))))

lemma oIx_eq (j : Fin E.n) (w : (encE E).V) :
    oIx E.encode j.val (vIx E w).val = ((encE E).eK.symm ((encE E).site (reg E j), w)).val := by
  have h := numK_symm_val (graph E) ((encE E).site (reg E j)) w
  have hc := coordsF_sites E (encE E).κ ((encE E).site (reg E j))
  rw [Enc.site, coordsF_emb] at hc
  have hs := siteL_info (graph E) (numE E) (reg E j)
  rw [show (numE E (reg E j)).val = (graph E).L - 1 + j.val from numE_inr E (Sum.inl j)] at hs
  have hd : digitsL (encE E).κ (encE E).κ ((graph E).L - 1 + j.val) =
      digitsL (qV E) (encE E).κ (sitesEquiv (fE E) (encE E).κ
        ((encE E).site (reg E j))).val := hs.symm.trans hc
  have hq : 0 < qV E := by positivity
  have hv : valL (qV E) (digitsL (qV E) (encE E).κ
      (sitesEquiv (fE E) (encE E).κ ((encE E).site (reg E j))).val) =
      (sitesEquiv (fE E) (encE E).κ ((encE E).site (reg E j))).val := by
    rw [valL_digitsL _ hq, Nat.mod_eq_of_lt (sitesEquiv (fE E) (encE E).κ _).isLt]
  have hm : (sitesEquiv (fE E) (encE E).κ ((encE E).site (reg E j))).val ≤ mcap E.encode := by
    have h1 : (sitesEquiv (fE E) (encE E).κ ((encE E).site (reg E j))).val < nSites E.encode :=
      (nSites_encode E).symm ▸ (sitesEquiv (fE E) (encE E).κ ((encE E).site (reg E j))).isLt
    exact (Nat.le_of_lt h1).trans (nSites_le _)
  rw [oIx, qOf_encode, kOf_encode, lOf_encode, hd, valC_eq, hv, min_eq_right hm]
  exact h.symm

/-- **The query edge of `(j, w)` has code `edgeC2` at its canonical position.** -/
theorem edgeC2_rk (j : Fin E.n) (w : (encE E).V) :
    letI := MatchE.rkEH (Ports.portSys (SA E) (kA E)) (covers2 E)
    edgeC2 E.encode (canF E j w).val = rk (qEdge2 E j w) := by
  have hq : 0 < qV E := by positivity
  have h1 : (canF E j w).val / qV E = j.val := by
    show (j.val * qV E + (vIx E w).val) / qV E = _
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt (vIx E w).isLt, zero_add]
  have h2 : (canF E j w).val % qV E = (vIx E w).val := by
    show (j.val * qV E + (vIx E w).val) % qV E = _
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (vIx E w).isLt]
  rw [edgeC2, qOf_encode, h1, h2, oIx_eq]
  rfl

lemma canF_surj (k : ℕ) (hk : k < E.n * qV E) : ∃ j w, (canF E j w).val = k := by
  have hq : 0 < qV E := by positivity
  have hj : k / qV E < E.n := by rw [Nat.div_lt_iff_lt_mul hq]; exact hk
  refine ⟨⟨_, hj⟩, (vEquiv (tdeg (graph E))).symm ⟨k % qV E, Nat.mod_lt _ hq⟩, ?_⟩
  show k / qV E * qV E + (vIx E _).val = k
  simp only [vIx, Equiv.apply_symm_apply]
  rw [Nat.mul_comm]; exact Nat.div_add_mod k (qV E)

lemma qEdge2_inj {j j' : Fin E.n} {w w' : (encE E).V} (h : qEdge2 E j w = qEdge2 E j' w') :
    j = j' ∧ w = w' := by
  have h1 := congrArg (fun p => p.1.1) (Sum.inl.inj h)
  have h2 : lkVar E (yO E ((encE E).eK.symm ((encE E).site (reg E j), w))) =
      lkVar E (yO E ((encE E).eK.symm ((encE E).site (reg E j'), w'))) := Sum.inl.inj h1
  have h3 := (lk (encE E) (progA (encE E).m).nF false).injective (Sum.inl.inj h2)
  have h4 := (Prod.mk.inj (Sum.inl.inj (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj
    (Sum.inr.inj (Sum.inr.inj h3)))))).1)).2
  obtain ⟨h5, h6⟩ := Prod.mk.inj ((encE E).eK.symm.injective h4)
  exact ⟨Sum.inl.inj (Sum.inr.inj (site_inj E h5)), h6⟩

/-- **The prefix of class (2)**: the query edge codes in canonical order. -/
def preF (l : List Bool) : List (List ℕ) := (List.range (nOf l * qOf l)).map (edgeC2 l)

lemma length_preF : (preF E.encode).length = E.n * qV E := by
  rw [preF, List.length_map, List.length_range, nOf_encode, qOf_encode]

lemma preF_get (k : ℕ) (hk : k < (preF E.encode).length) (j : Fin E.n) (w : (encE E).V)
    (hx : (canF E j w).val = k) :
    letI := MatchE.rkEH (Ports.portSys (SA E) (kA E)) (covers2 E)
    (preF E.encode)[k] = rk (qEdge2 E j w) := by
  subst hx
  rw [← edgeC2_rk]
  simp [preF]

lemma canF_lt (j : Fin E.n) (w : (encE E).V) : (canF E j w).val < (preF E.encode).length := by
  rw [length_preF]
  show j.val * qV E + (vIx E w).val < _
  have h1 := (vIx E w).isLt
  have : (j.val + 1) * qV E ≤ E.n * qV E := Nat.mul_le_mul_right _ j.isLt
  nlinarith

/-- **The numbering hypotheses of class (2).** -/
theorem spec2 :
    letI := MatchE.rkEH (Ports.portSys (SA E) (kA E)) (covers2 E)
    Number.Spec (X := EH2 E) rk (preF E.encode) (enumEH2.f E.encode) := by
  let _ := MatchE.rkEH (Ports.portSys (SA E) (kA E)) (covers2 E)
  have hdec : ∀ k (hk : k < (preF E.encode).length), ∃ j w, (canF E j w).val = k := by
    intro k hk; rw [length_preF] at hk; exact canF_surj E k hk
  refine ⟨Ranked.inj, enumEH2.nodup E, fun c => MatchE.enumEH2_mem E c, ?_, ?_⟩
  · rw [List.nodup_iff_injective_get]
    intro x y hxy
    obtain ⟨j, w, hx⟩ := hdec x.val x.isLt
    obtain ⟨j', w', hy⟩ := hdec y.val y.isLt
    have ex : (preF E.encode).get x = rk (qEdge2 E j w) := preF_get E _ x.isLt j w hx
    have ey : (preF E.encode).get y = rk (qEdge2 E j' w') := preF_get E _ y.isLt j' w' hy
    rw [ex, ey] at hxy
    obtain ⟨r1, r2⟩ := qEdge2_inj E (Ranked.inj hxy)
    subst r1 r2
    exact Fin.ext (hx.symm.trans hy)
  · intro c hc
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨j, w, hx⟩ := hdec k hk
    rw [preF_get E k hk j w hx]
    exact (MatchE.enumEH2_mem E _).2 ⟨_, rfl⟩

noncomputable instance instFV2 : Fintype (Ports.portSys (SA E) (kA E)).V :=
  (Ports.portSys (SA E) (kA E)).fV
noncomputable instance instFR2 : Fintype (Ports.portSys (SA E) (kA E)).R :=
  (Ports.portSys (SA E) (kA E)).fR
noncomputable instance instFEH2 : Fintype (EH2 E) := inferInstance

/-- The coordinate numbering of a class (2) instance, typed at `I.full ζ`. -/
noncomputable def eEZ (I : QuadInput) (ζ : ℚ) (hζ : 0 < ζ ∧ ζ ≤ 1) : I.TP.EH ≃ Fin (I.full ζ hζ).n :=
  I.HP.eE

/-- The coordinate numbering `eE` of the class (2) instance, typed at `EH2 E`. -/
noncomputable def eE2 : EH2 E ≃ Fin (instF E).n := eEZ (Asm.QE E) (zetaE E) (zetaE_ok E)

lemma card2 : (enumEH2.f E.encode).length = (instF E).n :=
  (spec2 E).card.symm.trans ((Fintype.card_congr (eE2 E)).trans (Fintype.card_fin _))

/-- The numbering of the class (2) edge type by the prefix listing. -/
noncomputable def numE2 : EH2 E ≃ Fin (instF E).n :=
  (Number.numOf (spec2 E)).trans (finCongr (card2 E))

/-- **The canonical coordinate numbering of class (2)**, as a renumbering of `instF E`. -/
noncomputable def πF : Fin (instF E).n ≃ Fin (instF E).n := (eE2 E).symm.trans (numE2 E)

lemma locF_eq (j : Fin E.n) (w : (encE E).V) : locF E j w = eE2 E (qEdge2 E j w) := rfl

lemma πF_locF (j : Fin E.n) (w : (encE E).V) : πF E (locF E j w) = numE2 E (qEdge2 E j w) := by
  show numE2 E ((eE2 E).symm (eE2 E (qEdge2 E j w))) = _
  rw [Equiv.symm_apply_apply]

lemma numE2_val (e : EH2 E) : (numE2 E e).val = (Number.numOf (spec2 E) e).val := by
  rw [numE2, Equiv.trans_apply, finCongr_apply, Fin.val_cast]

/-- **The canonical numbering of class (2) satisfies the prefix specification.** -/
theorem prefixF_num : PrefixF E (πF E) := by
  intro j w
  rw [πF_locF]
  apply Fin.ext
  rw [numE2_val]
  exact Number.numOf_pre (spec2 E) _ _ (canF_lt E j w)
    (preF_get E _ (canF_lt E j w) j w rfl).symm

/-! ### Class (2): the vertices -/

/-- The vertex type of the class (2) instance. -/
abbrev VH2 := ((Ports.portSys (SA E) (kA E)).toOcc (covers2 E)).VH

noncomputable instance instRkVH2 (E : EndOfLine) : Ranked (VH2 E) := rkVH _ _
noncomputable instance instFVH2 : Fintype (VH2 E) := inferInstance

theorem specV2 :
    letI := rkVH (Ports.portSys (SA E) (kA E)) (covers2 E)
    Number.Spec (X := VH2 E) rk [] (enumVH2.f E.encode) :=
  ⟨Ranked.inj, enumVH2.nodup E, fun c => enumVH2.mem E c, List.nodup_nil, fun _ h => absurd h
    List.not_mem_nil⟩

/-- The vertex numbering of a class (2) instance. -/
noncomputable def eVZ (I : QuadInput) : I.TP.VH ≃ Fin I.HP.toH3.nv := I.HP.eV

/-- The vertex numbering `eV` of the class (2) instance, typed at `VH2 E`. -/
noncomputable def eV2 : VH2 E ≃ Fin (Asm.QE E).HP.toH3.nv := eVZ (Asm.QE E)

lemma cardV2 : (enumVH2.f E.encode).length = (Asm.QE E).HP.toH3.nv :=
  (specV2 E).card.symm.trans ((Fintype.card_congr (eV2 E)).trans (Fintype.card_fin _))

/-- **The canonical vertex numbering of class (2)** (it orders the row sets). -/
noncomputable def numV2 : VH2 E ≃ Fin (Asm.QE E).HP.toH3.nv :=
  (Number.numOf (specV2 E)).trans (finCongr (cardV2 E))

lemma numV2_val (v : VH2 E) : (numV2 E v).val = (Number.numOf (specV2 E) v).val := by
  rw [numV2, Equiv.trans_apply, finCongr_apply, Fin.val_cast]

/-! ### Cost -/

section Cost

open LenE ShiftE

theorem poly_patCode : Poly patCode := by unfold patCode; fun_prop

attribute [local irreducible] patCode in
@[fun_prop] theorem patCodeFn {α : Type} [Coded α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun a => patCode (f a)) := poly_patCode.comp hf

attribute [local irreducible] patCode Enum.pc in
theorem poly_brC : Poly brC := by unfold brC; fun_prop

attribute [local irreducible] brC in
@[fun_prop] theorem brCFn {α : Type} [Coded α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun a => brC (f a)) := poly_brC.comp hf

attribute [local irreducible] kOf lOf siteCode digitsL in
theorem poly_regSC : Poly (fun p : List Bool × ℕ => regSC p.1 p.2) := by
  unfold regSC
  exact siteCodeFn (digitsLFn (kOfFn fst) (kOfFn fst) (add.comp ((sub.comp ((lOfFn fst).pair
    (const 1))).pair snd)))

attribute [local irreducible] regSC in
@[fun_prop] theorem regSCFn {α : Type} [Coded α] {l : α → List Bool} {j : α → ℕ} (hl : Poly l)
    (hj : Poly j) : Poly (fun a => regSC (l a) (j a)) :=
  Poly.comp (g := fun p : List Bool × ℕ => regSC p.1 p.2) poly_regSC (hl.pair hj)

attribute [local irreducible] lOf in
theorem poly_nBOf : Poly nBOf := by unfold nBOf; fun_prop

attribute [local irreducible] nBOf in
@[fun_prop] theorem nBOfFn {α : Type} [Coded α] {l : α → List Bool} (hl : Poly l) :
    Poly (fun a => nBOf (l a)) := poly_nBOf.comp hl

attribute [local irreducible] nOf in
@[fun_prop] theorem nOfFn {α : Type} [Coded α] {l : α → List Bool} (hl : Poly l) :
    Poly (fun a => nOf (l a)) := poly_nOf.comp hl

@[fun_prop] theorem portCFn {α : Type} [Coded α] {f : α → List ℕ} (hf : Poly f) :
    Poly (fun a => MatchE.portC (f a)) := by
  unfold MatchE.portC
  exact TermE.consFn' (const 0) (pcFn (pcFn hf (const _)) (const _))

attribute [local irreducible] qOf nBOf brC regSC vTC lkC MatchE.portC in
theorem poly_edgeC1 : Poly (fun p : List Bool × ℕ => edgeC1 p.1 p.2) := by
  unfold edgeC1
  have h : Poly (fun p : List Bool × ℕ => 0 :: 0 :: 0 :: lkC false (vTC (brC (p.2 % (nBOf p.1 *
      qOf p.1) / qOf p.1)) (regSC p.1 (p.2 / (nBOf p.1 * qOf p.1))) (p.2 % qOf p.1))) :=
    TermE.consFn' (const 0) (TermE.consFn' (const 0) (TermE.consFn' (const 0) (by fun_prop)))
  exact portCFn h

attribute [local irreducible] nOf qOf nBOf edgeC1 in
/-- **The class (1) prefix is `Poly`.** -/
theorem poly_preE : Poly preE := by
  unfold preE
  exact mapFn (f := fun q : List Bool × ℕ => edgeC1 q.1 q.2) poly_edgeC1 (by fun_prop)

attribute [local irreducible] qOf kOf lOf mcap valC digitsL in
theorem poly_oIx : Poly (fun p : List Bool × ℕ × ℕ => oIx p.1 p.2.1 p.2.2) := by
  unfold oIx
  have hl : Poly (fun p : List Bool × ℕ × ℕ => p.1) := fst
  have hj : Poly (fun p : List Bool × ℕ × ℕ => p.2.1) := fst.comp snd
  have hr : Poly (fun p : List Bool × ℕ × ℕ => p.2.2) := snd.comp snd
  have hm : Poly (fun p : List Bool × ℕ × ℕ => mcap p.1) := poly_mcap.comp hl
  have hd : Poly (fun p : List Bool × ℕ × ℕ => digitsL (kOf p.1) (kOf p.1) (lOf p.1 - 1 + p.2.1)) :=
    digitsLFn (kOfFn hl) (kOfFn hl) (add.comp ((sub.comp ((lOfFn hl).pair (const 1))).pair hj))
  exact add.comp (hr.pair (mul.comp ((qOfFn hl).pair (valCFn hm (qOfFn hl) hd))))

attribute [local irreducible] oIx in
@[fun_prop] theorem oIxFn {α : Type} [Coded α] {l : α → List Bool} {j r : α → ℕ} (hl : Poly l)
    (hj : Poly j) (hr : Poly r) : Poly (fun a => oIx (l a) (j a) (r a)) :=
  Poly.comp (g := fun p : List Bool × ℕ × ℕ => oIx p.1 p.2.1 p.2.2) poly_oIx (hl.pair (hj.pair hr))

attribute [local irreducible] qOf oIx oC lkC MatchE.portC in
theorem poly_edgeC2 : Poly (fun p : List Bool × ℕ => edgeC2 p.1 p.2) := by
  unfold edgeC2
  have h : Poly (fun p : List Bool × ℕ => 0 :: 0 :: lkC false (oC 0 (oIx p.1 (p.2 / qOf p.1)
      (p.2 % qOf p.1)))) :=
    TermE.consFn' (const 0) (TermE.consFn' (const 0) (by fun_prop))
  exact portCFn h

attribute [local irreducible] nOf qOf edgeC2 in
/-- **The class (2) prefix is `Poly`.** -/
theorem poly_preF : Poly preF := by
  unfold preF
  exact mapFn (f := fun q : List Bool × ℕ => edgeC2 q.1 q.2) poly_edgeC2 (by fun_prop)

end Cost

/-! ### The numberings on codes

Each numbering is the position in a `Poly` listing of codes, and its inverse reads the listing. -/

/-- The class (1) edge listing: the queries, then the remaining edges. -/
noncomputable def ordE1 (l : List Bool) : List (List ℕ) := Number.ordL (preE l) (enumEH1.f l)
/-- The class (1) vertex listing. -/
noncomputable def ordV1 (l : List Bool) : List (List ℕ) := Number.ordL [] (enumVH1.f l)
/-- The class (2) edge listing. -/
noncomputable def ordE2 (l : List Bool) : List (List ℕ) := Number.ordL (preF l) (enumEH2.f l)
/-- The class (2) vertex listing. -/
noncomputable def ordV2 (l : List Bool) : List (List ℕ) := Number.ordL [] (enumVH2.f l)

attribute [local irreducible] preE in
theorem poly_ordE1 : Poly ordE1 := by
  have e : ordE1 = fun l => Number.ordL (preE l) (enumEH1.f l) := rfl
  rw [e]
  have h := Poly.comp (g := fun p : List (List ℕ) × List (List ℕ) => Number.ordL p.1 p.2)
    poly_ordL (poly_preE.pair enumEH1.poly)
  exact h
theorem poly_ordV1 : Poly ordV1 := by
  have h := Poly.comp (g := fun p : List (List ℕ) × List (List ℕ) => Number.ordL p.1 p.2)
    poly_ordL ((const ([] : List (List ℕ))).pair enumVH1.poly)
  exact h
attribute [local irreducible] preF in
theorem poly_ordE2 : Poly ordE2 := by
  have e : ordE2 = fun l => Number.ordL (preF l) (enumEH2.f l) := rfl
  rw [e]
  have h := Poly.comp (g := fun p : List (List ℕ) × List (List ℕ) => Number.ordL p.1 p.2)
    poly_ordL (poly_preF.pair enumEH2.poly)
  exact h
theorem poly_ordV2 : Poly ordV2 := by
  have h := Poly.comp (g := fun p : List (List ℕ) × List (List ℕ) => Number.ordL p.1 p.2)
    poly_ordL ((const ([] : List (List ℕ))).pair enumVH2.poly)
  exact h

lemma length_ordE1 : (ordE1 E.encode).length = (instE E).H.ne :=
  (Number.length_ordL (spec1 E).nodup_pre (spec1 E).nodup_all (spec1 E).sub).trans (card1 E)
lemma length_ordV1 : (ordV1 E.encode).length = (instE E).H.nv :=
  (Number.length_ordL (specV1 E).nodup_pre (specV1 E).nodup_all (specV1 E).sub).trans (cardV1 E)
lemma length_ordE2 : (ordE2 E.encode).length = (instF E).n :=
  (Number.length_ordL (spec2 E).nodup_pre (spec2 E).nodup_all (spec2 E).sub).trans (card2 E)
lemma length_ordV2 : (ordV2 E.encode).length = (Asm.QE E).HP.toH3.nv :=
  (Number.length_ordL (specV2 E).nodup_pre (specV2 E).nodup_all (specV2 E).sub).trans (cardV2 E)

/-- **Class (1) edges**: the number of `x` is the position of its code. -/
theorem numE1_code (x : EH1 E) :
    letI := MatchE.rkEH (Pad.pad (Ports.portSys (SA E) (kA E))) Pad.covers
    (numE1 E x).val = Number.posOf (ordE1 E.encode) (rk x) :=
  (numE1_val E x).trans (Number.numOf_val (spec1 E) x)

/-- **Class (1) edges**: the element numbered `k` has the code at position `k`. -/
theorem numE1_symm_code (k : Fin (instE E).H.ne) :
    letI := MatchE.rkEH (Pad.pad (Ports.portSys (SA E) (kA E))) Pad.covers
    (ordE1 E.encode)[k.val]? = some (rk ((numE1 E).symm k)) := by
  let _ := MatchE.rkEH (Pad.pad (Ports.portSys (SA E) (kA E))) Pad.covers
  have h := Number.numOf_symm (spec1 E) (finCongr (card1 E).symm k)
  have e : (numE1 E).symm k = (Number.numOf (spec1 E)).symm (finCongr (card1 E).symm k) := rfl
  simp only [finCongr_apply, Fin.val_cast] at h
  rw [e, finCongr_apply, h]
  show (Number.ordL (preE E.encode) (enumEH1.f E.encode))[k.val]? = _
  exact List.getElem?_eq_getElem _

/-- **Class (1) vertices**: the number of `x` is the position of its code. -/
theorem numV1_code (x : VH1 E) :
    letI := rkVH (Pad.pad (Ports.portSys (SA E) (kA E))) Pad.covers
    (numV1 E x).val = Number.posOf (ordV1 E.encode) (rk x) :=
  (numV1_val E x).trans (Number.numOf_val (specV1 E) x)

/-- **Class (1) vertices**: the element numbered `k` has the code at position `k`. -/
theorem numV1_symm_code (k : Fin (instE E).H.nv) :
    letI := rkVH (Pad.pad (Ports.portSys (SA E) (kA E))) Pad.covers
    (ordV1 E.encode)[k.val]? = some (rk ((numV1 E).symm k)) := by
  let _ := rkVH (Pad.pad (Ports.portSys (SA E) (kA E))) Pad.covers
  have h := Number.numOf_symm (specV1 E) (finCongr (cardV1 E).symm k)
  have e : (numV1 E).symm k = (Number.numOf (specV1 E)).symm (finCongr (cardV1 E).symm k) := rfl
  simp only [finCongr_apply, Fin.val_cast] at h
  rw [e, finCongr_apply, h]
  show (Number.ordL [] (enumVH1.f E.encode))[k.val]? = _
  exact List.getElem?_eq_getElem _

/-- **Class (2) edges**: the number of `x` is the position of its code. -/
theorem numE2_code (x : EH2 E) :
    letI := MatchE.rkEH (Ports.portSys (SA E) (kA E)) (covers2 E)
    (numE2 E x).val = Number.posOf (ordE2 E.encode) (rk x) :=
  (numE2_val E x).trans (Number.numOf_val (spec2 E) x)

/-- **Class (2) edges**: the element numbered `k` has the code at position `k`. -/
theorem numE2_symm_code (k : Fin (instF E).n) :
    letI := MatchE.rkEH (Ports.portSys (SA E) (kA E)) (covers2 E)
    (ordE2 E.encode)[k.val]? = some (rk ((numE2 E).symm k)) := by
  let _ := MatchE.rkEH (Ports.portSys (SA E) (kA E)) (covers2 E)
  have h := Number.numOf_symm (spec2 E) (finCongr (card2 E).symm k)
  have e : (numE2 E).symm k = (Number.numOf (spec2 E)).symm (finCongr (card2 E).symm k) := rfl
  simp only [finCongr_apply, Fin.val_cast] at h
  rw [e, finCongr_apply, h]
  show (Number.ordL (preF E.encode) (enumEH2.f E.encode))[k.val]? = _
  exact List.getElem?_eq_getElem _

/-- **Class (2) vertices**: the number of `x` is the position of its code. -/
theorem numV2_code (x : VH2 E) :
    letI := rkVH (Ports.portSys (SA E) (kA E)) (covers2 E)
    (numV2 E x).val = Number.posOf (ordV2 E.encode) (rk x) :=
  (numV2_val E x).trans (Number.numOf_val (specV2 E) x)

/-- **Class (2) vertices**: the element numbered `k` has the code at position `k`. -/
theorem numV2_symm_code (k : Fin (Asm.QE E).HP.toH3.nv) :
    letI := rkVH (Ports.portSys (SA E) (kA E)) (covers2 E)
    (ordV2 E.encode)[k.val]? = some (rk ((numV2 E).symm k)) := by
  let _ := rkVH (Ports.portSys (SA E) (kA E)) (covers2 E)
  have h := Number.numOf_symm (specV2 E) (finCongr (cardV2 E).symm k)
  have e : (numV2 E).symm k = (Number.numOf (specV2 E)).symm (finCongr (cardV2 E).symm k) := rfl
  simp only [finCongr_apply, Fin.val_cast] at h
  rw [e, finCongr_apply, h]
  show (Number.ordL [] (enumVH2.f E.encode))[k.val]? = _
  exact List.getElem?_eq_getElem _

/-- The renumbered class (1) instance sees edge `e` at `numE1 e`. -/
lemma πE1_eE1 (e : EH1 E) : πE1 E (eE1 E e) = numE1 E e := by
  show numE1 E ((eE1 E).symm (eE1 E e)) = _
  rw [Equiv.symm_apply_apply]

lemma πV1_eV1 (v : VH1 E) : πV1 E (eV1 E v) = numV1 E v := by
  show numV1 E ((eV1 E).symm (eV1 E v)) = _
  rw [Equiv.symm_apply_apply]

lemma πF_eE2 (e : EH2 E) : πF E (eE2 E e) = numE2 E e := by
  show numE2 E ((eE2 E).symm (eE2 E e)) = _
  rw [Equiv.symm_apply_apply]

end Lemmata.PolyhedralPPAD.NumE
