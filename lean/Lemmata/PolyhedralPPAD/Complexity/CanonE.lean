module

public import Lemmata.PolyhedralPPAD.Complexity.CanonF
public import Lemmata.PolyhedralPPAD.Complexity.Digits

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Class (1): a uniform decoder on the canonically numbered instance

The class (1) decoder, for register bit `j` and `w ∈ V = F₂ᵗ`, evaluates
`∑_{β, a} χ(a, w) · x[locE j β a]`, where `locE j β a = idxE (yT β (site (reg j)) a)`. The
locations depend on `(j, β, a)` but not on `w`, and they are pairwise distinct (`locE_inj`).
The builder specification reserves the output prefix for them. A numbering `πE` of the edges is
**canonical** (`PrefixE`) if `πE (locE j β a) = j·(P q) + (index(a) + q · index(β))`, where
`P = 64 L` is the number of branches (`brE`), `q = 2ᵗ = |F|`, and `index(a) = fEquiv a`.
Canonical numberings exist (`exists_prefixE`).

The character is explicit on indices: `χ(a, w) = ∏_{k<t} (−1)^{a_k w_k}` (`chi_eq`), and its
sign is computed by `t` halving steps (`sgnB`, `sgnB_eq`). The table `canTableE` asks, for row
`j` and `r < q`, about the sign of `∑_{k < P q} ±x[j·P q + k]`, with sign `sgnB t (k mod q) r`.

* **`decE_eq`**: on every canonical `πE`, `uDecE (E.encode, xs)` is `decEs` of `ptOf xs ∘ πE`
  (order invariance: sums reindexed along `finProdFinEquiv`, `brE`, `fEquiv`).
* **`decE_sound`**: the class (1) end-to-end statement.
* **`poly_uDecE`**: `uDecE` is `Poly`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Compiler.QuadInput

/-- The class (1) read coordinates are pairwise distinct. -/
theorem ixB_inj (I : QuadInput) : Function.Injective I.ixB := by
  intro v v' h
  have h1 : I.toCompilerInput.toCompilable.T.repIx (Sum.inl (Ports.orig v)) =
      I.toCompilerInput.toCompilable.T.repIx (Sum.inl (Ports.orig v')) :=
    I.toCompilerInput.toCompilable.G.eE.injective h
  have h2 := congrArg (fun p => p.1.1) (Sum.inl.inj h1)
  exact Sum.inl.inj (Sum.inl.inj h2)

end Lemmata.PolyhedralPPAD.Compiler.QuadInput

namespace Lemmata.PolyhedralPPAD.Asm

open Lookup Coding LG Compiler Complexity ParseEOL Params

/-! ### The Walsh sign on indices -/

/-- One halving step; the flag records an odd number of common one bits. -/
def wStep (q : ℕ × ℕ × Bool) : ℕ × ℕ × Bool :=
  (q.1 / 2, q.2.1 / 2, xor q.2.2 (decide (q.1 % 2 * (q.2.1 % 2) ≠ 0)))

/-- The sign `χ(a, r) = 1` on indices `a, r < 2ᵗ`. -/
def sgnB (t a r : ℕ) : Bool := !(wStep^[t] (a, r, false)).2.2

/-- The factor of bit `k`. -/
def wf (a r k : ℕ) : ℤ := if a / 2 ^ k % 2 * (r / 2 ^ k % 2) = 0 then 1 else -1

lemma iterate_wStep (a r : ℕ) : ∀ i, (wStep^[i] (a, r, false)).1 = a / 2 ^ i ∧
    (wStep^[i] (a, r, false)).2.1 = r / 2 ^ i ∧
    ∏ k ∈ range i, wf a r k = if (wStep^[i] (a, r, false)).2.2 then -1 else 1
  | 0 => by simp
  | i + 1 => by
      obtain ⟨h1, h2, h3⟩ := iterate_wStep a r i
      rw [Function.iterate_succ_apply']
      refine ⟨?_, ?_, ?_⟩
      · simp only [wStep, h1, Nat.div_div_eq_div_mul, pow_succ]
      · simp only [wStep, h2, Nat.div_div_eq_div_mul, pow_succ]
      · rw [prod_range_succ, h3]
        simp only [wStep, h1, h2, wf]
        cases (wStep^[i] (a, r, false)).2.2 <;>
          by_cases h : a / 2 ^ i % 2 * (r / 2 ^ i % 2) = 0 <;> simp [h]

lemma sgnB_eq (t a r : ℕ) : sgnB t a r = decide (∏ k ∈ range t, wf a r k = 1) := by
  rw [sgnB, (iterate_wStep a r t).2.2]
  cases (wStep^[t] (a, r, false)).2.2 <;> simp

lemma iterate_wStep_le : ∀ (j : ℕ) (q : ℕ × ℕ × Bool),
    (wStep^[j] q).1 ≤ q.1 ∧ (wStep^[j] q).2.1 ≤ q.2.1
  | 0, _ => ⟨le_rfl, le_rfl⟩
  | j + 1, q => by
      rw [Function.iterate_succ_apply']
      obtain ⟨h1, h2⟩ := iterate_wStep_le j q
      exact ⟨le_trans (Nat.div_le_self _ _) h1, le_trans (Nat.div_le_self _ _) h2⟩

variable (E : EndOfLine)

/-! ### Branches and the field -/

/-- `(Fin 3 → Bool) ≃ Fin 8`. -/
def e8 : (Fin 3 → Bool) ≃ Fin (2 ^ 3) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv

/-- The number of branches. -/
def nB : ℕ := (graph E).L * (2 ^ 3 * 2 ^ 3)

/-- **The explicit numbering of the branches**: `(s, u, v) ↦ (s, (u, v))` in mixed radix. -/
def brE : Branch (graph E) ≃ Fin (nB E) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr e8 e8).trans finProdFinEquiv)).trans
    finProdFinEquiv

/-- The index of a field element. -/
noncomputable def fE : (encE E).F ≃ Fin (qV E) := fEquiv (graph E)

lemma eF_fE (a : (encE E).F) : eF (graph E) a = (vEquiv (tdeg (graph E))).symm (fE E a) := by
  show eF (graph E) a = (vEquiv (tdeg (graph E))).symm (vEquiv (tdeg (graph E)) (eF (graph E) a))
  rw [Equiv.symm_apply_apply]

lemma vsymm_val (x : Fin (qV E)) (i : Fin (tdeg (graph E))) :
    ((vEquiv (tdeg (graph E))).symm x i : ZMod 2).val = x.val / 2 ^ i.val % 2 := rfl

lemma zmod2_mul (u v : ZMod 2) : u * v = 0 ↔ u.val * v.val = 0 := by revert u v; decide

/-- **The character on indices.** -/
lemma chi_eq (a : (encE E).F) (w : (encE E).V) :
    (encE E).χ a w = ((∏ k ∈ range (tdeg (graph E)), wf (fE E a).val (vIx E w).val k : ℤ) : ℝ) := by
  show binaryWalsh (tdeg (graph E)) (eF (graph E) a) w = _
  unfold binaryWalsh
  rw [Int.cast_prod, ← Fin.prod_univ_eq_prod_range
    (fun k => ((wf (fE E a).val (vIx E w).val k : ℤ) : ℝ))]
  refine prod_congr rfl fun i _ => ?_
  have hw : w = (vEquiv (tdeg (graph E))).symm (vIx E w) :=
    ((vEquiv (tdeg (graph E))).symm_apply_apply w).symm
  have hz : eF (graph E) a i * w i = 0 ↔
      (fE E a).val / 2 ^ i.val % 2 * ((vIx E w).val / 2 ^ i.val % 2) = 0 := by
    rw [zmod2_mul, eF_fE, vsymm_val]
    conv_lhs => rw [hw]
    rw [vsymm_val]
  unfold wf
  by_cases h : eF (graph E) a i * w i = 0
  · rw [if_pos h, if_pos (hz.1 h)]; simp
  · rw [if_neg h, if_neg (fun h' => h (hz.2 h'))]; simp

lemma chi_sgn (a : (encE E).F) (w : (encE E).V) :
    (encE E).χ a w = if sgnB (tdeg (graph E)) (fE E a).val (vIx E w).val then 1 else -1 := by
  rw [sgnB_eq]
  rcases (encE E).sign a w with h | h
  · have h' := h
    rw [chi_eq] at h'
    have : (∏ k ∈ range (tdeg (graph E)), wf (fE E a).val (vIx E w).val k) = 1 := by
      exact_mod_cast h'
    rw [h, decide_eq_true this, if_pos rfl]
  · have h' := h
    rw [chi_eq] at h'
    have : (∏ k ∈ range (tdeg (graph E)), wf (fE E a).val (vIx E w).val k) ≠ 1 := by
      intro h1; rw [h1] at h'; norm_num at h'
    rw [h, decide_eq_false this]; simp

/-! ### The query locations and canonical numberings -/

/-- Class (1): the coordinate read for register bit `j`, branch `β` and `a ∈ F`. -/
noncomputable def locE (j : Fin E.n) (β : Branch (graph E)) (a : (encE E).F) :
    Fin (instE E).H.ne :=
  idxE E (yT E β ((encE E).site (reg E j)) a)

lemma idxE_inj : Function.Injective (idxE E) := by
  intro y y' h
  have h3 : lkVar E y = lkVar E y' := (QE E).ixB_inj h
  exact (lk (encE E) (progA (encE E).m).nF false).injective (Sum.inl.inj h3)

lemma locE_inj : Function.Injective
    (fun p : Fin E.n × Branch (graph E) × (encE E).F => locE E p.1 p.2.1 p.2.2) := by
  rintro ⟨j, β, a⟩ ⟨j', β', a'⟩ h
  have h1 : yT E β ((encE E).site (reg E j)) a = yT E β' ((encE E).site (reg E j')) a' :=
    idxE_inj E h
  obtain ⟨h2, h3⟩ := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h1))
  obtain ⟨h4, h5⟩ := Prod.mk.inj h3
  have h6 : reg E j = reg E j' := site_inj E h4
  have h7 : j = j' := Sum.inl.inj (Sum.inr.inj h6)
  rw [h7, h2, h5]

lemma card_br : Fintype.card (Branch (graph E)) = nB E := by
  rw [Fintype.card_congr (brE E), Fintype.card_fin]

lemma card_F : Fintype.card (encE E).F = qV E := by
  rw [Fintype.card_congr (fE E), Fintype.card_fin]

lemma npq_le : E.n * (nB E * qV E) ≤ (instE E).H.ne := by
  have := Fintype.card_le_of_injective _ (locE_inj E)
  rwa [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, card_br, card_F,
    Fintype.card_fin] at this

/-- The canonical position `j·(P q) + (index a + q · index β)`. -/
noncomputable def canE (j : Fin E.n) (β : Branch (graph E)) (a : (encE E).F) : Fin (instE E).H.ne :=
  ⟨j.val * (nB E * qV E) + (finProdFinEquiv (brE E β, fE E a)).val, by
    have h1 := (finProdFinEquiv (brE E β, fE E a)).isLt
    have h2 : (j.val + 1) * (nB E * qV E) ≤ E.n * (nB E * qV E) := Nat.mul_le_mul_right _ j.isLt
    have := npq_le E
    rw [add_mul, one_mul] at h2
    omega⟩

/-- **The builder specification of class (1), prefix part.** -/
def PrefixE (πE : Fin (instE E).H.ne ≃ Fin (instE E).H.ne) : Prop :=
  ∀ j β a, πE (locE E j β a) = canE E j β a

lemma canE_inj : Function.Injective
    (fun p : Fin E.n × Branch (graph E) × (encE E).F => canE E p.1 p.2.1 p.2.2) := by
  rintro ⟨j, β, a⟩ ⟨j', β', a'⟩ h
  have h' : j.val * (nB E * qV E) + (finProdFinEquiv (brE E β, fE E a)).val =
      j'.val * (nB E * qV E) + (finProdFinEquiv (brE E β', fE E a')).val := congrArg Fin.val h
  have hw := (finProdFinEquiv (brE E β, fE E a)).isLt
  have hw' := (finProdFinEquiv (brE E β', fE E a')).isLt
  have hv : (finProdFinEquiv (brE E β, fE E a)).val = (finProdFinEquiv (brE E β', fE E a')).val := by
    have := congrArg (· % (nB E * qV E)) h'
    simp only [Nat.mul_add_mod', Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hw'] at this
    exact this
  rw [hv] at h'
  have hpos : 0 < nB E * qV E := lt_of_le_of_lt (Nat.zero_le _) hw
  have hj : j.val = j'.val := Nat.eq_of_mul_eq_mul_right hpos (Nat.add_right_cancel h')
  obtain ⟨hb, ha⟩ := Prod.mk.inj (finProdFinEquiv.injective (Fin.ext hv))
  rw [Fin.ext hj, (brE E).injective hb, (fE E).injective ha]

/-- **Canonical numberings exist.** -/
theorem exists_prefixE : ∃ πE, PrefixE E πE := by
  obtain ⟨π, hπ⟩ := exists_perm_ext _ _ (locE_inj E) (canE_inj E)
  exact ⟨π, fun j β a => hπ (j, β, a)⟩

/-! ### The canonical table and the decoder -/

/-- The terms of row `j`, query `r`: `k < P q` with sign `sgnB t (k mod q) r`. -/
def canTermsE (t q P j r : ℕ) : List Term :=
  (List.range (P * q)).map fun k => (sgnB t (k % q) r, j * (P * q) + k)

/-- Row `j`. -/
def canRowE (t q P j : ℕ) : Row :=
  (List.range q).map fun r => ((canTermsE t q P j r, false), decide (r % 2 = 0))

/-- **The canonical table of class (1).** -/
def canTableE (n t q P : ℕ) : List Row := (List.range n).map (canRowE t q P)

/-- `t`, read off the encoded instance. -/
def tOf (l : List Bool) : ℕ := (params (bitsOf l)).2.1

/-- `L`, read off the encoded instance. -/
def lOf (l : List Bool) : ℕ :=
  let p := parseC (l.length, l)
  let g := (parseC (l.length, p.2.2)).2.1
  2 * ((p.1 + p.2.1 + p.1) + (p.1 + g + p.1) + p.1)

/-- **The class (1) decoder.** -/
def uDecE (p : List Bool × List QEnt) : List Bool :=
  tabDec (canTableE (nOf p.1) (tOf p.1) (qOf p.1) (lOf p.1 * (2 ^ 3 * 2 ^ 3)), p.2)

lemma tOf_encode : tOf E.encode = tdeg (graph E) := by
  unfold tOf; rw [bitsOf_encode, params_eq]

lemma lOf_encode : lOf E.encode = (graph E).L := by
  have hS := n_le_circuit E.S
  have hP := n_le_circuit E.P
  have gS := gateCount_le_circuit E.S
  have gP := gateCount_le_circuit E.P
  have hl : E.encode.length = E.S.encode.length + E.P.encode.length := by
    simp [EndOfLine.encode]
  have h1 : parseC (E.encode.length, E.encode) = (E.n, E.S.gateCount, E.P.encode) :=
    parseC_enc E.S _ (by omega) (by omega) E.P.encode
  have h2 : parseC (E.encode.length, E.P.encode) = (E.n, E.P.gateCount, []) := by
    have := parseC_enc E.P E.encode.length (by omega) (by omega) []
    rwa [List.append_nil] at this
  unfold lOf
  rw [h1]
  dsimp only
  rw [h2, LG.graph_L]
  rfl

lemma sum_range_list {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

/-- The query value as a sum over branches and field elements. -/
lemma qeval_canTermsE (xs : List QEnt) (j r : ℕ) :
    qeval xs (canTermsE (tdeg (graph E)) (qV E) (nB E) j r, false) =
      ∑ β : Branch (graph E), ∑ a : (encE E).F,
        (if sgnB (tdeg (graph E)) (fE E a).val r then 1 else -1) *
          qval (entry xs (j * (nB E * qV E) + (finProdFinEquiv (brE E β, fE E a)).val)) := by
  unfold qeval canTermsE
  simp only [Bool.false_eq_true, ite_false, sub_zero, List.map_map]
  rw [sum_range_list, Finset.sum_range]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  rw [← (brE E).sum_comp]
  refine Fintype.sum_congr _ _ fun β => ?_
  rw [← (fE E).sum_comp]
  refine Fintype.sum_congr _ _ fun a => ?_
  simp only [Function.comp_apply, tval]
  congr 2
  rw [finProdFinEquiv_apply_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (fE E a).isLt]

/-- **On every canonical numbering, `uDecE` is the sign decoder of the renumbered point.** -/
theorem decE_eq (πE : Fin (instE E).H.ne ≃ Fin (instE E).H.ne) (hπ : PrefixE E πE)
    (xs : List QEnt) :
    uDecE (E.encode, xs) = List.ofFn (decEs E (ptOf xs (instE E).H.ne ∘ πE)) := by
  unfold uDecE
  rw [nOf_encode, tOf_encode, qOf_encode, lOf_encode, show (graph E).L * (2 ^ 3 * 2 ^ 3) = nB E from rfl,
    tabDec_eq, canTableE, List.map_map]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < E.n := by simpa using h1
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn, decEs_eq]
  simp only [Function.comp_apply]
  unfold Enc.bitDec
  rw [decide_eq_decide]
  simp only [canRowE, List.forall_mem_map, List.mem_range, decide_eq_true_eq]
  have key : ∀ w : (encE E).V, (∑ β, ∑ a, ptOf xs (instE E).H.ne
      (πE (idxE E (yT E β ((encE E).eK ((encE E).eK.symm ((encE E).site (reg E ⟨i, hi⟩), w))).1 a))) *
        (encE E).χ a ((encE E).eK ((encE E).eK.symm ((encE E).site (reg E ⟨i, hi⟩), w))).2) =
      ((qeval xs (canTermsE (tdeg (graph E)) (qV E) (nB E) i (vIx E w).val, false) : ℚ) : ℝ) := by
    intro w
    simp only [Equiv.apply_symm_apply]
    rw [qeval_canTermsE, Rat.cast_sum]
    refine Fintype.sum_congr _ _ fun β => ?_
    rw [Rat.cast_sum]
    refine Fintype.sum_congr _ _ fun a => ?_
    have hloc := hπ ⟨i, hi⟩ β a
    unfold locE at hloc
    rw [hloc, chi_sgn]
    simp only [ptOf, canE, Rat.cast_mul]
    split_ifs <;> push_cast <;> ring
  simp only [key, Rat.cast_pos, chi_one, w0_iff]
  constructor
  · intro h w
    exact h _ (vIx E w).isLt
  · intro h r hr
    have := h ((vEquiv (tdeg (graph E))).symm ⟨r, hr⟩)
    simp only [vIx, Equiv.apply_symm_apply] at this
    exact this

attribute [local irreducible] QE in
lemma sound_stepE {ρ : ℝ}
    (h : ∀ E : EndOfLine, (instE E).PermSound (fun y => E.IsSolution (decEs E y)) ρ)
    (πE : Fin (instE E).H.ne ≃ Fin (instE E).H.ne) (πV : Fin (instE E).H.nv ≃ Fin (instE E).H.nv)
    (xs : List QEnt)
    (hx : ptOf xs (instE E).H.ne ∈ ((instE E).perm πE πV).H.matchingPolytope)
    (hg : GapLE ((instE E).perm πE πV).H.matchingPolytope ((instE E).perm πE πV).M
      (ptOf xs (instE E).H.ne) ρ) :
    E.IsSolution (decEs E (ptOf xs (instE E).H.ne ∘ πE)) := by
  have h' := h E
  unfold MatchingInstance.PermSound at h'
  exact h' πE πV (ptOf xs (instE E).H.ne) hx hg

attribute [local irreducible] QE in
/-- The witness `xs` is a point of the instance renumbered by `(πE, πV)`, at gap `≤ ρ`. -/
def GoodE (πE : Fin (instE E).H.ne ≃ Fin (instE E).H.ne) (πV : Fin (instE E).H.nv ≃ Fin (instE E).H.nv)
    (xs : List QEnt) (ρ : ℝ) : Prop :=
  ptOf xs (instE E).H.ne ∈ ((instE E).perm πE πV).H.matchingPolytope ∧
    GapLE ((instE E).perm πE πV).H.matchingPolytope ((instE E).perm πE πV).M
      (ptOf xs (instE E).H.ne) ρ

/-- **Class (1), end to end.** There is `ρ > 0` such that for every instance `E`, every
renumbering `(πE, πV)` with `πE` canonical, and every rational witness `xs` whose point lies in
the renumbered instance at gap `≤ ρ`, `uDecE (E.encode, xs)` is an End-of-Line solution. -/
theorem decE_sound : ∃ ρ : ℝ, 0 < ρ ∧ ∀ (E : EndOfLine)
    (πE : Fin (instE E).H.ne ≃ Fin (instE E).H.ne) (πV : Fin (instE E).H.nv ≃ Fin (instE E).H.nv),
    PrefixE E πE → ∀ xs : List QEnt, GoodE E πE πV xs ρ →
      ∃ s : Fin E.n → Bool, E.IsSolution s ∧ uDecE (E.encode, xs) = List.ofFn s := by
  obtain ⟨ρ, hρ, h⟩ := eol_reduction_sign_perm
  exact ⟨ρ, hρ, fun E πE πV hπ xs hx =>
    ⟨_, sound_stepE E h πE πV xs hx.1 hx.2, decE_eq E πE hπ xs⟩⟩

end Lemmata.PolyhedralPPAD.Asm

/-! ### Cost -/

namespace Lemmata.PolyhedralPPAD.Superstring.BitCode.Poly

open Lemmata.PolyhedralPPAD.Asm Lemmata.PolyhedralPPAD.ParseEOL Lemmata.PolyhedralPPAD.Params Lemmata.PolyhedralPPAD.Complexity

lemma bitSize_bool_eq (b b' : Bool) : bitSize b = bitSize b' := by cases b <;> cases b' <;> rfl

theorem poly_wStep : Poly wStep := by
  unfold wStep
  exact (Poly.div.comp (fst.pair (const 2))).pair ((Poly.div.comp ((fst.comp snd).pair (const 2))).pair
    (xorFn (snd.comp snd) (not.comp (isZero.comp (mul.comp ((mod.comp (fst.pair (const 2))).pair
      (mod.comp ((fst.comp snd).pair (const 2)))))))))

theorem poly_sgnB : Poly (fun p : ℕ × ℕ × ℕ => sgnB p.1 p.2.1 p.2.2) := by
  have hi := poly_wStep.iterate Polynomial.X (by
    intro n q j _
    obtain ⟨e1, e2⟩ := iterate_wStep_le j q
    rw [← Prod.eta (wStep^[j] q), ← Prod.eta (wStep^[j] q).2]
    rcases q with ⟨a, r, b⟩
    simp only at e1 e2
    simp only [bitSize_prod, bitSize_nat, Polynomial.eval_X]
    rw [bitSize_bool_eq _ b]
    omega)
  have h := not.comp (snd.comp (snd.comp (hi.comp (fst.pair ((fst.comp snd).pair
    ((snd.comp snd).pair (const false)))))))
  convert h using 1
  funext p
  simp [sgnB]

section
attribute [local irreducible] sgnB params bitsOf parseC

theorem poly_canTermsE : Poly (fun p : (ℕ × ℕ × ℕ) × ℕ × ℕ =>
    canTermsE p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  unfold canTermsE
  have hPq : Poly (fun p : (ℕ × ℕ × ℕ) × ℕ × ℕ => p.1.2.2 * p.1.2.1) :=
    mul.comp ((snd.comp (snd.comp fst)).pair (fst.comp (snd.comp fst)))
  have hs : Poly (fun c : ((ℕ × ℕ × ℕ) × ℕ × ℕ) × ℕ =>
      sgnB c.1.1.1 (c.2 % c.1.1.2.1) c.1.2.2) :=
    Poly.comp (g := fun p : ℕ × ℕ × ℕ => sgnB p.1 p.2.1 p.2.2) poly_sgnB
      ((fst.comp (fst.comp fst)).pair ((mod.comp (snd.pair (fst.comp (snd.comp (fst.comp fst))))).pair
        (snd.comp (snd.comp fst))))
  have hk : Poly (fun c : ((ℕ × ℕ × ℕ) × ℕ × ℕ) × ℕ =>
      c.1.2.1 * (c.1.1.2.2 * c.1.1.2.1) + c.2) :=
    add.comp ((mul.comp ((fst.comp (snd.comp fst)).pair (hPq.comp fst))).pair snd)
  exact mapFn (hs.pair hk) (range.comp hPq)

theorem poly_canRowE : Poly (fun p : (ℕ × ℕ × ℕ) × ℕ => canRowE p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  unfold canRowE
  have ht : Poly (fun c : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => canTermsE c.1.1.1 c.1.1.2.1 c.1.1.2.2 c.1.2 c.2) :=
    Poly.comp (g := fun p : (ℕ × ℕ × ℕ) × ℕ × ℕ => canTermsE p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      poly_canTermsE ((fst.comp fst).pair ((snd.comp fst).pair snd))
  exact mapFn ((ht.pair (const false)).pair (eqFn (mod.comp (snd.pair (const 2))) (const 0)))
    (range.comp (fst.comp (snd.comp fst)))

theorem poly_canTableE : Poly (fun p : ℕ × ℕ × ℕ × ℕ => canTableE p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold canTableE
  have h : Poly (fun c : (ℕ × ℕ × ℕ × ℕ) × ℕ => canRowE c.1.2.1 c.1.2.2.1 c.1.2.2.2 c.2) :=
    Poly.comp (g := fun p : (ℕ × ℕ × ℕ) × ℕ => canRowE p.1.1 p.1.2.1 p.1.2.2 p.2) poly_canRowE
      ((snd.comp fst).pair snd)
  exact mapFn h (range.comp fst)

theorem poly_tOf : Poly tOf := by
  have hp : Poly (fun l : List Bool => params (bitsOf l)) := poly_paramsOf
  have hs : Poly (fun l : List Bool => (params (bitsOf l)).2) := Poly.comp (g := Prod.snd) snd hp
  have h := Poly.comp (g := Prod.fst) fst hs
  exact h

theorem poly_lOf : Poly lOf := by
  have hp : Poly (fun l : List Bool => parseC (l.length, l)) := poly_parseC.comp (length.pair id)
  have hn : Poly (fun l : List Bool => (parseC (l.length, l)).1) := Poly.comp (g := Prod.fst) fst hp
  have hs : Poly (fun l : List Bool => (parseC (l.length, l)).2) := Poly.comp (g := Prod.snd) snd hp
  have hg : Poly (fun l : List Bool => (parseC (l.length, l)).2.1) := Poly.comp (g := Prod.fst) fst hs
  have hr : Poly (fun l : List Bool => (parseC (l.length, l)).2.2) := Poly.comp (g := Prod.snd) snd hs
  have hp2 : Poly (fun l : List Bool => parseC (l.length, (parseC (l.length, l)).2.2)) :=
    poly_parseC.comp (length.pair hr)
  have hg2 : Poly (fun l : List Bool => (parseC (l.length, (parseC (l.length, l)).2.2)).2.1) :=
    Poly.comp (g := Prod.fst) fst (Poly.comp (g := Prod.snd) snd hp2)
  have h : Poly (fun l : List Bool => 2 * (((parseC (l.length, l)).1 + (parseC (l.length, l)).2.1 +
      (parseC (l.length, l)).1) + ((parseC (l.length, l)).1 +
      (parseC (l.length, (parseC (l.length, l)).2.2)).2.1 + (parseC (l.length, l)).1) +
      (parseC (l.length, l)).1)) :=
    mul.comp ((const 2).pair (add.comp ((add.comp ((add.comp ((add.comp (hn.pair hg)).pair hn)).pair
      (add.comp ((add.comp (hn.pair hg2)).pair hn)))).pair hn)))
  have e : lOf = fun l : List Bool => 2 * (((parseC (l.length, l)).1 + (parseC (l.length, l)).2.1 +
      (parseC (l.length, l)).1) + ((parseC (l.length, l)).1 +
      (parseC (l.length, (parseC (l.length, l)).2.2)).2.1 + (parseC (l.length, l)).1) +
      (parseC (l.length, l)).1) := by
    funext l; unfold lOf; rfl
  rw [e]; exact h

end

attribute [local irreducible] nOf tOf qOf lOf canTableE in
/-- **The class (1) decoder is `Poly`**, on (encoded instance, rational witness). -/
theorem poly_uDecE : Poly uDecE := by
  have hP : Poly (fun l : List Bool => lOf l * (2 ^ 3 * 2 ^ 3)) := mul.comp (poly_lOf.pair (const _))
  have hargs : Poly (fun l : List Bool => (nOf l, tOf l, qOf l, lOf l * (2 ^ 3 * 2 ^ 3))) :=
    poly_nOf.pair (poly_tOf.pair (poly_qOf.pair hP))
  have h1 : Poly (fun p : List Bool × List QEnt =>
      canTableE (nOf p.1) (tOf p.1) (qOf p.1) (lOf p.1 * (2 ^ 3 * 2 ^ 3))) :=
    Poly.comp (g := fun p : ℕ × ℕ × ℕ × ℕ => canTableE p.1 p.2.1 p.2.2.1 p.2.2.2) poly_canTableE
      (hargs.comp fst)
  have h := Poly.comp (g := tabDec) polyTabDec (h1.pair snd)
  exact h

end Lemmata.PolyhedralPPAD.Superstring.BitCode.Poly
