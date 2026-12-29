module

public import Lemmata.PolyhedralPPAD.Complexity.Perm
public import Lemmata.PolyhedralPPAD.Complexity.ParseEOL

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Class (2): a uniform decoder on the canonically numbered instance

The decoder of class (2) reads, for each register bit `j < n` and each
`w ∈ V = F₂ᵗ`, one coordinate `locF j w` of the compiled instance. These locations are
pairwise distinct (`locF_inj`). The builder specification reserves the prefix of the output
coordinates for them: a numbering `π` of the instance is **canonical** (`PrefixF`) if
`π (locF j w) = j·2ᵗ + index(w)`. Canonical numberings exist (`exists_prefixF`). The rest of
the coordinates are free, and an efficient enumeration of them is still part of the builder.

On a canonically numbered instance the decoder is explicit: the table `canTableF n 2ᵗ` asks,
for row `j`, whether `2·x[j·2ᵗ + r] − 1 > 0` exactly for the even `r`. This is the sign
`χ(1, w)` (`chi_one`). The decoder reads `n` and `2ᵗ` off `E.encode` (`nOf`, `qOf`).

* **`decF_eq`**: on every canonical `π`, `uDecF (E.encode, xs)` is the decoder `decFs` of the
  point `ptOf xs ∘ π`. The proof uses order invariance only (`∀` over the rows), never an
  enumeration order of `V`.
* **`decF_sound`**: there is `ρ > 0` such that, for every `E`, every canonical `π` and every
  rational witness `xs` whose point lies in the renumbered instance with gap `≤ ρ`,
  `uDecF (E.encode, xs)` is the list of an End-of-Line solution.
* **`poly_decF`**: `uDecF` is `Poly`, with no table supplied.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Compiler.QuadInput

/-- The class (2) read coordinates are pairwise distinct. -/
theorem ixZ_inj (I : QuadInput) (ζ : ℚ) (hζ : 0 < ζ ∧ ζ ≤ 1) : Function.Injective (I.ixZ ζ hζ) := by
  intro v v' h
  have h1 : I.TP.repIx (Ports.orig v) = I.TP.repIx (Ports.orig v') := I.HP.eE.injective h
  have h2 := congrArg (fun p => p.1.1) (Sum.inl.inj h1)
  simpa using h2

end Lemmata.PolyhedralPPAD.Compiler.QuadInput

namespace Lemmata.PolyhedralPPAD.Asm

open Lookup Coding LG Compiler Complexity ParseEOL Params

variable (E : EndOfLine)

/-! ### The query locations -/

/-- Class (2): the coordinate read for register bit `j` and `w`. -/
noncomputable def locF (j : Fin E.n) (w : (encE E).V) : Fin (instF E).n :=
  idxF E (yO E ((encE E).eK.symm ((encE E).site (reg E j), w)))

lemma idxF_inj : Function.Injective (idxF E) := by
  intro y y' h
  have h3 : lkVar E y = lkVar E y' := (QE E).ixZ_inj (zetaE E) (zetaE_ok E) h
  exact (lk (encE E) (progA (encE E).m).nF false).injective (Sum.inl.inj h3)

lemma site_inj : Function.Injective ((encE E).site) := fun b b' h =>
  (encE E).info_inj (Enc.emb_inj' (encE E).lam_inj _ h)

lemma locF_inj : Function.Injective (fun p : Fin E.n × (encE E).V => locF E p.1 p.2) := by
  rintro ⟨j, w⟩ ⟨j', w'⟩ h
  have h1 : yO E ((encE E).eK.symm ((encE E).site (reg E j), w)) =
      yO E ((encE E).eK.symm ((encE E).site (reg E j'), w')) := idxF_inj E h
  have h2 := (Prod.mk.inj (Sum.inl.inj (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj
    (Sum.inr.inj (Sum.inr.inj h1)))))).1)).2
  obtain ⟨h3, h4⟩ := Prod.mk.inj ((encE E).eK.symm.injective h2)
  have h5 : reg E j = reg E j' := site_inj E h3
  have h6 : j = j' := Sum.inl.inj (Sum.inr.inj h5)
  rw [h6, h4]

/-! ### Canonical numberings -/

/-- `|V| = 2ᵗ`. -/
noncomputable abbrev qV : ℕ := 2 ^ tdeg (graph E)

/-- The index of `w ∈ F₂ᵗ`. -/
noncomputable def vIx (w : (encE E).V) : Fin (qV E) := vEquiv (tdeg (graph E)) w

lemma card_V : Fintype.card (encE E).V = qV E := by
  show Fintype.card (Fin (tdeg (graph E)) → ZMod 2) = _
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

lemma nq_le : E.n * qV E ≤ (instF E).n := by
  have := Fintype.card_le_of_injective _ (locF_inj E)
  rwa [Fintype.card_prod, Fintype.card_fin, card_V, Fintype.card_fin] at this

/-- The canonical position `j·2ᵗ + index(w)`. -/
noncomputable def canF (j : Fin E.n) (w : (encE E).V) : Fin (instF E).n :=
  ⟨j.val * qV E + (vIx E w).val, by
    have h1 := (vIx E w).isLt
    have h2 : (j.val + 1) * qV E ≤ E.n * qV E := Nat.mul_le_mul_right _ j.isLt
    have := nq_le E
    rw [add_mul, one_mul] at h2
    omega⟩

/-- **The builder specification of class (2), prefix part**: the query locations take the
canonical positions. -/
def PrefixF (π : Fin (instF E).n ≃ Fin (instF E).n) : Prop :=
  ∀ j w, π (locF E j w) = canF E j w

lemma canF_inj : Function.Injective (fun p : Fin E.n × (encE E).V => canF E p.1 p.2) := by
  rintro ⟨j, w⟩ ⟨j', w'⟩ h
  have h' : j.val * qV E + (vIx E w).val = j'.val * qV E + (vIx E w').val := congrArg Fin.val h
  have hw := (vIx E w).isLt
  have hw' := (vIx E w').isLt
  have hv : (vIx E w).val = (vIx E w').val := by
    have := congrArg (· % qV E) h'
    simp only [Nat.mul_add_mod', Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hw'] at this
    exact this
  rw [hv] at h'
  have hj : j.val = j'.val :=
    Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (tdeg (graph E))) (Nat.add_right_cancel h')
  have : w = w' := (vEquiv (tdeg (graph E))).injective (Fin.ext hv)
  rw [Fin.ext hj, this]

/-- Two embeddings of a finite type extend to a permutation. -/
lemma exists_perm_ext {A : Type} [Finite A] {N : ℕ} (ι κ : A → Fin N) (hι : Function.Injective ι)
    (hκ : Function.Injective κ) : ∃ π : Equiv.Perm (Fin N), ∀ a, π (ι a) = κ a := by
  classical
  let e := (Equiv.ofInjective ι hι).symm.trans (Equiv.ofInjective κ hκ)
  refine ⟨e.extendSubtype, fun a => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (ι a) ⟨a, rfl⟩]
  simp [e, Equiv.ofInjective_symm_apply]

/-- **Canonical numberings exist.** -/
theorem exists_prefixF : ∃ π, PrefixF E π := by
  obtain ⟨π, hπ⟩ := exists_perm_ext _ _ (locF_inj E) (canF_inj E)
  exact ⟨π, fun j w => hπ (j, w)⟩

/-! ### The sign `χ(1, w)` -/

lemma getElem_oneL : ∀ (t i : ℕ) (h : i < (GF2.oneL t).length),
    (GF2.oneL t)[i] = decide (i = 0)
  | 0, i, h => by simp [GF2.oneL] at h
  | t + 1, 0, _ => rfl
  | t + 1, i + 1, _ => by simp [GF2.oneL]

lemma eF_one (i : Fin (tdeg (graph E))) :
    eF (graph E) (1 : FF (graph E)) i = if i.val = 0 then 1 else 0 := by
  change GF2.bit ((GF2.oneL (tdeg (graph E)))[i.val]'(by rw [GF2.length_oneL]; exact i.isLt)) = _
  rw [getElem_oneL]
  split_ifs with h <;> simp [h]

/-- `χ(1, w) = 1` iff the constant coefficient of `w` vanishes. -/
lemma chi_one (w : (encE E).V) :
    (encE E).χ 1 w = 1 ↔ w ⟨0, tdeg_pos _⟩ = 0 := by
  show binaryWalsh (tdeg (graph E)) (eF (graph E) 1) w = 1 ↔ _
  unfold binaryWalsh
  rw [Finset.prod_eq_single (⟨0, tdeg_pos _⟩ : Fin (tdeg (graph E)))]
  · rw [eF_one]
    simp only [↓reduceIte, one_mul]
    split_ifs with h
    · simp [h]
    · simp only [h, iff_false]; norm_num
  · intro i _ hi
    rw [eF_one, ite_eq_right_iff.2 (fun h => absurd (Fin.ext h) hi)]
    simp
  · simp

lemma vEquiv_symm_zero (r : Fin (qV E)) :
    ((vEquiv (tdeg (graph E))).symm r ⟨0, tdeg_pos _⟩ : ZMod 2) = 0 ↔ r.val % 2 = 0 := by
  have h : ((vEquiv (tdeg (graph E))).symm r ⟨0, tdeg_pos _⟩ : ZMod 2).val = r.val / 2 ^ 0 % 2 :=
    rfl
  rw [← ZMod.val_eq_zero, h, pow_zero, Nat.div_one]

lemma w0_iff (w : (encE E).V) : w ⟨0, tdeg_pos _⟩ = 0 ↔ (vIx E w).val % 2 = 0 := by
  have e : (vEquiv (tdeg (graph E))).symm (vIx E w) = w :=
    (vEquiv (tdeg (graph E))).symm_apply_apply w
  have := vEquiv_symm_zero E (vIx E w)
  rw [e] at this
  exact this

lemma cast_iff (a : ℚ) : (0 < 2 * (a : ℝ) - 1) ↔ 0 < 2 * a - 1 := by
  have : ((2 * a - 1 : ℚ) : ℝ) = 2 * (a : ℝ) - 1 := by push_cast; ring
  rw [← this, Rat.cast_pos]

/-! ### The canonical table and the decoder -/

/-- Row `j`: query `2·x[j·q + r] − 1` with expected sign `r` even. -/
def canRowF (q j : ℕ) : Row :=
  (List.range q).map fun r => (([(true, j * q + r), (true, j * q + r)], true), decide (r % 2 = 0))

/-- **The canonical table of class (2).** -/
def canTableF (n q : ℕ) : List Row := (List.range n).map (canRowF q)

/-- `n`, read off the encoded instance. -/
def nOf (l : List Bool) : ℕ := (parseC (l.length, l)).1

/-- `2ᵗ`, read off the encoded instance (saturated at `16κ²`, which it never reaches). -/
def qOf (l : List Bool) : ℕ :=
  capPow (16 * ((params (bitsOf l)).1 * (params (bitsOf l)).1)) 2 (params (bitsOf l)).2.1

/-- **The class (2) decoder**: encoded instance and rational witness to a bit string. -/
def uDecF (p : List Bool × List QEnt) : List Bool := tabDec (canTableF (nOf p.1) (qOf p.1), p.2)

lemma nOf_encode : nOf E.encode = E.n := by
  unfold nOf
  rw [show E.encode = E.S.encode ++ E.P.encode from rfl]
  have hS := n_le_circuit E.S
  have gS := gateCount_le_circuit E.S
  have hl : (E.S.encode ++ E.P.encode).length = E.S.encode.length + E.P.encode.length :=
    List.length_append
  rw [parseC_enc E.S _ (by omega) (by omega)]

lemma qOf_encode : qOf E.encode = qV E := by
  unfold qOf
  rw [bitsOf_encode, params_eq, capPow_eq]
  exact min_eq_left (two_pow_tdeg_le (graph E))

lemma qeval_two (xs : List QEnt) (k : ℕ) :
    qeval xs ([(true, k), (true, k)], true) = 2 * qval (entry xs k) - 1 := by
  simp only [qeval, tval, ite_true, one_mul, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  ring

/-- **On every canonical numbering, `uDecF` is the sign decoder of the renumbered point.** -/
theorem decF_eq (π : Fin (instF E).n ≃ Fin (instF E).n) (hπ : PrefixF E π) (xs : List QEnt) :
    uDecF (E.encode, xs) = List.ofFn (decFs E (ptOf xs (instF E).n ∘ π)) := by
  unfold uDecF
  rw [nOf_encode, qOf_encode, tabDec_eq, canTableF, List.map_map]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < E.n := by simpa using h1
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn, decFs_eq]
  simp only [Function.comp_apply]
  unfold Enc.bitDec
  rw [decide_eq_decide]
  simp only [canRowF, List.forall_mem_map, List.mem_range, decide_eq_true_eq, qeval_two]
  have key : ∀ w, ptOf xs (instF E).n (π (idxF E (yO E ((encE E).eK.symm
      ((encE E).site (reg E ⟨i, hi⟩), w))))) = (qval (entry xs (i * qV E + (vIx E w).val)) : ℝ) := by
    intro w
    have := hπ ⟨i, hi⟩ w
    unfold locF at this
    rw [this]; rfl
  simp only [key, chi_one, w0_iff, cast_iff]
  constructor
  · intro h w
    exact h _ (vIx E w).isLt
  · intro h r hr
    have := h ((vEquiv (tdeg (graph E))).symm ⟨r, hr⟩)
    simpa [vIx] using this

attribute [local irreducible] instF in
lemma sound_step {ρ : ℝ}
    (h : ∀ E : EndOfLine, (instF E).PermSound (fun y => E.IsSolution (decFs E y)) ρ)
    (π : Fin (instF E).n ≃ Fin (instF E).n) (xs : List QEnt)
    (hx : ptOf xs (instF E).n ∈ ((instF E).perm π).polytope)
    (hg : GapLE ((instF E).perm π).polytope ((instF E).perm π).M (ptOf xs (instF E).n) ρ) :
    E.IsSolution (decFs E (ptOf xs (instF E).n ∘ π)) := by
  have h' := h E
  unfold FullInstance.PermSound at h'
  exact h' π (ptOf xs (instF E).n) hx hg

attribute [local irreducible] instF in
/-- The witness `xs` is a point of the instance renumbered by `π`, at gap `≤ ρ`. -/
def GoodF (π : Fin (instF E).n ≃ Fin (instF E).n) (xs : List QEnt) (ρ : ℝ) : Prop :=
  ptOf xs (instF E).n ∈ ((instF E).perm π).polytope ∧
    GapLE ((instF E).perm π).polytope ((instF E).perm π).M (ptOf xs (instF E).n) ρ

/-- **Class (2), end to end.** There is `ρ > 0` such that for every instance `E`, every
canonical numbering `π`, and every rational witness `xs` whose point lies in the
renumbered instance at gap `≤ ρ` (`GoodF`), the decoder `uDecF (E.encode, xs)` returns an
End-of-Line solution. -/
theorem decF_sound : ∃ ρ : ℝ, 0 < ρ ∧ ∀ (E : EndOfLine) (π : Fin (instF E).n ≃ Fin (instF E).n),
    PrefixF E π → ∀ xs : List QEnt, GoodF E π xs ρ →
      ∃ s : Fin E.n → Bool, E.IsSolution s ∧ uDecF (E.encode, xs) = List.ofFn s := by
  obtain ⟨ρ, hρ, h⟩ := eol_reduction_full_sign_perm
  exact ⟨ρ, hρ, fun E π hπ xs hx => ⟨_, sound_step E h π xs hx.1 hx.2, decF_eq E π hπ xs⟩⟩

end Lemmata.PolyhedralPPAD.Asm

/-! ### Cost -/

namespace Lemmata.PolyhedralPPAD.Superstring.BitCode.Poly

open Lemmata.PolyhedralPPAD.Asm Lemmata.PolyhedralPPAD.ParseEOL Lemmata.PolyhedralPPAD.Params Lemmata.PolyhedralPPAD.Complexity

section
attribute [local irreducible] params bitsOf parseC

theorem poly_canRowF : Poly (fun p : ℕ × ℕ => canRowF p.1 p.2) := by
  unfold canRowF
  have hk : Poly (fun c : (ℕ × ℕ) × ℕ => c.1.2 * c.1.1 + c.2) :=
    add.comp ((mul.comp ((snd.comp fst).pair (fst.comp fst))).pair snd)
  have ht : Poly (fun c : (ℕ × ℕ) × ℕ => ((true, c.1.2 * c.1.1 + c.2) : Term)) :=
    (const true).pair hk
  have hq : Poly (fun c : (ℕ × ℕ) × ℕ =>
      ((([(true, c.1.2 * c.1.1 + c.2), (true, c.1.2 * c.1.1 + c.2)], true) : Query),
        decide (c.2 % 2 = 0))) :=
    ((cons.comp (ht.pair (cons.comp (ht.pair (const ([] : List Term)))))).pair (const true)).pair
      (eqFn (mod.comp (snd.pair (const 2))) (const 0))
  exact mapFn hq (range.comp fst)

theorem poly_canTableF : Poly (fun p : ℕ × ℕ => canTableF p.1 p.2) := by
  unfold canTableF
  have h : Poly (fun c : (ℕ × ℕ) × ℕ => canRowF c.1.2 c.2) :=
    poly_canRowF.comp ((snd.comp fst).pair snd)
  exact mapFn h (range.comp fst)

theorem poly_nOf : Poly nOf := by
  unfold nOf
  exact fst.comp (poly_parseC.comp (length.pair id))

theorem poly_qOf : Poly qOf := by
  have hp : Poly (fun l : List Bool => params (bitsOf l)) := poly_paramsOf
  have hk : Poly (fun l : List Bool => (params (bitsOf l)).1) := Poly.comp (g := Prod.fst) fst hp
  have hs : Poly (fun l : List Bool => (params (bitsOf l)).2) := Poly.comp (g := Prod.snd) snd hp
  have ht : Poly (fun l : List Bool => (params (bitsOf l)).2.1) := Poly.comp (g := Prod.fst) fst hs
  have hB : Poly (fun l : List Bool => 16 * ((params (bitsOf l)).1 * (params (bitsOf l)).1)) :=
    mul.comp ((const 16).pair (mul.comp (hk.pair hk)))
  have h := capPowFn hB (const 2) ht
  exact h

end

attribute [local irreducible] nOf qOf canTableF in
/-- **The class (2) decoder is `Poly`**, on (encoded instance, rational witness). -/
theorem poly_uDecF : Poly uDecF := by
  have h1 : Poly (fun p : List Bool × List QEnt => canTableF (nOf p.1) (qOf p.1)) :=
    Poly.comp (g := fun p : ℕ × ℕ => canTableF p.1 p.2) poly_canTableF
      ((poly_nOf.comp fst).pair (poly_qOf.comp fst))
  have h := Poly.comp (g := tabDec) polyTabDec (h1.pair snd)
  exact h

end Lemmata.PolyhedralPPAD.Superstring.BitCode.Poly
