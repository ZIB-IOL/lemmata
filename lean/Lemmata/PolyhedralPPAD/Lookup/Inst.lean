module

public import Lemmata.PolyhedralPPAD.Lookup.Enc
public import Lemmata.PolyhedralPPAD.Complexity.GF2

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The standard encoding of a local graph

Manuscript: Section 5.2 ("The encoding"): "Let `F = F_q` with `q = 2^t` the least power of two
with `q ≥ 8κ²` … `χ_α(v) = (−1)^{α·v}` after fixing an `F₂`-basis."

For every local graph `Γ`, `stdEnc Γ : Enc Γ` is built as follows.

* `κ` is the least integer `≥ 2` with `κ^κ ≥ |Bits Γ|`.
* `t = ⌈log₂ (8κ²)⌉` and `F = GF2.GFE (GF2.stdMod t)`: bit vectors of length `t` modulo the
  first irreducible `X^t + c` (`Complexity/GF2.lean`), so `|F| = 2^t ≥ 8κ²`. Elements,
  `Fintype`, `DecidableEq` and the field operations are explicit (computable) list programs.
* `lam i = binVec i`: the residue whose coefficients are the binary digits of `i < κ ≤ 2^t`.
* `info b = digitsS κ κ (ν b)`: the base-`κ` digits of the number `ν b < |Bits| ≤ κ^κ` of the
  bit, for a numbering `ν` (`stdEncN Γ ν`); `stdEnc` uses a classical `ν`.
* `V = F₂ᵗ`, and `χ a v = binaryWalsh t (e a) v`, where `e = GFE.coeffEquiv : F ≃ F₂ᵗ` is the
  coefficient vector. Orthogonality and the sign property are all that `Enc` uses, and both
  are invariant under relabelling. In particular `χ` is not required to be a character of
  `(F, +)`.
-/

open Finset Function

namespace Lemmata.PolyhedralPPAD.Lookup

open Coding LG

lemma card_sites (F : Type) [Fintype F] : ∀ n, Fintype.card (Sites F n) = Fintype.card F ^ n
  | 0 => rfl
  | n + 1 => by
      show Fintype.card (Sites F n × F) = _
      rw [Fintype.card_prod, card_sites F n, pow_succ]

lemma binaryWalsh_sign (t : ℕ) (a v : Fin t → ZMod 2) :
    binaryWalsh t a v = 1 ∨ binaryWalsh t a v = -1 := by
  unfold binaryWalsh
  refine Finset.prod_induction _ (fun x : ℝ => x = 1 ∨ x = -1) ?_ (Or.inl rfl) ?_
  · rintro x y (rfl | rfl) (rfl | rfl) <;> norm_num
  · intro j _; split_ifs <;> simp

/-- Relabelling preserves orthogonality. -/
lemma orth_comp {S S' V : Type} [DecidableEq S] [DecidableEq S'] [Fintype V] {χ : S' → V → ℝ} (hχ : Orthogonal χ) (e : S ≃ S') :
    Orthogonal fun a v => χ (e a) v := by
  intro α β
  rw [hχ (e α) (e β)]
  simp only [e.apply_eq_iff_eq]

variable (Γ : LocalGraph)

lemma exists_kappa : ∃ k : ℕ, 2 ≤ k ∧ Fintype.card (Bits Γ) ≤ k ^ k :=
  ⟨max 2 (Fintype.card (Bits Γ)), le_max_left _ _, by
    have h2 : 1 ≤ max 2 (Fintype.card (Bits Γ)) := by omega
    calc Fintype.card (Bits Γ) ≤ max 2 (Fintype.card (Bits Γ)) := le_max_right _ _
      _ = max 2 (Fintype.card (Bits Γ)) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) h2⟩

/-- `κ`: the least integer `≥ 2` with `κ^κ ≥ |Bits|`. -/
noncomputable def kap : ℕ := Nat.find (exists_kappa Γ)

lemma kap_spec : 2 ≤ kap Γ ∧ Fintype.card (Bits Γ) ≤ kap Γ ^ kap Γ :=
  Nat.find_spec (exists_kappa Γ)

/-- `t = ⌈log₂ (8κ²)⌉`. -/
noncomputable def tdeg : ℕ := Nat.clog 2 (8 * kap Γ ^ 2)

lemma tdeg_pos : 0 < tdeg Γ := by
  unfold tdeg
  refine Nat.clog_pos (by norm_num) ?_
  have := (kap_spec Γ).1
  nlinarith

lemma tdeg_ge : 8 * kap Γ ^ 2 ≤ 2 ^ tdeg Γ := Nat.le_pow_clog (by norm_num) _

/-- The modulus `X^t + c` of the field: the first irreducible one of degree `t`. -/
noncomputable abbrev modF : GF2.Mod2 := GF2.stdMod (tdeg Γ)

instance factIrr : Fact (Irreducible (modF Γ).P) := ⟨GF2.stdMod_irr (tdeg_pos Γ)⟩

/-- The field `F_{2^t}`, on bit vectors of length `t`. -/
abbrev FF : Type := GF2.GFE (modF Γ)

lemma card_FF : Fintype.card (FF Γ) = 2 ^ tdeg Γ := GF2.GFE.card

lemma card_FF_eq : Fintype.card (FF Γ) = Fintype.card (Fin (tdeg Γ) → ZMod 2) := by
  rw [card_FF, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- The coefficient vector `F ≃ F₂ᵗ`. -/
noncomputable def eF : FF Γ ≃ (Fin (tdeg Γ) → ZMod 2) := GF2.GFE.coeffEquiv

lemma kap_le : Fintype.card (Fin (kap Γ)) ≤ Fintype.card (FF Γ) := by
  rw [Fintype.card_fin, card_FF]
  have := tdeg_ge Γ
  have : kap Γ ≤ 8 * kap Γ ^ 2 := by nlinarith
  omega

lemma bits_le : Fintype.card (Bits Γ) ≤ Fintype.card (Sites (Fin (kap Γ)) (kap Γ)) := by
  rw [card_sites, Fintype.card_fin]; exact (kap_spec Γ).2

lemma kap_lt : kap Γ < 2 ^ tdeg Γ := by
  have := tdeg_ge Γ
  have h2 := (kap_spec Γ).1
  nlinarith

/-- The interpolation points: `lam i` has the binary digits of `i` as coefficients. -/
noncomputable def lamE : Fin (kap Γ) ↪ FF Γ :=
  ⟨fun i => GF2.GFE.binVec i.val, fun i j h =>
    Fin.ext (GF2.GFE.binVec_inj (lt_trans i.isLt (kap_lt Γ)) (lt_trans j.isLt (kap_lt Γ)) h)⟩

/-- The base-`κ` digits of `x`, least significant last: a site of `Λ^n` for `Λ = Fin κ`. -/
def digitsS (κ : ℕ) (hκ : 0 < κ) : (n : ℕ) → ℕ → Sites (Fin κ) n
  | 0, _ => ()
  | n + 1, x => (digitsS κ hκ n (x / κ), ⟨x % κ, Nat.mod_lt _ hκ⟩)

lemma digitsS_inj (κ : ℕ) (hκ : 0 < κ) : ∀ (n : ℕ) {x y : ℕ}, x < κ ^ n → y < κ ^ n →
    digitsS κ hκ n x = digitsS κ hκ n y → x = y
  | 0, x, y, hx, hy, _ => by simp at hx hy; omega
  | n + 1, x, y, hx, hy, h => by
      have h' : ((digitsS κ hκ n (x / κ), (⟨x % κ, Nat.mod_lt _ hκ⟩ : Fin κ)) :
          Sites (Fin κ) n × Fin κ) = (digitsS κ hκ n (y / κ), ⟨y % κ, Nat.mod_lt _ hκ⟩) := h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h'
      have h := And.intro h1 (Fin.mk.inj h2)
      have hx' : x / κ < κ ^ n := Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact hx)
      have hy' : y / κ < κ ^ n := Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact hy)
      have hq := digitsS_inj κ hκ n hx' hy' h.1
      rw [← Nat.div_add_mod x κ, ← Nat.div_add_mod y κ, hq, h.2]

lemma kap_pos : 0 < kap Γ := by have := (kap_spec Γ).1; omega

/-- The placement of the bits, given a numbering `ν` of them: the bit numbered `i` sits at
the base-`κ` digits of `i`. -/
noncomputable def infoN (ν : Bits Γ ↪ Fin (Fintype.card (Bits Γ))) : Bits Γ ↪ Sites (Fin (kap Γ)) (kap Γ) :=
  ⟨fun b => digitsS (kap Γ) (kap_pos Γ) (kap Γ) (ν b).val, fun b b' h =>
    ν.injective (Fin.ext (digitsS_inj _ _ _ (lt_of_lt_of_le (ν b).isLt (kap_spec Γ).2)
      (lt_of_lt_of_le (ν b').isLt (kap_spec Γ).2) h))⟩

/-- Mixed-radix numbering of `Sites F n` from a numbering of `F`, last coordinate least
significant. -/
def sitesEquiv {F : Type} {q : ℕ} (e : F ≃ Fin q) : (n : ℕ) → Sites F n ≃ Fin (q ^ n)
  | 0 => finOneEquiv.symm.trans (finCongr (pow_zero q).symm)
  | n + 1 => ((Equiv.prodCongr (sitesEquiv e n) e).trans finProdFinEquiv).trans
      (finCongr (pow_succ q n).symm)

/-- The coefficient-vector numbering of `F₂ᵗ`. -/
def vEquiv (t : ℕ) : (Fin t → ZMod 2) ≃ Fin (2 ^ t) :=
  (finFunctionFinEquiv : (Fin t → Fin 2) ≃ Fin (2 ^ t))

/-- The numbering of the field `F = GFE`: its coefficient vector read in binary. -/
noncomputable def fEquiv : FF Γ ≃ Fin (2 ^ tdeg Γ) := (eF Γ).trans (vEquiv (tdeg Γ))

/-- The numbering of the positions `Sites F κ × F₂ᵗ`: site index times `2^t` plus the vector. -/
noncomputable def kEquiv : Sites (FF Γ) (kap Γ) × (Fin (tdeg Γ) → ZMod 2) ≃
    Fin ((2 ^ tdeg Γ) ^ kap Γ * 2 ^ tdeg Γ) :=
  (Equiv.prodCongr (sitesEquiv (fEquiv Γ) (kap Γ)) (vEquiv (tdeg Γ))).trans finProdFinEquiv

lemma card_K : Fintype.card (Sites (FF Γ) (kap Γ) × (Fin (tdeg Γ) → ZMod 2)) =
    (2 ^ tdeg Γ) ^ kap Γ * 2 ^ tdeg Γ := by
  rw [Fintype.card_congr (kEquiv Γ), Fintype.card_fin]

/-- **The explicit numbering of the positions.** -/
noncomputable def numK : Fin (Fintype.card (Sites (FF Γ) (kap Γ) × (Fin (tdeg Γ) → ZMod 2))) ≃
    Sites (FF Γ) (kap Γ) × (Fin (tdeg Γ) → ZMod 2) :=
  (finCongr (card_K Γ)).trans (kEquiv Γ).symm

/-- Closed form: position `(s, v)` has index `index(s) · 2^t + index(v)`. -/
theorem numK_symm_val (s : Sites (FF Γ) (kap Γ)) (v : Fin (tdeg Γ) → ZMod 2) :
    ((numK Γ).symm (s, v)).val =
      (vEquiv (tdeg Γ) v).val + 2 ^ tdeg Γ * (sitesEquiv (fEquiv Γ) (kap Γ) s).val := by
  simp [numK, kEquiv, finProdFinEquiv_apply_val]

/-- **The standard encoding with the bit numbering `ν`.** -/
noncomputable def stdEncN (ν : Bits Γ ↪ Fin (Fintype.card (Bits Γ))) : Enc Γ where
  F := FF Γ
  κ := kap Γ
  lam := lamE Γ
  V := Fin (tdeg Γ) → ZMod 2
  χ a v := binaryWalsh (tdeg Γ) (eF Γ a) v
  info := infoN Γ ν
  char2 := GF2.GFE.char2
  hκ := kap_pos Γ
  hq := by
    have h := tdeg_ge Γ
    rw [card_FF]
    exact_mod_cast h
  lam_inj := (lamE Γ).injective
  info_inj := (infoN Γ ν).injective
  orth := orth_comp (binaryWalsh_orth _) (eF Γ)
  sign a v := binaryWalsh_sign _ _ _
  hV := Fintype.card_pos (α := Fin (tdeg Γ) → ZMod 2)
  num := numK Γ
  numF := (finCongr (card_FF Γ)).trans (fEquiv Γ).symm

/-- **The standard encoding**, with some numbering of the bits (an abstract `Γ.Pos` has no
explicit one; for the transcript graph see `Assembly/Main.lean`). -/
noncomputable def stdEnc : Enc Γ := stdEncN Γ (Fintype.equivFin (Bits Γ)).toEmbedding

/-- The placement is explicit given `ν`. -/
theorem stdEncN_info (ν : Bits Γ ↪ Fin (Fintype.card (Bits Γ))) (b : Bits Γ) :
    (stdEncN Γ ν).info b = digitsS (kap Γ) (kap_pos Γ) (kap Γ) (ν b).val := rfl

/-! ### The explicit interface of the field of `stdEnc` -/

/-- Field elements are bit vectors of length `t`; the product is the Horner program `fmul`
modulo `X^t + firstIrr t`, definitionally. -/
theorem stdEnc_mul_val (x y : (stdEnc Γ).F) :
    GF2.GFE.val (M := modF Γ) (x * y) =
      GF2.fmul (GF2.firstIrr (tdeg Γ)) (tdeg Γ) (GF2.GFE.val (M := modF Γ) x)
        (GF2.GFE.val (M := modF Γ) y) := rfl

/-- The sum is coefficientwise `xor`, definitionally. -/
theorem stdEnc_add_val (x y : (stdEnc Γ).F) :
    GF2.GFE.val (M := modF Γ) (x + y) =
      GF2.padd (GF2.GFE.val (M := modF Γ) x) (GF2.GFE.val (M := modF Γ) y) := rfl

/-- The interpolation points are the binary digits. -/
theorem stdEnc_lam_val (i : Fin (stdEnc Γ).κ) :
    GF2.GFE.val (M := modF Γ) ((stdEnc Γ).lam i) = List.ofFn fun j : Fin (tdeg Γ) => i.val.testBit j :=
  rfl

/-- The signs read the coefficient vector. -/
theorem stdEnc_chi (a : (stdEnc Γ).F) (v : (stdEnc Γ).V) :
    (stdEnc Γ).χ a v = binaryWalsh (tdeg Γ) (GF2.GFE.coeffEquiv (M := modF Γ) a) v := rfl

/-- The field of `stdEnc` is `F₂[X]/(X^t + c)` with `X^t + c` irreducible. -/
noncomputable def stdEnc_ringEquiv : (stdEnc Γ).F ≃+* AdjoinRoot (modF Γ).P := GF2.GFE.ringEquiv

end Lemmata.PolyhedralPPAD.Lookup
