module

public import Lemmata.PolyhedralPPAD.Complexity.WeakEOL
public import Lemmata.PolyhedralPPAD.Complexity.EndOfLine
public import Mathlib.Data.Nat.Size
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Fixed-width words for the door graph of `lem:weakfp`

The interface from the oriented door graph (`WeakEOL`: `succ`, `pred` on `Node n`) to the
End-of-Line problem on `{0,1}^m` (`EndOfLine`).

* `WordCode α V m`: an encoder `enc : α → {0,1}^m` and a partial inverse `dec` with
  `dec (enc x) = some x` on valid `x` (**completeness**) and, conversely, `dec b = some x ⇒
  V x ∧ enc x = b` (**soundness**: no aliases). Soundness is what rules out spurious endpoints:
  a word decoding to `x` *is* `enc x`, so the lifted maps on it are those of `x`.
* `WordCode.lift f`: `b ↦ enc (f x)` if `dec b = some x`, and `b` itself on rejected words.
  `lift_of_none` (rejected words are fixed), `lift_enc` (commutes with encoding), `lift_lift`,
  `lift_lift_ne` (a word moves under `lift g ∘ lift f` iff it decodes to a node moving under
  `g ∘ f`), the zero promises `lift_zero_*` and `isSol_iff`.
* `WordCode.shift c`: xor by a constant word; with `c = enc z` it encodes `z` as all-false.
* `eol`: the End-of-Line instance from a code with `enc F₀ = 0` and **given** circuits computing
  `lift succ`, `lift pred` (circuit construction and cost are separate obligations, carried
  here as the hypotheses `hS`, `hP`). `eol_solution`: every solution decodes to a valid node
  `x ≠ F₀` of dimension `n` that is fully coloured.
* `nodeCode n N`: a concrete code of width `width n N = |n| + n·|N| + n·|n|` (`|k| = Nat.size k`,
  the binary length): `e` in binary, each `q i ∈ [0, N]` in binary, each `π i ∈ Fin n` in
  binary, xor-shifted so that `enc F₀` is all-false. `width_le`: `≤ (n + 1)(|N| + n)`;
  `width_pos` for `n ≥ 1`, `width_zero` for `n = 0`, where `answer_dim_zero` gives the answer
  `F₀` directly (no End-of-Line instance: `EndOfLine.n_pos`).
-/

namespace Lemmata.PolyhedralPPAD
namespace WeakBits

open WeakEOL Function

/-- Words of width `m`. -/
abbrev Word (m : ℕ) := Fin m → Bool

/-- A fixed-width code of the elements satisfying `V`, with a partial inverse that accepts
exactly the codewords of valid elements. -/
structure WordCode (α : Type*) (V : α → Prop) (m : ℕ) where
  enc : α → Word m
  dec : Word m → Option α
  dec_enc : ∀ x, V x → dec (enc x) = some x
  sound : ∀ {b x}, dec b = some x → V x ∧ enc x = b

namespace WordCode

variable {α : Type*} {V : α → Prop} {m : ℕ} (C : WordCode α V m)

lemma enc_inj {x y : α} (hx : V x) (hy : V y) (h : C.enc x = C.enc y) : x = y := by
  have h' := C.dec_enc x hx
  rw [h, C.dec_enc y hy] at h'
  exact (Option.some_injective _ h').symm

/-- Lifting a move: through `dec`, then `f`, then `enc`; rejected words are fixed. -/
def lift (f : α → α) (b : Word m) : Word m := (C.dec b).elim b (fun x => C.enc (f x))

variable {C} {f g : α → α} {b : Word m} {x : α}

lemma lift_of_none (h : C.dec b = none) : C.lift f b = b := by simp [lift, h]

lemma lift_of_some (h : C.dec b = some x) : C.lift f b = C.enc (f x) := by simp [lift, h]

lemma lift_enc (hx : V x) : C.lift f (C.enc x) = C.enc (f x) := lift_of_some (C.dec_enc x hx)

lemma lift_lift (hf : ∀ y, V y → V (f y)) (b : Word m) :
    C.lift g (C.lift f b) = C.lift (g ∘ f) b := by
  cases h : C.dec b with
  | none => rw [lift_of_none h, lift_of_none h, lift_of_none h]
  | some x =>
    rw [lift_of_some h, lift_of_some h, lift_enc (hf x (C.sound h).1)]
    rfl

/-- A word moves under `lift g ∘ lift f` iff it decodes to an element moving under `g ∘ f`. -/
lemma lift_lift_ne (hf : ∀ y, V y → V (f y)) (hg : ∀ y, V y → V (g y)) :
    C.lift g (C.lift f b) ≠ b ↔ ∃ x, C.dec b = some x ∧ g (f x) ≠ x := by
  rw [lift_lift hf]
  cases h : C.dec b with
  | none => simp [lift_of_none h]
  | some x =>
    obtain ⟨hv, he⟩ := C.sound h
    rw [lift_of_some h]
    simp only [Option.some.injEq, exists_eq_left', comp_apply]
    constructor
    · intro hne heq; exact hne (by rw [heq, he])
    · intro hne heq
      exact hne (C.enc_inj (hg _ (hf _ hv)) hv (heq.trans he.symm))

variable {z : α} (hz : V z) (h0 : C.enc z = fun _ => false)
include hz h0

lemma lift_zero_fix (hP : f z = z) : C.lift f (fun _ => false) = fun _ => false := by
  rw [← h0, lift_enc hz, hP]

lemma lift_zero_ne (hf : ∀ y, V y → V (f y)) (hS : f z ≠ z) :
    C.lift f (fun _ => false) ≠ fun _ => false := by
  rw [← h0, lift_enc hz]
  exact fun h => hS (C.enc_inj (hf z hz) hz h)

lemma lift_zero_back (hf : ∀ y, V y → V (f y)) (hPS : g (f z) = z) :
    C.lift g (C.lift f (fun _ => false)) = fun _ => false := by
  rw [← h0, lift_enc hz, lift_enc (hf z hz), hPS]

/-- The End-of-Line solution condition through a code: a nonzero word is a solution iff it
decodes to a valid element other than `z` at which `P ∘ S` or `S ∘ P` moves. -/
theorem isSol_iff {S P : α → α} (hS : ∀ y, V y → V (S y)) (hP : ∀ y, V y → V (P y)) :
    (b ≠ (fun _ => false) ∧ (C.lift P (C.lift S b) ≠ b ∨ C.lift S (C.lift P b) ≠ b)) ↔
      ∃ x, C.dec b = some x ∧ V x ∧ C.enc x = b ∧ x ≠ z ∧ (P (S x) ≠ x ∨ S (P x) ≠ x) := by
  rw [lift_lift_ne hS hP, lift_lift_ne hP hS]
  constructor
  · rintro ⟨hb, ⟨x, hx, hm⟩ | ⟨x, hx, hm⟩⟩ <;>
    · obtain ⟨hv, he⟩ := C.sound hx
      refine ⟨x, hx, hv, he, fun hxz => hb ?_, by tauto⟩
      rw [← he, hxz, h0]
  · rintro ⟨x, hx, hv, he, hxz, hm⟩
    refine ⟨fun hb => hxz (C.enc_inj hv hz (by rw [he, hb, h0])), ?_⟩
    rcases hm with hm | hm
    · exact Or.inl ⟨x, hx, hm⟩
    · exact Or.inr ⟨x, hx, hm⟩

omit hz h0

/-- Xor by a constant word. -/
def shift (C : WordCode α V m) (c : Word m) : WordCode α V m where
  enc x := fun j => xor (C.enc x j) (c j)
  dec b := C.dec fun j => xor (b j) (c j)
  dec_enc x hx := by simpa using C.dec_enc x hx
  sound {b x} h := by
    obtain ⟨hv, he⟩ := C.sound h
    exact ⟨hv, funext fun j => by rw [he]; simp⟩

lemma shift_enc_self (C : WordCode α V m) (z : α) : (C.shift (C.enc z)).enc z = fun _ => false :=
  funext fun j => by simp [shift]

end WordCode

/-! ### The End-of-Line instance from a code and circuits for the lifted moves -/

section EOL

open WordCode

variable {n N m : ℕ} {col : (Fin n → ℕ) → ℕ}

/-- The End-of-Line instance of `lem:weakfp` from a code with `enc F₀ = 0` and circuits
computing the lifted successor and predecessor. -/
def eol (hc : Colouring n N col) (hN : 0 < N) (hn : 0 < n) (C : WordCode (Node n) (Valid N) m)
    (h0 : C.enc (F0 N) = fun _ => false) (hm : 0 < m) (S P : BooleanCircuit m)
    (hS : S.eval = C.lift (succ N col)) (hP : P.eval = C.lift (pred N col)) : EndOfLine where
  n := m
  n_pos := hm
  S := S
  P := P
  pred_zero := by rw [hP]; exact lift_zero_fix valid_F0 h0 (pred_F0 hc)
  succ_zero := by
    rw [hS]; exact lift_zero_ne valid_F0 h0 (fun _ hy => succ_valid hc hN hy) (succ_F0_ne hc hn)
  pred_succ_zero := by
    rw [hS, hP]
    exact lift_zero_back valid_F0 h0 (fun _ hy => succ_valid hc hN hy) (pred_succ_F0 hc hN hn)

/-- **Endpoint decoding.** Every End-of-Line solution decodes to a valid node `x ≠ F₀` whose
codeword it is, of dimension `n` and fully coloured. -/
theorem eol_solution (hc : Colouring n N col) (hN : 0 < N) (hn : 0 < n)
    (C : WordCode (Node n) (Valid N) m) (h0 : C.enc (F0 N) = fun _ => false) (hm : 0 < m)
    (S P : BooleanCircuit m) (hS : S.eval = C.lift (succ N col))
    (hP : P.eval = C.lift (pred N col)) (b : Word m)
    (hb : (eol hc hN hn C h0 hm S P hS hP).IsSolution b) :
    ∃ x, C.dec b = some x ∧ Valid N x ∧ C.enc x = b ∧ x ≠ F0 N ∧ x.e = n ∧ FC col x := by
  have hb' : b ≠ (fun _ => false) ∧ (C.lift (pred N col) (C.lift (succ N col) b) ≠ b ∨
      C.lift (succ N col) (C.lift (pred N col) b) ≠ b) := by
    simpa [EndOfLine.IsSolution, eol, hS, hP] using hb
  obtain ⟨x, hx, hv, he, hF, hm'⟩ := (isSol_iff valid_F0 h0 (fun _ hy => succ_valid hc hN hy)
    (fun _ hy => pred_valid hc hN hy)).1 hb'
  exact ⟨x, hx, hv, he, hF, endpoint hc hN hv hF hm'⟩

end EOL

/-! ### Binary fields -/

section Bits

/-- `{0,1}^w ≃ [0, 2^w)`, little-endian binary (`finFunctionFinEquiv` in base `2`). -/
def bE (w : ℕ) : (Fin w → Bool) ≃ Fin (2 ^ w) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv

/-- The `w`-bit binary word of `v` (reduced mod `2^w`). -/
def toBits (w v : ℕ) : Fin w → Bool := (bE w).symm ⟨v % 2 ^ w, Nat.mod_lt _ (by positivity)⟩

/-- The value of a `w`-bit word. -/
def ofBits {w : ℕ} (f : Fin w → Bool) : ℕ := (bE w f).val

lemma ofBits_lt {w : ℕ} (f : Fin w → Bool) : ofBits f < 2 ^ w := (bE w f).isLt

lemma ofBits_toBits {w v : ℕ} (h : v < 2 ^ w) : ofBits (toBits w v) = v := by
  simp [ofBits, toBits, Nat.mod_eq_of_lt h]

lemma toBits_ofBits {w : ℕ} (f : Fin w → Bool) : toBits w (ofBits f) = f := by
  have : (⟨ofBits f % 2 ^ w, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ w)) = bE w f :=
    Fin.ext (Nat.mod_eq_of_lt (ofBits_lt f))
  simp only [toBits, this, Equiv.symm_apply_apply]

/-- The bits are the binary digits. -/
lemma toBits_apply (w v : ℕ) (j : Fin w) : toBits w v j = decide (v % 2 ^ w / 2 ^ j.val % 2 = 1) := by
  have h := finFunctionFinEquiv_symm_apply_val (m := 2) (n := w)
    ⟨v % 2 ^ w, Nat.mod_lt _ (by positivity)⟩ j
  simp only [toBits, bE, Equiv.symm_trans_apply, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply,
    Equiv.symm_symm, Equiv.refl_symm, Equiv.coe_refl, comp_apply, id_eq] at h ⊢
  generalize (finFunctionFinEquiv.symm ⟨v % 2 ^ w, _⟩ j : Fin 2) = a at h
  fin_cases a <;> simp [finTwoEquiv] at h ⊢ <;> omega

end Bits

/-! ### The concrete code of nodes -/

section Layout

/-- Width of the binary layout: `e` (`|n|` bits), `q` (`n · |N|` bits), `π` (`n · |n|` bits). -/
def width (n N : ℕ) : ℕ := Nat.size n + (n * Nat.size N + n * Nat.size n)

/-- `{0,1}^(a+b) ≃ {0,1}^a × {0,1}^b`. -/
def appendE (a b : ℕ) : Word (a + b) ≃ Word a × Word b :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

/-- `{0,1}^(n·w) ≃ ({0,1}^w)^n`, row `i` at positions `i·w, …, i·w + w − 1`. -/
def gridE (n w : ℕ) : Word (n * w) ≃ (Fin n → Fin w → Bool) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

/-- The fields of a word. -/
abbrev Fields (n N : ℕ) :=
  Word (Nat.size n) × (Fin n → Fin (Nat.size N) → Bool) × (Fin n → Fin (Nat.size n) → Bool)

/-- The explicit layout `e ‖ q 0 ‖ … ‖ q (n−1) ‖ π 0 ‖ … ‖ π (n−1)`. -/
def layout (n N : ℕ) : Word (width n N) ≃ Fields n N :=
  (appendE _ _).trans (Equiv.prodCongr (Equiv.refl _)
    ((appendE _ _).trans (Equiv.prodCongr (gridE _ _) (gridE _ _))))

variable {n N : ℕ}

/-- The fields of a node. -/
def rawEnc (x : Node n) : Fields n N :=
  (toBits _ x.e, fun i => toBits _ (x.q i), fun i => toBits _ (x.π i).val)

/-- Parsing: the permutation field must be an injective map `Fin n → Fin n`, and the parsed
node must be valid. -/
noncomputable def rawDec (f : Fields n N) : Option (Node n) := by
  classical
  exact if h : ∀ i, ofBits (f.2.2 i) < n then
    if hi : Injective (fun i => (⟨ofBits (f.2.2 i), h i⟩ : Fin n)) then
      if Valid N (⟨ofBits f.1, fun i => ofBits (f.2.1 i),
          Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hi)⟩ : Node n) then
        some ⟨ofBits f.1, fun i => ofBits (f.2.1 i),
          Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hi)⟩
      else none
    else none
  else none

lemma _root_.Lemmata.PolyhedralPPAD.WeakEOL.Valid.q_le {x : Node n} (hx : Valid N x) (i : Fin n) : x.q i ≤ N := by
  by_cases h : i.val < x.e
  · exact (hx.q_lt i h).le
  · exact (hx.q_eq i (by omega)).le

lemma rawDec_rawEnc {x : Node n} (hx : Valid N x) : rawDec (N := N) (rawEnc x) = some x := by
  classical
  have he : ofBits (toBits (Nat.size n) x.e) = x.e :=
    ofBits_toBits (lt_of_le_of_lt hx.e_le (Nat.lt_size_self n))
  have hq : ∀ i, ofBits (toBits (Nat.size N) (x.q i)) = x.q i := fun i =>
    ofBits_toBits (lt_of_le_of_lt (hx.q_le i) (Nat.lt_size_self N))
  have hp : ∀ i : Fin n, ofBits (toBits (Nat.size n) (x.π i).val) = (x.π i).val := fun i =>
    ofBits_toBits ((x.π i).isLt.trans (Nat.lt_size_self n))
  have h1 : ∀ i : Fin n, ofBits (toBits (Nat.size n) (x.π i).val) < n := fun i => by
    rw [hp]; exact (x.π i).isLt
  have hf : (fun i => (⟨ofBits (toBits (Nat.size n) (x.π i).val), h1 i⟩ : Fin n)) = x.π :=
    funext fun i => Fin.ext (hp i)
  have h2 : Injective (fun i => (⟨ofBits (toBits (Nat.size n) (x.π i).val), h1 i⟩ : Fin n)) := by
    rw [hf]; exact x.π.injective
  have hnode : (⟨ofBits (toBits (Nat.size n) x.e), fun i => ofBits (toBits (Nat.size N) (x.q i)),
      Equiv.ofBijective _ (Finite.injective_iff_bijective.1 h2)⟩ : Node n) = x := by
    ext1
    · exact he
    · exact funext hq
    · exact Equiv.ext fun i => by simp [hf]
  unfold rawDec rawEnc
  simp only [h1, implies_true, ↓reduceDIte, h2, hnode, hx, ↓reduceIte]

lemma rawDec_sound {f : Fields n N} {x : Node n} (h : rawDec f = some x) :
    Valid N x ∧ rawEnc x = f := by
  classical
  unfold rawDec at h
  split_ifs at h with h1 h2 h3
  cases h
  refine ⟨h3, ?_⟩
  obtain ⟨fe, fq, fp⟩ := f
  simp only [rawEnc, Equiv.ofBijective_apply, toBits_ofBits]

/-- The unshifted code. -/
noncomputable def rawCode (n N : ℕ) : WordCode (Node n) (Valid N) (width n N) where
  enc x := (layout n N).symm (rawEnc x)
  dec b := rawDec (layout n N b)
  dec_enc x hx := by simpa using rawDec_rawEnc hx
  sound {b x} h := by
    obtain ⟨hv, he⟩ := rawDec_sound h
    exact ⟨hv, by rw [he, Equiv.symm_apply_apply]⟩

/-- **The code of nodes**: binary fields, xor-shifted so that `F₀` is the all-false word. -/
noncomputable def nodeCode (n N : ℕ) : WordCode (Node n) (Valid N) (width n N) :=
  (rawCode n N).shift ((rawCode n N).enc (F0 N))

theorem nodeCode_F0 : (nodeCode n N).enc (F0 N) = fun _ => false :=
  WordCode.shift_enc_self _ _

/-- No aliases: a word decodes to `x` only if `x` is valid and the word is `enc x`. -/
theorem nodeCode_dec_eq_some {b : Word (width n N)} {x : Node n} :
    (nodeCode n N).dec b = some x ↔ Valid N x ∧ (nodeCode n N).enc x = b :=
  ⟨(nodeCode n N).sound, fun ⟨hv, he⟩ => he ▸ (nodeCode n N).dec_enc x hv⟩

theorem width_le : width n N ≤ (n + 1) * (Nat.size N + n) := by
  have h : Nat.size n ≤ n := Nat.size_le.2 n.lt_two_pow_self
  unfold width
  nlinarith

theorem width_pos (hn : 0 < n) : 0 < width n N := by
  have := Nat.size_pos.2 hn
  unfold width; omega

theorem width_zero (hn : n = 0) : width n N = 0 := by subst hn; simp [width]

end Layout

/-! ### The End-of-Line instance with the concrete code; dimension zero -/

section Final

variable {n N : ℕ} {col : (Fin n → ℕ) → ℕ}

/-- The End-of-Line instance of `lem:weakfp` on `nodeCode`, from circuits computing the lifted
moves (`n ≥ 1`). -/
noncomputable def weakEOL (hc : Colouring n N col) (hN : 0 < N) (hn : 0 < n)
    (S P : BooleanCircuit (width n N)) (hS : S.eval = (nodeCode n N).lift (succ N col))
    (hP : P.eval = (nodeCode n N).lift (pred N col)) : EndOfLine :=
  eol hc hN hn (nodeCode n N) nodeCode_F0 (width_pos hn) S P hS hP

theorem weakEOL_solution (hc : Colouring n N col) (hN : 0 < N) (hn : 0 < n)
    (S P : BooleanCircuit (width n N)) (hS : S.eval = (nodeCode n N).lift (succ N col))
    (hP : P.eval = (nodeCode n N).lift (pred N col)) (b : Word (width n N))
    (hb : (weakEOL hc hN hn S P hS hP).IsSolution b) :
    ∃ x, (nodeCode n N).dec b = some x ∧ Valid N x ∧ (nodeCode n N).enc x = b ∧ x ≠ F0 N ∧
      x.e = n ∧ FC col x :=
  eol_solution hc hN hn _ _ _ S P hS hP b hb

/-- **Dimension zero**, outside End-of-Line: the width is `0` and `F₀` is itself the answer. -/
theorem answer_dim_zero (hc : Colouring n N col) (hn : n = 0) :
    width n N = 0 ∧ Valid N (F0 N : Node n) ∧ (F0 N : Node n).e = n ∧ FC col (F0 N : Node n) :=
  ⟨width_zero hn, valid_F0, (dim_zero hc hn valid_F0).2⟩

end Final

end WeakBits
end Lemmata.PolyhedralPPAD
