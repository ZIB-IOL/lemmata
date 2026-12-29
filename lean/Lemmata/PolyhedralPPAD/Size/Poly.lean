module

public import Lemmata.PolyhedralPPAD.Graph.Transcript
public import Lemmata.PolyhedralPPAD.Lookup.Enc
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Polynomial bounds in the size of an End-of-Line instance

`sz E = n + |S| + |P|` (input length plus the two gate counts) is the size measure;
`sz_le_length` relates it to the length of the bit encoding `E.length`.

`PolyB f`: `∃ C ≥ 0, ∃ d, ∀ E, f E ≤ C · sz(E)^d`. It is closed under constants, sums,
products of nonnegative functions, powers and domination (`PolyB.add`, `.mul`, `.pow`,
`.mono`). `C` and `d` are existential *constants*, independent of `E`.

Graph sizes (`lem:graph`): `|Pos| = 5n + |S| + |P|`, `L = 2|Pos|`, `|Bits| ≤ 15 sz`, and every
predicate list has length at most `L` (`preds_len_le`).
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Size

open LG

/-- The size of an End-of-Line instance: the input length and the gate counts. -/
def sz (E : EndOfLine) : ℕ := E.n + E.S.gateCount + E.P.gateCount

lemma encodeNat_len (k : ℕ) : 1 ≤ (encodeNat k).length := by
  simp [encodeNat]; omega

lemma encodeList_len {α : Type*} (f : α → BitString) (hf : ∀ x, 1 ≤ (f x).length) :
    ∀ l : List α, l.length ≤ (encodeList f l).length := by
  intro l
  unfold encodeList
  rw [List.length_append, List.length_flatMap]
  have : l.length ≤ (l.map fun x => (f x).length).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; have := hf a; omega
  omega

lemma circuit_len {n : ℕ} (C : BooleanCircuit n) : n + C.gateCount ≤ C.encode.length := by
  unfold BooleanCircuit.encode
  have h1 := encodeList_len encodeNat encodeNat_len (List.range n)
  have h2 := encodeList_len (fun i : Fin C.gateCount => encodeNat (n + i.val) ++ (C.gate i).encode)
    (fun i => by rw [List.length_append]; have := encodeNat_len (n + i.val); omega)
    (List.finRange C.gateCount)
  simp only [List.length_range, List.length_finRange] at h1 h2
  simp only [List.length_append]
  omega

/-- **`sz` is at most the length of the bit encoding of `E`.** Hence every bound
`f(E) ≤ C · sz(E)^d` is also a bound `f(E) ≤ C · |E|^d` in the input length. -/
theorem sz_le_length (E : EndOfLine) : sz E ≤ E.length := by
  unfold sz EndOfLine.length EndOfLine.encode
  rw [List.length_append]
  have := circuit_len E.S; have := circuit_len E.P
  omega

lemma one_le_sz (E : EndOfLine) : 1 ≤ sz E := by have := E.n_pos; unfold sz; omega

lemma one_le_sz_real (E : EndOfLine) : (1 : ℝ) ≤ sz E := by exact_mod_cast one_le_sz E

/-- `f` is bounded by a polynomial in `sz`. -/
def PolyB (f : EndOfLine → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ E, f E ≤ C * (sz E : ℝ) ^ d

namespace PolyB

lemma pow_mono (E : EndOfLine) {d d' : ℕ} (h : d ≤ d') : (sz E : ℝ) ^ d ≤ (sz E : ℝ) ^ d' :=
  pow_le_pow_right₀ (one_le_sz_real E) h

lemma const (c : ℝ) : PolyB fun _ => c :=
  ⟨max c 0, le_max_right _ _, 0, fun _ => by simp⟩

lemma sz : PolyB fun E => (Size.sz E : ℝ) := ⟨1, zero_le_one, 1, fun _ => by simp⟩

lemma mono {f g : EndOfLine → ℝ} (hg : PolyB g) (h : ∀ E, f E ≤ g E) : PolyB f := by
  obtain ⟨C, hC, d, hd⟩ := hg
  exact ⟨C, hC, d, fun E => (h E).trans (hd E)⟩

lemma add {f g : EndOfLine → ℝ} (hf : PolyB f) (hg : PolyB g) : PolyB fun E => f E + g E := by
  obtain ⟨C, hC, d, hd⟩ := hf
  obtain ⟨C', hC', d', hd'⟩ := hg
  refine ⟨C + C', by positivity, d + d', fun E => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (pow_mono E (Nat.le_add_right d d')) hC
  have h2 := mul_le_mul_of_nonneg_left (pow_mono E (Nat.le_add_left d' d)) hC'
  have := hd E; have := hd' E
  nlinarith

lemma mul {f g : EndOfLine → ℝ} (hf : PolyB f) (hg : PolyB g) (hf0 : ∀ E, 0 ≤ f E)
    (hg0 : ∀ E, 0 ≤ g E) : PolyB fun E => f E * g E := by
  obtain ⟨C, hC, d, hd⟩ := hf
  obtain ⟨C', hC', d', hd'⟩ := hg
  refine ⟨C * C', by positivity, d + d', fun E => ?_⟩
  rw [pow_add]
  calc f E * g E ≤ (C * (Size.sz E : ℝ) ^ d) * (C' * (Size.sz E : ℝ) ^ d') :=
        mul_le_mul (hd E) (hd' E) (hg0 E) (by have := hd E; linarith [hf0 E])
    _ = _ := by ring

lemma smul {f : EndOfLine → ℝ} (hf : PolyB f) (c : ℝ) (hc : 0 ≤ c) (hf0 : ∀ E, 0 ≤ f E) :
    PolyB fun E => c * f E :=
  (const c).mul hf (fun _ => hc) hf0

lemma pow {f : EndOfLine → ℝ} (hf : PolyB f) (hf0 : ∀ E, 0 ≤ f E) (k : ℕ) :
    PolyB fun E => f E ^ k := by
  induction k with
  | zero => simpa using const 1
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul hf (fun E => pow_nonneg (hf0 E) _) hf0

/-- A polynomial bound in `sz` is a polynomial bound in the input length `|E|`. -/
theorem to_length {f : EndOfLine → ℝ} (hf : PolyB f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ E, f E ≤ C * (E.length : ℝ) ^ d := by
  obtain ⟨C, hC, d, hd⟩ := hf
  refine ⟨C, hC, d, fun E => (hd E).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast sz_le_length E) _

end PolyB

/-! ### Sizes of the local graph -/

variable (E : EndOfLine)

lemma card_TPos : Fintype.card (TPos E) = 5 * E.n + E.S.gateCount + E.P.gateCount := by
  simp only [TPos]
  rw [Fintype.card_sum, Fintype.card_sum]
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card (α := Fin (cc E.P)),
    Fintype.card_eq_nat_card (α := Fin (cc E.S))]; simp [cc]; ring

lemma graph_L : (graph E).L = 2 * (5 * E.n + E.S.gateCount + E.P.gateCount) := by
  show 2 * (fwd E).T = _
  rw [T_eq]; unfold cc; ring

lemma graph_L_le : (graph E).L ≤ 10 * sz E := by rw [graph_L]; unfold sz; omega

lemma card_bits_le : Fintype.card (Lookup.Bits (graph E)) ≤ 15 * sz E := by
  show Fintype.card (Fin ((graph E).L - 1) ⊕ TPos E) ≤ _
  rw [Fintype.card_sum, Fintype.card_fin, card_TPos, graph_L]
  unfold sz; omega

section Half

variable {n : ℕ} {Pos : Type} (H : Half n Pos)

lemma fillPreds_len (k : ℕ) : (H.fillPreds k).length = cc H.C1 + 2 * cc H.C2 := by
  simp [Half.fillPreds]; ring

lemma erasePreds_len (e : ℕ) : (H.erasePreds e).length = cc H.C1 + cc H.C2 + n := by
  simp [Half.erasePreds]; ring

lemma preds_len (k : ℕ) : (H.preds k).length ≤ 2 * H.T := by
  unfold Half.preds Half.T
  split_ifs
  · rw [fillPreds_len]; omega
  · rw [erasePreds_len]; omega

end Half

lemma preds_len_le (s : Fin (graph E).L) : ((graph E).preds s).length ≤ (graph E).L := by
  show (if s.val ≤ (fwd E).T then (fwd E).preds s.val
    else (fwd E).swap.preds (2 * (fwd E).T - s.val)).length ≤ 2 * (fwd E).T
  split_ifs
  · exact preds_len _ _
  · have := preds_len (fwd E).swap (2 * (fwd E).T - s.val)
    rwa [Half.swap_T] at this

end Lemmata.PolyhedralPPAD.Size
