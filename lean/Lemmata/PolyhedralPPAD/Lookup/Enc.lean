module

public import Lemmata.PolyhedralPPAD.Coding.ModeWord
public import Lemmata.PolyhedralPPAD.Coding.Walsh
public import Lemmata.PolyhedralPPAD.Graph.Local
public import Lemmata.PolyhedralPPAD.Basic.Ranked

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The encoding of a local graph

Manuscript: Section 5.2 ("The encoding") and the definitions of Section 5.3.

An `Enc Γ` fixes, for a local graph `Γ`, a finite field `F` of characteristic two with
`|F| ≥ 8κ²`, `κ` interpolation points `lam`, an injective placement `info` of the label bits
into `Λ^κ`, and an orthogonal sign system `χ` on `F`.

* Label bits: the unary code of the stage (`L − 1` bits) and the data bits (`bitsOf`,
  injective).
* `arr x`: the array on `Λ^κ` carrying the bits at the information positions and `0` at the
  padding; `wd x = enc (arr x)`; `sgn x` its sign array on `m = |F^κ| · |V|` positions.
* `toCode H`: for a local graph with reciprocity the code words of the abstract graph satisfy
  `Field.Code` (`⟨c_v, c_w⟩_m ≤ 1/8`).
* `editS`, `editP`: the words added modulo two in a step (`succ_bits`, `pred_bits`), and
  `wd_xor`: the encoding is linear.
-/

open Finset Function

namespace Lemmata.PolyhedralPPAD.Lookup

open Coding LG

open Lemmata.PolyhedralPPAD (ndot dot)

instance instDecEqSites (F : Type) [DecidableEq F] : (n : ℕ) → DecidableEq (Sites F n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 => @instDecidableEqProd _ _ (instDecEqSites F n) _

/-- Label bits: the unary stage code and the data bits. -/
abbrev Bits (Γ : LocalGraph) : Type := Fin (Γ.L - 1) ⊕ Γ.Pos

/-- An encoding of the labels of `Γ`. -/
structure Enc (Γ : LocalGraph) where
  F : Type
  [fld : Field F]
  [fF : Fintype F]
  [dF : DecidableEq F]
  κ : ℕ
  lam : Fin κ → F
  V : Type
  [fV : Fintype V]
  [dV : DecidableEq V]
  χ : F → V → ℝ
  info : Bits Γ → Sites (Fin κ) κ
  char2 : (1 : F) + 1 = 0
  hκ : 0 < κ
  hq : 8 * (κ : ℝ) ^ 2 ≤ Fintype.card F
  lam_inj : Injective lam
  info_inj : Injective info
  orth : Orthogonal χ
  sign : ∀ a v, χ a v = 1 ∨ χ a v = -1
  hV : 0 < Fintype.card V
  /-- The numbering of the positions `Λ`-sites × `V` of the sign arrays. -/
  num : Fin (Fintype.card (Sites F κ × V)) ≃ Sites F κ × V
  /-- The numbering of the field elements. -/
  numF : Fin (Fintype.card F) ≃ F

attribute [instance] Enc.fld Enc.fF Enc.dF Enc.fV Enc.dV

/-- Ranks of sites, from ranks of the alphabet. -/
instance instRankedSites (F : Type) [Ranked F] : (n : ℕ) → Ranked (Sites F n)
  | 0 => inferInstanceAs (Ranked Unit)
  | n + 1 => letI := instRankedSites F n; inferInstanceAs (Ranked (Sites F n × F))

/-- The rank of a field element: its number. -/
instance Enc.instRankedF {Γ : LocalGraph} (𝔈 : Enc Γ) : Ranked 𝔈.F := Ranked.ofEquiv 𝔈.numF.symm

namespace Enc

variable {Γ : LocalGraph} (𝔈 : Enc Γ)

/-- Unary stage bit `j`: `1{s ≥ j + 1}`. -/
def stageBit (s : Fin Γ.L) (j : Fin (Γ.L - 1)) : Bool := decide (j.val + 1 ≤ s.val)

/-- The bits of a label. -/
def bitsOf (v : Γ.Label) : Bits Γ → Bool
  | Sum.inl j => stageBit v.1 j
  | Sum.inr p => v.2 p

/-- A bit as a field element. -/
def bitF (b : Bool) : 𝔈.F := if b then 1 else 0

/-- The array on `Λ^κ` of a bit vector. -/
def arr (x : Bits Γ → Bool) : Sites (Fin 𝔈.κ) 𝔈.κ → 𝔈.F :=
  fun z => ∑ b, if 𝔈.info b = z then 𝔈.bitF (x b) else 0

/-- The tensor code word of a bit vector. -/
noncomputable def wd (x : Bits Γ → Bool) : Sites 𝔈.F 𝔈.κ → 𝔈.F := enc 𝔈.lam 𝔈.κ (𝔈.arr x)

/-- Positions of the sign arrays. -/
abbrev K : Type := Sites 𝔈.F 𝔈.κ × 𝔈.V

/-- The array length. -/
noncomputable def m : ℕ := Fintype.card 𝔈.K

/-- Indexing of the positions: the numbering `num` carried by the encoding. -/
def eK : Fin 𝔈.m ≃ 𝔈.K := 𝔈.num

/-- The sign array of a bit vector. -/
noncomputable def sgn (x : Bits Γ → Bool) : Fin 𝔈.m → ℝ :=
  fun i => Wword 𝔈.χ (𝔈.wd x) (𝔈.eK i)

lemma hκq : 𝔈.κ ≤ Fintype.card 𝔈.F + 1 := by
  have h := 𝔈.hq
  have hk : (1 : ℝ) ≤ 𝔈.κ := by exact_mod_cast 𝔈.hκ
  have h2 : (𝔈.κ : ℝ) ≤ Fintype.card 𝔈.F + 1 := by nlinarith
  exact_mod_cast h2

lemma arr_at (x : Bits Γ → Bool) (b : Bits Γ) : 𝔈.arr x (𝔈.info b) = 𝔈.bitF (x b) := by
  unfold arr
  rw [sum_eq_single b]
  · simp
  · intro b' _ hb'; rw [if_neg (fun h => hb' (𝔈.info_inj h))]
  · simp

lemma arr_pad (x : Bits Γ → Bool) (z : Sites (Fin 𝔈.κ) 𝔈.κ) (hz : ∀ b, 𝔈.info b ≠ z) :
    𝔈.arr x z = 0 := by
  unfold arr; exact sum_eq_zero fun b _ => if_neg (hz b)

lemma bitF_xor (a b : Bool) : 𝔈.bitF (xor a b) = 𝔈.bitF a + 𝔈.bitF b := by
  cases a <;> cases b <;> simp [bitF, 𝔈.char2]

lemma bitF_inj {a b : Bool} (h : 𝔈.bitF a = 𝔈.bitF b) : a = b := by
  cases a <;> cases b <;> simp_all [bitF]

lemma arr_xor (x y : Bits Γ → Bool) : 𝔈.arr (fun b => xor (x b) (y b)) = 𝔈.arr x + 𝔈.arr y := by
  funext z; unfold arr
  simp only [Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  split_ifs <;> simp [bitF_xor]

lemma enc_add (n : ℕ) (a b : Sites (Fin 𝔈.κ) n → 𝔈.F) :
    enc 𝔈.lam n (a + b) = enc 𝔈.lam n a + enc 𝔈.lam n b := by
  have := enc_sub (lam := 𝔈.lam) n (a + b) b
  rw [add_sub_cancel_right] at this
  rw [this]; abel

/-- The encoding is linear over `F₂`. -/
lemma wd_xor (x y : Bits Γ → Bool) : 𝔈.wd (fun b => xor (x b) (y b)) = 𝔈.wd x + 𝔈.wd y := by
  unfold wd; rw [arr_xor, enc_add]

lemma wd_mem (x : Bits Γ → Bool) : 𝔈.wd x ∈ TC 𝔈.κ 𝔈.κ := enc_mem 𝔈.lam_inj 𝔈.hκ _ _

lemma wd_emb (x : Bits Γ → Bool) (z : Sites (Fin 𝔈.κ) 𝔈.κ) :
    𝔈.wd x (emb 𝔈.lam 𝔈.κ z) = 𝔈.arr x z := enc_emb 𝔈.lam_inj _ _ _

lemma arr_inj : Injective 𝔈.arr := by
  intro x y h
  funext b
  have := congrFun h (𝔈.info b)
  rw [arr_at, arr_at] at this
  exact 𝔈.bitF_inj this

lemma stageBit_inj : Injective (stageBit (Γ := Γ)) := by
  intro s s' h
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have hj : s.val < Γ.L - 1 := by have := s'.isLt; omega
    have := congrFun h ⟨s.val, hj⟩
    simp [stageBit] at this; omega
  · have hj : s'.val < Γ.L - 1 := by have := s.isLt; omega
    have := congrFun h ⟨s'.val, hj⟩
    simp [stageBit] at this; omega

lemma bitsOf_inj : Injective (bitsOf (Γ := Γ)) := by
  intro v w h
  obtain ⟨s, d⟩ := v; obtain ⟨s', d'⟩ := w
  have hs : s = s' := stageBit_inj (funext fun j => congrFun h (Sum.inl j))
  have hd : d = d' := funext fun p => congrFun h (Sum.inr p)
  rw [hs, hd]

lemma m_pos : 0 < 𝔈.m := by
  unfold m
  have : Nonempty 𝔈.V := Fintype.card_pos_iff.1 𝔈.hV
  have : Nonempty (Sites 𝔈.F 𝔈.κ) := instNonemptySites _ _
  exact Fintype.card_pos

/-- `ndot` of sign arrays is the normalized pairing on `K`. -/
lemma ndot_sgn (f g : 𝔈.K → ℝ) :
    ndot (fun i => f (𝔈.eK i)) (fun i => g (𝔈.eK i)) = mdot f g := by
  unfold ndot dot mdot
  rw [Fintype.card_fin]
  have : ∑ i : Fin 𝔈.m, f (𝔈.eK i) * g (𝔈.eK i) = ∑ k : 𝔈.K, f k * g k :=
    Equiv.sum_comp 𝔈.eK (fun k => f k * g k)
  rw [this, show (𝔈.m : ℝ) = Fintype.card (Sites 𝔈.F 𝔈.κ) * Fintype.card 𝔈.V by
    unfold m; rw [Fintype.card_prod]; push_cast; ring]

lemma Delta_ge : (7 : ℝ) / 8 ≤ (1 - ((𝔈.κ : ℝ) - 1) / Fintype.card 𝔈.F) ^ 𝔈.κ :=
  rs_tensor_bound 𝔈.hq 𝔈.hκ

/-- Distinct bit vectors have sign arrays with correlation at most `1/8`. -/
lemma sgn_corr {x y : Bits Γ → Bool} (hxy : x ≠ y) : ndot (𝔈.sgn x) (𝔈.sgn y) ≤ 1 / 8 := by
  have h1 := 𝔈.ndot_sgn (Wword 𝔈.χ (𝔈.wd x)) (Wword 𝔈.χ (𝔈.wd y))
  unfold sgn
  rw [h1, walsh_agree 𝔈.χ 𝔈.orth 𝔈.hV]
  have h2 := enc_agree 𝔈.lam_inj 𝔈.hκ 𝔈.hκq 𝔈.κ (fun h => hxy (𝔈.arr_inj h))
  have hu : unif 𝔈.F 𝔈.κ = fun _ => 1 / (Fintype.card (Sites 𝔈.F 𝔈.κ) : ℝ) :=
    funext (unif_eq _)
  rw [hu] at h2
  have := 𝔈.Delta_ge
  unfold wd
  linarith

lemma sgn_sign (x : Bits Γ → Bool) (i : Fin 𝔈.m) : 𝔈.sgn x i = 1 ∨ 𝔈.sgn x i = -1 := 𝔈.sign _ _

/-- The code of the abstract graph of a local graph with reciprocity. -/
noncomputable def toCode {vs : Γ.Label} (H : Γ.Recip vs) : Field.Code (LocalGraph.toGraph H) 𝔈.m where
  c v := 𝔈.sgn (bitsOf v.1)
  sign v i := 𝔈.sgn_sign _ i
  corr v w hvw := 𝔈.sgn_corr fun h => hvw (Subtype.ext (bitsOf_inj h))
  pos := 𝔈.m_pos

/-! ### Edits -/

/-- The word added in a step forward at stage `s` with addressed values `ρ`. -/
def editS (s : Fin Γ.L) (ρ : Fin 3 → Bool) : Bits Γ → Bool
  | Sum.inl j => xor (stageBit (s + 1) j) (stageBit s j)
  | Sum.inr p => decide (p = (Γ.rs s).pos) && (Γ.rs s).val ρ

/-- The word added in a step back at stage `s` with addressed values `ρ`. -/
def editP (s : Fin Γ.L) (ρ : Fin 3 → Bool) : Bits Γ → Bool
  | Sum.inl j => xor (stageBit (s - 1) j) (stageBit s j)
  | Sum.inr p => decide (p = (Γ.rp s).pos) && (Γ.rp s).val ρ

lemma succ_bits {v w : Γ.Label} (h : Γ.succ v = some w) :
    bitsOf w = fun b => xor (bitsOf v b) (editS v.1 (v.2 ∘ (Γ.rs v.1).a) b) := by
  obtain ⟨s, d⟩ := v
  unfold LocalGraph.succ Rule.apply at h
  split_ifs at h with hex
  swap; · simp at h
  simp only [Option.map_some, Option.some.injEq] at h
  subst h
  funext b
  rcases b with j | p
  · simp only [bitsOf, editS]; cases stageBit (s + 1) j <;> cases stageBit s j <;> rfl
  · simp only [bitsOf, editS, update_apply]
    by_cases hp : p = (Γ.rs s).pos
    · subst hp; simp
    · simp [hp]

lemma pred_bits {v w : Γ.Label} (h : Γ.pred v = some w) :
    bitsOf w = fun b => xor (bitsOf v b) (editP v.1 (v.2 ∘ (Γ.rp v.1).a) b) := by
  obtain ⟨s, d⟩ := v
  unfold LocalGraph.pred Rule.apply at h
  split_ifs at h with hex
  swap; · simp at h
  simp only [Option.map_some, Option.some.injEq] at h
  subst h
  funext b
  rcases b with j | p
  · simp only [bitsOf, editP]; cases stageBit (s - 1) j <;> cases stageBit s j <;> rfl
  · simp only [bitsOf, editP, update_apply]
    by_cases hp : p = (Γ.rp s).pos
    · subst hp; simp
    · simp [hp]

lemma succ_isSome (v : Γ.Label) :
    (Γ.succ v).isSome = (Γ.rs v.1).ex (v.2 ∘ (Γ.rs v.1).a) := by
  unfold LocalGraph.succ Rule.apply
  split_ifs with h <;> simp [h]

lemma pred_isSome (v : Γ.Label) :
    (Γ.pred v).isSome = (Γ.rp v.1).ex (v.2 ∘ (Γ.rp v.1).a) := by
  unfold LocalGraph.pred Rule.apply
  split_ifs with h <;> simp [h]

end Enc

end Lemmata.PolyhedralPPAD.Lookup
