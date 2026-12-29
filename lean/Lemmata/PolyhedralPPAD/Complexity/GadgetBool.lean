module

public import Lemmata.PolyhedralPPAD.Complexity.GadgetMore

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Boolean combinators over gadgets

Expression-style builders: a one-bit gadget is a Boolean expression over its inputs, and these
combine them (`andB`, `orB`, `xorB`, `notB`, `iteB`), quantify over families (`allV`, `anyV`,
`parV`), assemble words and arbitrary output types (`wordV`, `famE`), extract bits (`bitW`), and
keep the inputs next to new outputs for sharing (`keep`). Each has an exact gate count.
-/

namespace Lemmata.PolyhedralPPAD
namespace Circ

variable {ι κ : Type}

section
variable {f₁ f₂ f₃ : (ι → Bool) → Unit → Bool}

/-- An input bit. -/
def inG (a : ι) : Gad ι Unit (fun x _ => x a) := wire (fun _ => a)

def andB (G₁ : Gad ι Unit f₁) (G₂ : Gad ι Unit f₂) : Gad ι Unit (fun x _ => f₁ x () && f₂ x ()) :=
  ((G₁.par G₂).seq (andG (.inl ()) (.inr ()))).cast (by funext x u; rfl)

def orB (G₁ : Gad ι Unit f₁) (G₂ : Gad ι Unit f₂) : Gad ι Unit (fun x _ => f₁ x () || f₂ x ()) :=
  ((G₁.par G₂).seq (orG (.inl ()) (.inr ()))).cast (by funext x u; rfl)

def xorB (G₁ : Gad ι Unit f₁) (G₂ : Gad ι Unit f₂) : Gad ι Unit (fun x _ => xor (f₁ x ()) (f₂ x ())) :=
  ((G₁.par G₂).seq (xorG (.inl ()) (.inr ()))).cast (by funext x u; rfl)

def notB (G₁ : Gad ι Unit f₁) : Gad ι Unit (fun x _ => !f₁ x ()) :=
  (G₁.seq (notG ())).cast (by funext x u; rfl)

/-- `if f₁ then f₂ else f₃`. -/
def iteB (G₁ : Gad ι Unit f₁) (G₂ : Gad ι Unit f₂) (G₃ : Gad ι Unit f₃) :
    Gad ι Unit (fun x _ => if f₁ x () then f₂ x () else f₃ x ()) :=
  ((G₁.par (G₂.par G₃)).seq (muxG (.inl ()) (.inr (.inl ())) (.inr (.inr ())))).cast
    (by funext x u; rfl)

@[simp] lemma size_inG (a : ι) : (inG a).size = 0 := rfl
@[simp] lemma size_andB (G₁ : Gad ι Unit f₁) (G₂ : Gad ι Unit f₂) :
    (andB G₁ G₂).size = G₁.size + G₂.size + 1 := rfl
@[simp] lemma size_orB (G₁ : Gad ι Unit f₁) (G₂ : Gad ι Unit f₂) :
    (orB G₁ G₂).size = G₁.size + G₂.size + 1 := rfl
@[simp] lemma size_xorB (G₁ : Gad ι Unit f₁) (G₂ : Gad ι Unit f₂) :
    (xorB G₁ G₂).size = G₁.size + G₂.size + 4 := rfl
@[simp] lemma size_notB (G₁ : Gad ι Unit f₁) : (notB G₁).size = G₁.size + 1 := rfl
@[simp] lemma size_iteB (G₁ : Gad ι Unit f₁) (G₂ : Gad ι Unit f₂) (G₃ : Gad ι Unit f₃) :
    (iteB G₁ G₂ G₃).size = G₁.size + (G₂.size + G₃.size) + 4 := rfl

end

section
variable {K : ℕ} {f : Fin K → (ι → Bool) → Unit → Bool}

/-- `∀ i, f i`. -/
def allV (K : ℕ) {f : Fin K → (ι → Bool) → Unit → Bool} (G : (i : Fin K) → Gad ι Unit (f i)) :
    Gad ι Unit (fun x _ => decide (∀ i, f i x () = true)) :=
  (((vec K G).map (fun i => (i, ()))).seq (allG K)).cast (by funext x u; rfl)

/-- `∃ i, f i`. -/
def anyV (K : ℕ) {f : Fin K → (ι → Bool) → Unit → Bool} (G : (i : Fin K) → Gad ι Unit (f i)) :
    Gad ι Unit (fun x _ => decide (∃ i, f i x () = true)) :=
  (((vec K G).map (fun i => (i, ()))).seq (anyG K)).cast (by funext x u; rfl)

/-- Parity of the family. -/
def parV (K : ℕ) {f : Fin K → (ι → Bool) → Unit → Bool} (G : (i : Fin K) → Gad ι Unit (f i)) :
    Gad ι Unit (fun x _ => parF (fun i => f i x ())) :=
  (((vec K G).map (fun i => (i, ()))).seq (parityG K)).cast (by funext x u; rfl)

/-- A word from bit gadgets. -/
def wordV (K : ℕ) {f : Fin K → (ι → Bool) → Unit → Bool} (G : (i : Fin K) → Gad ι Unit (f i)) :
    Gad ι (Fin K) (fun x i => f i x ()) :=
  ((vec K G).map (fun i => (i, ()))).cast (by funext x u; rfl)

lemma size_allV_le (G : (i : Fin K) → Gad ι Unit (f i)) :
    (allV K G).size ≤ ∑ i, (G i).size + K + 3 := by
  have := size_allG K
  simp only [allV, Gad.size_cast, Gad.size_seq, Gad.size_map, size_vec]; omega

lemma size_anyV_le (G : (i : Fin K) → Gad ι Unit (f i)) :
    (anyV K G).size ≤ ∑ i, (G i).size + K + 3 := by
  have := size_anyG K
  simp only [anyV, Gad.size_cast, Gad.size_seq, Gad.size_map, size_vec]; omega

lemma size_parV_le (G : (i : Fin K) → Gad ι Unit (f i)) :
    (parV K G).size ≤ ∑ i, (G i).size + 4 * K + 3 := by
  have := size_parityG_le K
  simp only [parV, Gad.size_cast, Gad.size_seq, Gad.size_map, size_vec]; omega

lemma size_wordV (G : (i : Fin K) → Gad ι Unit (f i)) : (wordV K G).size = ∑ i, (G i).size := by
  simp [wordV, size_vec]

end

/-- Outputs indexed by any type in bijection with `Fin K`. -/
def famE {K : ℕ} (e : κ ≃ Fin K) {f : κ → (ι → Bool) → Unit → Bool}
    (G : (z : κ) → Gad ι Unit (f z)) : Gad ι κ (fun x z => f z x ()) :=
  ((vec K (fun t => G (e.symm t))).map (fun z => (e z, ()))).cast (by
    funext x z
    simp)

lemma size_famE {K : ℕ} (e : κ ≃ Fin K) {f : κ → (ι → Bool) → Unit → Bool}
    (G : (z : κ) → Gad ι Unit (f z)) : (famE e G).size = ∑ t, (G (e.symm t)).size := by
  simp [famE, size_vec]

/-- Bit `t` of a word gadget. -/
def bitW {w : ℕ} {f : (ι → Bool) → Fin w → Bool} (G : Gad ι (Fin w) f) (t : Fin w) :
    Gad ι Unit (fun x _ => f x t) := (G.map (fun _ => t)).cast (by funext x u; rfl)

@[simp] lemma size_bitW {w : ℕ} {f : (ι → Bool) → Fin w → Bool} (G : Gad ι (Fin w) f)
    (t : Fin w) : (bitW G t).size = G.size := by simp [bitW]

/-- Keep the inputs alongside new outputs (sharing). -/
def keep {f : (ι → Bool) → κ → Bool} (G : Gad ι κ f) : Gad ι (ι ⊕ κ) (fun x => Sum.elim x (f x)) :=
  ((wire id).par G).cast (by funext x z; rfl)

@[simp] lemma size_keep {f : (ι → Bool) → κ → Bool} (G : Gad ι κ f) : (keep G).size = G.size := by
  simp [keep]

/-- A bit xor a constant: a wire or a negation. -/
def bitC (a : ι) : (c : Bool) → Gad ι Unit (fun x _ => xor (x a) c)
  | true => (notG a).cast (by funext x u; simp)
  | false => (inG a).cast (by funext x u; simp)

lemma size_bitC_le (a : ι) (c : Bool) : (bitC a c).size ≤ 1 := by
  cases c <;> simp [bitC]

end Circ
end Lemmata.PolyhedralPPAD
