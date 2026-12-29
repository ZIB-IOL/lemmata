module

public import Lemmata.PolyhedralPPAD.Complexity.GadgetRCNum
public import Lemmata.PolyhedralPPAD.Complexity.GadgetBool

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Relocatable codes of the Boolean gadget combinators

Single-output gadgets are numbered `fun _ => 0`.

* `muxR`, `andBR`, `orBR`, `xorBR`, `notBR`, `iteBR`: `rep_muxG`, `rep_inG`, `rep_andB`, `rep_orB`,
  `rep_xorB`, `rep_notB`, `rep_iteB`, `rep_bitC`, `rep_bitW`, `rep_keep`; the builders are `Poly`
  in their argument codes.
* `foldR op base k`: the common recursion of `allG`, `anyG`, `parityG` (`rep_allG`, `rep_anyG`,
  `rep_parityG`), `Poly` in unary `k` (`poly_foldR`).
* Families: `rep_allV`, `rep_anyV`, `rep_parV`, `rep_wordV`, `rep_famE`, from the member codes
  side by side (`parL`, each trimmed to one output by `trim1`).
-/

namespace Lemmata.PolyhedralPPAD
namespace Circ

open Superstring.BitCode Superstring.BitCode.Poly

variable {ι κ : Type}

theorem poly_trim1 : Poly trim1 := by
  unfold trim1
  exact fst.pair (cons.comp (((poly_getD ref0).comp (snd.pair (const 0))).pair (const [])))

@[fun_prop] theorem poly_trim1Fn {α : Type} [Coded α] {f : α → RC} (hf : Poly f) :
    Poly (fun a => trim1 (f a)) := poly_trim1.comp hf

/-! ### Multiplexer and Boolean combinators -/

/-- The code of `muxG s a b`: `(s ∧ a) ∨ (¬s ∧ b)`. -/
def muxR (s a b : ℕ) : RC :=
  seqR (parR (gateR 0 s a) (seqR (parR (gateR 2 s s) (wireR [b])) (gateR 0 0 1))) (gateR 1 0 1)

theorem rep_muxG (s a b : ι) (ei : ι → ℕ) :
    Rep (muxG s a b) ei (fun _ => 0) (muxR (ei s) (ei a) (ei b)) := by
  unfold muxG
  apply Rep.cast
  exact ((rep_andG s a ei).par (((rep_notG s ei).par
    (Rep.wire (eκ := fun _ : Unit => 0) (r := fun _ : Unit => b) (m := [ei b]) (fun _ => rfl))).seq
      (rep_andG (Sum.inl ()) (Sum.inr ()) _))).seq (rep_orG (Sum.inl ()) (Sum.inr ()) _)

theorem rep_inG (a : ι) (ei : ι → ℕ) : Rep (inG a) ei (fun _ => 0) (wireR [ei a]) :=
  Rep.wire (fun _ => rfl)

section
variable {f₁ f₂ f₃ : (ι → Bool) → Unit → Bool} {G₁ : Gad ι Unit f₁} {G₂ : Gad ι Unit f₂}
  {G₃ : Gad ι Unit f₃} {ei : ι → ℕ} {R₁ R₂ R₃ : RC}

def andBR (R₁ R₂ : RC) : RC := seqR (parR R₁ R₂) (gateR 0 0 R₁.2.length)
def orBR (R₁ R₂ : RC) : RC := seqR (parR R₁ R₂) (gateR 1 0 R₁.2.length)
def xorBR (R₁ R₂ : RC) : RC := seqR (parR R₁ R₂) (xorR 0 R₁.2.length)
def notBR (R₁ : RC) : RC := seqR R₁ (gateR 2 0 0)
def iteBR (R₁ R₂ R₃ : RC) : RC :=
  seqR (parR R₁ (parR R₂ R₃)) (muxR 0 R₁.2.length (R₁.2.length + R₂.2.length))

theorem rep_andB (h₁ : Rep G₁ ei (fun _ => 0) R₁) (h₂ : Rep G₂ ei (fun _ => 0) R₂) :
    Rep (andB G₁ G₂) ei (fun _ => 0) (andBR R₁ R₂) := by
  unfold andB; apply Rep.cast; exact (h₁.par h₂).seq (rep_andG _ _ _)

theorem rep_orB (h₁ : Rep G₁ ei (fun _ => 0) R₁) (h₂ : Rep G₂ ei (fun _ => 0) R₂) :
    Rep (orB G₁ G₂) ei (fun _ => 0) (orBR R₁ R₂) := by
  unfold orB; apply Rep.cast; exact (h₁.par h₂).seq (rep_orG _ _ _)

theorem rep_xorB (h₁ : Rep G₁ ei (fun _ => 0) R₁) (h₂ : Rep G₂ ei (fun _ => 0) R₂) :
    Rep (xorB G₁ G₂) ei (fun _ => 0) (xorBR R₁ R₂) := by
  unfold xorB; apply Rep.cast; exact (h₁.par h₂).seq (rep_xorG _ _ _)

theorem rep_notB (h₁ : Rep G₁ ei (fun _ => 0) R₁) : Rep (notB G₁) ei (fun _ => 0) (notBR R₁) := by
  unfold notB; apply Rep.cast; exact h₁.seq (rep_notG _ _)

theorem rep_iteB (h₁ : Rep G₁ ei (fun _ => 0) R₁) (h₂ : Rep G₂ ei (fun _ => 0) R₂)
    (h₃ : Rep G₃ ei (fun _ => 0) R₃) : Rep (iteB G₁ G₂ G₃) ei (fun _ => 0) (iteBR R₁ R₂ R₃) := by
  unfold iteB; apply Rep.cast; exact (h₁.par (h₂.par h₃)).seq (rep_muxG _ _ _ _)

end

/-- The code of `bitC a c`. -/
def bitCR (a : ℕ) (c : Bool) : RC := if c then gateR 2 a a else wireR [a]

theorem rep_bitC (a : ι) (c : Bool) (ei : ι → ℕ) : Rep (bitC a c) ei (fun _ => 0) (bitCR (ei a) c) := by
  cases c
  · exact (rep_inG a ei).cast (by funext x u; simp)
  · exact (rep_notG a ei).cast (by funext x u; simp)

theorem rep_bitW {w : ℕ} {f : (ι → Bool) → Fin w → Bool} {G : Gad ι (Fin w) f} {ei : ι → ℕ}
    {R : RC} (h : Rep G ei Fin.val R) (t : Fin w) :
    Rep (bitW G t) ei (fun _ => 0) (seqR R (wireR [t.val])) := by
  unfold bitW; apply Rep.cast; exact h.map (fun _ => rfl)

theorem rep_keep {f : (ι → Bool) → κ → Bool} {G : Gad ι κ f} {ei : ι → ℕ} {eκ : κ → ℕ} {R : RC}
    (h : Rep G ei eκ R) (M : ℕ) (hM : ∀ i, ei i < M) :
    Rep (keep G) ei (Sum.elim ei (fun j => M + eκ j)) (parR (wireR (List.range M)) R) := by
  unfold keep; apply Rep.cast
  have hw : Rep (wire (id : ι → ι)) ei ei (wireR (List.range M)) :=
    Rep.wire fun j => by simp [hM j]
  exact (hw.par h).congr (by simp [wireR]) rfl

/-! ### Costs of the builders -/

theorem poly_muxR : Poly (fun p : ℕ × ℕ × ℕ => muxR p.1 p.2.1 p.2.2) := by
  unfold muxR
  have hg : ∀ t : ℕ, Poly (fun q : ℕ × ℕ => gateR t q.1 q.2) := fun t =>
    poly_gateR.comp ((const t).pair Poly.id)
  have h1 := (hg 0).comp (fst.pair (fst.comp snd) : Poly (fun p : ℕ × ℕ × ℕ => (p.1, p.2.1)))
  have h2 := (hg 2).comp (fst.pair fst : Poly (fun p : ℕ × ℕ × ℕ => (p.1, p.1)))
  have h3 := poly_wireR.comp (cons.comp ((snd.comp snd).pair (const [])) :
    Poly (fun p : ℕ × ℕ × ℕ => [p.2.2]))
  fun_prop

theorem poly_andBR : Poly (fun p : RC × RC => andBR p.1 p.2) := by
  unfold andBR
  have := poly_gateR.comp ((const 0).pair ((const 0).pair (Poly.length.comp (snd.comp fst))) :
    Poly (fun p : RC × RC => (0, 0, p.1.2.length)))
  fun_prop

theorem poly_orBR : Poly (fun p : RC × RC => orBR p.1 p.2) := by
  unfold orBR
  have := poly_gateR.comp ((const 1).pair ((const 0).pair (Poly.length.comp (snd.comp fst))) :
    Poly (fun p : RC × RC => (1, 0, p.1.2.length)))
  fun_prop

/-! ### `allG`, `anyG`, `parityG` -/

/-- The recursion `G (k + 1) = op (x 0, G k (x ∘ succ))` on codes. -/
def foldR (op base : RC) : ℕ → RC
  | 0 => base
  | k + 1 => seqR (parR (wireR [0]) (seqR (wireR ((List.range k).map (· + 1))) (foldR op base k))) op

theorem rep_allG : ∀ k, Rep (allG k) Fin.val (fun _ => 0) (foldR (gateR 0 0 1) (constR true) k)
  | 0 => by unfold allG; exact (rep_constG true _).cast _
  | k + 1 => by
    rw [allG]; apply Rep.cast
    exact ((Rep.wire (eκ := fun _ : Unit => 0) (r := fun _ : Unit => (0 : Fin (k + 1))) (m := [0])
      (fun _ => rfl)).par ((rep_allG k).pre (m := (List.range k).map (· + 1))
        (fun i => by simp))).seq (rep_andG _ _ _)

theorem rep_anyG : ∀ k, Rep (anyG k) Fin.val (fun _ => 0) (foldR (gateR 1 0 1) (constR false) k)
  | 0 => by unfold anyG; exact (rep_constG false _).cast _
  | k + 1 => by
    rw [anyG]; apply Rep.cast
    exact ((Rep.wire (eκ := fun _ : Unit => 0) (r := fun _ : Unit => (0 : Fin (k + 1))) (m := [0])
      (fun _ => rfl)).par ((rep_anyG k).pre (m := (List.range k).map (· + 1))
        (fun i => by simp))).seq (rep_orG _ _ _)

theorem rep_parityG : ∀ k, Rep (parityG k) Fin.val (fun _ => 0) (foldR (xorR 0 1) (constR false) k)
  | 0 => by unfold parityG; exact (rep_constG false _).cast _
  | k + 1 => by
    rw [parityG]; apply Rep.cast
    exact ((Rep.wire (eκ := fun _ : Unit => 0) (r := fun _ : Unit => (0 : Fin (k + 1))) (m := [0])
      (fun _ => rfl)).par ((rep_parityG k).pre (m := (List.range k).map (· + 1))
        (fun i => by simp))).seq (rep_xorG _ _ _)

lemma length_foldR_1 (op base : RC) : ∀ k, (foldR op base k).1.length = base.1.length + k * op.1.length
  | 0 => by simp [foldR]
  | k + 1 => by simp [foldR, length_foldR_1 op base k, wireR]; ring

lemma length_foldR_2 (op base : RC) : ∀ k, (foldR op base k).2.length ≤ base.2.length + op.2.length
  | 0 => by simp [foldR]
  | k + 1 => by simp [foldR]

/-- **The fold codes are `Poly`** in unary `k`, for fixed bounded `op` and `base`. -/
theorem poly_foldR {op base : RC} {Bo Bb : ℕ} (ho : RCB Bo op) (hb : RCB Bb base) :
    Poly (foldR op base) := by
  set c := Bo + Bb + base.1.length + op.1.length + base.2.length + op.2.length + 1 with hc
  have hB : ∀ j, RCB (c * (j + 1)) (foldR op base j) := by
    intro j
    induction j with
    | zero => exact hb.mono (by simp; omega)
    | succ k ih =>
      have hm : RCB k (wireR ((List.range k).map (· + 1))) :=
        RCB.wireR fun x hx => by simp only [List.mem_map, List.mem_range] at hx; omega
      have h0 : RCB 0 (wireR [0]) := RCB.wireR fun x hx => by simp at hx; omega
      refine ((h0.parR (hm.seqR ih)).seqR ho).mono ?_
      simp only [length_parR_1, length_seqR_1, wireR, List.length_nil, length_foldR_1]
      have : c * (k + 1) ≤ c * (k + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
      have : k ≤ c * (k + 1 + 1) := by nlinarith
      have : base.1.length + k * op.1.length + Bo ≤ c * (k + 1 + 1) := by nlinarith
      omega
  refine poly_of_iterRC (s := fun p => seqR (parR (wireR [0])
    (seqR (wireR ((List.range p.1).map (· + 1))) p.2)) op) ?_ (fun _ => rfl) c hB fun j => ?_
  · have := (poly_rangeMap 1).comp (fst (α := ℕ) (β := RC))
    fun_prop
  · rw [length_foldR_1]
    have := length_foldR_2 op base j
    have : j * op.1.length ≤ j * c := Nat.mul_le_mul_left _ (by omega)
    nlinarith

lemma RCB_constR (b : Bool) : RCB 2 (constR b) := by
  cases b <;> (unfold RCB gateB refB; decide)

lemma RCB_gate01 (t : ℕ) (ht : t ≤ 2) : RCB 1 (gateR t 0 1) := RCB.gateR ht (by omega) le_rfl

lemma RCB_xorR01 : RCB 4 (xorR 0 1) := by unfold RCB gateB refB; decide

theorem poly_allR : Poly (foldR (gateR 0 0 1) (constR true)) :=
  poly_foldR (RCB_gate01 0 (by omega)) (RCB_constR true)
theorem poly_anyR : Poly (foldR (gateR 1 0 1) (constR false)) :=
  poly_foldR (RCB_gate01 1 (by omega)) (RCB_constR false)
theorem poly_parityR : Poly (foldR (xorR 0 1) (constR false)) :=
  poly_foldR RCB_xorR01 (RCB_constR false)

/-! ### Families of single-output gadgets -/

section Families
variable {K : ℕ} {f : Fin K → (ι → Bool) → Unit → Bool} {G : (i : Fin K) → Gad ι Unit (f i)}
  {ei : ι → ℕ} {R : Fin K → RC}

/-- The member codes side by side, one output each. -/
def famR (R : Fin K → RC) : RC := parL (List.ofFn fun i => trim1 (R i))

theorem rep_vec1 (h : ∀ i, Rep (G i) ei (fun _ => 0) (R i)) :
    Rep ((vec K G).map (fun i => (i, ()))) ei Fin.val (famR R) :=
  ((Rep.vec 1 K G (fun i => trim1 (R i)) (fun i => (h i).trim1) (fun _ => rfl)).mapI _).congr
    (by funext i; simp) rfl

theorem rep_wordV (h : ∀ i, Rep (G i) ei (fun _ => 0) (R i)) :
    Rep (wordV K G) ei Fin.val (famR R) := by
  unfold wordV; exact (rep_vec1 h).cast _

theorem rep_allV (h : ∀ i, Rep (G i) ei (fun _ => 0) (R i)) :
    Rep (allV K G) ei (fun _ => 0) (seqR (famR R) (foldR (gateR 0 0 1) (constR true) K)) := by
  unfold allV; exact ((rep_vec1 h).seq (rep_allG K)).cast _

theorem rep_anyV (h : ∀ i, Rep (G i) ei (fun _ => 0) (R i)) :
    Rep (anyV K G) ei (fun _ => 0) (seqR (famR R) (foldR (gateR 1 0 1) (constR false) K)) := by
  unfold anyV; exact ((rep_vec1 h).seq (rep_anyG K)).cast _

theorem rep_parV (h : ∀ i, Rep (G i) ei (fun _ => 0) (R i)) :
    Rep (parV K G) ei (fun _ => 0) (seqR (famR R) (foldR (xorR 0 1) (constR false) K)) := by
  unfold parV; exact ((rep_vec1 h).seq (rep_parityG K)).cast _

end Families

theorem rep_famE {K : ℕ} (e : κ ≃ Fin K) {f : κ → (ι → Bool) → Unit → Bool}
    {G : (z : κ) → Gad ι Unit (f z)} {ei : ι → ℕ} {R : κ → RC}
    (h : ∀ z, Rep (G z) ei (fun _ => 0) (R z)) :
    Rep (famE e G) ei (fun z => (e z).val) (famR (fun t => R (e.symm t))) := by
  unfold famE; apply Rep.cast
  exact ((Rep.vec 1 K _ (fun t => trim1 (R (e.symm t))) (fun t => (h _).trim1)
    (fun _ => rfl)).mapI _).congr (by funext z; simp) rfl

/-- Families given by a `Poly` member generator are `Poly`. -/
theorem poly_famR {α : Type} [Coded α] {g : α × ℕ → RC} (hg : Poly g) {K : α → ℕ} (hK : Poly K) :
    Poly (fun a => famR (fun i : Fin (K a) => g (a, i.val))) := by
  have e : ∀ a, famR (fun i : Fin (K a) => g (a, i.val)) =
      parL ((List.range (K a)).map fun i => trim1 (g (a, i))) := by
    intro a
    rw [famR, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  simp only [e]
  exact poly_parLFn (mapFn (f := fun q : α × ℕ => trim1 (g q)) (by fun_prop) (Poly.range.comp hK))

end Circ
end Lemmata.PolyhedralPPAD
