module

public import Lemmata.PolyhedralPPAD.Complexity.GadgetRCMore
public import Lemmata.PolyhedralPPAD.Complexity.WeakCircE

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Relocatable codes of the door-circuit combinators

The generic combinators of `WeakCircB`, `WeakCircD`, `WeakCircE`: static choices `gIte`, `gDite`
(the code is `if c then R₁ else R₂`; it never depends on the proof of `c`), word multiplexers
`iteW`, `iteV`, `muxE`, comparisons `ltW`, `eqW`, `ltV`, `eqV`, input words `inV`.
-/

namespace Lemmata.PolyhedralPPAD
namespace Circ

open WeakBits

variable {ι κ : Type} {w : ℕ}

theorem rep_gIte (c : Prop) [Decidable c] {f₁ f₂ : (ι → Bool) → κ → Bool} {G₁ : Gad ι κ f₁}
    {G₂ : Gad ι κ f₂} {ei : ι → ℕ} {eo : κ → ℕ} {R₁ R₂ : RC} (h₁ : Rep G₁ ei eo R₁)
    (h₂ : Rep G₂ ei eo R₂) : Rep (gIte c G₁ G₂) ei eo (if c then R₁ else R₂) := by
  unfold gIte
  by_cases h : c
  · rw [dite_eq_left h, ite_eq_left h]; exact h₁.cast _
  · rw [dite_eq_right h, ite_eq_right h]; exact h₂.cast _

theorem rep_gDite (c : Prop) [Decidable c] {f₁ : c → (ι → Bool) → κ → Bool}
    {f₂ : (ι → Bool) → κ → Bool} {G₁ : (h : c) → Gad ι κ (f₁ h)} {G₂ : Gad ι κ f₂} {ei : ι → ℕ}
    {eo : κ → ℕ} {R₁ R₂ : RC} (h₁ : ∀ h : c, Rep (G₁ h) ei eo R₁) (h₂ : Rep G₂ ei eo R₂) :
    Rep (gDite c G₁ G₂) ei eo (if c then R₁ else R₂) := by
  unfold gDite
  by_cases h : c
  · rw [dite_eq_left h, ite_eq_left h]; exact (h₁ h).cast _
  · rw [dite_eq_right h, ite_eq_right h]; exact h₂.cast _

section Words
variable {fs : (ι → Bool) → Unit → Bool} {S : Gad ι Unit fs} {ei : ι → ℕ} {RS RA RB : RC}

/-- The code of `iteW S A B`. -/
def iteWR (w : ℕ) (RS RA RB : RC) : RC :=
  seqR (parR RS (parR RA RB))
    (famR fun t : Fin w => muxR 0 (RS.2.length + t.val) (RS.2.length + (RA.2.length + t.val)))

theorem rep_iteW {fa fb : (ι → Bool) → Fin w → Bool} {A : Gad ι (Fin w) fa} {B : Gad ι (Fin w) fb}
    (hS : Rep S ei (fun _ => 0) RS) (hA : Rep A ei Fin.val RA) (hB : Rep B ei Fin.val RB) :
    Rep (iteW S A B) ei Fin.val (iteWR w RS RA RB) := by
  unfold iteW; apply Rep.cast
  exact (hS.par (hA.par hB)).seq (rep_muxW _ _ _ _ _)

theorem rep_iteV {va vb : (ι → Bool) → ℕ} {A : Gad ι (Fin w) (fun x => toBits w (va x))}
    {B : Gad ι (Fin w) (fun x => toBits w (vb x))} (hS : Rep S ei (fun _ => 0) RS)
    (hA : Rep A ei Fin.val RA) (hB : Rep B ei Fin.val RB) :
    Rep (iteV S A B) ei Fin.val (iteWR w RS RA RB) := by
  unfold iteV; exact (rep_iteW hS hA hB).cast _

/-- The code of `ltW A B`. -/
def ltWR (w : ℕ) (RA RB : RC) : RC :=
  seqR (parR RA RB) (ltR w (List.ofFn fun t : Fin w => t.val)
    (List.ofFn fun t : Fin w => RA.2.length + t.val))

/-- The code of `eqW A B`. -/
def eqWR (w : ℕ) (RA RB : RC) : RC :=
  seqR (parR RA RB) (eqR w (List.ofFn fun t : Fin w => t.val)
    (List.ofFn fun t : Fin w => RA.2.length + t.val))

theorem rep_ltW {fa fb : (ι → Bool) → Fin w → Bool} {A : Gad ι (Fin w) fa} {B : Gad ι (Fin w) fb}
    (hA : Rep A ei Fin.val RA) (hB : Rep B ei Fin.val RB) :
    Rep (ltW A B) ei (fun _ => 0) (ltWR w RA RB) := by
  unfold ltW; apply Rep.cast
  exact (hA.par hB).seq (rep_ltG w _ _ _)

theorem rep_eqW {fa fb : (ι → Bool) → Fin w → Bool} {A : Gad ι (Fin w) fa} {B : Gad ι (Fin w) fb}
    (hA : Rep A ei Fin.val RA) (hB : Rep B ei Fin.val RB) :
    Rep (eqW A B) ei (fun _ => 0) (eqWR w RA RB) := by
  unfold eqW; apply Rep.cast
  exact (hA.par hB).seq (rep_eqG w _ _ _)

theorem rep_ltV {va vb : (ι → Bool) → ℕ} {A : Gad ι (Fin w) (fun x => toBits w (va x))}
    {B : Gad ι (Fin w) (fun x => toBits w (vb x))} (hA : Rep A ei Fin.val RA)
    (hB : Rep B ei Fin.val RB) : Rep (ltV A B) ei (fun _ => 0) (ltWR w RA RB) := by
  unfold ltV; exact (rep_ltW hA hB).cast _

theorem rep_eqV {va vb : (ι → Bool) → ℕ} {A : Gad ι (Fin w) (fun x => toBits w (va x))}
    {B : Gad ι (Fin w) (fun x => toBits w (vb x))} (hA : Rep A ei Fin.val RA)
    (hB : Rep B ei Fin.val RB) : Rep (eqV A B) ei (fun _ => 0) (eqWR w RA RB) := by
  unfold eqV; exact (rep_eqW hA hB).cast _

theorem rep_inV (a : Fin w → ι) (ei : ι → ℕ) :
    Rep (inV a) ei Fin.val (wireR (List.ofFn (ei ∘ a))) := by
  unfold inV
  exact (Rep.wire (eκ := Fin.val) fun t => by simp).cast _

/-- The code of `muxE e S A B`, outputs of `A`, `B` numbered `eA`, `eB`. -/
def muxER {K : ℕ} (e : κ ≃ Fin K) (eA eB : κ → ℕ) (RS RA : RC) : RC :=
  famR fun t : Fin K => muxR 0 (RS.2.length + eA (e.symm t)) (RS.2.length + (RA.2.length + eB (e.symm t)))

theorem rep_muxE {K : ℕ} (e : κ ≃ Fin K) {fa fb : (ι → Bool) → κ → Bool} {A : Gad ι κ fa}
    {B : Gad ι κ fb} {eA eB : κ → ℕ} (hS : Rep S ei (fun _ => 0) RS) (hA : Rep A ei eA RA)
    (hB : Rep B ei eB RB) :
    Rep (muxE e S A B) ei (fun z => (e z).val)
      (seqR (parR RS (parR RA RB)) (muxER e eA eB RS RA)) := by
  unfold muxE; apply Rep.cast
  exact (hS.par (hA.par hB)).seq (rep_famE e fun z => rep_muxG _ _ _ _)

end Words

/-! ### The unshift stage -/

open WeakCirc WeakEOL in
/-- **The unshift stage**: field bit `z` is output `posE n N z`; the code is a family of wires and
negations by the shift word `cW n N`. -/
theorem rep_unshG (n N : ℕ) :
    Rep (unshG n N) Fin.val (fun z => (posE n N z).val)
      (famR fun t : Fin (width n N) => bitCR t.val (cW n N t)) := by
  unfold unshG; apply Rep.cast
  exact (rep_famE (posE n N) fun z => rep_bitC _ _ _).congr rfl (by simp)

end Circ
end Lemmata.PolyhedralPPAD
