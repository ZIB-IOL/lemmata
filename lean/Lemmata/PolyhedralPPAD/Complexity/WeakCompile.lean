module

public import Lemmata.PolyhedralPPAD.Complexity.WeakMachine
public import Lemmata.PolyhedralPPAD.Complexity.WeakCircPF

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# From a polynomial bit-stack evaluator to a uniform family of Boolean circuits

The program is fixed. The generator takes arbitrary hardwired instance data,
an ordered list of input pins and a requested output length. In particular
the polynomial clock is computed before any vertex bits are known.
-/

noncomputable section

namespace Lemmata.PolyhedralPPAD.WeakCompiler

open Superstring.BitCode Superstring.BitCode.Poly Circ

variable {ι α : Type} [Coded α]

theorem Input.cons {ei : ι → ℕ} {rs d} (h : Input ei rs d)
    {r : RC} {f : (ι → Bool) → Bool}
    (hr : HasCode ei (fun _ : Unit => 0) r (fun x _ => f x)) :
    Input ei (r :: rs) (fun x => f x :: d x) where
  len x := by simp [h.len]
  get t := by cases t with
    | zero => exact hr
    | succ t => exact h.get t

def pinsR (ks : List ℕ) :=
  (ks.flatMap fun i => [constR false, wireR [i]]) ++ [constR true]

def template (a : α) (ks : List ℕ) := (bits a).map constR ++ pinsR ks

theorem poly_template : Poly (fun q : α × List ℕ => template q.1 q.2) := by
  have hp := Superstring.BitCode.Poly.map
    (f := fun i : ℕ => [constR false, wireR [i]]) (by fun_prop)
  unfold template pinsR
  simp only [List.flatMap_def]
  exact Poly.append.comp (((Superstring.BitCode.Poly.map (poly_boolFn constR)).comp
    (encoding.comp fst)).pair (Poly.append.comp ((flatten.comp (hp.comp snd)).pair (const _))))

theorem pins_input (ei : ι → ℕ) (ks : List ι) :
    Input ei (pinsR (ks.map ei)) (fun x => bits (ks.map x)) := by
  induction ks with
  | nil =>
    have h : Input ei [] (fun _ => []) := by
      refine ⟨fun _ => rfl, fun t => ?_⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_nil, Option.getD_none]
      exact ⟨_, rep_constG false ei⟩
    exact h.cons (f := fun _ => true) ⟨_, rep_constG true ei⟩
  | cons k ks ih =>
    exact (ih.cons (f := fun x => x k) ⟨_, rep_inG k ei⟩).cons
      (f := fun _ => false) ⟨_, rep_constG false ei⟩

theorem template_input (ei : ι → ℕ) (a : α) (ks : List ι) :
    Input ei (template a (ks.map ei)) (fun x => bits (a, ks.map x)) := by
  unfold template
  simp only [bits_prod]
  induction bits a with
  | nil => exact pins_input ei ks
  | cons b bs ih => exact ih.cons (f := fun _ => b) ⟨_, rep_constG b ei⟩

/-- As in the bit-stack TM certificate, restrict the register names to the
finite support before building the constant transition table. -/
theorem finite_program {β : Type} [Coded β] (f : α → β) (hf : Poly f) :
    ∃ (K : Type) (_ : DecidableEq K) (_ : Fintype K) (i o : K) (p : Block K)
      (P : Polynomial ℕ), ∀ a, ∃ n ≤ P.eval (bitSize a),
        p.Exec (single i (bits a)) (single o (bits (f a))) n := by
  obtain ⟨K,d,i,o,p,P,h⟩ := hf
  let U := insert i (insert o p.support)
  let R := ↥U
  let i' : R := ⟨i, by simp [U]⟩
  let o' : R := ⟨o, by simp [U]⟩
  let reg : K → R := fun k => if h : k ∈ U then ⟨k,h⟩ else i'
  have hreg : ∀ k ∈ p.support, (reg k).val = k := by
    intro k hk
    simp only [reg, dite_eq_left (show k ∈ U by simp [U,hk])]
  have hs (r : R) (w : List Bool) :
      single r.val w ∘ (Subtype.val : R → K) = single r w := by
    funext j
    simp [single]
  refine ⟨R, inferInstance, inferInstance, i', o', p.rename reg, P, ?_⟩
  intro a
  obtain ⟨n,hn,he⟩ := h a
  refine ⟨n,hn,?_⟩
  rw [← hs i', ← hs o']
  exact he.pullback reg (Subtype.val : R → K) Subtype.val_injective hreg

/-- Uniform compilation, including generation cost, semantic correctness
on every bit string and an explicit relative code accepted by the door compiler. -/
theorem compile (f : α × List Bool → List Bool) (hf : Poly f) :
    ∃ gen : α × List ℕ × ℕ → RC, Poly gen ∧
      ∀ {ι : Type} (ei : ι → ℕ) (a : α) (ks : List ι) (m : ℕ),
      HasCode ei Fin.val (gen (a,ks.map ei,m))
        (fun x (j : Fin m) => (f (a,ks.map x)).getD j.val false) := by
  obtain ⟨K,d,k,i,o,p,P,hp⟩ := finite_program f hf
  obtain ⟨gen,hg,h⟩ := machine p i o
  have ht := (poly_template (α := α)).comp (fst.pair (fst.comp (snd (β := List ℕ × ℕ))))
  refine ⟨_, hg.comp (ht.pair (((WeakCirc.evalFn P).comp (Poly.length.comp ht)).pair
    (snd.comp snd))), ?_⟩
  intro ι ei a ks m
  have hd := template_input ei a ks
  apply h hd _ m (fun x => f (a,ks.map x))
  intro x
  simp only [Function.comp_apply]
  rw [← hd.len x]
  exact hp _

end Lemmata.PolyhedralPPAD.WeakCompiler
