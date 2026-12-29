module

public import Lemmata.PolyhedralPPAD.Complexity.GadgetRCSum

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Uniform unrolling of relative circuit codes

The truth tables below have fixed finite arity. Only the number of copies of a
layer and its wiring depend on the input. Prepending layers allows an additive
bound per old reference even for arbitrary (possibly malformed) relative codes.
-/

noncomputable section

namespace Lemmata.PolyhedralPPAD.WeakCompiler

open Superstring.BitCode Superstring.BitCode.Poly Circ

variable {ι κ μ : Type}

def HasCode (ei : ι → ℕ) (eo : κ → ℕ) (R : RC) (f : (ι → Bool) → κ → Bool) : Prop :=
  ∃ G : Gad ι κ f, Rep G ei eo R

theorem HasCode.seq {ei : ι → ℕ} {ej : κ → ℕ} {ek : μ → ℕ} {A B : RC}
    {f : (ι → Bool) → κ → Bool} {g : (κ → Bool) → μ → Bool}
    (ha : HasCode ei ej A f) (hb : HasCode ej ek B g) :
    HasCode ei ek (seqR A B) (fun x => g (f x)) := by
  obtain ⟨_, a⟩ := ha
  obtain ⟨_, b⟩ := hb
  exact ⟨_, a.seq b⟩

theorem HasCode.vec {w : ℕ} {ei : ι → ℕ} {ej : κ → ℕ} {R : Fin w → RC}
    {f : Fin w → (ι → Bool) → κ → Bool} {c : ℕ}
    (h : ∀ i, HasCode ei ej (R i) (f i)) (hl : ∀ i, (R i).2.length = c) :
    HasCode ei (fun p : Fin w × κ => p.1.val * c + ej p.2)
      (parL (List.ofFn R)) (fun x p => f p.1 x p.2) := by
  choose G hG using h
  exact ⟨_, Rep.vec c w G R hG hl⟩

private theorem tableBit (ei : ι → ℕ) (s : Finset ι) (f : (ι → Bool) → Bool)
    (h : ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y) :
    ∃ R, HasCode ei (fun _ : Unit => 0) R (fun x _ => f x) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨_, _, (rep_constG (f fun _ => false) ei).cast ?_⟩
    funext x _
    exact h _ _ (by simp)
  | @insert a s _ ih =>
    have hh (v : Bool) := ih (fun x => f (Function.update x a v)) (by
      intro x y he
      apply h
      intro i hi
      by_cases ha : i = a
      · simp [ha]
      · simp [ha, he i ((Finset.mem_insert.mp hi).resolve_left ha)])
    obtain ⟨_, _, ht⟩ := hh true
    obtain ⟨_, _, hf⟩ := hh false
    refine ⟨_, _, (rep_iteB (rep_inG a ei) ht hf).cast ?_⟩
    funext x _
    cases he : x a <;> simp [← he]

def index [Fintype κ] (k : κ) := (Fintype.equivFin κ k).val

theorem table [Fintype ι] [Fintype κ] (ei : ι → ℕ) (f : (ι → Bool) → κ → Bool) :
    ∃ R, HasCode ei index R f ∧ R.2.length = Fintype.card κ := by
  classical
  have hh (k : κ) := tableBit ei Finset.univ (fun x => f x k)
    (fun x y h => by rw [show x = y from funext fun i => h i (Finset.mem_univ _)])
  unfold HasCode at hh
  choose R G hG using hh
  refine ⟨_, ⟨_, rep_famE (Fintype.equivFin κ) hG⟩, ?_⟩
  simp [famR, Function.comp_def]

private lemma subBound (A : RC) (r : Ref) :
    bitSize (rsub A.2 A.1.length r) ≤ bitSize r + bitSize A := by
  have h := length_le_bitSize' A.1
  have e := bitSize_prod A.1 A.2
  rw [Prod.mk.eta] at e
  unfold rsub
  split
  · rw [List.getD_eq_getElem?_getD]
    cases he : A.2[r.2]? with
    | none =>
      have := length_le_bitSize A.1
      have := length_le_bitSize A.2
      obtain ⟨a,b⟩ := r
      simp [ref0]
      omega
    | some a => have := bitSize_mem (List.mem_of_getElem? he); simp; omega
  · split
    · obtain ⟨m,n⟩ := r
      simp only [bitSize_prod, bitSize_nat] at *
      omega
    · omega

private lemma seqBound (A B : RC) :
    bitSize (seqR A B) ≤ bitSize B + (1 + (B.1.length + B.2.length) * 2) * bitSize A := by
  have hg (g : RGate) : bitSize (rgsub A.2 A.1.length g) ≤ bitSize g + 2 * bitSize A := by
    obtain ⟨t,a,b⟩ := g
    simp only [rgsub, bitSize_prod]
    have := subBound A a
    have := subBound A b
    omega
  have h1 := bitSize_map_le hg B.1
  have h2 := bitSize_map_le (subBound A) B.2
  have h3 := bitSize_append A.1 (B.1.map (rgsub A.2 A.1.length))
  have e : ∀ R : RC, bitSize R = bitSize R.1 + bitSize R.2 := fun R => bitSize_prod R.1 R.2
  rw [e A, e B, e (seqR _ _)]
  rw [e A] at h1 h2
  simp only [seqR]
  nlinarith

def unroll (A B : RC) : ℕ → RC
  | 0 => B
  | n+1 => seqR A (unroll A B n)

theorem unroll_size (A B : RC) (n j : ℕ) (hj : j ≤ n) :
    bitSize (unroll A B j) ≤ bitSize B +
      n * ((1 + (n * A.1.length + B.1.length + B.2.length) * 2) * bitSize A) := by
  have len (k : ℕ) : (unroll A B k).1.length = k * A.1.length + B.1.length ∧
      (unroll A B k).2.length = B.2.length := by
    induction k with
    | zero => simp [unroll]
    | succ k ih => simp only [unroll, length_seqR_1, length_seqR_2, ih.1, ih.2, Nat.succ_mul]; exact ⟨by omega, trivial⟩
  refine le_trans (b := bitSize B +
    j * ((1 + (n * A.1.length + B.1.length + B.2.length) * 2) * bitSize A)) ?_ (by gcongr)
  induction j with
  | zero => simp [unroll]
  | succ k ih =>
    rw [unroll, Nat.succ_mul, ← Nat.add_assoc]
    refine (seqBound _ _).trans (Nat.add_le_add (ih (by omega)) ?_)
    rw [(len k).1, (len k).2]
    gcongr
    omega

theorem poly_unroll : Poly (fun q : (RC × RC) × ℕ => unroll q.1.1 q.1.2 q.2) := by
  apply poly_of_iterP (F := fun p : RC × RC => unroll p.1 p.2)
    (z := Prod.snd) (s := fun q => seqR q.1.1.1 q.2)
    snd (by fun_prop) (fun _ => rfl) (fun _ _ => rfl)
    (B := fun q => bitSize q.1.2 +
      q.2 * ((1 + (q.2 * q.1.1.1.length + q.1.2.1.length + q.1.2.2.length) * 2) *
        bitSize q.1.1))
  · fun_prop
  · exact fun p => unroll_size p.1 p.2

end Lemmata.PolyhedralPPAD.WeakCompiler
