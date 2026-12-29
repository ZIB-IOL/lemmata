module

public import Lemmata.PolyhedralPPAD.Complexity.Exact.FracOps

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Uniform computation on indexed inputs

A proof supplies a single total polynomial-time program. Its specification
can refer to mathematical indices without requiring a machine representation
of their types or of proofs attached to the indices.
-/

open Finset
open scoped Classical
noncomputable section
namespace Lemmata.PolyhedralPPAD.Exact
open Asm Size
open Superstring.BitCode Superstring.BitCode.Poly Ranked Enum NumE
open Complexity PaperMembership
open OutF
open PDDec AllowE

variable {I J A B C : Type} [Coded A] [Coded B] [Coded C]

def POn (e : I → A) (f : I → B) : Prop := ∃ g : A → B, Poly g ∧ ∀ i, g (e i) = f i

def RealOn (e : I → A) (x : I → ℝ) : Prop :=
  ∃ g : A → FractionCode, Poly g ∧ ∀ i, Represents (g (e i)) (x i)

variable {e : I → A} {d : J → C} {f : I → B} {x y : I → ℝ}

theorem POn.input (e : I → A) : POn e e := ⟨id, Poly.id, fun _ => rfl⟩

theorem POn.const (b : B) : POn e (fun _ => b) := ⟨_, Superstring.BitCode.Poly.const b, fun _ => rfl⟩

theorem POn.congr (h : POn e f) {g : I → B} (he : ∀ i, f i = g i) : POn e g :=
  funext he ▸ h

theorem POn.comp (h : POn e f) {g : B → C} (hg : Poly g) : POn e (fun i => g (f i)) := by
  obtain ⟨u, hu, eu⟩ := h
  exact ⟨_, hg.comp hu, fun i => congrArg g (eu i)⟩

theorem POn.pair (h : POn e f) {g : I → C} (hg : POn e g) :
    POn e (fun i => (f i, g i)) := by
  obtain ⟨u, hu, eu⟩ := h
  obtain ⟨v, hv, ev⟩ := hg
  exact ⟨_, hu.pair hv, fun i => Prod.ext (eu i) (ev i)⟩

theorem POn.fst {g : I → B × C} (h : POn e g) : POn e (fun i => (g i).1) := h.comp Poly.fst
theorem POn.snd {g : I → B × C} (h : POn e g) : POn e (fun i => (g i).2) := h.comp Poly.snd

theorem POn.pull (h : POn e f) (s : J → I) (hd : POn d (fun j => e (s j))) :
    POn d (fun j => f (s j)) := by
  obtain ⟨u, hu, eu⟩ := h
  exact (hd.comp hu).congr fun j => eu _

theorem POn.test [DecidableEq B] {g : I → B} (h : POn e f) (hg : POn e g) :
    POn e (fun i => decide (f i = g i)) := (h.pair hg).comp Poly.eq

theorem POn.atD {l : I → List B} {n : I → ℕ} (h : POn e l) (hn : POn e n) (b : B) :
    POn e (fun i => (l i)[n i]?.getD b) := by
  obtain ⟨u, hu, eu⟩ := h
  obtain ⟨v, hv, ev⟩ := hn
  exact ⟨_, getDFn b hu hv, fun i => by simp only [eu, ev]⟩

theorem POn.left {g : I → List ℕ} (h : POn e g) :
    POn e (fun i => pfst (g i)) := h.comp (pfstFn Poly.id)

theorem POn.right {g : I → List ℕ} (h : POn e g) :
    POn e (fun i => psnd (g i)) := h.comp (psndFn Poly.id)

theorem POn.rep {g : I → FractionCode} (h : POn e g) (hr : ∀ i, Represents (g i) (x i)) :
    RealOn e x := by
  obtain ⟨u, hu, eu⟩ := h
  exact ⟨u, hu, fun i => by rw [eu]; exact hr i⟩

theorem POn.rat {g : I → QEnt} (h : POn e g) (hp : ∀ i, 0 < bv (g i).2) :
    RealOn e (fun i => (qval (g i) : ℝ)) :=
  (h.comp (poly_unpackFrac Poly.id)).rep (fun i => unpackFrac_ok _ (hp i))

theorem POn.word {g : I → Word} (h : POn e g) : RealOn e (fun i => (val (g i) : ℝ)) :=
  (h.pair (POn.const (natW 1))).rep (by simp [Represents])

theorem RealOn.congr (h : RealOn e x) (he : ∀ i, x i = y i) : RealOn e y := funext he ▸ h

theorem RealOn.pull (h : RealOn e x) (s : J → I) (hd : POn d (fun j => e (s j))) :
    RealOn d (fun j => x (s j)) := by
  obtain ⟨u, hu, eu⟩ := h
  exact (hd.comp hu).rep (fun j => eu _)

theorem RealOn.nat {n : I → ℕ} (h : POn e n) : RealOn e (fun i => (n i : ℝ)) :=
  (h.comp (show Poly natW by fun_prop)).word.congr (by simp)

theorem RealOn.const (q : ℚ) : RealOn e (fun _ => (q : ℝ)) :=
  ((POn.const (e := e) (binaryRat q)).rat fun _ => (binaryRat_ok q).1).congr
    (by simp [(binaryRat_ok q).2])

theorem RealOn.zero : RealOn e (fun _ => 0) := (RealOn.const 0).congr (by simp)
theorem RealOn.one : RealOn e (fun _ => 1) := (RealOn.const 1).congr (by simp)

theorem RealOn.neg (h : RealOn e x) : RealOn e (fun i => -x i) := by
  obtain ⟨u, hu, eu⟩ := h
  exact ⟨_, poly_codeMinus hu, fun i => (eu i).neg⟩

theorem RealOn.inv (h : RealOn e x) : RealOn e (fun i => (x i)⁻¹) := by
  obtain ⟨u, hu, eu⟩ := h
  exact ⟨_, poly_invFrac hu, fun i => (eu i).inv⟩

theorem RealOn.abs (h : RealOn e x) : RealOn e (fun i => |x i|) := by
  obtain ⟨u, hu, eu⟩ := h
  exact ⟨_, poly_absFrac hu, fun i => (eu i).abs⟩

theorem RealOn.mul (h : RealOn e x) (k : RealOn e y) : RealOn e (fun i => x i * y i) := by
  obtain ⟨u, hu, eu⟩ := h
  obtain ⟨v, hv, ev⟩ := k
  exact ⟨_, poly_codeTimes hu hv, fun i => (eu i).mul (ev i)⟩

theorem RealOn.add (h : RealOn e x) (k : RealOn e y) : RealOn e (fun i => x i + y i) := by
  obtain ⟨u, hu, eu⟩ := h
  obtain ⟨v, hv, ev⟩ := k
  exact ⟨_, poly_codePlus hu hv, fun i => (eu i).add (ev i)⟩

theorem RealOn.sub (h : RealOn e x) (k : RealOn e y) : RealOn e (fun i => x i - y i) :=
  by simpa only [sub_eq_add_neg] using h.add k.neg

theorem RealOn.div (h : RealOn e x) (k : RealOn e y) : RealOn e (fun i => x i / y i) :=
  by simpa only [div_eq_mul_inv] using h.mul k.inv

theorem RealOn.pow (h : RealOn e x) (n : ℕ) : RealOn e (fun i => x i ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .one
  | succ n ih => simp only [pow_succ]; exact ih.mul h

theorem RealOn.pick {P : I → Prop} [∀ i, Decidable (P i)]
    (hp : POn e (fun i => decide (P i))) (h : RealOn e x) (k : RealOn e y) :
    RealOn e (fun i => if P i then x i else y i) := by
  obtain ⟨u, hu, eu⟩ := h
  obtain ⟨v, hv, ev⟩ := k
  obtain ⟨w, hw, ew⟩ := hp
  refine ⟨_, Poly.ite hw hu hv, fun i => ?_⟩
  by_cases hi : P i
  · simpa only [ew, hi, decide_true, ite_true] using eu i
  · simpa [ew, hi] using ev i

theorem RealOn.sum {X : Type} [Fintype X] {z : I → X → ℝ}
    (h : ∀ a, RealOn e (fun i => z i a)) : RealOn e (fun i => ∑ a, z i a) := by
  suffices ∀ s : Finset X, RealOn e (fun i => ∑ a ∈ s, z i a) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .zero
  | @insert a s ha ih => simp only [sum_insert ha]; exact (h a).add ih

theorem RealOn.prod {X : Type} [Fintype X] {z : I → X → ℝ}
    (h : ∀ a, RealOn e (fun i => z i a)) : RealOn e (fun i => ∏ a, z i a) := by
  suffices ∀ s : Finset X, RealOn e (fun i => ∏ a ∈ s, z i a) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact .one
  | @insert a s ha ih => simp only [prod_insert ha]; exact (h a).mul ih

theorem RealOn.casesOf {X : Type} [Fintype X] [Ranked X] {z : I → X → ℝ} {a : I → X}
    (ha : POn e (fun i => rk (a i))) (h : ∀ b, RealOn e (fun i => z i b)) :
    RealOn e (fun i => z i (a i)) := by
  have ht (b : X) := RealOn.pick (ha.test (POn.const (rk b))) (h b) RealOn.zero
  exact (RealOn.sum (z := fun i b => if rk (a i) = rk b then z i b else 0) ht).congr
    (by simp [Ranked.inj.eq_iff])

/-- Add one encoded argument to a family of inputs. -/
def inputWith {X : I → Type} (e : I → A) (c : ∀ i, X i → B) : (Σ i, X i) → A × B :=
  fun p => (e p.1, c p.1 p.2)

theorem RealOn.enumSum {X : I → Type} [∀ i, Fintype (X i)] {l : I → List (List ℕ)}
    {c : ∀ i, X i → List ℕ} {z : ∀ i, X i → ℝ}
    (hl : POn e l) (hc : ∀ i, Number.Spec (c i) [] (l i))
    (h : RealOn (inputWith e c) (fun p => z p.1 p.2)) :
    RealOn e (fun i => ∑ a, z i a) := by
  obtain ⟨u, hu, eu⟩ := h
  obtain ⟨v, hv, ev⟩ := hl
  refine ⟨_, poly_addList.comp (mapFn (poly_packFrac hu) hv), fun i => ?_⟩
  let w := fun a => packFrac (u (e i, a))
  have hw (a : X i) : 0 < bv (w (c i a)).2 ∧ (qval (w (c i a)) : ℝ) = z i a :=
    (eu ⟨i,a⟩).signed
  change Represents (addList ((v (e i)).map w)) _
  rw [ev]
  have hp : ∀ q ∈ (l i).map w, 0 < bv q.2 := by
    intro q hq
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
    obtain ⟨a, rfl⟩ := ((hc i).mem_all b).mp hb
    exact (hw a).1
  have he : (l i).toFinset = univ.image (c i) := by ext a; simp [(hc i).mem_all]
  have hr := addList_ok _ hp
  rw [List.map_map, ← List.sum_toFinset _ (hc i).nodup_all, he, sum_image
    (Set.injOn_of_injective (hc i).inj)] at hr
  simpa only [Function.comp_apply, (hw _).2] using hr

/-- A binary rational representation of a vector with positive denominators. -/
def RationalVector {n : ℕ} (xs : List QEnt) (p : Fin n → ℝ) : Prop :=
  xs.length = n ∧ (∀ q ∈ xs, 0 < bv q.2) ∧ Asm.ptOf xs n = p

variable {ys : I → List QEnt}

theorem RealOn.vector {n : I → ℕ} {u : ∀ i, Fin (n i) → ℝ} {k : ∀ i, Fin (n i)}
    (hy : POn e ys) (hv : ∀ i, RationalVector (ys i) (u i))
    (hk : POn e (fun i => (k i).val)) : RealOn e (fun i => u i (k i)) := by
  have hp (i) : 0 < bv (Complexity.entry (ys i) (k i)).2 := by
    have hl : (k i).val < (ys i).length := (k i).isLt.trans_eq (hv i).1.symm
    rw [Complexity.entry, List.getElem?_eq_getElem hl]
    exact (hv i).2.1 _ (List.getElem_mem hl)
  exact ((hy.atD hk _).rat hp).congr fun i => congrFun (hv i).2.2 (k i)

end Lemmata.PolyhedralPPAD.Exact
