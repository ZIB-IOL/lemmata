module

public import Lemmata.PolyhedralPPAD.Complexity.WeakBits
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Fintype.Inv

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Computable parse, signs and steps of the door graph

Computable counterparts of the classical objects of `WeakEOL` / `WeakBits`, each proved equal
to the original, as the specification a circuit has to meet.

* `parse : Word (width n N) → Option (Node n)` (unshift, split the fields, read them in binary,
  check the permutation field is an injective map into `Fin n` and the node is valid);
  `parse_eq : parse b = (nodeCode n N).dec b`; `accept b := (parse b).isSome`, `accept_iff`.
* `sgnC`: sign of a self-map of `Fin m` as a product over inversions (`1` if not injective);
  `sgnC_eq : sgnC f = sgnF f`, `sgnC_perm : sgnC π = sign π`; `isignC = isign`.
* `stepC N col s x`: search the candidate links `(e, k)`, `k ≤ e`, and `(e + 1, e + 1)` (in the
  order `k = 0, …, e + 1`) for one of sign `s`, then cross it with `nbr`; `stepC_eq`: equal to
  `step` on valid nodes.
* `liftC g b`, `succW`, `predW`: the word-level moves, computable relative to `col`;
  `succW_eq : succW N col = (nodeCode n N).lift (succ N col)`, `predW_eq`.
-/

namespace Lemmata.PolyhedralPPAD
namespace WeakBits

open WeakEOL Function Equiv

variable {n N : ℕ}

instance (N : ℕ) : DecidablePred (Valid (n := n) N) := fun x =>
  decidable_of_iff (x.e ≤ n ∧ (∀ i : Fin n, i.val < x.e → x.q i < N) ∧
      (∀ i : Fin n, x.e ≤ i.val → x.q i = N) ∧ ∀ i : Fin n, x.e ≤ i.val → x.π i = i)
    ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

/-! ### The parse -/

/-- The shift constant: the raw word of `F₀`. -/
def cW (n N : ℕ) : Word (width n N) := (layout n N).symm (rawEnc (F0 N : Node n))

/-- The encoder of `nodeCode`, computably. -/
def encW (x : Node n) : Word (width n N) :=
  fun j => xor ((layout n N).symm (rawEnc x) j) (cW n N j)

lemma encW_eq (x : Node n) : encW (N := N) x = (nodeCode n N).enc x := rfl

/-- The fields of an (unshifted) word. -/
def fieldsW (b : Word (width n N)) : Fields n N := layout n N fun j => xor (b j) (cW n N j)

lemma fieldsW_encW (x : Node n) : fieldsW (encW (N := N) x) = rawEnc x := by
  simp [fieldsW, encW]

/-- An injective self-map of `Fin n` as a permutation, with a computable inverse. -/
def permOf (p : Fin n → Fin n) (h : Injective p) : Perm (Fin n) :=
  have hb := Finite.injective_iff_bijective.1 h
  ⟨p, Fintype.bijInv hb, Fintype.leftInverse_bijInv hb, Fintype.rightInverse_bijInv hb⟩

lemma permOf_eq (p : Fin n → Fin n) (h : Injective p) :
    permOf p h = Equiv.ofBijective p (Finite.injective_iff_bijective.1 h) := Equiv.ext fun _ => rfl

/-- The computable parse of a word. -/
def parse (b : Word (width n N)) : Option (Node n) :=
  if h : ∀ i, ofBits ((fieldsW b).2.2 i) < n then
    if hi : Injective (fun i => (⟨ofBits ((fieldsW b).2.2 i), h i⟩ : Fin n)) then
      if Valid N (⟨ofBits (fieldsW b).1, fun i => ofBits ((fieldsW b).2.1 i), permOf _ hi⟩ : Node n)
      then some ⟨ofBits (fieldsW b).1, fun i => ofBits ((fieldsW b).2.1 i), permOf _ hi⟩
      else none
    else none
  else none

theorem parse_eq (b : Word (width n N)) : parse b = (nodeCode n N).dec b := by
  classical
  change parse b = rawDec (fieldsW b)
  unfold parse rawDec
  by_cases h : ∀ i, ofBits ((fieldsW b).2.2 i) < n
  · simp only [h, implies_true, ↓reduceDIte]
    by_cases hi : Injective (fun i => (⟨ofBits ((fieldsW b).2.2 i), h i⟩ : Fin n))
    · simp only [hi, ↓reduceDIte, permOf_eq]
      by_cases hv : Valid N (⟨ofBits (fieldsW b).1, fun i => ofBits ((fieldsW b).2.1 i),
          Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hi)⟩ : Node n)
      · simp only [hv, ↓reduceIte]
      · simp only [hv, ↓reduceIte]
    · simp only [hi, ↓reduceDIte]
  · simp only [h, ↓reduceDIte]

/-- Acceptance of a word. -/
def accept (b : Word (width n N)) : Bool := (parse b).isSome

theorem accept_iff (b : Word (width n N)) : accept b = true ↔ (nodeCode n N).dec b ≠ none := by
  rw [accept, parse_eq, Option.isSome_iff_ne_none]

lemma parse_encW {x : Node n} (hx : Valid N x) : parse (encW (N := N) x) = some x := by
  rw [parse_eq, encW_eq]; exact (nodeCode n N).dec_enc x hx

lemma parse_sound {b : Word (width n N)} {x : Node n} (h : parse b = some x) :
    Valid N x ∧ encW x = b := by
  rw [parse_eq] at h; exact (nodeCode n N).sound h

/-! ### Signs -/

/-- The sign of a self-map of `Fin m` over its inversions; `1` if it is not injective. -/
def sgnC {m : ℕ} (f : Fin m → Fin m) : ℤˣ :=
  if Injective f then ∏ j, ∏ i ∈ Finset.Iio j, (if f i < f j then 1 else -1) else 1

lemma sgnC_eq {m : ℕ} (f : Fin m → Fin m) : sgnC f = sgnF f := by
  classical
  unfold sgnC sgnF
  by_cases h : Injective f
  · simp only [h, ↓reduceIte, ↓reduceDIte, Perm.sign_eq_prod_prod_Iio, Equiv.ofBijective_apply]
  · simp only [h, ↓reduceIte, ↓reduceDIte]

lemma sgnC_perm {m : ℕ} (σ : Perm (Fin m)) : sgnC σ = Perm.sign σ := by
  simp only [sgnC, σ.injective, ↓reduceIte, Perm.sign_eq_prod_prod_Iio]

variable {col : (Fin n → ℕ) → ℕ}

/-- The incidence sign, computably. -/
def isignC (col : (Fin n → ℕ) → ℕ) (x : Node n) (d k : ℕ) : ℤˣ :=
  (-1) ^ d * sgnC x.π * sgnC (lab col x d k)

lemma isignC_eq (x : Node n) (d k : ℕ) : isignC col x d k = isign col x d k := by
  rw [isignC, isign, sgnC_perm, sgnC_eq]

instance (col : (Fin n → ℕ) → ℕ) (x : Node n) (d k : ℕ) : Decidable (Link col x d k) := by
  unfold Link; infer_instance

/-! ### Steps -/

/-- The dimension of candidate link number `k`: `(e, k)` for `k ≤ e`, else `(k, k)`. -/
def dOf (x : Node n) (k : ℕ) : ℕ := if k ≤ x.e then x.e else k

/-- Candidate `k` is a link of sign `s`. -/
def isLinkS (col : (Fin n → ℕ) → ℕ) (s : ℤˣ) (x : Node n) (k : ℕ) : Bool :=
  decide (Link col x (dOf x k) k ∧ isignC col x (dOf x k) k = s)

/-- The step across the link of sign `s`, computably. -/
def stepC (N : ℕ) (col : (Fin n → ℕ) → ℕ) (s : ℤˣ) (x : Node n) : Node n :=
  match (List.range (x.e + 2)).find? (isLinkS col s x) with
  | some k => nbr N x (dOf x k) k
  | none => x

lemma link_dOf {x : Node n} {d k : ℕ} (hl : Link col x d k) : k < x.e + 2 ∧ dOf x k = d := by
  obtain ⟨-, -, hk, hd, -⟩ := hl
  unfold WeakBits.dOf
  rcases hd with rfl | ⟨rfl, rfl⟩
  · exact ⟨by omega, by simp [hk]⟩
  · exact ⟨by omega, by simp⟩

theorem stepC_eq (hc : Colouring n N col) {x : Node n} (hx : Valid N x) (s : ℤˣ) :
    stepC N col s x = step N col s x := by
  unfold stepC
  cases h : (List.range (x.e + 2)).find? (isLinkS col s x) with
  | some k =>
    have hk := List.find?_some h
    simp only [isLinkS, decide_eq_true_eq] at hk
    rw [step_of_link hc hx hk.1 ((isignC_eq _ _ _).symm.trans hk.2)]
  | none =>
    show x = step N col s x
    refine (step_of_not fun ⟨d, k, hl, hs⟩ => ?_).symm
    have hn := List.find?_eq_none.1 h k (List.mem_range.2 (link_dOf hl).1)
    simp only [isLinkS, decide_eq_true_eq, not_and, (link_dOf hl).2] at hn
    exact hn hl ((isignC_eq _ _ _).trans hs)

/-! ### Word-level moves -/

/-- A node move on words, computably: rejected words are fixed. -/
def liftC (g : Node n → Node n) (b : Word (width n N)) : Word (width n N) :=
  match parse b with
  | some x => encW (g x)
  | none => b

lemma liftC_eq (g : Node n → Node n) (b : Word (width n N)) :
    liftC g b = (nodeCode n N).lift g b := by
  unfold liftC WordCode.lift
  rw [parse_eq]
  cases (nodeCode n N).dec b <;> rfl

/-- Word-level successor. -/
def succW (N : ℕ) (col : (Fin n → ℕ) → ℕ) : Word (width n N) → Word (width n N) :=
  liftC (stepC N col (-1))

/-- Word-level predecessor. -/
def predW (N : ℕ) (col : (Fin n → ℕ) → ℕ) : Word (width n N) → Word (width n N) :=
  liftC (stepC N col 1)

lemma liftC_stepC (hc : Colouring n N col) (s : ℤˣ) (b : Word (width n N)) :
    liftC (stepC N col s) b = (nodeCode n N).lift (step N col s) b := by
  rw [← liftC_eq]
  unfold liftC
  cases h : parse b with
  | none => rfl
  | some x => dsimp only; rw [stepC_eq hc (parse_sound h).1]

theorem succW_eq (hc : Colouring n N col) : succW N col = (nodeCode n N).lift (succ N col) :=
  funext (liftC_stepC hc _)

theorem predW_eq (hc : Colouring n N col) : predW N col = (nodeCode n N).lift (pred N col) :=
  funext (liftC_stepC hc _)

end WeakBits
end Lemmata.PolyhedralPPAD
