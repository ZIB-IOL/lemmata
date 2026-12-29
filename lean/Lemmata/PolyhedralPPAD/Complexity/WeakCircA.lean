module

public import Lemmata.PolyhedralPPAD.Complexity.WeakStep
public import Lemmata.PolyhedralPPAD.Complexity.GadgetBool

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The door-graph circuit, part A: fields and acceptance

* `FI n N`: the field bits (`e`; `q i`; `π i`), `posE : FI n N ≃ Fin (width n N)` their
  positions in the word (`layout_apply`).
* `unsh b`: the unshifted field bits, computed by `unshG` (`≤ width` gates: wires and negations).
* `eV`, `qV`, `pV`: the field values; `Rep y x`: the bits `y` carry the fields of `x`
  (`rep_of_parse`).
* `accF`: acceptance from field values; **`accF_unsh : accF (unsh b) = accept b`**; the gadget
  `accG F` computes `accF` on the field wires `F : FI n N → ι` of any wire type.
-/

namespace Lemmata.PolyhedralPPAD
namespace WeakCirc

open WeakEOL WeakBits Circ Function

variable {n N : ℕ}

/-- The field bits. -/
abbrev FI (n N : ℕ) :=
  Fin (Nat.size n) ⊕ ((Fin n × Fin (Nat.size N)) ⊕ (Fin n × Fin (Nat.size n)))

/-- Positions of the field bits in the word. -/
def posE (n N : ℕ) : FI n N ≃ Fin (width n N) :=
  (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

def iE (t : Fin (Nat.size n)) : FI n N := .inl t
def iQ (i : Fin n) (t : Fin (Nat.size N)) : FI n N := .inr (.inl (i, t))
def iP (i : Fin n) (t : Fin (Nat.size n)) : FI n N := .inr (.inr (i, t))

lemma layout_apply (b : Word (width n N)) : layout n N b =
    (fun t => b (posE n N (iE t)), fun i t => b (posE n N (iQ i t)),
      fun i t => b (posE n N (iP i t))) := rfl

/-- The unshifted field bits of a word. -/
def unsh (b : Word (width n N)) : FI n N → Bool :=
  fun z => xor (b (posE n N z)) (cW n N (posE n N z))

lemma fieldsW_eq (b : Word (width n N)) : fieldsW b =
    (fun t => unsh b (iE t), fun i t => unsh b (iQ i t), fun i t => unsh b (iP i t)) := rfl

/-- The unshift gadget. -/
def unshG (n N : ℕ) : Gad (Fin (width n N)) (FI n N) (fun b z => unsh b z) :=
  (famE (posE n N) (fun z => bitC (posE n N z) (cW n N (posE n N z)))).cast (by
    funext b z; rfl)

lemma size_unshG_le : (unshG n N).size ≤ width n N := by
  simp only [unshG, Gad.size_cast, size_famE]
  calc _ ≤ ∑ _t : Fin (width n N), 1 := Finset.sum_le_sum fun t _ => size_bitC_le _ _
    _ = width n N := by simp

/-! ### Values -/

def eV (y : FI n N → Bool) : ℕ := ofBits (fun t => y (iE t))
def qV (y : FI n N → Bool) (i : Fin n) : ℕ := ofBits (fun t => y (iQ i t))
def pV (y : FI n N → Bool) (i : Fin n) : ℕ := ofBits (fun t => y (iP i t))

/-- The bits `y` carry the fields of `x`. -/
structure Rep (y : FI n N → Bool) (x : Node n) : Prop where
  e : eV y = x.e
  q : ∀ i, qV y i = x.q i
  p : ∀ i, pV y i = (x.π i).val

lemma rep_of_parse {b : Word (width n N)} {x : Node n} (h : parse b = some x) :
    Rep (unsh b) x := by
  obtain ⟨hv, he⟩ := parse_sound h
  have hf : fieldsW b = rawEnc x := by rw [← he, fieldsW_encW]
  rw [fieldsW_eq] at hf
  simp only [rawEnc, Prod.mk.injEq] at hf
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · rw [eV, h1, ofBits_toBits (lt_of_le_of_lt hv.e_le (Nat.lt_size_self n))]
  · rw [qV, congrFun h2 i, ofBits_toBits (lt_of_le_of_lt (hv.q_le i) (Nat.lt_size_self N))]
  · rw [pV, congrFun h3 i, ofBits_toBits ((x.π i).isLt.trans (Nat.lt_size_self n))]

/-! ### Acceptance -/

/-- Acceptance from the field values. -/
def accF (y : FI n N → Bool) : Bool :=
  decide (∀ i : Fin n, pV y i < n) && decide (∀ i j : Fin n, i < j → pV y i ≠ pV y j) &&
    decide (eV y ≤ n) && decide (∀ i : Fin n, (i.val < eV y → qV y i < N) ∧
      (eV y ≤ i.val → qV y i = N ∧ pV y i = i.val))

lemma injective_iff_lt {p : Fin n → Fin n} : Injective p ↔ ∀ i j, i < j → p i ≠ p j := by
  constructor
  · exact fun h i j hij he => hij.ne (h he)
  · intro h i j he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact h i j hl he
    · exact h j i hl he.symm

theorem accF_unsh (b : Word (width n N)) : accF (unsh b) = accept b := by
  have key : (parse b).isSome = true ↔ (∀ i : Fin n, pV (unsh b) i < n) ∧
      (∀ i j : Fin n, i < j → pV (unsh b) i ≠ pV (unsh b) j) ∧ eV (unsh b) ≤ n ∧
      ∀ i : Fin n, (i.val < eV (unsh b) → qV (unsh b) i < N) ∧
        (eV (unsh b) ≤ i.val → qV (unsh b) i = N ∧ pV (unsh b) i = i.val) := by
    unfold parse
    by_cases h1 : ∀ i, ofBits ((fieldsW b).2.2 i) < n
    · simp only [h1, implies_true, ↓reduceDIte]
      have h1' : ∀ i : Fin n, pV (unsh b) i < n := h1
      by_cases hi : Injective (fun i => (⟨ofBits ((fieldsW b).2.2 i), h1 i⟩ : Fin n))
      · simp only [hi, ↓reduceDIte]
        have hi' : ∀ i j : Fin n, i < j → pV (unsh b) i ≠ pV (unsh b) j := fun i j hij he =>
          injective_iff_lt.1 hi i j hij (Fin.ext he)
        split_ifs with hv
        · simp only [Option.isSome_some, true_iff]
          refine ⟨h1', hi', hv.e_le, fun i => ⟨fun h => hv.q_lt i h, fun h => ⟨hv.q_eq i h, ?_⟩⟩⟩
          have := congrArg Fin.val (hv.π_fix i h)
          exact this
        · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
          intro _ _ he hq
          exact hv ⟨he, fun i h => (hq i).1 h, fun i h => ((hq i).2 h).1,
            fun i h => Fin.ext ((hq i).2 h).2⟩
      · simp only [hi, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
        exact fun _ h2 => absurd (injective_iff_lt.2 fun i j hij he => h2 i j hij
          (by have := Fin.mk.inj_iff.1 he; exact this)) hi
    · simp only [h1, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
      exact fun h => absurd h h1
  rw [accept]
  cases h : (parse b).isSome
  · rw [h] at key
    have : ¬ _ := fun hc => Bool.false_ne_true (key.2 hc)
    simp only [accF, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_contra hc
    simp only [not_or, not_not] at hc
    exact this ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩
  · rw [h] at key
    obtain ⟨a1, a2, a3, a4⟩ := key.1 rfl
    simp only [accF, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩

/-! ### The acceptance gadget -/

variable {ι : Type} (F : FI n N → ι)

lemma eV_comp (x : ι → Bool) : eV (fun z => x (F z)) = ofBits (fun t => x (F (iE t))) := rfl
lemma qV_comp (x : ι → Bool) (i : Fin n) :
    qV (fun z => x (F z)) i = ofBits (fun t => x (F (iQ i t))) := rfl
lemma pV_comp (x : ι → Bool) (i : Fin n) :
    pV (fun z => x (F z)) i = ofBits (fun t => x (F (iP i t))) := rfl

/-- `i < j → p_i ≠ p_j`. -/
def pairG (i j : Fin n) : Gad ι Unit (fun x _ => decide (i < j →
    ofBits (fun t => x (F (iP i t))) ≠ ofBits (fun t => x (F (iP j t))))) :=
  if h : i < j then
    (notB (eqG (Nat.size n) (fun t => F (iP i t)) (fun t => F (iP j t)))).cast (by
      funext x _; simp [h])
  else (constG true).cast (by funext x _; simp [h])

/-- The acceptance gadget on field wires `F`. -/
def accG : Gad ι Unit (fun x _ => accF (fun z => x (F z))) :=
  (andB (andB (andB
    (allV n (fun i => ltCG (Nat.size n) (fun t => F (iP i t)) n))
    (allV n (fun i => allV n (fun j => pairG F i j))))
    (notB (gtCG (Nat.size n) (fun t => F (iE t)) n)))
    (allV n (fun i => andB
      (orB (notB (gtCG (Nat.size n) (fun t => F (iE t)) i.val))
        (ltCG (Nat.size N) (fun t => F (iQ i t)) N))
      (orB (gtCG (Nat.size n) (fun t => F (iE t)) i.val)
        (andB (eqCG (Nat.size N) (fun t => F (iQ i t)) N)
          (eqCG (Nat.size n) (fun t => F (iP i t)) i.val)))))).cast (by
    funext x _
    rw [Bool.eq_iff_iff]
    simp only [accF, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
      not_lt]
    simp only [eV_comp, qV_comp, pV_comp]
    refine and_congr Iff.rfl (forall_congr' fun i => ?_)
    by_cases h1 : i.val < ofBits (fun t => x (F (iE t)))
    · simp [h1, not_le.2 h1]
    · simp [h1, not_lt.1 h1])

end WeakCirc
end Lemmata.PolyhedralPPAD
