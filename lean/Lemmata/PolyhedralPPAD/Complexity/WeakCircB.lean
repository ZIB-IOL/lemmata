module

public import Lemmata.PolyhedralPPAD.Complexity.WeakCircA

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The door-graph circuit, part B: vertices and colours

* Word tools: `gIte`, `gDite` (static choice), `iteW` (word multiplexer), `ltW`, `eqW`
  (comparison of computed words), `ofBits_snoc`, `ofBits_ite`.
* `ColCirc n N col`: the colour circuit, an explicit gadget from the binary coordinates
  (`n` words of `|N|` bits) to a binary colour word of `|n| + 1` bits, correct on `{0..N}^n`.
  This is the interface to the rational evaluation of `T` (`gridColour`), a separate task.
* `tG` (`[π⁻¹ i < j]`), `vertW` (the vertex coordinate `q i + [π⁻¹ i < j]`), `colW` (its colour),
  `colStage`: the shared stage `FI ↦ FI ⊕ colours`.
* **`colW_val`**: on the bits of a valid node and `j ≤ e`, the colour word is `col (vert x j)`.
-/

namespace Lemmata.PolyhedralPPAD
namespace Circ

open WeakBits

variable {ι κ : Type} {w : ℕ}

/-- Static choice. -/
def gIte (c : Prop) [Decidable c] {f₁ f₂ : (ι → Bool) → κ → Bool} (G₁ : Gad ι κ f₁)
    (G₂ : Gad ι κ f₂) : Gad ι κ (fun x j => if c then f₁ x j else f₂ x j) :=
  if h : c then G₁.cast (by funext x j; simp [h]) else G₂.cast (by funext x j; simp [h])

@[simp] lemma size_gIte_le (c : Prop) [Decidable c] {f₁ f₂ : (ι → Bool) → κ → Bool}
    (G₁ : Gad ι κ f₁) (G₂ : Gad ι κ f₂) : (gIte c G₁ G₂).size ≤ G₁.size + G₂.size := by
  unfold gIte; split <;> simp

/-- Static dependent choice. -/
def gDite (c : Prop) [Decidable c] {f₁ : c → (ι → Bool) → κ → Bool} {f₂ : (ι → Bool) → κ → Bool}
    (G₁ : (h : c) → Gad ι κ (f₁ h)) (G₂ : Gad ι κ f₂) :
    Gad ι κ (fun x j => if h : c then f₁ h x j else f₂ x j) :=
  if h : c then (G₁ h).cast (by funext x j; simp [h]) else G₂.cast (by funext x j; simp [h])

/-- Word multiplexer. -/
def iteW {fs : (ι → Bool) → Unit → Bool} {fa fb : (ι → Bool) → Fin w → Bool}
    (S : Gad ι Unit fs) (A : Gad ι (Fin w) fa) (B : Gad ι (Fin w) fb) :
    Gad ι (Fin w) (fun x t => if fs x () then fa x t else fb x t) :=
  ((S.par (A.par B)).seq (muxW w (.inl ()) (fun t => .inr (.inl t)) (fun t => .inr (.inr t)))).cast
    (by funext x t; rfl)

/-- Comparison of computed words. -/
def ltW {fa fb : (ι → Bool) → Fin w → Bool} (A : Gad ι (Fin w) fa) (B : Gad ι (Fin w) fb) :
    Gad ι Unit (fun x _ => decide (ofBits (fa x) < ofBits (fb x))) :=
  ((A.par B).seq (ltG w (fun t => .inl t) (fun t => .inr t))).cast (by funext x _; rfl)

def eqW {fa fb : (ι → Bool) → Fin w → Bool} (A : Gad ι (Fin w) fa) (B : Gad ι (Fin w) fb) :
    Gad ι Unit (fun x _ => decide (ofBits (fa x) = ofBits (fb x))) :=
  ((A.par B).seq (eqG w (fun t => .inl t) (fun t => .inr t))).cast (by funext x _; rfl)

lemma ofBits_ite (c : Bool) (f g : Fin w → Bool) :
    ofBits (fun t => if c then f t else g t) = if c then ofBits f else ofBits g := by
  cases c <;> rfl

lemma ofBits_snoc (f : Fin (w + 1) → Bool) :
    ofBits f = ofBits (fun i => f i.castSucc) + (f (Fin.last w)).toNat * 2 ^ w := by
  rw [ofBits_eq_sum, ofBits_eq_sum, Fin.sum_univ_castSucc]
  simp

lemma ofBits_mod_two (f : Fin (w + 1) → Bool) : ofBits f % 2 = (f 0).toNat := by
  rw [ofBits_succ]; have := toNat_le_one (f 0); omega

end Circ

namespace WeakCirc

open WeakEOL WeakBits Circ Function

variable {n N : ℕ} {col : (Fin n → ℕ) → ℕ}

/-- The colour circuit: binary coordinates in, binary colour (`|n| + 1` bits) out, correct on
`{0..N}^n`. -/
structure ColCirc (n N : ℕ) (col : (Fin n → ℕ) → ℕ) where
  g : (Fin n × Fin (Nat.size N) → Bool) → Fin (Nat.size n + 1) → Bool
  G : Gad (Fin n × Fin (Nat.size N)) (Fin (Nat.size n + 1)) g
  spec : ∀ v : Fin n × Fin (Nat.size N) → Bool, (∀ i, ofBits (fun t => v (i, t)) ≤ N) →
    ofBits (g v) = col (fun i => ofBits (fun t => v (i, t)))

variable {ι : Type} (F : FI n N → ι)

/-- `[π⁻¹ i < j]`: some `p < j` has `π p = i`. -/
def tG (j : ℕ) (i : Fin n) : Gad ι Unit (fun x _ =>
    decide (∃ p : Fin n, p.val < j ∧ ofBits (fun t => x (F (iP p t))) = i.val)) :=
  (anyV n (fun p => gIte (p.val < j) (eqCG (Nat.size n) (fun t => F (iP p t)) i.val)
    (constG false))).cast (by
      funext x _
      simp only [decide_eq_decide]
      refine exists_congr fun p => ?_
      by_cases h : p.val < j <;> simp [h])

/-- The vertex coordinate `q i + [π⁻¹ i < j]`. -/
def vertW (j : ℕ) (i : Fin n) : Gad ι (Fin (Nat.size N)) (fun x =>
    incF (decide (∃ p : Fin n, p.val < j ∧ ofBits (fun t => x (F (iP p t))) = i.val))
      (fun t => x (F (iQ i t)))) :=
  (((tG F j i).par (wire (fun t => F (iQ i t)))).seq (incG (Nat.size N))).cast (by
    funext x t; rfl)

/-- The colour of vertex `j`. -/
def colW (C : ColCirc n N col) (j : ℕ) : Gad ι (Fin (Nat.size n + 1)) (fun x =>
    C.g (fun p => incF (decide (∃ q : Fin n, q.val < j ∧ ofBits (fun t => x (F (iP q t))) =
      p.1.val)) (fun t => x (F (iQ p.1 t))) p.2)) :=
  ((vec n (fun i => vertW F j i)).seq C.G).cast (by funext x t; rfl)

/-- The colour value of vertex `j` from field bits. -/
def colV (C : ColCirc n N col) (y : FI n N → Bool) (j : ℕ) : ℕ :=
  ofBits (C.g (fun p => incF (decide (∃ q : Fin n, q.val < j ∧ pV y q = p.1.val))
    (fun t => y (iQ p.1 t)) p.2))

lemma colW_fn (C : ColCirc n N col) (x : ι → Bool) (j : ℕ) :
    ofBits (C.g (fun p => incF (decide (∃ q : Fin n, q.val < j ∧
      ofBits (fun t => x (F (iP q t))) = p.1.val)) (fun t => x (F (iQ p.1 t))) p.2)) =
    colV C (fun z => x (F z)) j := rfl

/-- **The colour word of vertex `j ≤ e` is `col (vert x j)`.** -/
theorem colV_eq (C : ColCirc n N col) {y : FI n N → Bool} {x : Node n} (hr : Rep y x)
    (hv : Valid N x) {j : ℕ} (hj : j ≤ x.e) : colV C y j = col (vert x j) := by
  have ht : ∀ i : Fin n, (∃ q : Fin n, q.val < j ∧ pV y q = i.val) ↔ (x.π.symm i).val < j :=
    fun i => by
      constructor
      · rintro ⟨q, hq, he⟩
        have : x.π q = i := Fin.ext (by rw [← hr.p q]; exact he)
        rw [← this, Equiv.symm_apply_apply]; exact hq
      · intro h
        exact ⟨x.π.symm i, h, by rw [hr.p, Equiv.apply_symm_apply]⟩
  have hvert : ∀ i : Fin n, ofBits (incF (decide (∃ q : Fin n, q.val < j ∧ pV y q = i.val))
      (fun t => y (iQ i t))) = vert x j i := fun i => by
    have hd : decide (∃ q : Fin n, q.val < j ∧ pV y q = i.val) = decide ((x.π.symm i).val < j) := by
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_iff]; exact ht i
    have hle := hv.vert_le hj i
    have hq : ofBits (fun t => y (iQ i t)) = x.q i := hr.q i
    rw [ofBits_incF _ _ ?_]
    · rw [hq, vert, hd]
      by_cases h : (x.π.symm i).val < j <;> simp [h]
    · rw [hq]
      have : vert x j i = x.q i + (decide (∃ q : Fin n, q.val < j ∧ pV y q = i.val)).toNat := by
        rw [vert, hd]; by_cases h : (x.π.symm i).val < j <;> simp [h]
      rw [← this]
      exact lt_of_le_of_lt hle (Nat.lt_size_self N)
  unfold colV
  rw [C.spec _ (fun i => by rw [hvert]; exact hv.vert_le hj i)]
  congr 1
  funext i
  exact hvert i

/-- **The shared colour stage**: the fields and the colours of the vertices `0, …, n`. -/
def colStage (C : ColCirc n N col) :
    Gad (FI n N) (FI n N ⊕ (Fin (n + 1) × Fin (Nat.size n + 1)))
      (fun y => Sum.elim y (fun p => C.g (fun r => incF (decide (∃ q : Fin n, q.val < p.1.val ∧
        ofBits (fun t => y (iP q t)) = r.1.val)) (fun t => y (iQ r.1 t)) r.2) p.2)) :=
  keep (vec (n + 1) (fun j => colW id C j.val))

end WeakCirc
end Lemmata.PolyhedralPPAD
