module

public import Lemmata.PolyhedralPPAD.Complexity.GadgetRCWord
public import Lemmata.PolyhedralPPAD.Complexity.GadgetMore

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Relocatable codes of the constant comparators and of word selection

A constant `v` of width `w` enters a code as a bit list `bs` with `bs[t] = toBits w v t` and the
flag `c = decide (v < 2^w)`; producing `(bs, c)` from a unary `v` or a binary `N` is separate
arithmetic. The inputs are kept by `wireR (List.range M)`, so a bound `M` on the input numbers
`ei` is a parameter.

* `constWR`: `rep_constW'`; `eqCGR`, `ltCGR`, `gtCGR`: **`rep_eqCG`**, **`rep_ltCG`**,
  **`rep_gtCG`**; `selWR`: **`rep_selW`**.
-/

namespace Lemmata.PolyhedralPPAD
namespace Circ

open WeakBits

variable {ι : Type}

/-- A constant word from its bits. -/
def constWR (bs : List Bool) (w : ℕ) : RC := famR fun i : Fin w => constR (bs.getD i false)

theorem rep_constW' {w v : ℕ} {bs : List Bool} (hbs : ∀ t : Fin w, bs.getD t false = toBits w v t)
    (ei : ι → ℕ) : Rep (constW (ι := ι) w v) ei Fin.val (constWR bs w) :=
  (rep_constW w v ei).congr rfl (by simp only [constWR, hbs])

/-- The inputs kept, followed by the constant. -/
theorem rep_keepConst {w v M : ℕ} {bs : List Bool} {ei : ι → ℕ} (hM : ∀ i, ei i < M)
    (hbs : ∀ t : Fin w, bs.getD t false = toBits w v t) :
    Rep ((wire (id : ι → ι)).par (constW (ι := ι) w v)) ei (Sum.elim ei (fun t => M + t.val))
      (parR (wireR (List.range M)) (constWR bs w)) :=
  ((Rep.wire (eκ := ei) (m := List.range M) (r := (id : ι → ι)) fun j => by simp [hM j]).par
    (rep_constW' hbs ei)).congr (by simp [wireR]) rfl

/-- The code of `eqCG w a v`. -/
def eqCGR (M w : ℕ) (la : List ℕ) (bs : List Bool) (c : Bool) : RC :=
  if c then seqR (parR (wireR (List.range M)) (constWR bs w))
    (eqR w la (List.ofFn fun t : Fin w => M + t.val)) else constR false

/-- The code of `ltCG w a v`. -/
def ltCGR (M w : ℕ) (la : List ℕ) (bs : List Bool) (c : Bool) : RC :=
  if c then seqR (parR (wireR (List.range M)) (constWR bs w))
    (ltR w la (List.ofFn fun t : Fin w => M + t.val)) else constR true

/-- The code of `gtCG w a v`. -/
def gtCGR (M w : ℕ) (la : List ℕ) (bs : List Bool) (c : Bool) : RC :=
  if c then seqR (parR (wireR (List.range M)) (constWR bs w))
    (ltR w (List.ofFn fun t : Fin w => M + t.val) la) else constR false

section
variable {w v M : ℕ} {a : Fin w → ι} {ei : ι → ℕ} {bs : List Bool} {c : Bool}

theorem rep_eqCG (hM : ∀ i, ei i < M) (hbs : ∀ t : Fin w, bs.getD t false = toBits w v t)
    (hc : c = decide (v < 2 ^ w)) :
    Rep (eqCG w a v) ei (fun _ => 0) (eqCGR M w (List.ofFn (ei ∘ a)) bs c) := by
  unfold eqCG eqCGR
  by_cases h : v < 2 ^ w
  · rw [dite_eq_left h, ite_eq_left (by simpa [h] using hc)]
    exact Rep.cast ((rep_keepConst hM hbs).seq (rep_eqG w _ _ _)) _
  · rw [dite_eq_right h, ite_eq_right (by simpa [h] using hc)]
    exact Rep.cast (rep_constG false ei) _

theorem rep_ltCG (hM : ∀ i, ei i < M) (hbs : ∀ t : Fin w, bs.getD t false = toBits w v t)
    (hc : c = decide (v < 2 ^ w)) :
    Rep (ltCG w a v) ei (fun _ => 0) (ltCGR M w (List.ofFn (ei ∘ a)) bs c) := by
  unfold ltCG ltCGR
  by_cases h : v < 2 ^ w
  · rw [dite_eq_left h, ite_eq_left (by simpa [h] using hc)]
    exact Rep.cast ((rep_keepConst hM hbs).seq (rep_ltG w _ _ _)) _
  · rw [dite_eq_right h, ite_eq_right (by simpa [h] using hc)]
    exact Rep.cast (rep_constG true ei) _

theorem rep_gtCG (hM : ∀ i, ei i < M) (hbs : ∀ t : Fin w, bs.getD t false = toBits w v t)
    (hc : c = decide (v < 2 ^ w)) :
    Rep (gtCG w a v) ei (fun _ => 0) (gtCGR M w (List.ofFn (ei ∘ a)) bs c) := by
  unfold gtCG gtCGR
  by_cases h : v < 2 ^ w
  · rw [dite_eq_left h, ite_eq_left (by simpa [h] using hc)]
    exact Rep.cast ((rep_keepConst hM hbs).seq (rep_ltG w _ _ _)) _
  · rw [dite_eq_right h, ite_eq_right (by simpa [h] using hc)]
    exact Rep.cast (rep_constG false ei) _

end

/-! ### Selection -/

/-- The code of `selW n w wa A Q`: constants `bs i`, flags `cs i` for `i < n`. -/
def selWR (M n w wa : ℕ) (lA : List ℕ) (bs : Fin n → List Bool) (cs : Fin n → Bool)
    (lQ : Fin n → Fin w → ℕ) : RC :=
  seqR (parR (wireR (List.range M)) (famR fun i => eqCGR M wa lA (bs i) (cs i)))
    (famR fun t => seqR (famR fun i => gateR 0 (M + i.val) (lQ i t)) (foldR (gateR 1 0 1) (constR false) n))

/-- **`selW` is `selWR`.** -/
theorem rep_selW {n w wa M : ℕ} {A : Fin wa → ι} {Q : Fin n → Fin w → ι} {ei : ι → ℕ}
    (hM : ∀ i, ei i < M) {bs : Fin n → List Bool}
    (hbs : ∀ i (t : Fin wa), (bs i).getD t false = toBits wa i.val t) {cs : Fin n → Bool}
    (hcs : ∀ i, cs i = decide (i.val < 2 ^ wa)) :
    Rep (selW n w wa A Q) ei Fin.val
      (selWR M n w wa (List.ofFn (ei ∘ A)) bs cs (fun i t => ei (Q i t))) := by
  unfold selW selWR
  apply Rep.cast
  have h1 := ((Rep.wire (eκ := ei) (m := List.range M) (r := (id : ι → ι)) fun j => by
    simp [hM j]).par (Rep.vec 1 n _ _ (fun i => (rep_eqCG (a := A) hM (hbs i) (hcs i)).trim1)
      (fun _ => rfl))).congr (eo' := Sum.elim ei (fun p : Fin n × Unit => M + p.1.val))
    (by funext z; rcases z with z | ⟨i, _⟩ <;> simp [wireR]) rfl
  refine h1.seq ?_
  exact (rep_vec1 (fun t => (rep_vec1 (fun i => rep_andG (Sum.inr (i, ())) (Sum.inl (Q i t))
    (Sum.elim ei (fun p : Fin n × Unit => M + p.1.val)))).seq (rep_anyG n))).congr rfl rfl

end Circ
end Lemmata.PolyhedralPPAD
