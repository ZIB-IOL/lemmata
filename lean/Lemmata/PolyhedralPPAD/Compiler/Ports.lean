module

public import Lemmata.PolyhedralPPAD.Compiler.Pad

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Replicated ports

Manuscript: Section 8, "Rows of arity three and replicated ports", equation `eq:gainlift`.

Input: a row system `S` and an integer matrix `k : V → V → ℤ`. The *bilinear gain* of
replacing `p` by `q` is

  `Λ_k(p, q) = ∑_{i,j} k i j · (q i − p i) · p j`.

For each of the `|k i j|` units of the pair `(i, j)` create a target port, a fresh copy of
`p_i` if `k i j > 0` and of the complement `p̄_i` if `k i j < 0`, and a source port, a fresh
copy of `p_j`. A complement `p̄` of `p` is a variable with the row `p + p̄ = 1`, and a fresh
copy of `p` is a variable `p'` with the row `p' + p̄ = 1`. The matching has a single one from
each target port to its source port.

`gain_ports` is `eq:gainlift`: at every solution of the extended system the matched gain
equals `Λ_k` of the original variables. `QuadInput.build`, `QuadInput.decode` and
`QuadInput.sound` compose this with the three-colour compiler: a point of `P_H` with
normalized gap at most `ρ` decodes to a solution `p` of `S` with `Λ_k(p, q) ≤ ρ n` for every
solution `q`, and `n` is bounded explicitly (`QuadInput.build_card`).
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Compiler

/-- The bilinear gain `Λ_k(p, q) = ∑_{i,j} k i j (q i − p i) p j`. -/
def bilinGain {V : Type} [Fintype V] (k : V → V → ℤ) (p q : V → ℝ) : ℝ :=
  ∑ i, ∑ j, (k i j : ℝ) * (q i - p i) * p j

namespace Ports

variable (S : RowSys) (k : S.V → S.V → ℤ)

abbrev Unit' := Σ ij : S.V × S.V, Fin (k ij.1 ij.2).natAbs

abbrev V' := S.V ⊕ S.V ⊕ Unit' S k ⊕ Unit' S k
abbrev R' := S.R ⊕ S.V ⊕ Unit' S k ⊕ Unit' S k
abbrev O' := S.O ⊕ (S.V × Fin 2) ⊕ (Unit' S k × Fin 2) ⊕ (Unit' S k × Fin 2)

instance : DecidableEq (Unit' S k) := fun a b => by
  unfold Unit'; exact inferInstance

variable {S k}

/-- Original, complement, target and source variables. -/
abbrev orig (v : S.V) : V' S k := .inl v
abbrev comp (v : S.V) : V' S k := .inr (.inl v)
abbrev tgt (u : Unit' S k) : V' S k := .inr (.inr (.inl u))
abbrev srcv (u : Unit' S k) : V' S k := .inr (.inr (.inr u))

variable (S k)

def var' : O' S k → V' S k
  | .inl o => orig (S.var o)
  | .inr (.inl (v, j)) => if j = 0 then orig v else comp v
  | .inr (.inr (.inl (u, j))) =>
      if j = 0 then tgt u else if 0 < k u.1.1 u.1.2 then comp u.1.1 else orig u.1.1
  | .inr (.inr (.inr (u, j))) => if j = 0 then srcv u else comp u.1.2

def row' : O' S k → R' S k
  | .inl o => .inl (S.row o)
  | .inr (.inl (v, _)) => .inr (.inl v)
  | .inr (.inr (.inl (u, _))) => .inr (.inr (.inl u))
  | .inr (.inr (.inr (u, _))) => .inr (.inr (.inr u))

abbrev portSys : RowSys where
  V := V' S k
  R := R' S k
  O := O' S k
  var := var' S k
  row := row' S k

/-- The port matching: target `u` reads source `u`. -/
def M : Matching (V' S k) where
  src
    | .inr (.inr (.inl u)) => some (srcv u)
    | _ => none
  inj a a' j h h' := by
    rcases a with _ | _ | u | _ <;> simp at h
    rcases a' with _ | _ | u' | _ <;> simp at h'
    subst h; simp only [Sum.inr.injEq] at h'; rw [h']
  sq_zero a j h := by
    rcases a with _ | _ | u | _ <;> simp at h
    subst h; rfl

variable {S k}

/-! ### Row sums -/

lemma sum_orig {β : Type} [AddCommMonoid β] (g : O' S k → β) (r : S.R) :
    ∑ o ∈ univ.filter (fun o => row' S k o = .inl r), g o =
      ∑ o ∈ univ.filter (fun o => S.row o = r), g (.inl o) := by
  rw [sum_filter, Fintype.sum_sum_type, sum_filter]
  simp [row']

lemma sum_comp {β : Type} [AddCommMonoid β] (g : O' S k → β) (v : S.V) :
    ∑ o ∈ univ.filter (fun o => row' S k o = .inr (.inl v)), g o =
      g (.inr (.inl (v, 0))) + g (.inr (.inl (v, 1))) := by
  rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [row', reduceCtorEq, if_false, sum_const_zero, zero_add, Sum.inr.injEq,
    Sum.inl.injEq]
  rw [Fintype.sum_sum_type]
  simp only [reduceCtorEq, if_false, sum_const_zero, add_zero]
  rw [Fintype.sum_prod_type, sum_eq_single v]
  · simp [Fin.sum_univ_two]
  · intro w _ hw; simp [hw]
  · simp

lemma sum_tgt {β : Type} [AddCommMonoid β] (g : O' S k → β) (u : Unit' S k) :
    ∑ o ∈ univ.filter (fun o => row' S k o = .inr (.inr (.inl u))), g o =
      g (.inr (.inr (.inl (u, 0)))) + g (.inr (.inr (.inl (u, 1)))) := by
  rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [row', reduceCtorEq, if_false, sum_const_zero, zero_add, add_zero, Sum.inr.injEq,
    Sum.inl.injEq]
  rw [Fintype.sum_prod_type, sum_eq_single u]
  · simp [Fin.sum_univ_two]
  · intro w _ hw; simp [hw]
  · simp

lemma sum_src {β : Type} [AddCommMonoid β] (g : O' S k → β) (u : Unit' S k) :
    ∑ o ∈ univ.filter (fun o => row' S k o = .inr (.inr (.inr u))), g o =
      g (.inr (.inr (.inr (u, 0)))) + g (.inr (.inr (.inr (u, 1)))) := by
  rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [row', reduceCtorEq, if_false, sum_const_zero, zero_add, Sum.inr.injEq]
  rw [Fintype.sum_prod_type, sum_eq_single u]
  · simp [Fin.sum_univ_two]
  · intro w _ hw; simp [hw]
  · simp

/-! ### Solutions -/

/-- Restriction to the original variables. -/
def restrict (P : V' S k → ℝ) : S.V → ℝ := fun v => P (orig v)

/-- The values forced by the rows of the extended system. -/
lemma forced {P : V' S k → ℝ} (hP : (portSys S k).Sol P) :
    (∀ v, P (comp v) = 1 - P (orig v)) ∧
      (∀ u : Unit' S k, P (tgt u) =
        if 0 < k u.1.1 u.1.2 then P (orig u.1.1) else 1 - P (orig u.1.1)) ∧
      ∀ u : Unit' S k, P (srcv u) = P (orig u.1.2) := by
  have hc : ∀ v, P (comp v) = 1 - P (orig v) := by
    intro v
    have h := hP.2 (.inr (.inl v))
    have e := sum_comp (S := S) (k := k) (fun o => P (var' S k o)) v
    have := e.symm.trans h
    simp only [var'] at this
    simp at this
    linarith
  refine ⟨hc, fun u => ?_, fun u => ?_⟩
  · have h := hP.2 (.inr (.inr (.inl u)))
    have e := sum_tgt (S := S) (k := k) (fun o => P (var' S k o)) u
    have := e.symm.trans h
    simp only [var'] at this
    simp only [if_true, Fin.one_eq_zero_iff, one_ne_zero, if_false] at this
    split_ifs at this ⊢ with h0
    · rw [hc] at this; linarith
    · linarith
  · have h := hP.2 (.inr (.inr (.inr u)))
    have e := sum_src (S := S) (k := k) (fun o => P (var' S k o)) u
    have := e.symm.trans h
    simp only [var'] at this
    simp only [if_true, Fin.one_eq_zero_iff, one_ne_zero, if_false] at this
    rw [hc] at this; linarith

theorem restrict_sol {P : V' S k → ℝ} (hP : (portSys S k).Sol P) : S.Sol (restrict P) := by
  refine ⟨fun v => hP.1 _, fun r => ?_⟩
  have h := hP.2 (.inl r)
  have e := sum_orig (S := S) (k := k) (fun o => P (var' S k o)) r
  exact (by simpa [restrict, var'] using e.symm.trans h)

/-- Extension of an original solution. -/
def extend (q : S.V → ℝ) : V' S k → ℝ
  | .inl v => q v
  | .inr (.inl v) => 1 - q v
  | .inr (.inr (.inl u)) => if 0 < k u.1.1 u.1.2 then q u.1.1 else 1 - q u.1.1
  | .inr (.inr (.inr u)) => q u.1.2

theorem extend_sol {q : S.V → ℝ} (hq : S.Sol q) : (portSys S k).Sol (extend q) := by
  have hb := hq.1
  refine ⟨fun v => ?_, fun r' => ?_⟩
  · rcases v with v | v | u | u
    · exact hb v
    · simp only [extend]; constructor <;> linarith [hb v]
    · simp only [extend]; split_ifs <;> constructor <;> linarith [hb u.1.1]
    · exact hb _
  · rcases r' with r | v | u | u
    · show ∑ o ∈ univ.filter (fun o => row' S k o = .inl r), extend q (var' S k o) = 1
      rw [sum_orig]; simpa [var', extend] using hq.2 r
    · show ∑ o ∈ univ.filter (fun o => row' S k o = .inr (.inl v)), extend q (var' S k o) = 1
      rw [sum_comp]; simp [var', extend]
    · show ∑ o ∈ univ.filter (fun o => row' S k o = .inr (.inr (.inl u))),
        extend q (var' S k o) = 1
      rw [sum_tgt]; simp only [var', extend]
      by_cases h0 : 0 < k u.1.1 u.1.2 <;> simp [h0]
    · show ∑ o ∈ univ.filter (fun o => row' S k o = .inr (.inr (.inr u))),
        extend q (var' S k o) = 1
      rw [sum_src]; simp [var', extend]

theorem restrict_extend (q : S.V → ℝ) : restrict (extend (k := k) q) = q := rfl

/-! ### The gain identity `eq:gainlift` -/

lemma M_apply (P : V' S k → ℝ) (a : V' S k) :
    (M S k).apply P a = match a with
      | .inr (.inr (.inl u)) => P (srcv u)
      | _ => 0 := by
  rcases a with _ | _ | u | _ <;> rfl

/-- `eq:gainlift`: at solutions the matched gain is `Λ_k` of the original variables. -/
theorem gain_ports {P Q : V' S k → ℝ} (hP : (portSys S k).Sol P) (hQ : (portSys S k).Sol Q) :
    Gain (M S k) P Q = bilinGain k (restrict P) (restrict Q) := by
  obtain ⟨-, htP, hsP⟩ := forced hP
  obtain ⟨-, htQ, -⟩ := forced hQ
  unfold Gain dot
  simp only [M_apply]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  dsimp only
  simp only [mul_zero, sum_const_zero, zero_add, add_zero]
  rw [Fintype.sum_sigma]
  unfold bilinGain
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply]
  have hu : ∀ u : Fin (k i j).natAbs,
      (Q (tgt ⟨(i, j), u⟩) - P (tgt ⟨(i, j), u⟩)) * P (srcv ⟨(i, j), u⟩) =
        (if 0 < k i j then 1 else -1) * (Q (orig i) - P (orig i)) * P (orig j) := by
    intro u
    rw [htP, htQ, hsP]
    dsimp only
    split_ifs <;> ring
  rw [sum_congr rfl fun u _ => hu u, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold restrict
  rcases lt_trichotomy (k i j) 0 with h | h | h
  · rw [if_neg (by omega)]
    have : ((k i j).natAbs : ℝ) = -(k i j : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast h)]
    rw [this]; ring
  · simp [h]
  · rw [if_pos h]
    have : ((k i j).natAbs : ℝ) = (k i j : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast h)]
    rw [this]; ring

/-! ### Sizes -/

lemma size_ext_orig (r : S.R) : (portSys S k).size (.inl r) = S.size r := by
  unfold RowSys.size
  rw [card_eq_sum_ones, card_eq_sum_ones]
  exact sum_orig (S := S) (k := k) (fun _ => 1) r

lemma size_ext (r' : R' S k) (hpos : ∀ r, 1 ≤ S.size r) (hle : ∀ r, S.size r ≤ 3) :
    1 ≤ (portSys S k).size r' ∧ (portSys S k).size r' ≤ 3 := by
  rcases r' with r | v | u | u
  · rw [size_ext_orig]; exact ⟨hpos r, hle r⟩
  · unfold RowSys.size; rw [card_eq_sum_ones]
    show 1 ≤ ∑ o ∈ univ.filter (fun o => row' S k o = .inr (.inl v)), 1 ∧ _
    rw [sum_comp]; omega
  · unfold RowSys.size; rw [card_eq_sum_ones]
    show 1 ≤ ∑ o ∈ univ.filter (fun o => row' S k o = .inr (.inr (.inl u))), 1 ∧ _
    rw [sum_tgt]; omega
  · unfold RowSys.size; rw [card_eq_sum_ones]
    show 1 ≤ ∑ o ∈ univ.filter (fun o => row' S k o = .inr (.inr (.inr u))), 1 ∧ _
    rw [sum_src]; omega

/-- Number of port units. -/
def units (k : S.V → S.V → ℤ) : ℕ := ∑ i, ∑ j, (k i j).natAbs

lemma card_unit : Fintype.card (Unit' S k) = units k := by
  simp [Fintype.card_sigma, units, Fintype.sum_prod_type]

end Ports

/-! ### The composed compiler for bilinear gains -/

open Ports

/-- Input: a row system with rows of size one to three, an integer matrix `k` and an integral
solution. -/
structure QuadInput where
  S : RowSys
  k : S.V → S.V → ℤ
  size_pos : ∀ r, 1 ≤ S.size r
  size_le : ∀ r, S.size r ≤ 3
  p0 : S.V → Bool
  p0_sol : S.Sol fun v => if p0 v then 1 else 0

namespace QuadInput

variable (I : QuadInput)

/-- The input of the three-colour compiler. -/
noncomputable def toCompilerInput : CompilerInput where
  S := portSys I.S I.k
  Mv := M I.S I.k
  size_pos r := (size_ext r I.size_pos I.size_le).1
  size_le r := (size_ext r I.size_pos I.size_le).2
  p0 := fun v => decide (extend (k := I.k) (fun v => if I.p0 v then (1 : ℝ) else 0) v = 1)
  p0_sol := by
    have h := extend_sol (S := I.S) (k := I.k) I.p0_sol
    have : (fun v => if decide (extend (k := I.k) (fun v => if I.p0 v then (1 : ℝ) else 0) v = 1)
        then (1 : ℝ) else 0) = extend (k := I.k) (fun v => if I.p0 v then (1 : ℝ) else 0) := by
      funext v
      have h01 : extend (k := I.k) (fun v => if I.p0 v then (1 : ℝ) else 0) v = 0 ∨
          extend (k := I.k) (fun v => if I.p0 v then (1 : ℝ) else 0) v = 1 := by
        rcases v with v | v | u | u <;> simp only [extend] <;> (try split_ifs) <;> simp
      rcases h01 with h' | h' <;> simp [h']
    show (portSys I.S I.k).Sol _
    rw [this]; exact h

/-- **Construction**: the class (1) instance. -/
noncomputable def build : MatchingInstance := I.toCompilerInput.build

/-- **Decoder**. -/
noncomputable def decode (x : Fin I.build.H.ne → ℝ) : I.S.V → ℝ :=
  Ports.restrict (S := I.S) (k := I.k) (I.toCompilerInput.decode x)

theorem build_card : I.build.H.ne ≤
    19 * (3 * Fintype.card I.S.O + 12 * Fintype.card I.S.V + 18 * units I.k + 8) := by
  have h := I.toCompilerInput.build_card
  have hO : Fintype.card (O' I.S I.k) = Fintype.card I.S.O + 2 * Fintype.card I.S.V +
      4 * units I.k := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_unit]; ring
  have hV : Fintype.card (V' I.S I.k) = 2 * Fintype.card I.S.V + 2 * units I.k := by
    simp only [Fintype.card_sum, card_unit]; ring
  have : I.build.H.ne ≤ 19 * (3 * Fintype.card (O' I.S I.k) +
      3 * Fintype.card (V' I.S I.k) + 8) := h
  rw [hO, hV] at this
  omega

/-- **Soundness**: a point of `P_H` with normalized gap at most `ρ` decodes to a solution of
`S` whose bilinear gain against every solution is at most `ρ n`. -/
theorem sound {x : Fin I.build.H.ne → ℝ} {ρ : ℝ}
    (hx : x ∈ I.build.H.matchingPolytope)
    (hgap : GapLE I.build.H.matchingPolytope I.build.M x ρ) :
    I.S.Sol (I.decode x) ∧
      ∀ q, I.S.Sol q → bilinGain I.k (I.decode x) q ≤ ρ * I.build.H.ne := by
  obtain ⟨hs, hg⟩ := I.toCompilerInput.sound hx hgap
  refine ⟨restrict_sol hs, fun q hq => ?_⟩
  have hq' := extend_sol (S := I.S) (k := I.k) hq
  have := hg _ hq'
  have e := gain_ports hs hq'
  rw [restrict_extend] at e
  have e' : Gain I.toCompilerInput.Mv (I.toCompilerInput.decode x) (extend q) =
      bilinGain I.k (I.decode x) q := e
  rw [e'] at this
  exact this

end QuadInput

end Lemmata.PolyhedralPPAD.Compiler
