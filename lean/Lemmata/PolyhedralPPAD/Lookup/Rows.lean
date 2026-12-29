module

public import Lemmata.PolyhedralPPAD.Lookup.Decode
public import Lemmata.PolyhedralPPAD.Coding.Lines
public import Lemmata.PolyhedralPPAD.Assembly.Eqn

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The lookup polytope as linear equations

Manuscript: Section 5.3, the lookup polytope, and Section 8, "Rows of arity three": "The
lookup systems are written with such rows … Marginal relations, branch totals and the visible
outputs are expressed in this way. In a deterministic lift every variable, including partial
sums and complements, takes a value in `{0,1}`."

Variables (`LkV`): branch weights `W β`, site tables `T β i a`, line tables `L β ℓ f` (on the
Reed–Solomon words of every axis line, per branch, as in the manuscript), predicate tables
`P β π pat`, a pinned one `pin`, and the visible outputs with complements `O o b`.
The family `eqs` is the following list of equations.

* `∑_β W β = 1`; `∑_a T β i a = W β`; `∑_{f(t)=a} L β ℓ f = T β (ℓ t) a`.
* `T β i a + pin = pin` for every excluded entry (`allowT`: information sites carry bits,
  padding carries `0`, and stage and addressed bits are prescribed by `β`).
* `∑_{pat_k = b} P β π pat = T β (site of argument k) (b)`; `P β π pat + pin = pin` for patterns
  the predicate rejects; `pin = 1`.
* For every output, `∑_{S_o} (masses) + Ō = 1` and `O + Ō = 1`.

`toPt_OK`: every nonnegative solution gives a point of the lookup polytope (`Pt.OK`), whose
outputs are the output variables (`out_cb` etc.). `lift_holds`: the deterministic lift of a
valid label is a zero-one solution whose primary output is its code word (`lift_cb`).
-/

open Finset Function

namespace Lemmata.PolyhedralPPAD.Lookup

open Coding LG Asm
open Lemmata.PolyhedralPPAD (ndot dot)

namespace Enc

variable {Γ : LocalGraph} (𝔈 : Enc Γ)

lemma emb_inj' {F : Type} [Field F] {k : ℕ} {lam : Fin k → F} (h : Injective lam) :
    ∀ n, Injective (emb lam n)
  | 0 => fun _ _ _ => rfl
  | n + 1 => fun x y hxy => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
    exact Prod.ext (emb_inj' h n h1) (h h2)

/-- The Reed–Solomon words of degree `< κ` on `F`. -/
abbrev RSW : Type := {f : 𝔈.F → 𝔈.F // f ∈ rsCode 𝔈.κ}

noncomputable instance : Fintype 𝔈.RSW := Fintype.ofFinite _

/-- The rank of a Reed–Solomon word: its table of values, in the order `numF` of `F`. -/
instance instRankedRSW : Ranked 𝔈.RSW where
  rk f := Ranked.rk (fun i : Fin (Fintype.card 𝔈.F) => f.1 (𝔈.numF i))
  inj f g h := by
    have h' := Ranked.inj h
    refine Subtype.ext (funext fun x => ?_)
    have := congrFun h' (𝔈.numF.symm x)
    simpa using this

/-- The constant word. -/
def cw (a : 𝔈.F) : 𝔈.RSW := ⟨fun _ => a, ⟨Polynomial.C a, by simpa using 𝔈.hκ, by simp⟩⟩

/-- Output kinds: `(0, i)` primary, `(1, i)` successor, `(2, i)` predecessor; flags. -/
abbrev OutK : Type := (Fin 3 × Fin 𝔈.m) ⊕ Bool

/-- The variables of a lookup block. -/
abbrev LkV : Type :=
  Branch Γ ⊕ (Branch Γ × Sites 𝔈.F 𝔈.κ × 𝔈.F) ⊕ (Branch Γ × Line 𝔈.F 𝔈.κ × 𝔈.RSW) ⊕
    (Σ β : Branch Γ, Fin (Γ.preds β.1).length × (Fin 3 → Bool)) ⊕ Unit ⊕ (𝔈.OutK × Bool)

noncomputable instance instDecOutK : DecidableEq 𝔈.OutK := inferInstance
noncomputable instance instDecLkV : DecidableEq 𝔈.LkV :=
  @instDecidableEqSum _ _ inferInstance <| @instDecidableEqSum _ _ inferInstance <|
    @instDecidableEqSum _ _ inferInstance <| @instDecidableEqSum _ _ inferInstance <|
      @instDecidableEqSum _ _ inferInstance (@instDecidableEqProd _ _ (instDecOutK 𝔈) _)
noncomputable instance instFinLkV : Fintype 𝔈.LkV :=
  @instFintypeSum _ _ inferInstance <| @instFintypeSum _ _ inferInstance <|
    @instFintypeSum _ _ inferInstance <| @instFintypeSum _ _ inferInstance <|
      @instFintypeSum _ _ inferInstance inferInstance

variable {𝔈}

def vW (β : Branch Γ) : 𝔈.LkV := Sum.inl β
def vT (β : Branch Γ) (i : Sites 𝔈.F 𝔈.κ) (a : 𝔈.F) : 𝔈.LkV := Sum.inr (Sum.inl (β, i, a))
def vL (β : Branch Γ) (ℓ : Line 𝔈.F 𝔈.κ) (f : 𝔈.RSW) : 𝔈.LkV :=
  Sum.inr (Sum.inr (Sum.inl (β, ℓ, f)))
def vP (β : Branch Γ) (π : Fin (Γ.preds β.1).length) (pat : Fin 3 → Bool) : 𝔈.LkV :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨β, π, pat⟩)))
def vPin : 𝔈.LkV := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
def vO (o : 𝔈.OutK) (b : Bool) : 𝔈.LkV := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (o, b)))))

@[simps] def eW : Branch Γ ↪ 𝔈.LkV := ⟨vW, fun _ _ h => Sum.inl_injective h⟩
@[simps] def eT (β : Branch Γ) (i : Sites 𝔈.F 𝔈.κ) : 𝔈.F ↪ 𝔈.LkV :=
  ⟨vT β i, fun _ _ h => by simpa [vT] using h⟩
@[simps] def eT2 (i : Sites 𝔈.F 𝔈.κ) : Branch Γ × 𝔈.F ↪ 𝔈.LkV :=
  ⟨fun x => vT x.1 i x.2, fun x y h => by
    simp only [vT, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.2⟩
@[simps] def eL (β : Branch Γ) (ℓ : Line 𝔈.F 𝔈.κ) : 𝔈.RSW ↪ 𝔈.LkV :=
  ⟨vL β ℓ, fun _ _ h => by simpa [vL] using h⟩
@[simps] def eP (β : Branch Γ) (π : Fin (Γ.preds β.1).length) : (Fin 3 → Bool) ↪ 𝔈.LkV :=
  ⟨vP β π, fun _ _ h => by simpa [vP] using h⟩

variable (𝔈)

/-- An entry of a site table that the lookup polytope allows, for a bit. -/
def allowB (β : Branch Γ) (b : Bits Γ) (a : 𝔈.F) : Prop :=
  (a = 0 ∨ a = 1) ∧ (∀ j, b = Sum.inl j → a = 𝔈.bitF (stageBit β.1 j)) ∧
    (∀ k, b = Sum.inr ((Γ.rs β.1).a k) → a = 𝔈.bitF (β.2.1 k)) ∧
    (∀ k, b = Sum.inr ((Γ.rp β.1).a k) → a = 𝔈.bitF (β.2.2 k))

/-- An entry of a site table that the lookup polytope allows. -/
def allowT (β : Branch Γ) (i : Sites 𝔈.F 𝔈.κ) (a : 𝔈.F) : Prop :=
  (∀ b, 𝔈.site b = i → 𝔈.allowB β b a) ∧
    (∀ z, emb 𝔈.lam 𝔈.κ z = i → (∀ b, 𝔈.info b ≠ z) → a = 0)

/-- The translation of output kind `k`. -/
noncomputable def shift (k : Fin 3) (β : Branch Γ) : Sites 𝔈.F 𝔈.κ → 𝔈.F :=
  if k = 0 then 0 else if k = 1 then 𝔈.ES β else 𝔈.EP β

/-- The masses summed by an output. -/
noncomputable def outSet : 𝔈.OutK → Finset 𝔈.LkV
  | Sum.inl (k, i) => (univ.filter fun x : Branch Γ × 𝔈.F =>
      𝔈.χ (x.2 + 𝔈.shift k x.1 (𝔈.eK i).1) (𝔈.eK i).2 = 1).map (eT2 (𝔈.eK i).1)
  | Sum.inr true => (univ.filter fun β => exS β = true).map eW
  | Sum.inr false => (univ.filter fun β => exP β = true).map eW

/-- Equation indices. -/
abbrev LkE : Type :=
  Unit ⊕ (Branch Γ × Sites 𝔈.F 𝔈.κ) ⊕ (Branch Γ × Line 𝔈.F 𝔈.κ × 𝔈.F × 𝔈.F) ⊕
    {x : Branch Γ × Sites 𝔈.F 𝔈.κ × 𝔈.F // ¬ 𝔈.allowT x.1 x.2.1 x.2.2} ⊕
    (Σ β : Branch Γ, Fin (Γ.preds β.1).length × Fin 3 × Bool) ⊕
    {x : Σ β : Branch Γ, Fin (Γ.preds β.1).length × (Fin 3 → Bool) //
      ((Γ.preds x.1.1).get x.2.1).ok x.2.2 = false} ⊕ Unit ⊕ (𝔈.OutK × Bool)

noncomputable instance : Fintype 𝔈.LkE := by classical exact inferInstance
noncomputable instance : DecidableEq 𝔈.LkE := Classical.decEq _

/-- Left sides. -/
noncomputable def lhs : 𝔈.LkE → Finset 𝔈.LkV
  | Sum.inl () => univ.map eW
  | Sum.inr (Sum.inl (β, i)) => univ.map (eT β i)
  | Sum.inr (Sum.inr (Sum.inl (β, ℓ, t, a))) =>
      (univ.filter fun f : 𝔈.RSW => f.1 t = a).map (eL β ℓ)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl x))) => {vT x.1.1 x.1.2.1 x.1.2.2, vPin}
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨β, π, k, b⟩)))) =>
      (univ.filter fun pat : Fin 3 → Bool => pat k = b).map (eP β π)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))) => {vP x.1.1 x.1.2.1 x.1.2.2, vPin}
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))) => {vPin}
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (o, true))))))) =>
      insert (vO o false) (𝔈.outSet o)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (o, false))))))) =>
      {vO o true, vO o false}

/-- Right sides. -/
def rhs : 𝔈.LkE → Option 𝔈.LkV
  | Sum.inl () => none
  | Sum.inr (Sum.inl (β, _)) => some (vW β)
  | Sum.inr (Sum.inr (Sum.inl (β, ℓ, t, a))) => some (vT β (onLine ℓ t) a)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => some vPin
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨β, π, k, b⟩)))) =>
      some (vT β (𝔈.site (Sum.inr (((Γ.preds β.1).get π).p k))) (𝔈.bitF b))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))) => some vPin
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _))))) => none

lemma lhs_ne (e : 𝔈.LkE) : (𝔈.lhs e).Nonempty := by
  rcases e with ⟨⟩ | ⟨β, i⟩ | ⟨β, ℓ, t, a⟩ | x | ⟨β, π, k, b⟩ | x | ⟨⟩ | ⟨o, _ | _⟩
  · exact ⟨vW (Classical.arbitrary _), by simp [lhs, eW_apply]⟩
  · exact ⟨vT β i 0, by simp [lhs, eT_apply]⟩
  · exact ⟨_, mem_map_of_mem (eL β ℓ) (mem_filter.2 ⟨mem_univ (𝔈.cw a), rfl⟩)⟩
  · simp [lhs]
  · exact ⟨_, mem_map_of_mem (eP β π) (mem_filter.2 ⟨mem_univ (fun _ => b), rfl⟩)⟩
  · simp [lhs]
  · simp [lhs]
  · simp [lhs]
  · simp [lhs]

/-- The equations of a lookup block. -/
noncomputable def eqs : EqFam 𝔈.LkV where
  E := 𝔈.LkE
  lhs := 𝔈.lhs
  rhs := 𝔈.rhs
  ne := 𝔈.lhs_ne

/-! ### Extraction -/

variable {𝔈}

/-- The point of the lookup polytope carried by an assignment. -/
def toPt (a : 𝔈.LkV → ℝ) : 𝔈.Pt where
  w β := a (vW β)
  T β i x := a (vT β i x)
  P β π pat := a (vP β π pat)

section Extract

variable {a : 𝔈.LkV → ℝ} (ha : ∀ x, 0 ≤ a x) (hQ : 𝔈.eqs.Holds a)
include hQ

lemma eq_at (e : 𝔈.LkE) : ∑ x ∈ 𝔈.lhs e, a x = 𝔈.eqs.val a e := hQ e

lemma pin_one : a vPin = 1 := by
  have := eq_at hQ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))
  simpa [lhs, EqFam.val, eqs, rhs] using this

lemma zero_of_excl {β : Branch Γ} {i : Sites 𝔈.F 𝔈.κ} {x : 𝔈.F} (h : ¬ 𝔈.allowT β i x) :
    a (vT β i x) = 0 := by
  have := eq_at hQ (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(β, i, x), h⟩))))
  have hne : (vT β i x : 𝔈.LkV) ≠ vPin := by simp [vT, vPin]
  simp only [lhs, eqs, EqFam.val, rhs] at this
  rw [sum_pair hne] at this
  linarith

lemma P_zero {β : Branch Γ} {π : Fin (Γ.preds β.1).length} {pat : Fin 3 → Bool}
    (h : ((Γ.preds β.1).get π).ok pat = false) : a (vP β π pat) = 0 := by
  have := eq_at hQ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
    (Sum.inl ⟨⟨β, π, pat⟩, h⟩))))))
  have hne : (vP β π pat : 𝔈.LkV) ≠ vPin := by simp [vP, vPin]
  simp only [lhs, eqs, EqFam.val, rhs] at this
  rw [sum_pair hne] at this
  linarith

lemma T_sum' (β : Branch Γ) (i : Sites 𝔈.F 𝔈.κ) : ∑ x, a (vT β i x) = a (vW β) := by
  have := eq_at hQ (Sum.inr (Sum.inl (β, i)))
  simpa [lhs, eqs, EqFam.val, rhs, eT_apply] using this

lemma W_sum' : ∑ β, a (vW β) = 1 := by
  have := eq_at hQ (Sum.inl ())
  simpa [lhs, eqs, EqFam.val, rhs, eW_apply] using this

lemma L_marg (β : Branch Γ) (ℓ : Line 𝔈.F 𝔈.κ) (t x : 𝔈.F) :
    ∑ f ∈ univ.filter (fun f : 𝔈.RSW => f.1 t = x), a (vL β ℓ f) = a (vT β (onLine ℓ t) x) := by
  have := eq_at hQ (Sum.inr (Sum.inr (Sum.inl (β, ℓ, t, x))))
  simpa [lhs, eqs, EqFam.val, rhs, eL_apply] using this

lemma P_marg' (β : Branch Γ) (π : Fin (Γ.preds β.1).length) (k : Fin 3) (b : Bool) :
    (∑ pat, if pat k = b then a (vP β π pat) else 0) =
      a (vT β (𝔈.site (Sum.inr (((Γ.preds β.1).get π).p k))) (𝔈.bitF b)) := by
  have := eq_at hQ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨β, π, k, b⟩)))))
  simp only [lhs, eqs, EqFam.val, rhs, sum_map, eP_apply] at this
  rw [← this, sum_filter]

lemma out_sum (o : 𝔈.OutK) : a (vO o true) = ∑ x ∈ 𝔈.outSet o, a x := by
  have h1 := eq_at hQ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
    (Sum.inr (o, true))))))))
  have h2 := eq_at hQ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
    (Sum.inr (o, false))))))))
  have hn : vO o false ∉ 𝔈.outSet o := by
    rcases o with ⟨k, i⟩ | _ | _ <;> simp [outSet, vO, eT2_apply, eW_apply, vT, vW]
  have hne : (vO o true : 𝔈.LkV) ≠ vO o false := by simp [vO]
  simp only [lhs, eqs, EqFam.val, rhs] at h1 h2
  rw [sum_insert hn] at h1
  rw [sum_pair hne] at h2
  linarith

include ha

/-- The extracted point lies in the lookup polytope. -/
theorem toPt_OK : (toPt a).OK := by
  have hT : ∀ β i x, x ≠ 𝔈.bitF true → x ≠ 𝔈.bitF false → ∀ b, 𝔈.site b = i →
      a (vT β i x) = 0 := fun β i x h1 h0 b hb => zero_of_excl hQ fun h => by
    rcases (h.1 b hb).1 with h' | h'
    · exact h0 h'
    · exact h1 h'
  -- the table entry prescribed by a constraint carries the branch weight
  have hpres : ∀ β i (x0 : 𝔈.F), (∀ x, x ≠ x0 → ¬ 𝔈.allowT β i x) → ∀ x,
      a (vT β i x) = if x = x0 then a (vW β) else 0 := by
    intro β i x0 hex x
    have hs := T_sum' hQ β i
    rw [← add_sum_erase _ _ (mem_univ x0),
      sum_eq_zero fun y hy => zero_of_excl hQ (hex y (ne_of_mem_erase hy)), add_zero] at hs
    split_ifs with h
    · rw [h, hs]
    · exact zero_of_excl hQ (hex x h)
  have hsite : ∀ b b', 𝔈.site b = 𝔈.site b' → b = b' := fun b b' h =>
    𝔈.info_inj (emb_inj' 𝔈.lam_inj 𝔈.κ h)
  refine ⟨fun β => ha _, W_sum' hQ, fun β i x => ha _, fun β i => T_sum' hQ β i, ?_, ?_, ?_, ?_,
    ?_, ?_, fun β π pat => ha _, fun β π pat h => P_zero hQ h, fun β π k b => P_marg' hQ β π k b⟩
  · -- the aggregate lies in `QT`
    refine QT_of_lines 𝔈.κ _ (fun i => ?_) (fun ℓ => ?_)
    · refine ⟨fun x => sum_nonneg fun β _ => ha _, ?_⟩
      show ∑ x, ∑ β, a (vT β i x) = 1
      rw [sum_comm]; simp only [T_sum' hQ]; exact W_sum' hQ
    · refine ⟨𝔈.RSW, inferInstance, fun f => ∑ β, a (vL β ℓ f), fun f => f.1,
        fun f => sum_nonneg fun β _ => ha _, ?_, fun f => f.2, ?_⟩
      · rw [sum_comm]
        rw [← W_sum' hQ]
        refine sum_congr rfl fun β _ => ?_
        rw [← T_sum' hQ β (onLine ℓ 0)]
        rw [← sum_fiberwise univ (fun f : 𝔈.RSW => f.1 0)]
        exact sum_congr rfl fun x _ => L_marg hQ β ℓ 0 x
      · funext t x
        simp only [Pt.agg, toPt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, word, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun β _ => ?_
        rw [← L_marg hQ β ℓ t x, sum_filter]
        refine sum_congr rfl fun f _ => ?_
        by_cases h : f.1 t = x
        · simp [h]
        · simp [h, Ne.symm h]
  · intro β b x h0 h1
    exact zero_of_excl hQ fun h => by rcases (h.1 b rfl).1 with h' | h' <;> contradiction
  · intro β z hz x hx
    exact zero_of_excl hQ fun h => hx (h.2 z rfl hz)
  · intro β j x
    refine hpres β _ _ (fun y hy h => hy ((h.1 (Sum.inl j) rfl).2.1 j rfl)) x
  · intro β k x
    refine hpres β _ _ (fun y hy h => hy ((h.1 _ rfl).2.2.1 k rfl)) x
  · intro β k x
    refine hpres β _ _ (fun y hy h => hy ((h.1 _ rfl).2.2.2 k rfl)) x

omit ha in
lemma out_lin (k : Fin 3) (i : Fin 𝔈.m) :
    ∑ β, ∑ x, a (vT β (𝔈.eK i).1 x) * 𝔈.χ (x + 𝔈.shift k β (𝔈.eK i).1) (𝔈.eK i).2 =
      2 * a (vO (Sum.inl (k, i)) true) - 1 := by
  set j := (𝔈.eK i).1
  set v := (𝔈.eK i).2
  rw [out_sum hQ, outSet]
  simp only [sum_map, eT2_apply]
  rw [← Fintype.sum_prod_type' (f := fun β x => a (vT β j x) *
    𝔈.χ (x + 𝔈.shift k β j) v)]
  have htot : ∑ q : Branch Γ × 𝔈.F, a (vT q.1 j q.2) = 1 := by
    rw [Fintype.sum_prod_type]; simp only [T_sum' hQ]; exact W_sum' hQ
  rw [sum_filter]
  have : ∀ q : Branch Γ × 𝔈.F, a (vT q.1 j q.2) * 𝔈.χ (q.2 + 𝔈.shift k q.1 j) v =
      2 * (if 𝔈.χ (q.2 + 𝔈.shift k q.1 j) v = 1 then a (vT q.1 j q.2) else 0) -
        a (vT q.1 j q.2) := fun q => by
    rcases 𝔈.sign (q.2 + 𝔈.shift k q.1 j) v with h | h
    · simp [h]; ring
    · rw [h, if_neg (by norm_num)]; ring
  simp only [this, sum_sub_distrib, ← mul_sum, htot]
  rfl

end Extract

/-! ### Outputs of an extracted point -/

section Outputs

variable {a : 𝔈.LkV → ℝ} (hQ : 𝔈.eqs.Holds a)
include hQ

lemma out_cb (i : Fin 𝔈.m) : (toPt a).out.cb i = 2 * a (vO (Sum.inl (0, i)) true) - 1 := by
  rw [← out_lin hQ 0 i]
  simp [Pt.out, toPt, shift]

lemma out_cp (i : Fin 𝔈.m) : (toPt a).out.cp i = 2 * a (vO (Sum.inl (1, i)) true) - 1 := by
  rw [← out_lin hQ 1 i]
  simp [Pt.out, toPt, shift]

lemma out_cm (i : Fin 𝔈.m) : (toPt a).out.cm i = 2 * a (vO (Sum.inl (2, i)) true) - 1 := by
  rw [← out_lin hQ 2 i]
  simp [Pt.out, toPt, shift]

lemma out_fp : (toPt a).out.fp = a (vO (Sum.inr true) true) := by
  rw [out_sum hQ, outSet, sum_map, sum_filter]
  simp only [Pt.out, toPt, eW_apply]
  exact sum_congr rfl fun β _ => by split_ifs <;> simp

lemma out_fm : (toPt a).out.fm = a (vO (Sum.inr false) true) := by
  rw [out_sum hQ, outSet, sum_map, sum_filter]
  simp only [Pt.out, toPt, eW_apply]
  exact sum_congr rfl fun β _ => by split_ifs <;> simp

end Outputs

/-! ### The deterministic lift -/

section Lift

variable (𝔈)

/-- The branch of a label. -/
def bv (v : Γ.Label) : Branch Γ := (v.1, v.2 ∘ (Γ.rs v.1).a, v.2 ∘ (Γ.rp v.1).a)

/-- The encoded word of a label. -/
noncomputable def wv (v : Γ.Label) : Sites 𝔈.F 𝔈.κ → 𝔈.F := 𝔈.wd (bitsOf v)

/-- The outputs of the lift of a label. -/
noncomputable def cond (v : Γ.Label) : 𝔈.OutK → Bool
  | Sum.inl (k, i) =>
      decide (𝔈.χ (𝔈.wv v (𝔈.eK i).1 + 𝔈.shift k (bv v) (𝔈.eK i).1) (𝔈.eK i).2 = 1)
  | Sum.inr true => exS (bv v)
  | Sum.inr false => exP (bv v)

/-- The deterministic lift of a label, as a zero-one assignment. -/
noncomputable def liftB (v : Γ.Label) : 𝔈.LkV → Bool
  | Sum.inl β => decide (β = bv v)
  | Sum.inr (Sum.inl (β, i, x)) => decide (β = bv v ∧ x = 𝔈.wv v i)
  | Sum.inr (Sum.inr (Sum.inl (β, ℓ, f))) =>
      decide (β = bv v ∧ f.1 = fun t => 𝔈.wv v (onLine ℓ t))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨β, π, pat⟩))) =>
      decide (β = bv v ∧ pat = v.2 ∘ ((Γ.preds β.1).get π).p)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) => true
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (o, true))))) => 𝔈.cond v o
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (o, false))))) => !𝔈.cond v o

variable {𝔈}

lemma wv_site (v : Γ.Label) (b : Bits Γ) : 𝔈.wv v (𝔈.site b) = 𝔈.bitF (bitsOf v b) := by
  unfold wv site; rw [𝔈.wd_emb, 𝔈.arr_at]

lemma allow_lift (v : Γ.Label) (i : Sites 𝔈.F 𝔈.κ) : 𝔈.allowT (bv v) i (𝔈.wv v i) := by
  refine ⟨fun b hb => ?_, fun z hz hpad => ?_⟩
  · subst hb
    rw [wv_site]
    refine ⟨?_, fun j hj => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · cases bitsOf v b <;> simp [bitF]
    · subst hj; rfl
    · subst hk; rfl
    · subst hk; rfl
  · subst hz
    unfold wv; rw [𝔈.wd_emb, 𝔈.arr_pad _ _ hpad]

lemma ind_dec (p : Prop) [Decidable p] : EqSys.ind (decide p) = if p then 1 else 0 := by
  by_cases h : p <;> simp [h, EqSys.ind]

/-- The deterministic lift of a valid label solves the equations. -/
theorem lift_holds {v : Γ.Label} (hv : Γ.Valid v) :
    𝔈.eqs.Holds fun x => EqSys.ind (𝔈.liftB v x) := by
  have hpin : EqSys.ind (𝔈.liftB v vPin) = 1 := rfl
  intro e
  rcases e with ⟨⟩ | ⟨β, i⟩ | ⟨β, ℓ, t, x⟩ | ⟨⟨β, i, x⟩, hx⟩ | ⟨β, π, k, b⟩ | ⟨⟨β, π, pat⟩, hp⟩ |
    ⟨⟩ | ⟨o, _ | _⟩
  · simp only [eqs, lhs, EqFam.val, rhs, sum_map, eW_apply]
    simp [vW, liftB, ind_dec]
  · simp only [eqs, lhs, EqFam.val, rhs, sum_map, eT_apply]
    by_cases h : β = bv v <;> simp [vT, vW, liftB, ind_dec, h, EqSys.ind]
  · simp only [eqs, lhs, EqFam.val, rhs, sum_map, eL_apply]
    have hlw : (fun t => 𝔈.wv v (onLine ℓ t)) ∈ rsCode 𝔈.κ := TC_line 𝔈.κ (𝔈.wd_mem _) ℓ
    set f0 : 𝔈.RSW := ⟨_, hlw⟩
    have e1 : ∀ f : 𝔈.RSW, (f.1 = fun t => 𝔈.wv v (onLine ℓ t)) ↔ f = f0 :=
      fun f => ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩
    simp only [vL, vT, liftB, ind_dec, e1]
    rw [sum_filter]
    by_cases h : β = bv v
    · simp only [h, true_and]
      rw [Fintype.sum_eq_single f0 (fun f hf => by simp [hf])]
      simp [f0, eq_comm]
    · simp [h]
  · simp only [eqs, lhs, EqFam.val, rhs]
    have hne : (vT β i x : 𝔈.LkV) ≠ vPin := by simp [vT, vPin]
    rw [sum_pair hne, hpin]
    have : EqSys.ind (𝔈.liftB v (vT β i x)) = 0 := by
      simp only [vT, liftB, ind_dec]
      rw [if_neg]
      rintro ⟨rfl, rfl⟩
      exact hx (allow_lift v i)
    rw [this, zero_add]
  · simp only [eqs, lhs, EqFam.val, rhs, sum_map, eP_apply]
    simp only [vP, vT, liftB, ind_dec]
    rw [sum_filter]
    by_cases h : β = bv v
    · subst h
      simp only [true_and]
      rw [Fintype.sum_eq_single (v.2 ∘ ((Γ.preds (bv v).1).get π).p) (fun f hf => by
        rw [ite_eq_right_iff]; intro _; exact if_neg hf)]
      simp only [if_true, wv_site, bitsOf, Function.comp]
      by_cases hb : v.2 (((Γ.preds (bv v).1).get π).p k) = b
      · rw [if_pos hb, if_pos (by rw [hb])]
      · rw [if_neg hb, if_neg]
        intro h'; exact hb (𝔈.bitF_inj h').symm
    · simp [h]
  · simp only [eqs, lhs, EqFam.val, rhs]
    have hne : (vP β π pat : 𝔈.LkV) ≠ vPin := by simp [vP, vPin]
    rw [sum_pair hne, hpin]
    have : EqSys.ind (𝔈.liftB v (vP β π pat)) = 0 := by
      simp only [vP, liftB, ind_dec]
      rw [if_neg]
      rintro ⟨rfl, rfl⟩
      have := hv _ (List.get_mem _ π)
      simp only at hp
      rw [this] at hp
      exact Bool.noConfusion hp
    rw [this, zero_add]
  · simp [eqs, lhs, EqFam.val, rhs, hpin]
  · simp only [eqs, lhs, EqFam.val, rhs]
    have hne : (vO o true : 𝔈.LkV) ≠ vO o false := by simp [vO]
    rw [sum_pair hne]
    simp only [vO, liftB]
    cases 𝔈.cond v o <;> simp [EqSys.ind]
  · -- output sums
    simp only [eqs, lhs, EqFam.val, rhs]
    have hn : (vO o false : 𝔈.LkV) ∉ 𝔈.outSet o := by
      rcases o with ⟨k, i⟩ | _ | _ <;> simp [outSet, vO, vT, vW]
    rw [sum_insert hn]
    have hs : ∑ x ∈ 𝔈.outSet o, EqSys.ind (𝔈.liftB v x) = EqSys.ind (𝔈.cond v o) := by
      rcases o with ⟨k, i⟩ | _ | _
      · simp only [outSet, sum_map, eT2_apply, vT, liftB, ind_dec, cond]
        rw [sum_filter]
        have e1 : ∀ q : Branch Γ × 𝔈.F, (q.1 = bv v ∧ q.2 = 𝔈.wv v (𝔈.eK i).1) ↔
            q = (bv v, 𝔈.wv v (𝔈.eK i).1) := fun q => by
          constructor
          · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2
          · rintro rfl; exact ⟨rfl, rfl⟩
        simp only [e1]
        rw [Fintype.sum_eq_single (bv v, 𝔈.wv v (𝔈.eK i).1)]
        · simp
        · intro q hq; simp [hq]
      · simp only [outSet, sum_map, eW_apply, vW, liftB, ind_dec, cond]
        rw [sum_filter, Fintype.sum_eq_single (bv v)]
        · simp [EqSys.ind]
        · intro q hq; simp [hq]
      · simp only [outSet, sum_map, eW_apply, vW, liftB, ind_dec, cond]
        rw [sum_filter, Fintype.sum_eq_single (bv v)]
        · simp [EqSys.ind]
        · intro q hq; simp [hq]
    rw [hs]
    simp only [vO, liftB]
    cases 𝔈.cond v o <;> simp [EqSys.ind]

/-- The primary output of the lift is the code word. -/
theorem lift_cb (v : Γ.Label) (i : Fin 𝔈.m) :
    2 * EqSys.ind (𝔈.liftB v (vO (Sum.inl (0, i)) true)) - 1 = 𝔈.sgn (bitsOf v) i := by
  simp only [vO, liftB, cond, shift, if_true, Pi.zero_apply, add_zero, ind_dec]
  show _ = 𝔈.χ (𝔈.wv v (𝔈.eK i).1) (𝔈.eK i).2
  rcases 𝔈.sign (𝔈.wv v (𝔈.eK i).1) (𝔈.eK i).2 with h | h
  · rw [if_pos h, h]; norm_num
  · rw [if_neg (by rw [h]; norm_num), h]; norm_num

end Lift

end Enc

end Lemmata.PolyhedralPPAD.Lookup
