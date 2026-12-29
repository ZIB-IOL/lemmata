module

public import Lemmata.PolyhedralPPAD.Applications.CoupledMinMax.SquareTransport
public import Lemmata.PolyhedralPPAD.Complexity.FiniteTM

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Exact square dimension, payoff, constraints, parameters and reduction guarantees. -/

open Finset
noncomputable section
namespace Lemmata.PolyhedralPPAD.MinMax
open Superstring.BitCode Superstring.BitCode.Poly Complexity Asm OutF OutE PDBin PDDec
variable {n r : ℕ}

lemma ceil_exact (n : ℕ) :
    (⌈Real.sqrt (n + extra n : ℕ)⌉₊ : ℝ) = Real.sqrt (n + extra n : ℕ) := by
  rw [ceil_dim,sqrt_dim,qU_eq]

/-- The actual payoff and constraint programs implement the zero extension and the
band over the product with the cube. -/
def ProductGame (I : MMInst) (R : List (ARow (Fin n))) (M : Matching (Fin n))
    (a γ : ℝ) : Prop :=
  I.1 = n + extra n ∧ ∀ x y : Fin (n + extra n) → ℝ,
    I.pay x y = payoff γ (zeroBlock M (extra n)) x y ∧
    I.con x y = gOf (bandRows (extendRows (extra n) R) a 1) x y

/-- Both families use the same square dimension, prefix decoder and size polynomial. -/
def SquareAt (b : List Bool → BandData) (l : List Bool) (R : List (ARow (Fin n)))
    (M : Matching (Fin n)) (a : ℚ) (Sol : List Bool → Prop) (dec : List QEnt → List Bool)
    (P : Polynomial ℕ) : Prop :=
  let d := n + extra n
  let I := squareE b a l
  0 < d ∧ d = qU n ^ 2 ∧ d ≤ 4*n ∧
  (∀ x, x ∈ polyOf (extendRows (extra n) R) ↔ front x ∈ polyOf R ∧ back x ∈ cube _) ∧
  ProductGame I R M a (1 / Real.sqrt d) ∧ HardAt a I Sol dec (P.eval (bitSize l)) ∧
  I.eps = 4 * a^2 ∧ I.del = a ∧ I.lipG = 2 ∧ I.smL = 2 ∧
  (I.bndB : ℝ) = d / (2 * Real.sqrt d) ∧
  ∀ γ δ : QEnt, 0 < qval γ → 0 < qval δ → (qval δ : ℝ) ≤ 2 * a * Real.sqrt d →
    let J := squareG b a (l,γ,δ)
    ProductGame J R M a (qval γ) ∧ HardAt a J Sol dec (P.eval (bitSize (l,γ,δ))) ∧
    (J.eps : ℝ) = 4 * a * qval γ * Real.sqrt d * qval δ ∧ J.del = qval δ ∧
    (J.lipG : ℝ) = 2 * qval γ * Real.sqrt d ∧ (J.smL : ℝ) = 2 * qval γ ∧
    (J.bndB : ℝ) = qval γ * ((d : ℝ) / 2)

theorem square_of {b : List Bool → BandData} {l : List Bool} {a : ℚ}
    {R : List (ARow (Fin n))} {M : Matching (Fin n)}
    {Sol : List Bool → Prop} {dec : List QEnt → List Bool} {P Q : Polynomial ℕ}
    (ha : 0 < a) (ha1 : a ≤ 1) (he : (b l).1 = n)
    (hs : SrcOK (b l).2.1 M) (hr : RowsOK (b l).1 (b l).2.2 R a)
    (hm : ∀ u, u ∈ (b l).2.2.map decP ↔ u ∈ R) (hd : ∀ u ∈ (b l).2.2, bv u.2.2 ≠ 0)
    (hp : (polyOf R).Nonempty ∧ polyOf R ⊆ cube _)
    (hR : ∀ q : ℝ, 1 ≤ q → ∀ u ∈ R, ∀ x ∈ cube _, |dot u.α x - u.β / q| ≤ 4)
    (hE : HardAt a (mmE a (b l).1 (b l).2.1 (b l).2.2) Sol dec (P.eval (bitSize l)))
    (hG : ∀ γ δ, 0 < qval γ → 0 < qval δ →
      (qval δ : ℝ) ≤ 2 * a * ⌈Real.sqrt (b l).1⌉₊ →
      HardAt a (mmG a γ δ (b l).1 (b l).2.1 (b l).2.2) Sol dec (P.eval (bitSize (l,γ,δ))))
    (hQ : ∀ xs, bitSize (padWitness xs) ≤ Q.eval (bitSize xs)) :
    SquareAt b l R M a Sol dec (Q.comp P) := by
  subst n
  let n := (b l).1
  let d := n + extra n
  have hn : 0 < n := hE.1
  have hd' : 0 < d := Nat.add_pos_left hn _
  have hs' := padSrc_ok hs (extra n)
  have hr' := padRows_ok (extra n) hm hd a
  have hne := extendRows_nonempty hp.2 hp.1 (extra n)
  have hrange := extendRows_range (extra n) (a := (a : ℝ)) (by exact_mod_cast ha)
    (by exact_mod_cast ha1) hR
  have hE' := mmE_promises rfl hd' hs' ha hr' hrange hne
  have pa := mmE_params a d (padSrc (extra n) (b l).2.1) (padRows n (extra n) (b l).2.2)
  refine ⟨hd',square_dim n,square_le hn,extendRows_iff hp.2,⟨rfl,fun x y => ?_⟩,
    ?_,pa.1,pa.2.1,pa.2.2.1,pa.2.2.2.1,?_,fun γ δ hγ hδ hδd => ?_⟩
  · rw [← ceil_exact n]
    exact ⟨mmE_pay rfl hs' a x y,mmE_con hr' x y⟩
  · rw [Polynomial.eval_comp]
    exact transport_hard ha rfl rfl hE' (extendsE hs hp.2 hr hr') hE hQ
  · rw [← ceil_exact n]
    exact pa.2.2.2.2
  · have hδq : (qval δ : ℝ) ≤ 2 * a * ⌈Real.sqrt d⌉₊ := by rw [ceil_exact n]; exact hδd
    have hG' := mmG_promises rfl hd' hs' ha hr' hrange hne hγ hδ hδq
    rw [ceil_dim n] at hδq
    refine ⟨⟨rfl,fun x y => ⟨mmG_pay hs' a γ δ x y,mmG_con hr' γ δ x y⟩⟩,?_,?_⟩
    · rw [Polynomial.eval_comp]
      exact transport_hard ha rfl rfl hG' (extendsG hs hp.2 hr hr' γ δ) (hG γ δ hγ hδ hδq) hQ
    · rw [← ceil_exact n]
      exact mmG_params a γ δ d (padSrc (extra n) (b l).2.1) (padRows n (extra n) (b l).2.2)

end Lemmata.PolyhedralPPAD.MinMax
