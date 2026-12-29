module

public import Lemmata.SparseEquilibria.Encode

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `thm:tables` over the lifted polytopes: soundness and decoding from the column mean

The game of `thm:tables` is played on the lifted polytopes `InLift R id` (row) and `InLift R J`
(column) with the bilinear payoffs `⟨U(p), law(q)⟩` and `⟨U(q), law(p)⟩`.

* `eq_loss_dev`, `good_history_dev`: `eq:loss` and the good history need `gap ≤ 1` only against
  the deviations `devStrat` (not against all legal strategies);
* `readField`: the decoder's read-out of the field at a history from a law, by branch ratios;
  `field_eq_read` (`= b.z` for every action law);
* **`tables_lifted`**: for every finite joint law of points of the two lifted polytopes with
  `I(X;Y) ≤ L` and sum of regrets `≤ 1` (against all points), and `H ρ² > 9(6 C_L + 18·128 L)`,
  some history's candidate `y = J^{-1}(readField b̄ …)`, computed from the column mean law
  `b̄ = Σ_y p(y) law(col y)` alone, lies in `P` and solves the VI up to `2ρ/3`.
-/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse

variable {n H m : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]

lemma id_box {P : Set (Fin n → ℝ)} (hP : ∀ x ∈ P, ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∀ x ∈ P, ∀ i, 0 ≤ id x i ∧ id x i ≤ 2 := fun x hx i =>
  ⟨(hP x hx i).1, by simp only [id]; linarith [(hP x hx i).2]⟩

/-- `eq:loss` from `gap ≤ 1` against the deviations only. -/
theorem eq_loss_dev {P : Set (Fin n → ℝ)} {pr : (Fin n → ℝ) → Fin n → ℝ}
    {Jm : (Fin n → ℝ) → Fin n → ℝ} (hP : ∀ x ∈ P, ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hpr : IsProj P pr)
    (hJ : ∀ x ∈ P, ∀ i, 0 ≤ Jm x i ∧ Jm x i ≤ 2) (hn : 0 < n)
    (J : Joint X Y) (row : X → Strat n H) (col : Y → Strat n H)
    (hrow : ∀ x, Legal P id (row x)) (hcol : ∀ y, Legal P Jm (col y)) {L : ℝ}
    (hL : J.mutualInfo ≤ L)
    (hgap : ∀ (b : ActionLaw n H) (hb : ∀ ι φ, lawLow H ≤ b.law ι φ)
      (_ : ∀ k ι s o i, 0 ≤ b.z k ι s o i ∧ b.z k ι s o i ≤ 2)
      (a : ActionLaw n H) (ha : ∀ ι φ, lawLow H ≤ a.law ι φ)
      (_ : ∀ k ι s o i, 0 ≤ a.z k ι s o i ∧ a.z k ι s o i ≤ 2),
      (∑ y, J.pY y * payoff (devStrat hP hpr (id_box hP) b hb) (col y)) +
        (∑ x, J.pX x * payoff (devStrat hP hpr hJ a ha) (row x)) -
        ∑ x, ∑ y, J.μ x y * (payoff (row x) (col y) + payoff (col y) (row x)) ≤ 1) :
    (∑ x, J.pX x * visits (row x).a (condCol J (fun y => (col y).a) x)
        (lossField (row x).S (condCol J (fun y => (col y).a) x))) +
      ∑ y, J.pY y * visits (col y).a (condRow J (fun x => (row x).a) y)
        (lossField (col y).S (condRow J (fun x => (row x).a) y)) ≤
      (2 * L + 1 + 2 * eta0) / cS := by
  set b0 := avgCol J (fun y => (col y).a)
  set a0 := avgRow J (fun x => (row x).a)
  have hb0 : ∀ ι φ, lawLow H ≤ b0.law ι φ :=
    mix_lower (fun y => (col y).a) J.pY J.pY_nonneg J.sum_pY fun y ι φ => (hcol y).density ι φ
  have ha0 : ∀ ι φ, lawLow H ≤ a0.law ι φ :=
    mix_lower (fun x => (row x).a) J.swap.pY J.swap.pY_nonneg J.swap.sum_pY
      fun x ι φ => (hrow x).density ι φ
  have hzb : ∀ k ι s o i, 0 ≤ b0.z k ι s o i ∧ b0.z k ι s o i ≤ 2 :=
    mix_z_mem (fun y => (col y).a) J.pY J.pY_nonneg J.sum_pY fun y k ι s o i => by
      rw [(hcol y).field]; exact hJ _ ((hcol y).mem k ι s o) i
  have hza : ∀ k ι s o i, 0 ≤ a0.z k ι s o i ∧ a0.z k ι s o i ≤ 2 :=
    mix_z_mem (fun x => (row x).a) J.swap.pY J.swap.pY_nonneg J.swap.sum_pY fun x k ι s o i => by
      rw [(hrow x).field]; exact id_box hP _ ((hrow x).mem k ι s o) i
  exact eq_loss_paper J row col hn _ _ hL (dev_lower hP hpr (id_box hP) b0 hb0)
    (dev_lower hP hpr hJ a0 ha0) (hgap b0 hb0 hzb a0 ha0 hza)

/-- The good history from `gap ≤ 1` against the deviations only. -/
theorem good_history_dev {P : Set (Fin n → ℝ)} {pr : (Fin n → ℝ) → Fin n → ℝ}
    {Jm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)} (hP : ∀ x ∈ P, ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hPc : Convex ℝ P) (hpr : IsProj P pr) (hJ : ∀ u, ‖eu u‖ ≤ 2 * ‖eu (Jm u)‖)
    (hJP : ∀ x ∈ P, ∀ i, 0 ≤ Jm x i ∧ Jm x i ≤ 2) (hn : 0 < n)
    (J : Joint X Y) (row : X → Strat n H) (col : Y → Strat n H)
    (hrow : ∀ x, Legal P id (row x)) (hcol : ∀ y, Legal P Jm (col y)) {L ρ : ℝ} (hρ : 0 < ρ)
    (hL : J.mutualInfo ≤ L)
    (hgap : ∀ (b : ActionLaw n H) (hb : ∀ ι φ, lawLow H ≤ b.law ι φ)
      (_ : ∀ k ι s o i, 0 ≤ b.z k ι s o i ∧ b.z k ι s o i ≤ 2)
      (a : ActionLaw n H) (ha : ∀ ι φ, lawLow H ≤ a.law ι φ)
      (_ : ∀ k ι s o i, 0 ≤ a.z k ι s o i ∧ a.z k ι s o i ≤ 2),
      (∑ y, J.pY y * payoff (devStrat hP hpr (id_box hP) b hb) (col y)) +
        (∑ x, J.pX x * payoff (devStrat hP hpr hJP a ha) (row x)) -
        ∑ x, ∑ y, J.μ x y * (payoff (row x) (col y) + payoff (col y) (row x)) ≤ 1)
    (hH : 9 * (6 * ((2 * L + 1 + 2 * eta0) / cS) + 18 * 128 * L) < H * ρ ^ 2) :
    ∃ ι k s o, y0v J col ι k s o ∈ P ∧ Jm (y0v J col ι k s o) = z0v J col ι k s o ∧
      ‖eu (y0v J col ι k s o) - eu (pr (Jm (y0v J col ι k s o)))‖ ≤ ρ / 3 :=
  good_history hPc hpr hJ hrow hcol hn hρ
    (eq_loss_dev (Jm := ⇑Jm) hP hpr hJP hn J row col hrow hcol hL hgap) hL hH

/-! ### The decoder's read-out -/

/-- The field at the history `(ι_{<k}, mine_{<k}, theirs_{<k})` read off a law: coordinate `i`
is `16(q − 1/2)` for the branch ratio `q` at the list `ι` with `ι_k := i`. -/
def readField (law : Addr n H → Table H → ℝ) (ι : Addr n H) (k : Fin H) (mine theirs : Signs H) :
    Fin n → ℝ := fun i =>
  16 * ((∑ θ, if Agrees θ mine theirs k.val ∧ θ k (pre theirs k) = true then
    law (Function.update ι k i) θ else 0) /
      reach (law (Function.update ι k i)) mine theirs k.val - 1 / 2)

lemma pre_update {α : Type*} (s : Fin H → α) (k : Fin H) (c : α) :
    pre (Function.update s k c) k = pre s k :=
  pre_congr fun j hj => Function.update_of_ne (Fin.ne_of_lt hj) _ _

/-- The read-out recovers the field of every action law. -/
theorem field_eq_read (b : ActionLaw n H) (ι : Addr n H) (k : Fin H) (mine theirs : Signs H) :
    b.z k (pre ι k) (pre mine k) (pre theirs k) = readField b.law ι k mine theirs := by
  funext i
  have := field_of_law b (Function.update ι k i) mine theirs k
  simp only [HField.at, pre_update, Function.update_self] at this
  exact this

/-- The column mean law `b̄ = Σ_y p(y) law(col y)`. -/
def meanLaw (J : Joint X Y) (law : Y → Addr n H → Table H → ℝ) : Addr n H → Table H → ℝ :=
  fun ι θ => ∑ y, J.pY y * law y ι θ

lemma Rows.convex (R : Rows n m) : Convex ℝ R.poly := by
  intro x hx y hy a b ha hb hab j
  have e : ∑ i, R.α j i * (a • x + b • y) i = a * ∑ i, R.α j i * x i + b * ∑ i, R.α j i * y i := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left (hx j) ha
  have h2 := mul_le_mul_of_nonneg_left (hy j) hb
  have h3 : a * R.β j + b * R.β j = R.β j := by rw [← add_mul, hab, one_mul]
  linarith

/-! ### Soundness and decoding over the lifted polytopes -/

/-- **`thm:tables` over the lifted polytopes (soundness and decoding).** The row player plays
points `p` of `InLift R id`, the column player points `q` of `InLift R J`, with payoffs
`⟨U(p), law(q)⟩` and `⟨U(q), law(p)⟩`. For a finite joint law of points with `I(X;Y) ≤ L` and sum
of regrets at most one against all points, if `H ρ² > 9(6 C_L + 18·128 L)`, then some history's
candidate `y = J^{-1}(readField b̄ ι k o s)`, read from the column mean law `b̄` alone, lies in
`P` and solves the VI up to `2ρ/3`. -/
theorem tables_lifted {R : Rows n m} {pr : (Fin n → ℝ) → Fin n → ℝ}
    {Jm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)} {M Jinv : (Fin n → ℝ) → Fin n → ℝ}
    (hP : ∀ x ∈ R.poly, ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hpr : IsProj R.poly pr)
    (hJM : ∀ u, Jm u = u + M u) (hJ : ∀ u, ‖eu u‖ ≤ 2 * ‖eu (Jm u)‖)
    (hinv : ∀ u, Jinv (Jm u) = u) (hM : ∀ y ∈ R.poly, ‖eu (M y)‖ ≤ 1)
    (hJP : ∀ x ∈ R.poly, ∀ i, 0 ≤ Jm x i ∧ Jm x i ≤ 2) (hn : 0 < n)
    (J : Joint X Y) (row : X → Lift n H m) (col : Y → Lift n H m)
    (hrow : ∀ x, InLift R LinearMap.id (devLines H) (row x))
    (hcol : ∀ y, InLift R Jm (devLines H) (col y)) {L ρ : ℝ} (hρ : 0 < ρ)
    (hL : J.mutualInfo ≤ L)
    (hgap : ∀ p q, InLift R LinearMap.id (devLines H) p → InLift R Jm (devLines H) q →
      (∑ y, J.pY y * pairL p.U (col y).law) + (∑ x, J.pX x * pairL q.U (row x).law) -
        ∑ x, ∑ y, J.μ x y * (pairL (row x).U (col y).law + pairL (col y).U (row x).law) ≤ 1)
    (hH : 9 * (6 * ((2 * L + 1 + 2 * eta0) / cS) + 18 * 128 * L) < H * ρ ^ 2) :
    ∃ ι k s o, Jinv (readField (meanLaw J fun y => (col y).law) ι k o s) ∈ R.poly ∧
      ∀ w ∈ R.poly, ipn (w - Jinv (readField (meanLaw J fun y => (col y).law) ι k o s))
        (M (Jinv (readField (meanLaw J fun y => (col y).law) ι k o s))) ≤ 2 * ρ / 3 := by
  have hid : ∀ x ∈ R.poly, ∀ i, 0 ≤ (LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) x i ∧
      (LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) x i ≤ 2 := id_box hP
  let rowS : X → Strat n H := fun x => decode hP hid (hrow x) hn
  let colS : Y → Strat n H := fun y => decode hP hJP (hcol y) hn
  have hrowL : ∀ x, Legal R.poly id (rowS x) := fun x => decode_legal hP hid (hrow x) hn
  have hcolL : ∀ y, Legal R.poly Jm (colS y) := fun y => decode_legal hP hJP (hcol y) hn
  have hpay_rc (x : X) (y : Y) : payoff (rowS x) (colS y) = pairL (row x).U (col y).law :=
    decode_payoff hP hid (hrow x) hn (colS y)
  have hpay_cr (x : X) (y : Y) : payoff (colS y) (rowS x) = pairL (col y).U (row x).law :=
    decode_payoff hP hJP (hcol y) hn (rowS x)
  have hgap' : ∀ (b : ActionLaw n H) (hb : ∀ ι φ, lawLow H ≤ b.law ι φ)
      (_ : ∀ k ι s o i, 0 ≤ b.z k ι s o i ∧ b.z k ι s o i ≤ 2)
      (a : ActionLaw n H) (ha : ∀ ι φ, lawLow H ≤ a.law ι φ)
      (_ : ∀ k ι s o i, 0 ≤ a.z k ι s o i ∧ a.z k ι s o i ≤ 2),
      (∑ y, J.pY y * payoff (devStrat hP hpr (id_box hP) b hb) (colS y)) +
        (∑ x, J.pX x * payoff (devStrat hP hpr hJP a ha) (rowS x)) -
        ∑ x, ∑ y, J.μ x y * (payoff (rowS x) (colS y) + payoff (colS y) (rowS x)) ≤ 1 := by
    intro b hb hzb a ha hza
    have h1 (y : Y) : payoff (devStrat hP hpr (id_box hP) b hb) (colS y) =
        pairL (encodeDev hP hpr hid hn b hb (m := m)).U (col y).law :=
      encodeDev_payoff hP hpr hid hn b hb (colS y)
    have h2 (x : X) : payoff (devStrat hP hpr hJP a ha) (rowS x) =
        pairL (encodeDev hP hpr hJP hn a ha (m := m)).U (row x).law :=
      encodeDev_payoff hP hpr hJP hn a ha (rowS x)
    simp_rw [h1, h2, hpay_rc, hpay_cr]
    exact hgap _ _ (encodeDev_in hP hpr hid hn b hb hzb) (encodeDev_in hP hpr hJP hn a ha hza)
  obtain ⟨ι, k, s, o, hmem, hz, hnear⟩ := good_history_dev hP R.convex hpr hJ hJP hn J rowS colS
    hrowL hcolL hρ hL hgap' hH
  have hread : z0v J colS ι k s o = readField (meanLaw J fun y => (col y).law) ι k o s :=
    field_eq_read _ ι k o s
  refine ⟨ι, k, s, o, ?_⟩
  rw [← hread, ← hz, hinv]
  refine ⟨hmem, fun w hw => decode_vi hP hpr (hM _ hmem) ?_ hw⟩
  rw [← hJM]; exact hnear

end Lemmata.SparseEquilibria.Exchange
