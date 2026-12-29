module

public import Lemmata.SparseEquilibria.Decode

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The lifted polytope of `thm:tables` (`app:score`, linear implementation): decoding

The strategy polytope of either player in the variables of `app:score`, in own-first notation.
`P = {w : ⟨α_j, w⟩ ≤ β_j, j < m}` is given by rows (`Rows`), the sign field is `A x_v` with `A`
linear (`A = id` for the row player, `A = J` for the column player), and `L` are the rational
line families (with the remaining logarithm on `[2^{-2k_H-2}, N+1]`). A point `p : Lift n H m`
consists of
* the law `a(ι, Θ)` (`law`) and the reach `a_v` of every history (`av`);
* the scaled vectors `a_v x_v` (`X`), `a_v t_v` (`T`), `a_v h_v` (`hh`) and `a_w d_w` (`dd`);
* the scaled LP multipliers of `eq:support` (`mu0`, `mu`): `a_v h_v − ⟨w, a_v t_v⟩_n =
  μ₀ + Σ_j μ_j (β_j − ⟨α_j, w⟩)` identically in `w`, i.e. `T/n = Σ_j μ_j α_j` and
  `hh = μ₀ + Σ_j μ_j β_j`;
* the scaled score pieces: `gp` (sign piece, at `u = x_i + t_i`), `gq` (quadratic piece, at
  `x_i − t_i`) and `rr` (remaining logarithm, at `|F_w| d_w(Θ)`), each bounded above by
  `α (a_v · arg) + β a_v` for every line `α u + β` of its family and below by `a_v m_𝒜`.

`InLift R A L p` lists the constraints; every one is linear in `p` (`reach` is a sum of law
entries). The visible array is `Lift.U p ι Θ`: the sum, over the own prefixes consistent with the
fixed opposing table `Θ`, of the scaled sign scores `gp + gq − 2c·hh`, plus the scaled remaining
scores along the consistent full transcripts; it is a sum of coordinates of `p`, hence linear.

* `sum_own`: against a fixed opposing table, the own law weights a prefix by its reach;
* `Uimpl_eq`: `U_impl(ι, Θ)` of any strategy is the reach-weighted sum of its scores along the
  prefixes consistent with `Θ`;
* `decode`: a point of the polytope (for `n > 0`) gives a strategy (`Strat`) with
  `Legal (R.poly) A`, whose implemented `U` is exactly `Lift.U p` (`decode_U`); hence the payoff
  of decoded points is the bilinear form `⟨U(p), law(q)⟩` (`decode_payoff`).
-/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse

variable {n H m : ℕ}

/-! ### Prefixes consistent with a fixed opposing table -/

/-- The opposing signs produced by the table `φ` along the own signs `s`. -/
def resp (φ : Table H) (s : Signs H) : Signs H := fun j => φ j (pre s j)

lemma opp_eq_resp (θ φ : Table H) : opp θ φ = resp φ (own θ φ) := funext fun k => opp_eq θ φ k

lemma resp_congr (φ : Table H) {s s' : Signs H} {k : ℕ}
    (h : ∀ j : Fin H, j.val < k → s j = s' j) (j : Fin H) (hj : j.val ≤ k) :
    resp φ s j = resp φ s' j := by
  unfold resp; rw [pre_congr fun i hi => h i (by omega)]

lemma pre_resp_canon (φ : Table H) (s : Signs H) (k : Fin H) :
    pre (resp φ (canon k.val s)) k = pre (resp φ s) k :=
  pre_congr fun j hj => resp_congr φ (fun i hi => by simp [canon, hi]) j hj.le

lemma resp_canon (φ : Table H) (s : Signs H) (k : Fin H) :
    resp φ (canon k.val s) k = resp φ s k :=
  resp_congr φ (fun i hi => by simp [canon, hi]) k le_rfl

lemma agrees_resp (φ : Table H) (s : Signs H) (m : ℕ) : Agrees φ (resp φ s) s m :=
  fun _ _ => rfl

/-- Against a fixed opposing table `φ`, an own prefix below `m` is played with probability its
reach: `Σ_θ A(θ) G(own θ φ) = Σ_{s prefix} reach_A(s, resp φ s, m) G(s)` for `G` depending only
on the prefix. -/
theorem sum_own (m : ℕ) (A : Table H → ℝ) (φ : Table H) (G : Signs H → ℝ)
    (hG : ∀ s, G s = G (canon m s)) :
    ∑ θ, A θ * G (own θ φ) =
      ∑ s, if canon m s = s then reach A s (resp φ s) m * G s else 0 := by
  have h1 (θ : Table H) : A θ * G (own θ φ) =
      ∑ s, if canon m (own θ φ) = s then A θ * G s else 0 := by
    rw [hG (own θ φ), Fintype.sum_eq_single (canon m (own θ φ)) (fun s hs => by simp [Ne.symm hs])]
    simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hc : canon m s = s
  · rw [if_pos hc, reach, sum_mul]
    refine Finset.sum_congr rfl fun θ _ => ?_
    have hiff : canon m (own θ φ) = s ↔ Agrees θ s (resp φ s) m := by
      rw [canon_eq_iff]
      constructor
      · rintro ⟨_, h⟩
        have := (prefix_iff (θ := θ) (φ := φ) (s := s) (o := resp φ s) (m := m)).mp
          fun j hj => ⟨h j hj, by
            rw [opp_eq_resp]; exact resp_congr φ h j hj.le⟩
        exact this.1
      · intro hθ
        exact ⟨hc, fun j hj =>
          ((prefix_iff.mpr ⟨hθ, agrees_resp φ s m⟩) j hj).1⟩
    by_cases hθ : Agrees θ s (resp φ s) m
    · rw [if_pos (hiff.mpr hθ), if_pos hθ]
    · rw [if_neg (fun h => hθ (hiff.mp h)), if_neg hθ, zero_mul]
  · rw [if_neg hc]
    refine sum_eq_zero fun θ _ => if_neg fun h => hc ?_
    rw [← h]; exact (canon_eq_iff.mp rfl).1

/-- `U_impl` against a fixed opposing table, as the reach-weighted sum of the scores along the
consistent prefixes. -/
theorem Uimpl_eq {a : ActionLaw n H} {S : Scorer a} (I : Impl S) (ι : Addr n H) (φ : Table H) :
    Uimpl I ι φ =
      (∑ k : Fin H, ∑ s, if canon k.val s = s then
        reach (a.law ι) s (resp φ s) k.val * I.g.at ι s (resp φ s) k (resp φ s k) else 0) +
      ∑ s, reach (a.law ι) s (resp φ s) H * I.r ι (s, resp φ s) φ := by
  unfold Uimpl
  simp_rw [mul_add, sum_add_distrib, mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := sum_own k.val (a.law ι) φ (fun s => I.g.at ι s (resp φ s) k (resp φ s k)) (fun s => by
      simp only [HSign.at]; rw [pre_canon, pre_resp_canon, resp_canon])
    simp only [opp_eq_resp] at this ⊢
    exact this
  · have hc (s : Signs H) : canon H s = s := funext fun j => by simp [canon, j.isLt]
    have := sum_own H (a.law ι) φ (fun s => I.r ι (s, resp φ s) φ) (fun s => by rw [hc])
    simp only [opp_eq_resp, hc, if_true] at this ⊢
    exact this

/-! ### The variables and the constraints -/

/-- The rows `⟨α_j, w⟩ ≤ β_j` of a polytope. -/
structure Rows (n m : ℕ) where
  α : Fin m → Fin n → ℝ
  β : Fin m → ℝ

/-- The polytope of the rows. -/
def Rows.poly (R : Rows n m) : Set (Fin n → ℝ) := {w | ∀ j, ∑ i, R.α j i * w i ≤ R.β j}

/-- The variables of a lifted point. -/
structure Lift (n H m : ℕ) where
  law : Addr n H → Table H → ℝ
  av : HFun n H
  X : HField n H
  T : HField n H
  hh : HFun n H
  mu0 : HFun n H
  mu : (k : Fin H) → (Fin k → Fin n) → (Fin k → Bool) → (Fin k → Bool) → Fin m → ℝ
  dd : Addr n H → Signs H × Signs H → Table H → ℝ
  gp : HSign n H
  gq : HField n H
  rr : Addr n H → Signs H × Signs H → Table H → ℝ

/-- A rational line evaluated at a scaled argument: `α · (a u) + β · a`. -/
def lineScaled (p : ℚ × ℚ) (au a : ℝ) : ℝ := p.1 * au + p.2 * a

/-- The lower constant `m_𝒜 = min_ℓ min(ℓ(l), ℓ(r)) − 1` of a line family on `[l, r]`. -/
def Lines.lo {f : ℝ → ℝ} {l r ε : ℝ} (F : Lines f l r ε) : ℝ :=
  (univ.inf' ⟨⟨0, F.pos⟩, mem_univ _⟩ fun j => Min.min (lineEval (F.A j) l) (lineEval (F.A j) r)) - 1

/-- The (scaled) sign piece bounds for the opposing sign `σ`. -/
def signLines {ε m₀ M₀ : ℝ} (L : ScoreLines ε m₀ M₀) (σ : Bool) (g au a : ℝ) : Prop :=
  if σ then (∀ j, g ≤ lineScaled (L.plus.A j) au a) ∧ a * L.plus.lo ≤ g
  else (∀ j, g ≤ lineScaled (L.minus.A j) au a) ∧ a * L.minus.lo ≤ g

/-- The constraints of the lifted polytope. All are linear in the point. -/
structure InLift (R : Rows n m) (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) {ε : ℝ}
    (L : ScoreLines ε (dLow H) (Fintype.card (Table H) + 1)) (p : Lift n H m) : Prop where
  law_low : ∀ ι θ, lawLow H ≤ p.law ι θ
  law_sum : ∀ ι, ∑ θ, p.law ι θ = 1
  reach_eq : ∀ ι s o (k : Fin H), reach (p.law ι) s o k.val = p.av.at ι s o k
  plus : ∀ ι s o (k : Fin H),
    (∑ θ, if Agrees θ s o k.val ∧ θ k (pre o k) = true then p.law ι θ else 0) =
      p.av.at ι s o k / 2 + A (p.X k (pre ι k) (pre s k) (pre o k)) (ι k) / 16
  mem : ∀ k ιp sp op j, ∑ i, R.α j i * p.X k ιp sp op i ≤ R.β j * p.av k ιp sp op
  tlo : ∀ k ιp sp op i, -(3 * p.av k ιp sp op) ≤ p.T k ιp sp op i
  thi : ∀ k ιp sp op i, p.T k ιp sp op i ≤ 3 * p.av k ιp sp op
  hbox : ∀ k ιp sp op, p.hh k ιp sp op ≤ 4 * p.av k ιp sp op
  mu0_nonneg : ∀ k ιp sp op, 0 ≤ p.mu0 k ιp sp op
  mu_nonneg : ∀ k ιp sp op j, 0 ≤ p.mu k ιp sp op j
  dual_t : ∀ k ιp sp op i, p.T k ιp sp op i / n = ∑ j, p.mu k ιp sp op j * R.α j i
  dual_h : ∀ k ιp sp op, p.hh k ιp sp op = p.mu0 k ιp sp op + ∑ j, p.mu k ιp sp op j * R.β j
  d_low : ∀ ι w φ, chi w φ = 1 → dLow H * reach (p.law ι) w.1 w.2 H ≤ p.dd ι w φ
  d_off : ∀ ι w φ, chi w φ = 0 → p.dd ι w φ = 0
  d_sum : ∀ ι w, ∑ φ, chi w φ * p.dd ι w φ = reach (p.law ι) w.1 w.2 H
  gp_lines : ∀ k ιp sp op i σ, signLines L σ (p.gp k ιp sp op i σ)
    (p.X k ιp sp op i + p.T k ιp sp op i) (p.av k ιp sp op)
  gq_le : ∀ k ιp sp op i j, p.gq k ιp sp op i ≤
    lineScaled (L.quad.A j) (p.X k ιp sp op i - p.T k ιp sp op i) (p.av k ιp sp op)
  gq_ge : ∀ k ιp sp op i, p.av k ιp sp op * L.quad.lo ≤ p.gq k ιp sp op i
  rr_le : ∀ ι w φ, chi w φ = 1 → ∀ j, p.rr ι w φ ≤
    lineScaled (L.rest.A j) (cardF w * p.dd ι w φ) (reach (p.law ι) w.1 w.2 H)
  rr_ge : ∀ ι w φ, chi w φ = 1 → reach (p.law ι) w.1 w.2 H * L.rest.lo ≤ p.rr ι w φ
  rr_off : ∀ ι w φ, chi w φ = 0 → p.rr ι w φ = 0

/-- The visible array `U(p)`: a sum of coordinates of `p`. -/
def Lift.U (p : Lift n H m) (ι : Addr n H) (φ : Table H) : ℝ :=
  (∑ k : Fin H, ∑ s, if canon k.val s = s then
    p.gp k (pre ι k) (pre s k) (pre (resp φ s) k) (ι k) (resp φ s k) +
      p.gq k (pre ι k) (pre s k) (pre (resp φ s) k) (ι k) -
        2 * cS * p.hh k (pre ι k) (pre s k) (pre (resp φ s) k) else 0) +
  ∑ s, p.rr ι (s, resp φ s) φ

/-! ### Decoding a point -/

section Decode
variable {R : Rows n m} {A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)} {ε : ℝ}
  {L : ScoreLines ε (dLow H) (Fintype.card (Table H) + 1)} {p : Lift n H m}

lemma InLift.law_pos (hp : InLift R A L p) (ι : Addr n H) (θ : Table H) : 0 < p.law ι θ :=
  lt_of_lt_of_le lawLow_pos (hp.law_low ι θ)

/-- A reach under a positive law is positive. -/
lemma reach_pos_of {law : Table H → ℝ} (hl : ∀ θ, 0 < law θ) (s o : Signs H) (k : ℕ) :
    0 < reach law s o k := by
  unfold reach
  obtain ⟨θ, hθ⟩ : ∃ θ : Table H, Agrees θ s o k :=
    ⟨fun j _ => s j, fun _ _ => rfl⟩
  exact sum_pos' (fun θ _ => by split_ifs <;> [exact (hl θ).le; exact le_rfl])
    ⟨θ, mem_univ _, by rw [if_pos hθ]; exact hl θ⟩

lemma InLift.av_pos (hp : InLift R A L p) (hn : 0 < n) (k : Fin H) (ιp : Fin k → Fin n)
    (sp op : Fin k → Bool) : 0 < p.av k ιp sp op := by
  have e := hp.reach_eq (extend ιp ⟨0, hn⟩) (extend sp false) (extend op false) k
  simp only [HFun.at, pre_extend] at e
  rw [← e]
  exact reach_pos_of (hp.law_pos _) _ _ _

lemma InLift.reachH_pos (hp : InLift R A L p) (ι : Addr n H) (w : Signs H × Signs H) :
    0 < reach (p.law ι) w.1 w.2 H := reach_pos_of (hp.law_pos ι) _ _ _

/-- The decoded vector `x_v = X_v / a_v`. -/
def Lift.x (p : Lift n H m) : HField n H := fun k ιp sp op i => p.X k ιp sp op i / p.av k ιp sp op

lemma InLift.x_mem (hp : InLift R A L p) (hn : 0 < n) (k : Fin H) (ιp : Fin k → Fin n)
    (sp op : Fin k → Bool) : p.x k ιp sp op ∈ R.poly := by
  intro j
  have ha := hp.av_pos hn k ιp sp op
  have := hp.mem k ιp sp op j
  simp only [Lift.x, mul_div_assoc', ← sum_div]
  rw [div_le_iff₀ ha]; exact this

variable (hR : ∀ x ∈ R.poly, ∀ i, 0 ≤ x i ∧ x i ≤ 1)
  (hA : ∀ x ∈ R.poly, ∀ i, 0 ≤ A x i ∧ A x i ≤ 2)

lemma InLift.t_abs (hp : InLift R A L p) (hn : 0 < n) (k : Fin H) (ιp : Fin k → Fin n)
    (sp op : Fin k → Bool) (i : Fin n) :
    |p.T k ιp sp op i / p.av k ιp sp op| ≤ 3 := by
  have ha := hp.av_pos hn k ιp sp op
  rw [abs_le, le_div_iff₀ ha, div_le_iff₀ ha]
  exact ⟨by linarith [hp.tlo k ιp sp op i], hp.thi k ιp sp op i⟩

include hR in
lemma InLift.u_mem (hp : InLift R A L p) (hn : 0 < n) (k : Fin H) (ιp : Fin k → Fin n)
    (sp op : Fin k → Bool) (i : Fin n) :
    p.x k ιp sp op i + p.T k ιp sp op i / p.av k ιp sp op ∈ Set.Icc (-4 : ℝ) 4 ∧
      p.x k ιp sp op i - p.T k ιp sp op i / p.av k ιp sp op ∈ Set.Icc (-12 : ℝ) 12 := by
  have h1 := hR _ (hp.x_mem hn k ιp sp op) i
  have h2 := abs_le.mp (hp.t_abs hn k ιp sp op i)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]

include hA in
/-- The decoded action law. -/
def decodeLaw (hp : InLift R A L p) (hn : 0 < n) : ActionLaw n H where
  law := p.law
  pos := hp.law_pos
  sum_one := hp.law_sum
  z k ιp sp op := A (p.x k ιp sp op)
  bound k ιp sp op i := by
    have := hA _ (hp.x_mem hn k ιp sp op) i
    exact abs_le.mpr ⟨by linarith [this.1], by linarith [this.2]⟩
  plus ι s o k := by
    rw [hp.plus, hp.reach_eq]
    have ha := hp.av_pos hn k (pre ι k) (pre s k) (pre o k)
    have e : p.X k (pre ι k) (pre s k) (pre o k) =
        p.av k (pre ι k) (pre s k) (pre o k) • p.x k (pre ι k) (pre s k) (pre o k) := by
      funext i; simp only [Lift.x, Pi.smul_apply, smul_eq_mul]; field_simp
    rw [e, map_smul]
    simp only [HField.at, HFun.at, prob, Pi.smul_apply, smul_eq_mul]
    ring

/-- The decoded remaining-score density `d_w = (a_w d_w) / a_w` on the cell (`1` off it). -/
def Lift.d (p : Lift n H m) (ι : Addr n H) (w : Signs H × Signs H) (φ : Table H) : ℝ :=
  if chi w φ = 1 then p.dd ι w φ / reach (p.law ι) w.1 w.2 H else 1

lemma chi_cases (w : Signs H × Signs H) (φ : Table H) : chi w φ = 1 ∨ chi w φ = 0 := by
  unfold chi; split_ifs <;> simp

lemma InLift.d_pos (hp : InLift R A L p) (ι : Addr n H) (w : Signs H × Signs H) (φ : Table H) :
    0 < p.d ι w φ := by
  unfold Lift.d
  split_ifs with h
  · have hr := hp.reachH_pos ι w
    exact div_pos (lt_of_lt_of_le (mul_pos dLow_pos hr) (hp.d_low ι w φ h)) hr
  · exact one_pos

lemma InLift.dsum_one (hp : InLift R A L p) (ι : Addr n H) (w : Signs H × Signs H) :
    ∑ φ, chi w φ * p.d ι w φ = 1 := by
  have hr := hp.reachH_pos ι w
  have e (φ : Table H) : chi w φ * p.d ι w φ = chi w φ * p.dd ι w φ / reach (p.law ι) w.1 w.2 H := by
    unfold Lift.d
    rcases chi_cases w φ with h | h <;> simp [h]
  simp_rw [e]
  rw [← sum_div, hp.d_sum, div_self hr.ne']

include hA hR in
/-- The decoded scorer. -/
def decodeScorer (hp : InLift R A L p) (hn : 0 < n) : Scorer (decodeLaw hA hp hn) where
  x := p.x
  t k ιp sp op i := p.T k ιp sp op i / p.av k ιp sp op
  h k ιp sp op := p.hh k ιp sp op / p.av k ιp sp op
  d := p.d
  d_pos := hp.d_pos
  d_sum := hp.dsum_one
  bound k ιp sp op i := abs_le.mpr ⟨(hp.u_mem hR hn k ιp sp op i).1.1,
    (hp.u_mem hR hn k ιp sp op i).1.2⟩

lemma le_lines_min {f : ℝ → ℝ} {l r ε : ℝ} (F : Lines f l r ε) {v u : ℝ}
    (h : ∀ j, v ≤ lineEval (F.A j) u) : v ≤ F.min u :=
  le_inf' _ _ fun j _ => h j

lemma div_le_line {g au a : ℝ} (ha : 0 < a) (q : ℚ × ℚ) (h : g ≤ lineScaled q au a) :
    g / a ≤ lineEval q (au / a) := by
  rw [div_le_iff₀ ha]
  unfold lineScaled at h; unfold lineEval
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ ha.ne']; exact h

lemma signLines_div {ε m₀ M₀ : ℝ} (L : ScoreLines ε m₀ M₀) {σ : Bool} {g au a : ℝ}
    (ha : 0 < a) (h : signLines L σ g au a) (hu : au / a ∈ Set.Icc (-4 : ℝ) 4) :
    g / a ≤ signPiece (sgn σ 1) (au / a) := by
  refine le_trans ?_ (L.sign_le σ hu).1
  cases σ
  · simp only [signLines, Bool.false_eq_true, ↓reduceIte] at h
    simp only [ScoreLines.sign, Bool.false_eq_true, ↓reduceIte]
    exact le_lines_min _ fun j => div_le_line ha _ (h.1 j)
  · simp only [signLines, ↓reduceIte] at h
    simp only [ScoreLines.sign, ↓reduceIte]
    exact le_lines_min _ fun j => div_le_line ha _ (h.1 j)

/-- The decoded remaining score `r = (a_w r_w) / a_w` on the cell. -/
def Lift.r (p : Lift n H m) (ι : Addr n H) (w : Signs H × Signs H) (φ : Table H) : ℝ :=
  if chi w φ = 1 then p.rr ι w φ / reach (p.law ι) w.1 w.2 H else log (cardF w * p.d ι w φ)

lemma cardF_ge_one {w : Signs H × Signs H} {φ : Table H} (h : chi w φ = 1) : 1 ≤ cardF w := by
  unfold cardF
  have := Finset.single_le_sum (f := fun θ => chi w θ)
    (fun θ _ => by unfold chi; split_ifs <;> norm_num) (mem_univ φ)
  simpa [h] using this

lemma cardF_le (w : Signs H × Signs H) : cardF w ≤ Fintype.card (Table H) := by
  unfold cardF
  calc ∑ θ, chi w θ ≤ ∑ _θ : Table H, (1 : ℝ) :=
        sum_le_sum fun θ _ => by unfold chi; split_ifs <;> norm_num
    _ = Fintype.card (Table H) := by simp

lemma InLift.d_le_one (hp : InLift R A L p) (ι : Addr n H) (w : Signs H × Signs H) (φ : Table H)
    (h : chi w φ = 1) : p.d ι w φ ≤ 1 := by
  have hs := hp.dsum_one ι w
  have := Finset.single_le_sum (f := fun θ => chi w θ * p.d ι w θ)
    (fun θ _ => mul_nonneg (by unfold chi; split_ifs <;> norm_num) (hp.d_pos ι w θ).le)
    (mem_univ φ)
  simp only [h, one_mul] at this
  linarith

lemma InLift.rest_arg (hp : InLift R A L p) (ι : Addr n H) (w : Signs H × Signs H) (φ : Table H)
    (h : chi w φ = 1) :
    cardF w * p.d ι w φ ∈ Set.Icc (dLow H) (Fintype.card (Table H) + 1) := by
  have h1 := cardF_ge_one h
  have h2 := cardF_le w
  have hd1 := hp.d_le_one ι w φ h
  have hr := hp.reachH_pos ι w
  have hd0 : dLow H ≤ p.d ι w φ := by
    unfold Lift.d; rw [if_pos h, le_div_iff₀ hr]; exact hp.d_low ι w φ h
  constructor
  · calc dLow H ≤ p.d ι w φ := hd0
      _ = 1 * p.d ι w φ := (one_mul _).symm
      _ ≤ cardF w * p.d ι w φ := mul_le_mul_of_nonneg_right h1 (hp.d_pos ι w φ).le
  · calc cardF w * p.d ι w φ ≤ cardF w * 1 := mul_le_mul_of_nonneg_left hd1 (by linarith)
      _ ≤ _ := by linarith

include hA hR in
/-- The decoded implementation: the scaled scores divided by the reach. -/
def decodeImpl (hp : InLift R A L p) (hn : 0 < n) : Impl (decodeScorer hR hA hp hn) where
  g k ιp sp op i σ := (p.gp k ιp sp op i σ + p.gq k ιp sp op i - 2 * cS * p.hh k ιp sp op) /
    p.av k ιp sp op
  r := p.r
  g_le k ιp sp op i σ := by
    rw [exactSign_eq]
    have ha := hp.av_pos hn k ιp sp op
    have hu := hp.u_mem hR hn k ιp sp op i
    have ex : p.x k ιp sp op i + p.T k ιp sp op i / p.av k ιp sp op =
        (p.X k ιp sp op i + p.T k ιp sp op i) / p.av k ιp sp op := by
      simp only [Lift.x]; rw [add_div]
    have ey : p.x k ιp sp op i - p.T k ιp sp op i / p.av k ιp sp op =
        (p.X k ιp sp op i - p.T k ιp sp op i) / p.av k ιp sp op := by
      simp only [Lift.x]; rw [sub_div]
    have h1 := signLines_div L ha (hp.gp_lines k ιp sp op i σ) (ex ▸ hu.1)
    have h2 : p.gq k ιp sp op i / p.av k ιp sp op ≤
        quadPiece ((p.X k ιp sp op i - p.T k ιp sp op i) / p.av k ιp sp op) :=
      le_trans (le_lines_min _ fun j => div_le_line ha _ (hp.gq_le k ιp sp op i j))
        (L.quad.min_le (ey ▸ hu.2))
    simp only [decodeScorer]
    rw [ex, ey, add_sub_assoc, add_sub_assoc, add_div, sub_div, mul_div_assoc]
    linarith
  r_le ι w φ := by
    simp only [decodeScorer, Lift.r]
    split_ifs with h
    · have hr := hp.reachH_pos ι w
      refine le_trans (le_lines_min _ fun j => ?_) (L.rest.min_le (hp.rest_arg ι w φ h))
      have := div_le_line hr _ (hp.rr_le ι w φ h j)
      unfold Lift.d at this ⊢; rw [if_pos h]
      rwa [mul_div_assoc] at this
    · exact le_rfl

include hA hR in
/-- The decoded strategy. -/
def decode (hp : InLift R A L p) (hn : 0 < n) : Strat n H :=
  ⟨decodeLaw hA hp hn, decodeScorer hR hA hp hn, decodeImpl hR hA hp hn⟩

include hA hR in
/-- Decoded points are legal. -/
theorem decode_legal (hp : InLift R A L p) (hn : 0 < n) :
    Legal R.poly A (decode hR hA hp hn) where
  density := hp.law_low
  field _ _ _ _ := rfl
  mem k ιp sp op := hp.x_mem hn k ιp sp op
  tbox k ιp sp op i := hp.t_abs hn k ιp sp op i
  hbox k ιp sp op := by
    have ha := hp.av_pos hn k ιp sp op
    change p.hh k ιp sp op / p.av k ιp sp op ≤ 4
    rw [div_le_iff₀ ha]; exact hp.hbox k ιp sp op
  support k ιp sp op w hw := by
    have ha := hp.av_pos hn k ιp sp op
    change ipn w (fun i => p.T k ιp sp op i / p.av k ιp sp op) ≤ p.hh k ιp sp op / p.av k ιp sp op
    rw [le_div_iff₀ ha]
    have e : ipn w (fun i => p.T k ιp sp op i / p.av k ιp sp op) * p.av k ιp sp op =
        ∑ j, p.mu k ιp sp op j * ∑ i, R.α j i * w i := by
      unfold ipn
      rw [div_mul_eq_mul_div, sum_mul]
      rw [show (∑ i, w i * (p.T k ιp sp op i / p.av k ιp sp op) * p.av k ιp sp op) / n =
          ∑ i, w i * (p.T k ιp sp op i / n) by
        rw [sum_div]; exact Finset.sum_congr rfl fun i _ => by field_simp]
      simp_rw [hp.dual_t, mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [e, hp.dual_h]
    have : ∑ j, p.mu k ιp sp op j * ∑ i, R.α j i * w i ≤ ∑ j, p.mu k ιp sp op j * R.β j :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hw j) (hp.mu_nonneg k ιp sp op j)
    linarith [hp.mu0_nonneg k ιp sp op]
  dlow ι w φ h := by
    have hr := hp.reachH_pos ι w
    change dLow H ≤ p.d ι w φ
    unfold Lift.d; rw [if_pos h, le_div_iff₀ hr]; exact hp.d_low ι w φ h

include hA hR in
/-- The implemented `U` of a decoded point is the visible array `U(p)`. -/
theorem decode_U (hp : InLift R A L p) (hn : 0 < n) (ι : Addr n H) (φ : Table H) :
    Uimpl (decode hR hA hp hn).I ι φ = p.U ι φ := by
  rw [Uimpl_eq]
  unfold Lift.U
  congr 1
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · have ha := hp.av_pos hn k (pre ι k) (pre s k) (pre (resp φ s) k)
      change reach (p.law ι) s (resp φ s) k.val * ((p.gp _ _ _ _ _ _ + p.gq _ _ _ _ _ -
        2 * cS * p.hh _ _ _ _) / p.av _ _ _ _) = _
      rw [hp.reach_eq]
      simp only [HFun.at]
      field_simp
    · rfl
  · refine Finset.sum_congr rfl fun s _ => ?_
    have hc : chi (s, resp φ s) φ = 1 := by
      unfold chi; rw [if_pos (agrees_resp φ s H)]
    change reach (p.law ι) s (resp φ s) H * p.r ι (s, resp φ s) φ = _
    unfold Lift.r
    rw [if_pos hc]
    field_simp [(hp.reachH_pos ι (s, resp φ s)).ne']

/-- The pairing of an array with a law. -/
def pairL (V : Addr n H → Table H → ℝ) (law : Addr n H → Table H → ℝ) : ℝ :=
  avg fun ι => ∑ φ, law ι φ * V ι φ

include hA hR in
/-- The payoff of decoded points is the bilinear form `⟨U(p), law(q)⟩`. -/
theorem decode_payoff (hp : InLift R A L p) (hn : 0 < n) (τ : Strat n H) :
    payoff (decode hR hA hp hn) τ = pairL p.U τ.a.law := by
  unfold payoff pairing pairL
  simp_rw [decode_U]

end Decode

end Lemmata.SparseEquilibria.Exchange
