module

public import Lemmata.RollingBallRegret.Unknown.UniqueHull
public import Lemmata.RollingBallRegret.Unknown.Expectation

/-! The promise restricts both the interaction and every body used to certify a play. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.Unique
open MeasureTheory Minimax
variable {n m T : ℕ} {a : Space n} {D L r : ℝ} {C : Body a D r}
  {S : Type*} [MeasurableSpace S] {μ : Measure S} {A : RandomStrategy S n m}

/-- All calls through round k-1, including adaptive queries made before its feedback. -/
def compatible (a : Space n) (D : ℝ) (P : Strategy (Space n) m)
    (ω : ℕ → Round (Space n) m) (k : ℕ) : Set (Space n) :=
  {x | ∀ b : ℝ, 0 < b → ∀ B : Body a D b, UniqueMin B → ∀ F : Oracle B,
    P.Consistent F ω k → x ∈ B.carrier}

theorem prefix_certification (P : Strategy (Space n) m) (ω : ℕ → Round (Space n) m)
    (k : ℕ) (hr : 0 < r) (hC : UniqueMin C) (O : Oracle C) (h : P.Consistent O ω k) :
    compatible a D P ω k = hull a (prefixReply ω k) := by
  rw [← unique_hull_certification hr hC O ((consistent_iff P ω k O).mp h)]
  ext x
  simp only [compatible, uniqueCertifiedSet, Set.mem_ofPred_eq, consistent_iff]

def Certified (P : Strategy (Space n) m) (a : Space n) (D : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ C : Body a D r, UniqueMin C → ∀ (O : Oracle C)
    (ω : ℕ → Round (Space n) m) (t : ℕ), P.Consistent O ω (t + 1) →
      P.position a ω t ∈ C.carrier

theorem certified_iff_hull (P : Strategy (Space n) m) (a : Space n) (D : ℝ) :
    Certified P a D ↔
      ∀ r : ℝ, 0 < r → ∀ C : Body a D r, UniqueMin C → ∀ (O : Oracle C)
        (ω : ℕ → Round (Space n) m) (t : ℕ), P.Consistent O ω (t + 1) →
          P.position a ω t ∈ hull a (prefixReply ω (t + 1)) := by
  constructor
  · intro h r hr C hC O ω t hc
    rw [← prefix_certification P ω (t + 1) hr hC O hc]
    exact fun b hb B hB F hF => h b hb B hB F ω t hF
  · intro h r hr C hC O ω t hc
    exact hull_subset O ((consistent_iff P ω _ O).mp hc) (h r hr C hC O ω t hc)

/-- The null set may depend on the adaptive interaction. The event tests
all consistent promised bodies of all positive radii simultaneously. -/
def AdaptiveCertifiedAE (μ : Measure S) (A : RandomStrategy S n m) (T : ℕ) (D L : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ e : AdaptiveInstance n m T D L r, UniqueMin e.body → ∀ t < T,
    ∀ᵐ s ∂μ, (e.run (A.policy s) t).play ∈
      compatible 0 D (A.policy s) (e.trace (A.policy s)) (t + 1)

theorem adaptiveCertifiedAE_iff :
    AdaptiveCertifiedAE μ A T D L ↔
      ∀ r : ℝ, 0 < r → ∀ e : AdaptiveInstance n m T D L r, UniqueMin e.body →
        ∀ᵐ s ∂μ, ∀ t < T, (e.run (A.policy s) t).play ∈
          hull 0 (prefixReply (e.trace (A.policy s)) (t + 1)) := by
  have eq {r : ℝ} (hr : 0 < r) (e : AdaptiveInstance n m T D L r) (he : UniqueMin e.body)
      (s : S) (t : ℕ) := prefix_certification (A.policy s) _ (t + 1) hr he e.oracle
        (e.consistent (A.policy s) (t + 1))
  constructor
  · intro h r hr e he
    apply ae_all_iff.mpr
    intro t
    by_cases ht : t < T
    · filter_upwards [h r hr e he t ht] with s hs _
      rw [← eq hr e he s t]
      exact hs
    exact Filter.Eventually.of_forall fun _ h' => (ht h').elim
  · intro h r hr e he t ht
    filter_upwards [h r hr e he] with s hs
    rw [eq hr e he s t]
    exact hs t ht

/-- For the finite lower laws it suffices to assume certification on
oblivious promised interactions alone. -/
def CertifiedAE (μ : Measure S) (A : RandomStrategy S n m) (T : ℕ) (D L : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ e : Oblivious n T D L r, UniqueMin e.body → ∀ t < T,
    ∀ᵐ s ∂μ, ((e.game m).run (A.policy s) t).play ∈
      compatible 0 D (A.policy s) ((e.game m).trace (A.policy s)) (t + 1)

theorem AdaptiveCertifiedAE.oblivious (h : AdaptiveCertifiedAE μ A T D L) :
    CertifiedAE μ A T D L := fun r hr e => h r hr (e.game m)

theorem CertifiedAE.hull_mem (h : CertifiedAE μ A T D L) (hr : 0 < r)
    (e : Oblivious n T D L r) (he : UniqueMin e.body) :
    ∀ᵐ s ∂μ, ∀ t < T, ((e.game m).run (A.policy s) t).play ∈
      hull 0 (prefixReply ((e.game m).trace (A.policy s)) (t + 1)) := by
  apply ae_all_iff.mpr
  intro t
  by_cases ht : t < T
  · filter_upwards [h r hr e he t ht] with s hs _
    rw [← prefix_certification (A.policy s) _ (t + 1) hr he e.oracle
      ((e.game m).consistent (A.policy s) (t + 1))]
    exact hs
  exact Filter.Eventually.of_forall fun _ h' => (ht h').elim

theorem CertifiedAE.feasible (h : CertifiedAE μ A T D L) (hr : 0 < r)
    (e : Oblivious n T D L r) (he : UniqueMin e.body) (t : ℕ) (ht : t < T) :
    ∀ᵐ s ∂μ, ((e.game m).run (A.policy s) t).play ∈ e.body.carrier := by
  filter_upwards [h r hr e he t ht] with s hs
  exact hs r hr e.body he e.oracle ((e.game m).consistent (A.policy s) (t + 1))

end Lemmata.RollingBallRegret.Unknown.Unique
