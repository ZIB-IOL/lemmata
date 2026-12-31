module

public import Lemmata.RollingBallRegret.Unknown.Hull

/-! The finite-record result applied to adaptive strategies in the original protocol. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown

variable {n m : ℕ} {a : Space n} {D r : ℝ} {C : Body a D r}
variable (A : Strategy (Space n) m) (ω : ℕ → Round (Space n) m) (k : ℕ)

/-- Record the actual queries, representing the public padding in round zero
by zero directions. No call is required to fill those slots. -/
def prefixQuery (i : Fin k × Fin m) : Space n :=
  if i.1.val = 0 then 0 else
    A.query i.1 i.2 (fun s => ω s, fun j => (ω i.1).1 ⟨j.val, j.isLt.trans i.2.isLt⟩)

def prefixReply (i : Fin k × Fin m) : Space n := (ω i.1).1 i.2

theorem consistent_iff (O : Oracle C) :
    A.Consistent O ω k ↔ ∀ i, O.answer (prefixQuery A ω k i) = prefixReply ω k i := by
  constructor
  · rintro h ⟨t, j⟩
    by_cases ht : t.val = 0 <;>
      simpa [prefixQuery, prefixReply, ht, O.at_zero] using (h t.val t.isLt j).symm
  · intro h t ht j
    by_cases hz : t = 0 <;>
      simpa [prefixQuery, prefixReply, hz, O.at_zero] using (h (⟨t, ht⟩, j)).symm

/-- Only records through the current calls matter. In particular the current
gradient is absent from both the queries and the hull. -/
theorem prefix_certification (hr : 0 < r) (O : Oracle C) (h : A.Consistent O ω k) :
    {x | ∀ b : ℝ, 0 < b → ∀ (B : Body a D b) (F : Oracle B),
      A.Consistent F ω k → x ∈ B.carrier} = hull a (prefixReply ω k) := by
  rw [← hull_certification (prefixQuery A ω k) _ hr C O ((consistent_iff A ω k O).mp h)]
  ext x
  simp only [certifiedSet, Set.mem_ofPred_eq, consistent_iff]

/-- Characterization for one strategy chosen before the radius. The right side
tests hull membership only on realizable prefixes. -/
theorem certified_iff_hull (a : Space n) (D : ℝ) :
    (∀ r : ℝ, 0 < r → A.Certified a D r) ↔
      ∀ r : ℝ, 0 < r → ∀ (C : Body a D r) (O : Oracle C)
        (ω : ℕ → Round (Space n) m) (t : ℕ), A.Consistent O ω (t + 1) →
          A.position a ω t ∈ hull a (prefixReply ω (t + 1)) := by
  constructor
  · intro h r hr C O ω t hc
    rw [← prefix_certification A ω (t + 1) hr O hc]
    exact fun b hb B F hF => h b hb B F ω t hF
  · intro h r hr C O ω t hc
    exact hull_subset O ((consistent_iff A ω _ O).mp hc) (h r hr C O ω t hc)

end Lemmata.RollingBallRegret.Unknown
