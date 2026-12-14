module

public import Lemmata.PerfectComm.Rectangles
public import Lemmata.PerfectComm.Polytope

/-! A direct extended formulation. The only inequalities are sign constraints
on the original variables and on one variable per disjointness rectangle. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm
open Finset Classical
variable {α : Type} {G : SimpleGraph α}

def projection {I : Type} [Fintype I] (G : SimpleGraph α) (M : Finset α → I → ℝ) :
    Set (α → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∃ z : I → ℝ, (∀ i, 0 ≤ z i) ∧
    ∀ K : Finset α, G.IsClique (K : Set α) →
      (∑ v ∈ K, x v) + (∑ i, M K i * z i) = 1}

private lemma convex_projection {I : Type} [Fintype I] (M : Finset α → I → ℝ) :
    Convex ℝ (projection G M) := by
  rintro x ⟨px,z,pz,hz⟩ y ⟨py,w,pw,hw⟩ a b pa pb eq
  refine ⟨fun v => add_nonneg (mul_nonneg pa (px v)) (mul_nonneg pb (py v)),
    a • z + b • w,fun i => add_nonneg (mul_nonneg pa (pz i)) (mul_nonneg pb (pw i)),?_⟩
  intro K hK
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc
    _ = a * ((∑ v ∈ K, x v) + ∑ i, M K i * z i) +
        b * ((∑ v ∈ K, y v) + ∑ i, M K i * w i) := by
      simp only [mul_add,mul_sum,sum_add_distrib,mul_left_comm (M K _) a,
        mul_left_comm (M K _) b]
      ring
    _ = 1 := by rw [hz K hK,hw K hK,mul_one,mul_one,eq]

variable [Fintype α]

/-- A concrete sign-constrained extension with at most size inequalities.
All other constraints are affine equations indexed by cliques. -/
def HasCliqueLift (G : SimpleGraph α) (size : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (M : Finset α → I → ℝ),
    Fintype.card α + Fintype.card I ≤ size ∧
    (∀ K i, M K i = 0 ∨ M K i = 1) ∧ convexHull ℝ (points G) = projection G M

theorem extension_of_protocol (pg : Perfect G) {b : ℕ} (p : Can (game G) b) :
    HasCliqueLift G (Fintype.card α + 2^b) := by
  obtain ⟨q⟩ := p.rectangles
  let M (K : Finset α) (i : q.I) : ℝ := bit (q.left i K)
  refine ⟨q.I,q.finite,M,Nat.add_le_add_left q.bound _,?_,?_⟩
  · intro K i
    by_cases h : q.left i K <;> simp [M,bit,h]
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_projection M)
    rintro _ ⟨S,hs,rfl⟩
    let z (i : q.I) : ℝ := bit (q.right i S)
    refine ⟨fun v => Nat.cast_nonneg _, z,fun i => Nat.cast_nonneg _,?_⟩
    intro K hk
    have hz : (∑ i, M K i * z i) = if Disjoint K S then (1:ℝ) else 0 := by
      refine Eq.trans ?_ (q.exact_sum K S ⟨hk,hs⟩)
      apply sum_congr rfl
      intro i _
      by_cases a : q.left i K <;> by_cases b' : q.right i S <;> simp [M,z,bit,a,b']
    rw [hz]
    exact inc_sum hk hs
  · rintro x ⟨px,z,pz,hz⟩
    apply pg.from_cliques px
    intro K hk
    have h : 0 ≤ ∑ i, M K i * z i :=
      sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (pz i)
    exact (le_add_of_nonneg_right h).trans_eq (hz K hk)

/-- The stable-set polytope is the exact projection of an LP of the claimed size. -/
theorem perfect_extension (pg : Perfect G) :
    HasCliqueLift G (Fintype.card α + 2 ^ bits (Fintype.card α)) :=
  extension_of_protocol pg (perfect_communication pg)

end Lemmata.PerfectComm
