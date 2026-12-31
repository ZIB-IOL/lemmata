module

public import Lemmata.RollingBallRegret.Unknown.Valid
public import Mathlib.Tactic

/-! Connect the concrete pair update to the geometric recurrence. In
the swapped branch reorder the *old* cores to match the sorted replies. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.ListRule
open Grid Refresh Finset
open scoped RealInnerProductSpace
variable {n m T : ℕ} {U : Units T m} {G : Grid U} {A : ListRule G n}
  {a : Space n} {C : Body a A.D A.b} {O : Oracle C} {X : Inputs G n} {i k : ℕ}

noncomputable def normal (A : ListRule G n) (i : ℕ) (r : Row n) (k : ℕ) :=
  A.axis i r k (A.progress i r k)

theorem normal_unit (A : ListRule G n) (i : ℕ) (r : Row n) (k : ℕ) :
    ‖A.normal i r k‖ = 1 := A.unit_direction _

theorem step_target (G : Grid U) (i : ℕ) (r : Row n) (k : ℕ) :
    ListRule.target G i r (k+1) = ListRule.target G i r k + step G i r := by
  rw [ListRule.target,ListRule.target,Nat.cast_add,Nat.cast_one,add_smul,one_smul,add_assoc]

namespace Valid
variable (h : A.Valid O X)
include h

theorem matched (hi : i ≤ G.d) (hk : k < G.pairs i) :
    let r := A.row X i
    let g := A.normal i r k
    let p := A.result i r k
    ∃ x y : Space n, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ x + y = r.2.1.2.2 (2*k) + r.2.1.2.2 (2*k+1) ∧
      charge (G.weight i) (previous G i) x + charge (G.weight i) (previous G i) y =
        old G i r (2*k) + old G i r (2*k+1) ∧
      p.2.2 = unitDirection (g + G.coeff i • y) ∧
      gain g (G.coeff i) x (A.core r.1 p.1) + gain g (G.coeff i) y (A.core r.1 p.2) =
        A.gains i r k ∧ 0 ≤ A.gains i r k := by
  have he : 2*k < G.calls i := by unfold Grid.calls; omega
  have hf : 2*k+1 < G.calls i := by unfold Grid.calls; omega
  obtain ⟨ve,ge⟩ := h.rotated hi he (k := k) (by omega)
  obtain ⟨vf,gf⟩ := h.rotated hi hf (k := k) (by omega)
  have he' := (h.incoming hi he).2
  have hf' := (h.incoming hi hf).2
  dsimp only
  rcases (A.result_cases i (A.row X i) k).1 with hp | hp
  · rw [hp]
    exact ⟨_,_,he',hf',rfl,rfl,vf,rfl,add_nonneg ge gf⟩
  · rw [hp]
    refine ⟨_,_,hf',he',add_comm ..,add_comm ..,ve,?_,add_nonneg ge gf⟩
    exact add_comm (A.gainAt i (A.row X i) k (2*k+1)) (A.gainAt i (A.row X i) k (2*k))

theorem recurrence (hi : i ≤ G.d) (hk : k < G.pairs i) {u w d : Space n}
    (hu : ‖u‖ = 1) (hw : ‖w‖ ≤ 1)
    (hs : let r := A.row X i
          ⟪A.normal i r k,step G i r⟫ - G.weight i * A.gains i r k ≤
            2 * G.weight i * (U.a / 4 + ⟪u,d⟫ - U.a / 8 * (1 - ⟪u,w⟫))) :
    A.energy X i (k+1) ≤ max (U.a * mass i / 8)
      (A.energy X i k + 2 * G.weight i * (⟪w,d⟫ - U.a / 4 +
        (4 * ‖d‖ ^ 2 / U.a + 2 * U.a * G.coeff i ^ 2))) := by
  let r := A.row X i
  let p := A.result i r k
  let e := ListRule.target G i r k - A.progress i r k
  let g := A.normal i r k
  let R := A.charges i r k - old G i r (2*k) - old G i r (2*k+1)
  have he : e + step G i r = ‖ListRule.target G i r (k+1) - A.progress i r k‖ • g := by
    refine Eq.trans ?_ (A.residual _)
    rw [step_target]
    unfold e
    abel
  obtain ⟨x,y,hx,hy,hxy,ho,hv,hgain,hpos⟩ := h.matched hi hk
  let l := previous G i
  have hc : R + charge (G.weight i) l x + charge (G.weight i) l y = A.charges i r k := by
    unfold R l r
    linarith only [ho]
  have hb := hc.le.trans (A.charges_bound i r k hk.le)
  have hp := G.sweep_bounds i hi
  have hprev := (previous_bounds G i).1
  have hh := sweep (b := G.weight i) (l := G.coeff i) (R := R)
    U.pos (mass_pos i).le hp.1 hp.2 rfl rfl (A.normal_unit i r k) (norm_nonneg _) he
    hv hprev hprev hx hy (A.result_cases i r k).2 hb (hgain.symm ▸ hpos) hu hw
    (by rw [hgain]; exact hs)
  rw [hc] at hh
  have hd : ListRule.target G i r (k+1) - A.progress i r (k+1) =
      e + step G i r - G.weight i •
        ((A.core r.1 p.1 - x) + (A.core r.1 p.2 - y) + U.a • p.2.2) := by
    change x + y = r.2.1.2.2 (2*k) + r.2.1.2.2 (2*k+1) at hxy
    rw [step_target,progress,move]
    unfold e p result
    rw [← sub_sub, add_sub_right_comm (ListRule.target G i r k)]
    congr 3
    rw [← add_sub_add_comm, ← add_sub_add_comm, hxy]
  change ‖ListRule.target G i r (k+1) - A.progress i r (k+1)‖ + A.charges i r (k+1) ≤ _
  rw [hd, A.charges_step]
  exact hh

end Valid
end Lemmata.RollingBallRegret.Unknown.ListRule
