module

public import Lemmata.RollingBallRegret.Known.SphereNet
public import Lemmata.RollingBallRegret.FrameProbability
public import Mathlib.Tactic

/-! Known-radius hard prefixes in physical units. Either a public
ball or a finite scaled one-net gives a uniform support floor. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Known
open Minimax Unknown Real
open scoped RealInnerProductSpace
variable {k Q : ℕ} {D r : ℝ}

structure Setup (k : ℕ) (D r : ℝ) (kind : PublicSet := .ball) where
  hk : 0 < k
  hd : 2 * r < D
  hr : 0 ≤ r
  ε : ℝ
  pos : 0 < ε
  small : ε ≤ 1

namespace Setup
variable {kind : PublicSet} (P : Setup k D r kind) (F : Labels k Q)

def w (_ : Setup k D r kind) := (D - 2 * r) / 3
def A (_ : Setup k D r kind) := (D - 2 * r) / 2
def a := P.w / √k
def β := P.ε * P.a / 100
def δ := P.β / (100 * (k : ℝ) ^ 2)
def S := 2 * P.A ^ 2 / P.δ
def η := P.δ / (1 + P.a * k + P.w)

theorem width : 2 * P.A + 2 * r = D := by unfold A; ring
theorem w_pos : 0 < P.w := by unfold w; linarith [P.hd]
theorem axis_width : P.A = 3 * P.w / 2 := by unfold A w; ring
theorem a_pos : 0 < P.a := div_pos P.w_pos (sqrt_pos.mpr (by exact_mod_cast P.hk))
theorem a_le : P.a ≤ P.w := div_le_self P.w_pos.le (one_le_sqrt.mpr (by exact_mod_cast P.hk))
theorem beta_pos : 0 < P.β := div_pos (mul_pos P.pos P.a_pos) (by norm_num)
theorem beta_le : P.β ≤ P.w / 100 :=
  div_le_div_of_nonneg_right ((mul_le_of_le_one_left P.a_pos.le P.small).trans P.a_le) (by norm_num)
theorem delta_pos : 0 < P.δ := by have := P.hk; unfold δ; exact div_pos P.beta_pos (by positivity)
theorem delta_le : 100 * P.δ ≤ P.β := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast P.hk
  have he : P.δ * (100 * (k : ℝ) ^ 2) = P.β := div_mul_cancel₀ _ (by have := P.hk; positivity)
  linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hk) P.delta_pos.le]
theorem eta_pos : 0 < P.η := div_pos P.delta_pos (by have := P.a_pos; have := P.w_pos; positivity)

def points (c : ℕ) : Set (Space (dimension k Q)) :=
  kind.generators _ P.β ∪ {P.A • anchorAxis k Q, -(P.A • anchorAxis k Q)} ∪
    {x | x ∈ prefixAtoms F P.w P.hk c}

theorem mem_points {x : Space (dimension k Q)} {c : ℕ} :
    x ∈ P.points F c ↔ x ∈ kind.generators _ P.β ∨ x = P.A • anchorAxis k Q ∨
      x = -(P.A • anchorAxis k Q) ∨ ∃ j < c, atom (directionFrame F) P.w (slotAt P.hk j) = x := by
  simp [points, prefixAtoms, or_assoc]
  tauto

theorem mem (P : Setup k D r) {x : Space (dimension k Q)} {c : ℕ} :
    x ∈ P.points F c ↔ ‖x‖ ≤ P.β ∨ x = P.A • anchorAxis k Q ∨
      x = -(P.A • anchorAxis k Q) ∨ ∃ j < c, atom (directionFrame F) P.w (slotAt P.hk j) = x := by
  simp [points, PublicSet.generators, Metric.mem_closedBall, prefixAtoms, or_assoc]
  tauto

theorem finite_points (P : Setup k D r .net) (c : ℕ) : (P.points F c).Finite :=
  ((PublicSet.finite _ _).union ((Set.finite_singleton _).insert _)).union (List.finite_toSet _)

theorem data (c : ℕ) : Spindle.Data (P.points F c) P.A P.S P.δ := by
  have hA : 0 < P.A := by linarith [P.axis_width, P.w_pos]
  have hδ := P.delta_pos
  refine ⟨?_, (P.mem_points F).mpr (.inl (kind.zero _ P.beta_pos.le)), ?_, ?_, ?_, ?_⟩
  · exact ((kind.compact _ _).union ((Set.finite_singleton _).insert _).isCompact).union
      (List.finite_toSet _).isCompact
  · intro y hy
    rcases (P.mem_points F).mp hy with h | rfl | rfl | ⟨j,_,rfl⟩
    · linarith [kind.bound P.beta_pos.le h, P.beta_le, P.axis_width, P.w_pos]
    · simp [norm_smul, norm_anchorAxis, abs_of_pos hA]
    · simp [norm_smul, norm_anchorAxis, abs_of_pos hA]
    rw [P.axis_width]
    exact atom_norm _ (directionFrame_orth F) P.w_pos.le _
  · apply (le_div_iff₀ hδ).mpr
    have hh : P.δ ≤ 2 * P.A := by linarith [P.delta_le, P.beta_le, P.axis_width, P.w_pos]
    linarith [mul_le_mul_of_nonneg_left hh hA.le]
  · unfold S; positivity
  · exact (div_mul_cancel₀ _ hδ.ne').ge

def body (c : ℕ) := (P.data F c).body P.width P.hr
def oracle (c : ℕ) : Oracle (P.body F c) := (P.data F c).oracle P.width P.hr

theorem geometry (c : ℕ) : UniqueMin (P.body F c) ∧ Metric.diam (P.body F c).carrier = D ∧
    MaximumRadius (P.body F c) := by
  have hp : P.A • anchorAxis k Q ∈ P.points F c := (P.mem_points F).mpr (.inr (.inl rfl))
  have hn : -(P.A • anchorAxis k Q) ∈ P.points F c := (P.mem_points F).mpr (.inr (.inr (.inl rfl)))
  refine ⟨(P.data F c).unique _ _, (P.data F c).diameter _ _ (norm_anchorAxis ..) hp hn,
    (P.data F c).maximum _ _ (norm_anchorAxis ..) (norm_verticalAxis ..)
      ((real_inner_comm ..).trans (perpendicular_axes ..)) hp P.delta_pos ?_⟩
  intro y hy ne
  have h : P.β + 2 * P.δ ≤ P.A := by linarith [P.delta_le,P.beta_le,P.axis_width,P.w_pos]
  apply le_trans _ h
  apply add_le_add_left
  rcases (P.mem_points F).mp hy with hb | he | rfl | ⟨j,_,rfl⟩
  · exact (real_inner_le_norm ..).trans (by rw [norm_anchorAxis,one_mul]; exact kind.bound P.beta_pos.le hb)
  · contradiction
  · simp only [inner_neg_right,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_anchorAxis]
    linarith [P.beta_pos, P.axis_width, P.w_pos]
  rw [atom_flat _ _ (fun h => (perpendicular_frame F h).2)]
  exact P.beta_pos.le

end Setup
end Lemmata.RollingBallRegret.Known
end
