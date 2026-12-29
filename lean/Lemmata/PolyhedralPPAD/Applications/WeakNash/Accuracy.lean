module

public import Lemmata.PolyhedralPPAD.Applications.WeakNash.Chain
public import Lemmata.PolyhedralPPAD.Applications.WeakNash.Matching

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! A common rational normalized gap and two schedules for the full-dimensional row tolerance. -/

open Finset
open scoped Classical
noncomputable section
namespace Lemmata.PolyhedralPPAD.WeakNash
open Compiler

variable {m Q C q : ℕ} {ε δ : ℚ}

structure Scales (ε δ : ℚ) (Q q : ℕ) : Prop where
  pos : 0 < (ε : ℝ)
  Q_pos : 0 < Q
  q_pos : 0 < q
  pay : 24 ≤ (Q : ℝ) * ε * δ
  grid : 3 < (q : ℝ) * ε

lemma scales (hε : 0 < ε) (hδ : 0 < δ) : ∃ Q q, Scales ε δ Q q := by
  have he : (0 : ℝ) < ε := by exact_mod_cast hε
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ
  obtain ⟨Q,hQ⟩ := exists_nat_gt (24 / ((ε : ℝ)*δ))
  obtain ⟨q,hq⟩ := exists_nat_gt (3 / (ε : ℝ))
  refine ⟨Q,q,he,?_,?_,?_,((div_lt_iff₀ he).mp hq)⟩
  · exact_mod_cast lt_trans (show (0 : ℝ) < _ by positivity) hQ
  · exact_mod_cast lt_trans (show (0 : ℝ) < _ by positivity) hq
  · rw [mul_assoc]; exact ((div_lt_iff₀ (mul_pos he hd)).mp hQ).le

def width (Q : ℕ) := Chain.last Q+1

structure Budget (Q C : ℕ) : Prop where
  pos : 0 < C
  full : width Q ≤ C
  graph : Fintype.card (Graph.E Q) + Fintype.card Graph.D ≤ C

lemma budget (Q : ℕ) : ∃ C, Budget Q C := by
  let k := Fintype.card (Graph.E Q) + Fintype.card Graph.D
  exact ⟨width Q + k, Nat.add_pos_left (Nat.succ_pos _) _, Nat.le_add_right _ _,
    Nat.le_add_left _ _⟩

def rho (C : ℕ) : ℚ := 1/C
def base (C : ℕ) : ℕ := 4*C*C
def denom (vary : Bool) (C n : ℕ) : ℕ := if vary then base C*n else base C
def tol (vary : Bool) (C n : ℕ) : ℚ := 1/denom vary C n

lemma full_pos (Q : ℕ) (hm : 0 < m) : 0 < m*width Q := Nat.mul_pos hm (Nat.succ_pos _)

namespace Budget

variable (b : Budget Q C)
include b

theorem graph_le (hm : 0 < m) : Graph.dim m Q ≤ C*m := by
  rw [Graph.dim_eq,mul_comm m]
  apply le_trans _ (Nat.mul_le_mul_right m b.graph)
  rw [add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hm) _

theorem full_le (m : ℕ) : m*width Q ≤ C*m := by
  rw [mul_comm]; exact Nat.mul_le_mul_right _ b.full

lemma rho_pos : 0 < rho C := by
  have := b.pos
  unfold rho; positivity

variable (vary : Bool) {n : ℕ} (hn : 0 < n)
include hn

omit b in
lemma den_le : 4*C*C ≤ denom vary C n := by
  unfold denom
  split
  · exact Nat.le_mul_of_pos_right _ hn
  · exact le_rfl

lemma den_pos : 0 < denom vary C n :=
  lt_of_lt_of_le (by have := b.pos; positivity) (den_le (C := C) vary hn)

lemma tol_pos : 0 < tol vary C n := by
  have := b.den_pos vary hn
  unfold tol
  positivity

lemma tol_le : tol vary C n ≤ 1/4 := by
  have h : 4 ≤ denom vary C n := le_trans
    ((Nat.le_mul_of_pos_right _ b.pos).trans (Nat.le_mul_of_pos_right _ b.pos)) (den_le (C := C) vary hn)
  unfold tol
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)

lemma cost : 2*((width Q : ℝ)*tol vary C n) ≤ rho C := by
  have hc : (0 : ℝ) < C := by exact_mod_cast b.pos
  have hd : (0 : ℝ) < denom vary C n := by exact_mod_cast b.den_pos vary hn
  have hl : 2*width Q*C ≤ denom vary C n := le_trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide : 2 ≤ 4) b.full)) (den_le (C := C) vary hn)
  simp only [tol,rho,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
  field_simp
  exact_mod_cast hl

omit hn in
lemma charge {d : ℝ} (hd : d ≤ rho C) (h : n ≤ C*m) :
    (rho C : ℝ)*n + n*(d) ≤ 2*m := by
  have hc : (0 : ℝ) < C := by exact_mod_cast b.pos
  have ha : (rho C : ℝ)*n ≤ m := by
    rw [rho,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,one_div,inv_mul_le_iff₀ hc]
    exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) n)]

end Budget

/-- Strict feasibility gives ordinary ambient interior, including for
the inverse-linear tolerance. -/
theorem full_interior (A : FullInstance) : (interior A.polytope).Nonempty := by
  let U := ⋂ j : Fin A.n, {x : Fin A.n → ℝ | 0 < x j ∧ x j < 1}
  let V := ⋂ s : {s // s ∈ A.sets},
    {x : Fin A.n → ℝ | |∑ j ∈ s.val, x j - 1| < (A.ζ : ℝ)}
  have hu : IsOpen U := isOpen_iInter_of_finite fun j =>
    (isOpen_lt continuous_const (continuous_apply j)).inter
      (isOpen_lt (continuous_apply j) continuous_const)
  have hv : IsOpen V := isOpen_iInter_of_finite fun s => isOpen_lt
      ((continuous_finsetSum _ (fun j _ => continuous_apply j)).sub continuous_const).abs
      continuous_const
  have hs : U ∩ V ⊆ A.polytope := by
    rintro x ⟨hx,hx'⟩
    refine ⟨fun j => ?_,fun s h => le_of_lt (Set.mem_iInter.mp hx' ⟨s,h⟩)⟩
    have h : 0 < x j ∧ x j < 1 := Set.mem_iInter.mp hx j
    exact ⟨h.1.le,h.2.le⟩
  refine ⟨fun j => (A.x0 j : ℝ),interior_maximal hs (hu.inter hv) ?_⟩
  have hz := A.ζ_pos
  constructor
  · apply Set.mem_iInter.mpr
    intro j
    change 0 < (A.x0 j : ℝ) ∧ (A.x0 j : ℝ) < 1
    exact_mod_cast (show 0 < A.x0 j ∧ A.x0 j < 1 from
      ⟨by linarith [(A.strict_box j).1], by linarith [(A.strict_box j).2]⟩)
  · apply Set.mem_iInter.mpr
    intro s
    change |∑ j ∈ s.val, (A.x0 j : ℝ) - 1| < (A.ζ : ℝ)
    exact_mod_cast lt_of_le_of_lt (A.strict_rows s.val s.property) (by linarith : A.ζ-A.ζ/4 < A.ζ)

theorem graph_sound (G : Game m) (hm : 0 < m) (b : Budget Q C) (s : Scales ε δ Q q)
    {v : Fin (Graph.dim m Q) → ℝ} (hv : v ∈ (Graph.build G Q).H.matchingPolytope)
    (hg : GapLE (Graph.build G Q).H.matchingPolytope (Graph.build G Q).M v (rho C)) :
    Weak G ε δ (grid q (Graph.read Q v)) := by
  refine weak_grid G Q s.pos s.pay s.Q_pos s.q_pos s.grid (Graph.read_box G Q hv) ?_
  intro z hz
  have := b.charge (d := 0) (by exact_mod_cast b.rho_pos.le) (b.graph_le hm)
  exact (Graph.bound G Q hv hg z hz).trans (by simpa using this)

abbrev full (G : Game m) (hm : 0 < m) (b : Budget Q C) (vary : Bool) :=
  Chain.build G Q (tol vary C (m*width Q)) (b.tol_pos vary (full_pos Q hm))
    (b.tol_le vary (full_pos Q hm))

theorem full_sound (G : Game m) (hm : 0 < m) (b : Budget Q C) (s : Scales ε δ Q q)
    (vary : Bool) {v : Fin (m*width Q) → ℝ} (hv : v ∈ (full G hm b vary).polytope)
    (hg : GapLE (full G hm b vary).polytope (full G hm b vary).M v (rho C)) :
    Weak G ε δ (grid q (Chain.read v)) := by
  have hx : Chain.read v ∈ cube (Fin m) := fun i => hv.1 (Chain.atPos i 0)
  refine weak_grid G Q s.pos s.pay s.Q_pos s.q_pos s.grid hx ?_
  intro z hz
  have ha := b.charge (b.cost vary (full_pos Q hm)) (b.full_le m)
  exact (Chain.bound G Q _ _ _ hm hv hg z hz).trans ha

end Lemmata.PolyhedralPPAD.WeakNash
