module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.OracleCodes
public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.OracleSchedule

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Exact polynomial-time Euclidean projection onto a rational polyhedron

The input gives the integer half-spaces (one positive denominator cleared per
row) and a rational query. The algorithm computes a penalty bound, makes a
rounded integer cut run, takes the lowest-cost center, then recovers the exact
projection from the tight rows. No separation or projection program is supplied.
-/

namespace Lemmata.PolyhedralPPAD.Performative.Oracle

open Superstring.BitCode Superstring.BitCode.Poly Complexity PDDec Module
open scoped RealInnerProductSpace
noncomputable section

def setup (t : Input) : Data := (t, exponent t, 20 * exponent t)

def center (t : Input) (i : ℕ) :=
  (runC cutter (i, setup t, param (exponent t), start t.2.1.length (exponent t))).1

def best (N : ℕ) (f : ℕ → Word) :=
  PDDec.choose N fun i => (List.range (N+1)).all fun j => !wpos (wadd (f i) (wneg (f j)))

def pick (t : Input) :=
  best (steps t.2.1.length (exponent t)) fun i => score (setup t) (center t i)

/-- The bit-stack projection program, total on all codes. -/
def project (t : Input) : Vec :=
  if decide (t.2.1.length = 0) then t.2 else finish (setup t) (center t (pick t))

section Poly
variable {α : Type} [Coded α] {t : α → Input} {d k i : α → ℕ}

@[fun_prop] theorem poly_expFn (ht : Poly t) : Poly (fun s => exponent (t s)) :=
  poly_exponent.comp ht

@[fun_prop] theorem poly_setup (ht : Poly t) : Poly (fun s => setup (t s)) := by
  unfold setup; fun_prop

@[fun_prop] theorem poly_center (ht : Poly t) (hi : Poly i) :
    Poly (fun s => center (t s) (i s)) := by
  unfold center
  exact fst.comp ((poly_runC poly_cutter).comp (by fun_prop))

theorem poly_best {N : α → ℕ} {f : α → ℕ → Word} (hN : Poly N)
    (hf : Poly (fun s : α × ℕ => f s.1 s.2)) :
    Poly (fun s => best (N s) (f s)) := by
  unfold best
  refine poly_choose hN ?_
  have hi : Poly (fun s : (α × ℕ) × ℕ => f s.1.1 s.1.2) := hf.comp fst
  have hj : Poly (fun s : (α × ℕ) × ℕ => f s.1.1 s.2) := hf.comp ((fst.comp fst).pair snd)
  exact Poly.allFn (p := fun s : (α × ℕ) × ℕ =>
    !wpos (wadd (f s.1.1 s.1.2) (wneg (f s.1.1 s.2))))
      (Poly.not.comp (poly_pos (poly_add hi (poly_neg hj)))) (by fun_prop)

attribute [local irreducible] center setup score finish exponent

theorem poly_pick : Poly pick := by
  unfold pick
  exact poly_best (by fun_prop) (by fun_prop)

theorem poly_project : Poly project := by
  have := poly_pick
  unfold project; fun_prop

end Poly

lemma best_spec (N : ℕ) (f : ℕ → Word) (j : ℕ) (hj : j ≤ N) :
    val (f (best N f)) ≤ val (f j) := by
  let P (i : ℕ) := ∀ j ∈ Finset.range (N+1), val (f i) ≤ val (f j)
  classical
  have h : best N f = Nat.findGreatest P N := by
    refine choose_eq _ _ fun i _ => ?_
    simp only [P, List.all_eq_true, List.mem_range, Finset.mem_range, Bool.not_eq_true',
      ← Bool.not_eq_true, wpos_iff, val_add, val_neg, not_lt, ← sub_eq_add_neg, sub_nonpos]
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.range (N+1))
    (fun i => val (f i)) ⟨0, by simp⟩
  rw [h]
  exact Nat.findGreatest_spec (P := P) (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    hmin j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

variable {d k : ℕ}
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
variable {b : OrthonormalBasis (Fin d) ℝ W} {R : Rows} {u : Vec} {q p : W}

set_option maxHeartbeats 1500000 in
/-- Among polynomially many centers, the least score meets the objective threshold. -/
theorem pick_spec (hu : Represents b u q) (hd : 0 < d) (hk : k = exponent (R,u))
    (h : Bounds (normals (m := R.length) b R) (bound R) q p (2^k)) :
    ∃ z : Fin d → ℤ, RepV (center (R,u) (pick (R,u))) z ∧
      cost (normals (m := R.length) b R) (bound R) q (2^k) (grid b (20*k) z) ≤
        ‖p - q‖ ^ 2 + 1 / ((2 : ℝ)^k)^6 := by
  let B : ℝ := 2 ^ k
  let n := 20*k
  let t : Data := ((R,u), k, n)
  let A := normals (m := R.length) b R
  let P := param k
  let Rn : ℤ := 2 ^ (22*k)
  have hc : d = finrank ℝ W := by
    simpa using (Module.finrank_eq_card_basis b.toBasis).symm
  have hc' : Fintype.card (Fin d) = finrank ℝ W := by rwa [Fintype.card_fin]
  have hdim : 0 < finrank ℝ W := by omega
  have hdB : (d : ℝ) ≤ B := by
    have hdk : d ≤ k := by rw [hk, exponent]; simp only [hu.len, budgetBits]; omega
    unfold B
    exact_mod_cast (Nat.lt_two_pow_self (n := d)).le.trans
      (Nat.pow_le_pow_right (by decide) hdk)
  have hB : 16 ≤ B := h.large
  have hb : 0 < B := h.pos
  have hv := hu.pos
  have hR : 0 ≤ Rn := by unfold Rn; positivity
  have hr : 0 < 1 / B ^ 12 := by positivity
  have hδ : 0 ≤ 1 / B ^ 16 := by positivity
  obtain ⟨hT, hΓ, hγ, hacc, hδr, h8, hRδ⟩ := schedule (k := k) rfl hB hd hdB
  let G := integerCut (d := d) t
  let Z := zRun P.1 (val P.2.1) (bv P.2.2) G (fun _ => 0) Rn
  have hsetup : setup (R,u) = t := by simp [setup, t, n, hk]
  have hrep (i : ℕ) : RepV (center (R,u) i) (Z i).1 := by
    unfold center
    simp only [hsetup, ← hk, hu.len]
    exact (runC_rep b hdim hc (n := n) P hT hΓ hr hδ hγ hacc
      cutter t (G := G) (cutter_rep hu R k n) (X₀ := fun _ => 0) hR h8 hRδ
      (start d k) (start_rep d k).1 (start_rep d k).2 i).1
  let g : W → W := fun x => (bv u.2 * (2 : ℝ)^n) • direction A (bound R) q B x
  have hacc' : 28 / (2 : ℝ)^P.1 + (Fintype.card (Fin d) : ℝ)^2 / 2^n ≤ 1 / B^16 := by
    rw [Fintype.card_fin]; exact hacc
  have hrun := zRun_isRoundRun b hdim hc' (m := 0) hT hΓ hr hδ hγ hacc'
    (g := g) (G := G) (integerCut_spec hu R k n) (fun _ => 0) Rn
  have h0 : toW b (fun _ => ((0 : ℤ) : ℚ) / 2^n) = 0 := by simp [toW]
  have hrn : (((Rn : ℚ) / 2^n : ℚ) : ℝ) = B^2 := by
    unfold Rn n B; push_cast
    rw [show 22*k = 2*k + 20*k by omega, pow_add, mul_div_cancel_right₀ _ (by positivity),
      Nat.mul_comm 2 k, pow_mul]
  change IsRoundRun g (toW b (fun _ => ((0 : ℤ) : ℚ) / 2^n))
    (((Rn : ℚ) / 2^n : ℚ) : ℝ) (1/B^12) (1/B^16)
    (fun i => toP b (zDec n (Z i))) at hrun
  rw [h0, hrn] at hrun
  have hz : ‖p - 0‖ + 1 / B^12 ≤ B^2 := by
    have h1 : 1 ≤ B := by linarith
    have he : 1 / B^12 ≤ (1 : ℝ) := by
      rw [div_le_iff₀ (by positivity), one_mul]; exact one_le_pow₀ h1
    have hp : ‖p‖ ≤ B := h.point
    rw [sub_zero]; nlinarith
  let stop := fun x => cost A (bound R) q B x ≤ ‖p - q‖ ^ 2 + 1 / B^6
  have hg (x : W) (hx : ¬ stop x) : g x ≠ 0 ∧
      ∀ y ∈ Metric.closedBall p (1/B^12), ⟪g x, y - x⟫ ≤ 0 := by
    obtain ⟨hn, he⟩ := h.cut x hx
    unfold g
    refine ⟨smul_ne_zero (by positivity) hn, fun y hy => ?_⟩
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (he y hy)
  rw [hc] at hδr
  obtain ⟨j, hj, hjc⟩ := ell_stop_round_count hdim hr hz hδ hδr hg hrun
  rw [← hc] at hj
  have hj' : j ≤ steps u.1.length k := by
    rw [hu.len]
    exact hj.le.trans (count_bound d k rfl hB)
  let i := pick (R,u)
  refine ⟨_, hrep i, ?_⟩
  have hmin : val (score t (center (R,u) i)) ≤ val (score t (center (R,u) j)) := by
    have hidx : i = best (steps u.1.length k) (fun l => score t (center (R,u) l)) := by
      simp only [i, pick, hsetup, ← hk]
    rw [hidx]
    exact best_spec _ (fun l => score t (center (R,u) l)) j hj'
  rw [← Int.cast_le (R := ℝ)] at hmin
  unfold t at hmin
  rw [val_score hu R k n (hrep i), val_score hu R k n (hrep j),
    mul_le_mul_iff_right₀ (by positivity)] at hmin
  exact hmin.trans hjc

/-- Exact rational Euclidean projection in any orthonormal chart with an integer
half-space presentation. No dimensional lower bound or Slater condition. -/
theorem project_spec {X : Set W} {P : W → W} (hr : Description b R X)
    (hp : ∀ x, P x ∈ X ∧ ∀ w ∈ X, ⟪x - P x, w - P x⟫ ≤ 0) :
    Project b project R P := by
  intro u q hu
  by_cases hd : d = 0
  · have hn : u.1.length = 0 := hu.len.trans hd
    simp only [project, hn, decide_true, ↓reduceIte]
    exact ⟨hu.len, hu.pos, fun i => by have hi := i.isLt; omega⟩
  have hn : u.1.length ≠ 0 := by rwa [hu.len]
  obtain ⟨z, hz, he⟩ := pick_spec hu (Nat.pos_of_ne_zero hd) rfl (input_bounds hr hp hu).1
  simp only [project, hn, decide_false, Bool.false_eq_true, ↓reduceIte]
  unfold setup
  exact finish_spec (n := 20 * exponent (R,u)) hr hp hu rfl hz he

/-- Lift the projector through the instance's half-space reader. -/
def projector {β : Type} (rows : β → Rows) (t : β × Vec) := project (rows t.1, t.2)

theorem poly_projector {β : Type} [Coded β] {rows : β → Rows} (h : Poly rows) :
    Poly (projector rows) := poly_project.comp ((h.comp fst).pair snd)

theorem projector_spec {β : Type} {rows : β → Rows} {I : β} {X : Set W} {P : W → W}
    (hr : Description b (rows I) X)
    (hp : ∀ x, P x ∈ X ∧ ∀ w ∈ X, ⟪x - P x, w - P x⟫ ≤ 0) :
    Project b (projector rows) I P := by
  intro u q hu
  unfold projector
  exact project_spec hr hp u q hu

end
end Lemmata.PolyhedralPPAD.Performative.Oracle
