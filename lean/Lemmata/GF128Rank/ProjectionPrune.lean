module

public import Lemmata.GF128Rank.SpanEnumeration
public import Lemmata.GF128Rank.ProjectionBits

@[expose] public section

namespace Lemmata.GF128Rank

open Matrix

/-- Pack the coefficients of a matrix in row-major order. -/
def packMatrix {m n : ℕ} (a : Matrix (Fin m) (Fin n) F₂) : BitVec (m * n) :=
  packCoordinates fun i =>
    let ij := (finProdFinEquiv (m := m) (n := n)).symm i
    a ij.1 ij.2

@[simp] theorem matrixOfPacked_packMatrix {m n : ℕ} (a : Matrix (Fin m) (Fin n) F₂) :
    matrixOfPacked (m := m) (n := n) (packMatrix a) = a := by
  ext i j
  have he := congrFun (rowVector_packCoordinates (fun k : Fin (m * n) =>
    let ij := (finProdFinEquiv (m := m) (n := n)).symm k
    a ij.1 ij.2)) (finProdFinEquiv (i, j))
  change rowVector (packMatrix a) (finProdFinEquiv (i, j)) =
    a ((finProdFinEquiv (m := m) (n := n)).symm (finProdFinEquiv (i, j))).1
      ((finProdFinEquiv (m := m) (n := n)).symm (finProdFinEquiv (i, j))).2 at he
  rw [Equiv.symm_apply_apply] at he
  have hi : (finProdFinEquiv (m := m) (n := n) (i,j)).val = i.val * n + j.val := by
    change j.val + n * i.val = _
    ac_rfl
  change (if (packMatrix a).getLsbD (i.val * n + j.val) then (1 : F₂) else 0) = a i j
  change (if (packMatrix a).getLsbD (finProdFinEquiv (i,j)).val then (1 : F₂) else 0) = a i j at he
  rwa [hi] at he

theorem matrixOfPacked_xor {m n : ℕ} (a b : BitVec (m * n)) :
    matrixOfPacked (m := m) (n := n) (a ^^^ b) = matrixOfPacked a + matrixOfPacked b := by
  ext i j
  have h := congrFun (rowVector_xor a b) (finProdFinEquiv (i, j))
  simpa [matrixOfPacked, rowVector, finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using h

@[simp] theorem matrixOfPacked_zero {m n : ℕ} :
    matrixOfPacked (m := m) (n := n) (0 : BitVec (m * n)) = 0 := by
  ext i j
  simp [matrixOfPacked]

/-- Every projection used in a pruning node is rank nonincreasing. -/
theorem rank_project_le {l r : ℕ}
    (p : Matrix (Fin l) (Fin 7) F₂) (a : Matrix (Fin 7) (Fin 7) F₂)
    (q : Matrix (Fin 7) (Fin r) F₂) :
    (p * a * q).rank ≤ a.rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem projectPacked_spec {l r : ℕ} (p : BitVec (l * 7)) (q : BitVec (7 * r)) (w : BitVec 49) :
    matrixOfPacked (m := l) (n := r) (projectPacked p q w) =
      matrixOfPacked (m := l) (n := 7) p * matrixOfPacked (m := 7) (n := 7) w *
        matrixOfPacked (m := 7) (n := r) q := by
  exact projectedMatrixBits_spec p q w

theorem matrixOfPacked_injective {m n : ℕ} : Function.Injective (@matrixOfPacked m n) := by
  intro a b h
  apply rowVector_injective
  funext k
  let ij := (finProdFinEquiv (m := m) (n := n)).symm k
  have hk : (finProdFinEquiv (m := m) (n := n) ij).val = k.val :=
    congrArg Fin.val (Equiv.apply_symm_apply finProdFinEquiv k)
  have hi : ij.1.val * n + ij.2.val = k.val := by
    rw [← hk]
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  have hh := congrFun (congrFun h ij.1) ij.2
  simpa only [matrixOfPacked, Matrix.of_apply, hi, rowVector] using hh

theorem projectPacked_xor {l r : ℕ} (p : BitVec (l * 7)) (q : BitVec (7 * r)) (a b : BitVec 49) :
    projectPacked p q (a ^^^ b) = projectPacked p q a ^^^ projectPacked p q b := by
  apply matrixOfPacked_injective (m := l) (n := r)
  rw [matrixOfPacked_xor, projectPacked_spec, projectPacked_spec, projectPacked_spec,
    matrixOfPacked_xor, Matrix.mul_add, Matrix.add_mul]

@[simp] theorem projectPacked_zero {l r : ℕ} (p : BitVec (l * 7)) (q : BitVec (7 * r)) :
    projectPacked p q 0 = 0 := by
  apply matrixOfPacked_injective (m := l) (n := r)
  rw [projectPacked_spec, matrixOfPacked_zero, Matrix.mul_zero, Matrix.zero_mul, matrixOfPacked_zero]

/-- Check that the undecided generators vanish under a projection and that the
base already has projected rank above two. -/
def checkProjectionPrune {l r : ℕ} (p : BitVec (l * 7)) (q : BitVec (7 * r))
    (base : BitVec 49) (undecided : List (BitVec 49)) : Bool :=
  undecided.all (fun w => projectPacked p q w == 0) &&
    !packedRankLETwo (List.ofFn (packedRows (m := l) (n := r) (projectPacked p q base)))

/-- A validated projection node excludes an entire affine block. This is
independent of how the projection was found. -/
theorem checkProjectionPrune_sound {l r : ℕ} (p : BitVec (l * 7)) (q : BitVec (7 * r))
    (base : BitVec 49) (undecided : List (BitVec 49))
    (h : checkProjectionPrune p q base undecided = true) :
    ∀ x ∈ spanWords undecided, 2 < (matrixOfPacked (m := 7) (n := 7) (base ^^^ x)).rank := by
  let M := matrixOfPacked (m := 7) (n := 7)
  let P := matrixOfPacked (m := l) (n := 7) p
  let Q := matrixOfPacked (m := 7) (n := r) q
  simp only [checkProjectionPrune, Bool.and_eq_true] at h
  obtain ⟨hleft, hright⟩ := h
  have hv : ∀ w ∈ undecided, P * M w * Q = 0 := by
    intro w hw
    have hh := beq_iff_eq.mp (List.all_eq_true.mp hleft w hw)
    have hh' := congrArg (matrixOfPacked (m := l) (n := r)) hh
    simpa only [projectPacked_spec, matrixOfPacked_zero, M, P, Q] using hh'
  have hz : ∀ x ∈ spanWords undecided, P * M x * Q = 0 := by
    clear hleft hright
    induction undecided with
    | nil =>
      intro x hx
      have he : x = 0 := by simpa [spanWords] using hx
      subst x
      have hzero : M (0 : BitVec 49) = 0 := matrixOfPacked_zero
      rw [hzero, Matrix.mul_zero, Matrix.zero_mul]
    | cons a rest ih =>
      intro x hx
      rw [spanWords, List.mem_append, List.mem_map] at hx
      have ht := ih (fun w hw => hv w (by simp [hw]))
      rcases hx with hx | ⟨y, hy, rfl⟩
      · exact ht x hx
      · rw [show M (a ^^^ y) = M a + M y from matrixOfPacked_xor _ _,
          Matrix.mul_add, Matrix.add_mul, hv a (by simp), ht y hy, add_zero]
  have hr : 2 < (P * M base * Q).rank := by
    have hh : ¬ (matrixOfPacked (projectPacked p q base)).rank ≤ 2 := by
      intro hle
      rw [(packedRankLETwo_iff_packedMatrix _).mpr hle] at hright
      cases hright
    simpa only [projectPacked_spec, P, Q, M] using (not_le.mp hh)
  intro x hx
  have he : P * M (base ^^^ x) * Q = P * M base * Q := by
    rw [show M (base ^^^ x) = M base + M x from matrixOfPacked_xor _ _,
      Matrix.mul_add, Matrix.add_mul, hz x hx, add_zero]
  exact hr.trans_le (he ▸ rank_project_le P (M (base ^^^ x)) Q)

end Lemmata.GF128Rank
