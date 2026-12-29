module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The integer characteristic recurrence and exact recovery of active rows

Exact feasibility repair. For an integer matrix `L` put
`G = LᵀL` and run the Faddeev–LeVerrier recurrence `a₀ = 1`, `P₀ = I`,
`a_{k+1} = tr(G P_k)`, `P_{k+1} = a_{k+1} I − (k+1) G P_k` over `ℤ` (`PZ`, `aZ`).

* `splitU`, `over`, `unonneg`: sums `U f k S` over ordered selections without repetition (the
  elementary symmetric functions times `k!`, never named); `diagRep`, `aRep`: in an eigenbasis of
  `G` the recurrence is diagonal with entries `U`.
* `last_kernel`: at the last nonzero coefficient `a_s`, `a_s > 0` and `L P_s = 0`.
* `P_step`, `move_bound`: `a_s w − P_s w = s P_{s−1} Lᵀ(L w)`, so the motion is bounded by the
  row errors; `P_growth`: entries of `P_k` are at most `(2p²mH²)^k`.
* `cast_PZ`, `cast_aZ`, `cast_gram`: the integer recurrence casts to the real one.
* **`recover`**: from small residuals `|L w| ≤ t` of a homogeneous `w` with `w_j = 1`,
  `v = P_s w` has `v_j > 0`, `L v = 0` exactly, and `|v_i/v_j − w_i| ≤ 4e`.

Adapted from the earlier recurrence argument in `MembershipProbe.lean`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Recurrence
variable {ι : Type} [DecidableEq ι] (f : ι → ℝ)
/-- Sum of products over ordered selections without repetition. -/
noncomputable def U : ℕ → Finset ι → ℝ
  | 0, _ => 1
  | k+1, S => ∑ i ∈ S, f i * U k (S.erase i)

/-- Separate selections that contain a given index. -/
theorem splitU (k : ℕ) {S : Finset ι} {i : ι} (hi : i ∈ S) :
    U f (k+1) S = U f (k+1) (S.erase i) + (k+1 : ℝ) * f i * U f k (S.erase i) := by
  induction k generalizing S with
  | zero =>
    simp only [U, Nat.cast_zero, zero_add, one_mul, mul_one]
    exact (sum_erase_add _ _ hi).symm
  | succ k ih =>
    rw [U, ← sum_erase_add _ _ hi]
    have he : (∑ j ∈ S.erase i, f j * U f (k+1) (S.erase j)) =
        ∑ j ∈ S.erase i, (f j * U f (k+1) ((S.erase i).erase j) +
          ((k:ℝ)+1) * f i * (f j * U f k ((S.erase i).erase j))) := by
      refine sum_congr rfl fun j hj => ?_
      have h : i ∈ S.erase j := mem_erase.mpr ⟨(mem_erase.mp hj).1.symm, hi⟩
      rw [ih h, erase_right_comm]; ring
    rw [he, sum_add_distrib, ← mul_sum]
    change U f (k+2) (S.erase i) + ((k:ℝ)+1)*f i*U f (k+1) (S.erase i) +
      f i*U f (k+1) (S.erase i) = _
    push_cast; ring

theorem over (k : ℕ) (S : Finset ι) (hk : S.card < k) : U f k S = 0 := by
  induction k generalizing S with
  | zero => omega
  | succ k ih =>
    rw [U]
    refine sum_eq_zero fun i hi => ?_
    have he := card_erase_add_one hi
    rw [ih _ (by omega), mul_zero]

theorem unonneg (hf : ∀ i, 0 ≤ f i) (k : ℕ) (S : Finset ι) : 0 ≤ U f k S := by
  induction k generalizing S with
  | zero => exact zero_le_one
  | succ k ih => rw [U]; exact sum_nonneg fun i _ => mul_nonneg (hf i) (ih _)

open Matrix
open scoped Matrix
variable [Fintype ι]
noncomputable def P (G : Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | k+1 => trace (G * P G k) • (1 : Matrix ι ι ℝ) - ((k:ℝ)+1) • (G * P G k)
noncomputable def a (G : Matrix ι ι ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => trace (G * P G k)
theorem tr (V : unitary (Matrix ι ι ℝ)) (Y : Matrix ι ι ℝ) :
    trace ((Unitary.conjStarAlgAut ℝ _ V) Y) = trace Y := by
  rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle]
  simp
theorem diagRep (V : unitary (Matrix ι ι ℝ)) {G : Matrix ι ι ℝ}
    (h : G = (Unitary.conjStarAlgAut ℝ _ V) (diagonal f)) (k : ℕ) :
    P G k = (Unitary.conjStarAlgAut ℝ _ V) (diagonal (fun i => U f k (univ.erase i))) := by
  induction k with
  | zero => simp [P, U]
  | succ k ih =>
    let E := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) V
    have hh : G * P G k = E (diagonal (fun i => f i * U f k (univ.erase i))) := by
      rw [ih, h, ← map_mul, diagonal_mul_diagonal]
    rw [P, hh, tr, trace_diagonal]
    have hD : diagonal (fun i => U f (k+1) (univ.erase i)) =
        U f (k+1) univ • (1 : Matrix ι ι ℝ) -
        ((k:ℝ)+1) • diagonal (fun i => f i * U f k (univ.erase i)) := by
      rw [← diagonal_one', ← diagonal_smul, ← diagonal_smul, diagonal_sub]
      congr 1; funext i
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul]
      rw [splitU f k (mem_univ i)]; ring
    rw [hD, map_sub, map_smul, map_smul, map_one]
    rfl
theorem aRep (V : unitary (Matrix ι ι ℝ)) {G : Matrix ι ι ℝ}
    (h : G = (Unitary.conjStarAlgAut ℝ _ V) (diagonal f)) (k : ℕ) :
    a G k = U f k univ := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [a, diagRep f V h, h, ← map_mul, diagonal_mul_diagonal, tr, trace_diagonal]
    rfl
theorem annihilate {G : Matrix ι ι ℝ} (h : G.PosSemidef) (s : ℕ) (hz : a G (s+1) = 0) :
    G * P G s = 0 := by
  let V := h.1.eigenvectorUnitary
  let l := h.1.eigenvalues
  have he : G = Unitary.conjStarAlgAut ℝ _ V (diagonal l) := by
    simpa [V,l] using h.1.spectral_theorem
  have hn : ∀ i, 0 ≤ l i := h.eigenvalues_nonneg
  rw [aRep l V he, U] at hz
  have h0 := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hn i) (unonneg l hn s (univ.erase i)))).mp hz
  rw [diagRep l V he, he, ← map_mul, diagonal_mul_diagonal,
    show (fun i => l i * U l s (univ.erase i)) = (0 : ι → ℝ) from funext (fun i => h0 i (mem_univ _))]
  simp

theorem P_comm (G : Matrix ι ι ℝ) (s : ℕ) : P G s * G = G * P G s := by
  induction s with
  | zero => rw [P, Matrix.one_mul, Matrix.mul_one]
  | succ k ih =>
    rw [P, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, ih]

theorem P_step (G : Matrix ι ι ℝ) (k : ℕ) :
    a G (k+1) • (1 : Matrix ι ι ℝ) - P G (k+1) =
      ((k:ℝ)+1) • (P G k * G) := by
  rw [P_comm, P, a, sub_sub_cancel]

/-- At the last nonzero coefficient, every column lies in the desired kernel. -/
theorem last_kernel {κ : Type} [Fintype κ] (L : Matrix κ ι ℝ) {s : ℕ}
    (hne : a (Lᴴ * L) s ≠ 0)
    (hmax : ∀ k, s < k → k ≤ Fintype.card ι → a (Lᴴ * L) k = 0) :
    0 < a (Lᴴ * L) s ∧ L * P (Lᴴ * L) s = 0 := by
  have h := Matrix.posSemidef_conjTranspose_mul_self L
  let V := h.1.eigenvectorUnitary
  let l := h.1.eigenvalues
  have he : Lᴴ * L = Unitary.conjStarAlgAut ℝ _ V (diagonal l) := by
    simpa [V,l] using h.1.spectral_theorem
  constructor
  · refine lt_of_le_of_ne ?_ (Ne.symm hne)
    rw [aRep l V he]
    exact unonneg l h.eigenvalues_nonneg s _
  · apply (Matrix.conjTranspose_mul_self_mul_eq_zero L _).mp
    apply annihilate h
    by_cases hlt : s+1 ≤ Fintype.card ι
    · exact hmax _ (by omega) hlt
    · rw [aRep l V he]; exact over l _ _ (by rw [card_univ]; omega)

variable {κ : Type} [Fintype κ]
theorem sum_bound (u : κ → ℝ) {b : ℝ} (h : ∀ i, |u i| ≤ b) :
    |∑ i, u i| ≤ Fintype.card κ * b := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_card_nsmul univ (fun i => |u i|) b (fun i _ => h i)

omit [DecidableEq ι] [Fintype ι] in
theorem mv_bound (A : Matrix ι κ ℝ) (x : κ → ℝ) {b c : ℝ}
    (hA : ∀ i j, |A i j| ≤ b) (hx : ∀ j, |x j| ≤ c) (i : ι) :
    |(A *ᵥ x) i| ≤ Fintype.card κ * (b*c) := by
  refine sum_bound (fun j => A i j * x j) fun j => ?_
  rw [abs_mul]
  exact mul_le_mul (hA i j) (hx j) (abs_nonneg _) ((abs_nonneg _).trans (hA i j))

/-- The non-normalized displacement is bounded directly by the row errors. -/
theorem move_bound (L : Matrix κ ι ℝ) (w : ι → ℝ) {H W t : ℝ}
    (hH : 0 ≤ H) (hW : 0 ≤ W) (ht : 0 ≤ t)
    (hL : ∀ i j, |L i j| ≤ H) (hr : ∀ j, |(L *ᵥ w) j| ≤ t)
    {s : ℕ} (hs : s ≤ Fintype.card ι)
    (hP : ∀ k, k < s → ∀ i j, |P (Lᴴ * L) k i j| ≤ W) (i : ι) :
    |a (Lᴴ * L) s * w i - (P (Lᴴ * L) s *ᵥ w) i| ≤
        (Fintype.card ι : ℝ)^2 * Fintype.card κ * H * W * t := by
  cases s with
  | zero =>
    simp only [a, P, one_mul, one_mulVec, sub_self, abs_zero]
    positivity
  | succ k =>
    have hv := congrArg (fun A : Matrix ι ι ℝ => A *ᵥ w) (P_step (Lᴴ * L) k)
    simp only [sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec] at hv
    have hh := congrFun hv i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh
    have hL' : ∀ i j, |Lᴴ i j| ≤ H := fun i j => by simpa using hL j i
    have hu := mv_bound Lᴴ (L *ᵥ w) hL' hr
    have hv' := mv_bound (P (Lᴴ * L) k) _ (hP k (by omega)) hu i
    have hs' : (k : ℝ) + 1 ≤ Fintype.card ι := by exact_mod_cast hs
    rw [hh, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)+1)]
    exact (mul_le_mul hs' hv' (abs_nonneg _) (by positivity)).trans (by ring_nf; exact le_rfl)

omit [DecidableEq ι] [Fintype ι] in
/-- Convert homogeneous coordinates to ordinary coordinates. -/
theorem dehomogenize {w v : ι → ℝ} (j : ι) {c e : ℝ}
    (hc : 1 ≤ c) (he : e ≤ 1/2) (hw : ∀ i, |w i| ≤ 1)
    (hj : w j = 1) (hm : ∀ i, |c * w i - v i| ≤ e) :
    0 < v j ∧ ∀ i, |v i / v j - w i| ≤ 4 * e := by
  have hb := hm j
  rw [hj, mul_one] at hb
  have hj' : 1/2 ≤ v j := by linarith [(abs_le.mp hb).2]
  have hp : 0 < v j := by linarith
  refine ⟨hp, fun i => ?_⟩
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have h1 := mul_le_mul hb (hw i) (abs_nonneg _) ((abs_nonneg _).trans hb)
  rw [← abs_mul, mul_one] at h1
  have h2 := abs_sub ((c - v j)*w i) (c*w i - v i)
  rw [show (c - v j)*w i - (c*w i - v i) = v i - v j*w i by ring] at h2
  nlinarith [hm i, (abs_nonneg _).trans hb]


def growth (p m : ℕ) (H : ℝ) : ℝ := 2 * p^2 * m * H^2

omit [DecidableEq ι] [Fintype ι] in
theorem gramBound (L : Matrix κ ι ℝ) {H : ℝ} (hL : ∀ i j, |L i j| ≤ H) (i j : ι) :
    |(Lᴴ * L) i j| ≤ Fintype.card κ * (H * H) := by
  rw [Matrix.mul_apply]
  refine sum_bound _ fun k => ?_
  simp only [Matrix.conjTranspose_apply, star_trivial, abs_mul]
  exact mul_le_mul (hL k i) (hL k j) (abs_nonneg _) ((abs_nonneg _).trans (hL k i))

omit [DecidableEq ι] in
theorem auxBound {G Q : Matrix ι ι ℝ} {M W : ℝ}
    (hG : ∀ i j, |G i j| ≤ M) (hQ : ∀ i j, |Q i j| ≤ W) (i j : ι) :
    |(G * Q) i j| ≤ Fintype.card ι * (M * W) := by
  rw [Matrix.mul_apply]
  refine sum_bound _ fun k => ?_
  rw [abs_mul]
  exact mul_le_mul (hG i k) (hQ k j) (abs_nonneg _) ((abs_nonneg _).trans (hG i k))

theorem P_growth (L : Matrix κ ι ℝ) {H : ℝ} (hL : ∀ i j, |L i j| ≤ H)
    (k : ℕ) (hk : k ≤ Fintype.card ι) :
    ∀ i j, |P (Lᴴ * L) k i j| ≤ (growth (Fintype.card ι) (Fintype.card κ) H)^k := by
  induction k with
  | zero =>
    intro i j
    rw [P, pow_zero, Matrix.one_apply]
    split <;> simp
  | succ k ih =>
    let p : ℝ := Fintype.card ι
    let W := (growth (Fintype.card ι) (Fintype.card κ) H)^k
    let M : ℝ := Fintype.card κ * (H * H)
    have hW : 0 ≤ W := by unfold W growth; positivity
    have hM : 0 ≤ M := mul_nonneg (by positivity) (mul_self_nonneg H)
    have hp : 0 ≤ p := Nat.cast_nonneg _
    have hb := auxBound (gramBound L hL) (ih (by omega))
    have ht : |trace (Lᴴ * L * P (Lᴴ * L) k)| ≤ p*(p*(M*W)) :=
      sum_bound (fun i => (Lᴴ * L * P (Lᴴ * L) k) i i) fun i => hb i i
    have hk' : (k : ℝ) + 1 ≤ p := by unfold p; exact_mod_cast hk
    intro i j
    rw [P, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)+1)]
    have hi : |(1 : Matrix ι ι ℝ) i j| ≤ 1 := by rw [Matrix.one_apply]; split <;> simp
    apply (add_le_add (mul_le_mul ht hi (abs_nonneg _) (by positivity))
      (mul_le_mul hk' (hb i j) (abs_nonneg _) hp)).trans
    rw [pow_succ]
    unfold M W p growth
    exact le_of_eq (by ring)


def PZ (G : Matrix ι ι ℤ) : ℕ → Matrix ι ι ℤ
  | 0 => 1
  | k+1 => trace (G * PZ G k) • (1 : Matrix ι ι ℤ) - ((k:ℤ)+1) • (G * PZ G k)
def aZ (G : Matrix ι ι ℤ) : ℕ → ℤ
  | 0 => 1
  | k+1 => trace (G * PZ G k)

omit [DecidableEq ι] in
lemma cast_trace (G : Matrix ι ι ℤ) :
    ((trace G : ℤ) : ℝ) = trace (G.map (Int.castRingHom ℝ)) := by
  simp [Matrix.trace]

lemma cast_PZ (G : Matrix ι ι ℤ) (k : ℕ) :
    (PZ G k).map (Int.castRingHom ℝ) = P (G.map (Int.castRingHom ℝ)) k := by
  induction k with
  | zero => rw [PZ, P]; exact Matrix.map_one _ (map_zero _) (map_one _)
  | succ k ih =>
    rw [PZ, P, ← ih, ← Matrix.map_mul, ← cast_trace]
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    simp

lemma cast_aZ (G : Matrix ι ι ℤ) (k : ℕ) :
    (aZ G k : ℝ) = a (G.map (Int.castRingHom ℝ)) k := by
  cases k with
  | zero => simp [a, aZ]
  | succ k => rw [aZ, a, cast_trace, Matrix.map_mul, cast_PZ]

omit [DecidableEq ι] [Fintype ι] in
lemma cast_gram (L : Matrix κ ι ℤ) :
    (Lᵀ * L).map (Int.castRingHom ℝ) =
      (L.map (Int.castRingHom ℝ))ᴴ * L.map (Int.castRingHom ℝ) := by
  rw [Matrix.map_mul]
  congr 1

/-- Recovery on the active rows without dividing by the characteristic coefficient. -/
theorem recover (L : Matrix κ ι ℤ) (w : ι → ℝ) (j : ι) {s : ℕ} {H W t e : ℝ}
    (hs : s ≤ Fintype.card ι)
    (hne : aZ (Lᵀ * L) s ≠ 0)
    (hmax : ∀ k, s < k → k ≤ Fintype.card ι → aZ (Lᵀ * L) k = 0)
    (hw : ∀ i, |w i| ≤ 1) (hj : w j = 1)
    (hH : 0 ≤ H) (hW : 0 ≤ W) (ht : 0 ≤ t)
    (hL : ∀ i k, |(L i k : ℝ)| ≤ H)
    (hr : ∀ i, |(L.map (Int.castRingHom ℝ) *ᵥ w) i| ≤ t)
    (hpow : ∀ k, k < s → growth (Fintype.card ι) (Fintype.card κ) H ^ k ≤ W)
    (hd : (Fintype.card ι : ℝ)^2 * Fintype.card κ * H * W * t ≤ e)
    (he : e ≤ 1/2) :
    let v := (PZ (Lᵀ * L) s).map (Int.castRingHom ℝ) *ᵥ w
    0 < v j ∧ (L.map (Int.castRingHom ℝ)) *ᵥ v = 0 ∧ ∀ i, |v i / v j - w i| ≤ 4 * e := by
  let A := L.map (Int.castRingHom ℝ)
  have hc : ∀ k, (aZ (Lᵀ * L) k : ℝ) = a (Aᴴ * A) k :=
    fun k => by rw [cast_aZ, cast_gram]
  have hn : a (Aᴴ * A) s ≠ 0 := by rw [← hc s]; exact_mod_cast hne
  have hm : ∀ k, s < k → k ≤ Fintype.card ι → a (Aᴴ * A) k = 0 :=
    fun k h1 h2 => by rw [← hc, hmax k h1 h2, Int.cast_zero]
  obtain ⟨ha,hker⟩ := last_kernel A hn hm
  have ha1 : 1 ≤ a (Aᴴ * A) s := by
    rw [← hc] at ha ⊢
    have hz : 0 < aZ (Lᵀ * L) s := by exact_mod_cast ha
    exact_mod_cast (show 1 ≤ aZ (Lᵀ * L) s from hz)
  have hb : ∀ k, k < s → ∀ r c, |P (Aᴴ * A) k r c| ≤ W :=
    fun k hk r c => (P_growth A hL k (by omega) r c).trans (hpow k hk)
  have hmov := move_bound A w hH hW ht hL hr hs hb
  obtain ⟨hp,hq⟩ := dehomogenize (v := P (Aᴴ * A) s *ᵥ w) j ha1 he hw hj
    (fun i => (hmov i).trans hd)
  dsimp only
  rw [cast_PZ, cast_gram]
  refine ⟨hp, ?_, hq⟩
  change A *ᵥ P (Aᴴ * A) s *ᵥ w = 0
  rw [mulVec_mulVec, hker, zero_mulVec]

end Lemmata.PolyhedralPPAD.Recurrence
