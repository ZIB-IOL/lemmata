module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.Oracle
public import Lemmata.PolyhedralPPAD.Complexity.Exact.RatBits
public import Lemmata.PolyhedralPPAD.Basic.Farkas

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Height bounds for the exact Euclidean projection onto a rational polyhedron

The projection inequality gives LP dual multipliers. Restrict to active rows and
then an independent subfamily before applying Cramer's rule to the Gram system.
This argument needs neither an interior ball nor independence of the input rows.
-/

namespace Lemmata.PolyhedralPPAD.Performative.Oracle

open Exact Finset
open scoped RealInnerProductSpace
noncomputable section

variable {d m h : ℕ} {a : Fin m → Fin d → ℝ} {r : Fin m → ℝ} {q p : Fin d → ℝ}

def dualBits (d h : ℕ) : ℕ := 2 * detBits d (d * (h + h + 1) + h + 1)
def projectionBits (d m h : ℕ) : ℕ := h + m * (dualBits d h + h + 1) + 1

/-- The nonzero generators are precisely the nonzero active normals. -/
def active (a : Fin m → Fin d → ℝ) (r : Fin m → ℝ) (p : Fin d → ℝ) (j : Fin m) :=
  if a j ⬝ᵥ p = r j then a j else 0

lemma active_cone (hp : ∀ j, a j ⬝ᵥ p ≤ r j)
    (hproj : ∀ w, (∀ j, a j ⬝ᵥ w ≤ r j) → (q - p) ⬝ᵥ (w - p) ≤ 0) :
    q - p ∈ Farkas.cone (active a r p) := by
  obtain ⟨c, hc, hsum, hle⟩ :=
    Farkas.lp_dual a r (q - p) ((q - p) ⬝ᵥ p) ⟨p, hp⟩ (fun w hw => by
      have := hproj w hw
      rw [dotProduct_sub] at this
      exact sub_nonpos.mp this)
  have he : q - p = ∑ j, c j • a j := by
    funext i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hsum i
  have hz : ∑ j, c j * (r j - a j ⬝ᵥ p) ≤ 0 := by
    rw [he, sum_dotProduct] at hle
    simp only [mul_sub, sum_sub_distrib, smul_dotProduct, smul_eq_mul] at hle ⊢
    exact sub_nonpos.mpr hle
  refine ⟨c, hc, he.trans (sum_congr rfl fun j _ => ?_)⟩
  unfold active
  split
  · rfl
  · rename_i hne
    have hj := (single_le_sum (f := fun i => c i * (r i - a i ⬝ᵥ p))
      (fun i _ => mul_nonneg (hc i) (sub_nonneg.mpr (hp i))) (mem_univ j)).trans hz
    have := (hc j).eq_or_lt
    rcases this with hj0 | hj0
    · simp [← hj0]
    · exact False.elim ((mul_pos hj0 (sub_pos.mpr ((hp j).lt_of_ne hne))).not_ge hj)

lemma restrict_sum {E : Type*} [AddCommMonoid E] {S : Finset (Fin m)} {f : Fin m → E}
    (hoff : ∀ j ∉ S, f j = 0) : ∑ j, f j = ∑ j : S, f j := by
  exact (sum_subset (subset_univ S) (fun j _ hj => hoff j hj)).symm.trans (sum_attach S f).symm

lemma restrict_indep {v : Fin m → Fin d → ℝ} {S : Finset (Fin m)}
    (hi : Farkas.IndepOn v S) : LinearIndependent ℝ (fun i : S => v i) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf i
  let g (j : Fin m) := if h : j ∈ S then f ⟨j, h⟩ else 0
  have ho : ∀ j ∉ S, g j = 0 := fun j hj => by simp [g, hj]
  have hs : ∑ j, g j • v j = 0 := by
    rw [restrict_sum (S := S) (fun j hj => by rw [ho j hj, zero_smul])]
    simpa [g] using hf
  simpa [g] using hi g ho hs i

lemma multiplier_bits {v : Fin m → Fin d → ℝ} {c : Fin m → ℝ} {S : Finset (Fin m)}
    (hi : Farkas.IndepOn v S) (hoff : ∀ j ∉ S, c j = 0)
    (he : q - p = ∑ i, c i • v i)
    (hv : ∀ j i, RatBits h (v j i)) (hp : ∀ j, RatBits h (v j ⬝ᵥ p))
    (hq : ∀ i, RatBits h (q i)) (j : Fin m) : RatBits (dualBits d h) (c j) := by
  classical
  let _ : DecidableEq S := fun x y => Classical.propDecidable (x = y)
  by_cases hj : j ∈ S
  · let G : Matrix S S ℝ := Matrix.of (fun k i => v i ⬝ᵥ v k)
    have hind := restrict_indep hi
    have hn : Fintype.card S ≤ d := hind.fintype_card_le_finrank.trans
      (by simp)
    have hg : ∀ k i, RatBits (d * (h + h + 1) + h + 1) (G k i) := by
      intro k i
      have hh := RatBits.univSum fun t => (hv i t).mul (hv k t)
      rw [Fintype.card_fin] at hh
      exact hh.mono (by omega)
    rw [restrict_sum (S := S) (fun i h => by rw [hoff i h, zero_smul])] at he
    have hr : ∀ k : S, RatBits (d * (h + h + 1) + h + 1)
        (∑ i : S, c i • G k i) := by
      intro k
      have hh := (RatBits.univSum fun t => (hq t).mul (hv k t)).sub (hp k)
      rw [Fintype.card_fin] at hh
      change RatBits _ (q ⬝ᵥ v k - v k ⬝ᵥ p) at hh
      rw [dotProduct_comm (v k), ← sub_dotProduct, he, sum_dotProduct] at hh
      simpa only [smul_dotProduct, G, Matrix.of_apply] using hh
    rw [dualBits, two_mul]
    exact RatBits.cramer hn hg (gram_dot_ne_zero hind) hr ⟨j, hj⟩
  · rw [hoff j hj]; exact RatBits.zero _

/-- Rationality and polynomial bit heights of the projection and nonnegative
multipliers for the active rows. -/
theorem projection_bits (hp : ∀ j, a j ⬝ᵥ p ≤ r j)
    (hproj : ∀ w, (∀ j, a j ⬝ᵥ w ≤ r j) → (q - p) ⬝ᵥ (w - p) ≤ 0)
    (ha : ∀ j i, RatBits h (a j i)) (hr : ∀ j, RatBits h (r j))
    (hq : ∀ i, RatBits h (q i)) :
    (∀ i, RatBits (projectionBits d m h) (p i)) ∧
    ∃ c : Fin m → ℝ, (∀ j, 0 ≤ c j) ∧ (∀ j, RatBits (dualBits d h) (c j)) ∧
      q - p = ∑ j, c j • active a r p j := by
  obtain ⟨S, hi, c, hc, ho, he⟩ := Farkas.conic_caratheodory _ (active_cone hp hproj)
  have hv : ∀ j i, RatBits h (active a r p j i) := by
    intro j i
    unfold active
    split
    · exact ha j i
    · exact RatBits.zero _
  have ht : ∀ j, RatBits h (active a r p j ⬝ᵥ p) := by
    intro j
    unfold active
    split
    · rename_i heq; rw [heq]; exact hr j
    · rw [zero_dotProduct]; exact RatBits.zero _
  have hcb := multiplier_bits hi ho he hv ht hq
  refine ⟨fun i => ?_, c, hc, hcb, he⟩
  have hsum := RatBits.univSum fun j => (hcb j).mul (hv j i)
  rw [Fintype.card_fin] at hsum
  have hei := congrFun he i
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hei
  have hh := (hq i).sub hsum
  rwa [← hei, sub_sub_cancel] at hh

section Chart
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable {b : OrthonormalBasis (Fin d) ℝ W} {X : Set W} {P : W → W}

def coords (b : OrthonormalBasis (Fin d) ℝ W) (x : W) : Fin d → ℝ := fun i => ⟪b i, x⟫

lemma coords_sub (b : OrthonormalBasis (Fin d) ℝ W) (x y : W) :
    coords b (x - y) = coords b x - coords b y := by
  ext i; simp [coords, inner_sub_right]

lemma coords_sum (b : OrthonormalBasis (Fin d) ℝ W) (v : Fin d → ℝ) :
    coords b (∑ i, v i • b i) = v := by
  funext i
  simp [coords, inner_sum, inner_smul_right, orthonormal_iff_ite.1 b.orthonormal]

lemma coords_inner (b : OrthonormalBasis (Fin d) ℝ W) (x y : W) :
    coords b x ⬝ᵥ coords b y = ⟪x, y⟫ := by
  conv_rhs => lhs; rw [← b.sum_repr' x]
  simp [coords, dotProduct, sum_inner, inner_smul_left]

/-- A half-space description, possibly with dependent rows or empty interior. -/
def Describes (b : OrthonormalBasis (Fin d) ℝ W) (X : Set W)
    (a : Fin m → Fin d → ℝ) (r : Fin m → ℝ) : Prop :=
  ∀ x, x ∈ X ↔ ∀ j, a j ⬝ᵥ coords b x ≤ r j

theorem projection_chart (hX : Describes b X a r)
    (hP : ∀ x, P x ∈ X ∧ ∀ w ∈ X, ⟪x - P x, w - P x⟫ ≤ 0)
    (ha : ∀ j i, RatBits h (a j i)) (hr : ∀ j, RatBits h (r j))
    {x : W} (hx : ∀ i, RatBits h (coords b x i)) :
    (∀ i, RatBits (projectionBits d m h) (coords b (P x) i)) ∧
    ∃ c : Fin m → ℝ, (∀ j, 0 ≤ c j) ∧ (∀ j, RatBits (dualBits d h) (c j)) ∧
      coords b x - coords b (P x) = ∑ j, c j • active a r (coords b (P x)) j := by
  refine projection_bits ((hX _).mp (hP x).1) ?_ ha hr hx
  intro w hw
  let z := ∑ i, w i • b i
  have he : coords b z = w := coords_sum b w
  rw [← he, ← coords_sub, ← coords_sub, coords_inner]
  exact (hP x).2 z ((hX z).mpr (by rwa [he]))

end Chart
end
end Lemmata.PolyhedralPPAD.Performative.Oracle
