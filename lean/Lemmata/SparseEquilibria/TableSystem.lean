module

public import Lemmata.SparseEquilibria.FullPrecision
public import Lemmata.SparseEquilibria.DenseCode

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! The two lifted polytopes as a rational system in product coordinates.
The constant coordinate is fixed to one. Each inequality has its original
normalization, so the same slack works in the actual output matrices. -/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax
open Asm Size
open Superstring.BitCode Superstring.BitCode.Poly Ranked Enum NumE
open Complexity PaperMembership
open OutF PDDec AllowE

open Matrix

set_option synthInstance.maxSize 4000

variable {H : ℕ} {A : FullInstance}

def affineVec (z : FVar A H ⊕ FVar A H → ℝ) : HomCoord A H → ℝ :=
  fun i => i.elim 1 z

lemma affine_dot (r : SRow (FVar A H ⊕ FVar A H)) (z : FVar A H ⊕ FVar A H → ℝ) :
    homV r ⬝ᵥ affineVec z = tval r.terms z - r.rhs := by
  rw [homV_dot]
  simp [affineVec]

theorem affine_constraints (z : FVar A H ⊕ FVar A H → ℝ) {δ : ℝ} (hd : 0 ≤ δ) :
    (affineVec z ∈ dotKer (homRows (finRows A H)) ∧
      ∀ a : SlackSlot A H, homV (slotRow A a) ⬝ᵥ affineVec z ≤ -δ) ↔
    SatAll (finRows A H) z ∧ StrictRows δ (finRows A H) z := by
  constructor
  · rintro ⟨he,hi⟩
    have hs (r) (hr : r ∈ finRows A H) (hf : r.eq = false) :
        tval r.terms z + δ ≤ r.rhs := by
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hr
      obtain ⟨a,ha⟩ := (slotIndex A H).surjective ⟨j,hf⟩
      have h := hi a
      rw [← slotIndex_row,ha,affine_dot] at h
      dsimp only at h
      linarith
    refine ⟨fun r hr => ?_,fun r hr hf _ => hs r hr hf⟩
    unfold SRow.Sat
    split
    · rename_i h
      have hx := he _ (mem_homRows.mpr ⟨r,hr,h,rfl⟩)
      rw [affine_dot] at hx
      exact sub_eq_zero.mp hx
    · rename_i h
      have hx := hs r hr (Bool.eq_false_iff.mpr h)
      linarith
  · rintro ⟨hz,hs⟩
    constructor
    · intro v hv
      obtain ⟨r,hr,he,rfl⟩ := mem_homRows.mp hv
      rw [affine_dot,sub_eq_zero]
      simpa only [SRow.Sat,he,ite_true] using hz r hr
    · intro a
      rw [← slotIndex_row,affine_dot]
      have h := List.get_mem (finRows A H) (slotIndex A H a).val
      have hx := hs _ h (slotIndex A H a).property (mem_prodRows.mp h).2
      linarith

/-- Number of equations, equation matrix, inequality matrix and the linear
letter map used by the finite compiler. All matrices share the column order. -/
abbrev TableData := ℕ × List QEnt × List QEnt × List QEnt

variable {F : FullInput} {d : TableData}

def TableSpec (H : ℕ) (F : FullInput) (d : TableData) : Prop :=
  ∃ (L : Matrix (Fin d.1) (Fin (Fintype.card (HomCoord (fullA F) H))) ℚ)
    (M : Matrix (Fin (Fintype.card (SlackSlot (fullA F) H)))
      (Fin (Fintype.card (HomCoord (fullA F) H))) ℚ)
    (B : Matrix (Fin (Fintype.card (FinAlph (fullA F) H)))
      (Fin (Fintype.card (HomCoord (fullA F) H))) ℚ),
    QTable d.2.1 L ∧ QTable d.2.2.1 M ∧ QTable d.2.2.2 B ∧
    LetterTables (finLetter (fullA F) H) (homIndex H F) (letterIndex H F) L B ∧
    ∀ z δ, 0 ≤ δ →
      let x := affineVec z ∘ (homIndex H F).symm
      (L.map Rat.cast *ᵥ x = 0 ∧ ∀ j, (M.map Rat.cast *ᵥ x) j ≤ -δ) ↔
      SatAll (finRows (fullA F) H) z ∧ StrictRows δ (finRows (fullA F) H) z

/-- At zero margin this is the exact Cartesian product. At the supplied
positive margin it contains the canonical strict pair. -/
theorem table_geometry (A : FullInstance) (H : ℕ) (hn : 0 < A.n) :
    (∀ z, (SatAll (finRows A H) z ∧ StrictRows 0 (finRows A H) z) ↔
      InLift (fullR A) LinearMap.id (devLines H) (ofVec (z ∘ Sum.inl)) ∧
      InLift (fullR A) (jmap A.M) (devLines H) (ofVec (z ∘ Sum.inr))) ∧
    0 < finδ A H ∧ SatAll (finRows A H) (finStrict hn) ∧
    StrictRows (finδ A H) (finRows A H) (finStrict hn) := by
  refine ⟨fun z => ?_,finδ_pos,finStrict_mem hn,finStrict_rows hn⟩
  rw [← satAll_finRows]
  exact ⟨And.left,fun h => ⟨h,fun r hr he _ => by
    simpa [SRow.Sat,he] using h r hr⟩⟩

/-- Visible law densities and scores have a common bound for fixed height. -/
theorem visible_bounds (hn : 0 < A.n)
    {D : (Fin A.n → ℝ) →ₗ[ℝ] (Fin A.n → ℝ)} {q : Lift A.n H (fullRows A).length}
    (hq : InLift (fullR A) D (devLines H) q) :
    (∀ i t, 0 < Fintype.card (Table H) * q.law i t ∧
      Fintype.card (Table H) * q.law i t ≤ capB H ∧ |q.U i t| ≤ capB H) ∧
    (∑ i, ∑ t, Fintype.card (Table H) * q.law i t) = mBar A H := by
  constructor
  · intro i t
    have h := hq.law_pos i t
    have hl := mul_le_mul_of_nonneg_left (hq.law_le_one i t)
      (Nat.cast_nonneg (α := ℝ) (Fintype.card (Table H)))
    exact ⟨by positivity,by linarith [card_table_add_one_lt (H := H)],
      by linarith [full_U_abs A hq hn i t,UCap_add_one_lt (H := H)]⟩
  · simp only [← mul_sum,hq.law_sum,mul_one,sum_const,card_univ,nsmul_eq_mul,mBar]

theorem visible_payoff (hn : 0 < A.n) (U b : Addr A.n H → Table H → ℝ) :
    pairL U b = (∑ i, ∑ t, U i t * (Fintype.card (Table H) * b i t)) / mBar A H := by
  have he (i) (t) : U i t * (Fintype.card (Table H) * b i t) =
      Fintype.card (Table H) * (b i t * U i t) := by ring
  simp only [pairL,avg,he,← mul_sum,mBar,card_addr]
  field_simp

end Lemmata.SparseEquilibria.Exchange
