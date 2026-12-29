module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.LowerEvaluation

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Explicit rational inequality representation of the product domain.
A row stores the integer coefficients for the core, then those of the two new
coordinates, then the signed binary rational right side. Missing coefficients
in the first block are zero. No auxiliary variables are required. -/

noncomputable section
namespace Lemmata.PolyhedralPPAD.Performative.Lower
open Superstring.BitCode Superstring.BitCode.Poly Complexity MinMax
open PDDec (Word val natW zw wneg)

abbrev Row := List Word × Word × Word × WQ

def Holds {n : ℕ} (r : Row) (x : Fin n ⊕ Fin 2 → ℝ) : Prop :=
  dot (fun i : Fin n => (val (r.1.getD i.val zw) : ℝ)) (res x) +
    val r.2.1 * x (.inr 0) + val r.2.2.1 * x (.inr 1) ≤ wq r.2.2.2

def scaledRow (q : QEnt) (r : PRowE) : Row :=
  (r.1, zw, zw, prodQ (wordQ q) r.2)

def squareRows (D : QEnt) : List Row :=
  let half := wordQ (qmulE D (qOfRat (1/2)))
  [([], wneg (natW 1), zw, wz), ([], natW 1, zw, half),
   ([], zw, wneg (natW 1), wz), ([], zw, natW 1, half)]

def inequalities (I : Code) : List Row :=
  (rows1 I.1).map (scaledRow I.2.2) ++ squareRows I.2.1.1

theorem poly_inequalities : Poly inequalities := by
  have hr := poly_rows1
  have hh : Poly (fun D : QEnt => wordQ (qmulE D (qOfRat (1/2)))) :=
    poly_wordQ (poly_qmulE.comp (Poly.id.pair (const _)))
  have hb : Poly squareRows := by unfold squareRows; fun_prop
  unfold inequalities scaledRow
  fun_prop

variable {n : ℕ} {I : Code}

lemma scaledRow_iff {q : QEnt} (hq : 0 < qval q) (r : PRowE) (x : Fin n ⊕ Fin 2 → ℝ)
    (hr : 0 < bv r.2.2) :
    Holds (scaledRow q r) x ↔ dot (decP r).α (decode (qval q) x) ≤ (decP (n := n) r).β := by
  have ht : (0 : ℝ) < qval q := by exact_mod_cast hq
  have he := prod_ok (word_ok (positive_den hq)) (show Represents r.2 (wq r.2) from ⟨hr, rfl⟩)
  simp only [Holds, scaledRow, PDDec.val_zw, Int.cast_zero, zero_mul, add_zero, he.2,
    decode, dot_smul_right, inv_mul_le_iff₀ ht]
  rfl

lemma squareRows_iff (D : QEnt) (x : Fin n ⊕ Fin 2 → ℝ) (hd : 0 < qval D) :
    (∀ r ∈ squareRows D, Holds r x) ↔ ∀ i, 0 ≤ x (.inr i) ∧ x (.inr i) ≤ qval D / 2 := by
  have hq : 0 < qval (qmulE D (qOfRat (1/2))) := by simp only [qval_qmulE, qval_qOfRat]; positivity
  have he := (word_ok (positive_den hq)).2
  rw [qval_qmulE, qval_qOfRat, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
    ← div_eq_mul_one_div] at he
  simp [squareRows, Holds, dot, he, Fin.forall_fin_two, and_assoc, -one_div]

theorem inequalities_den (hθ : 0 < qval I.2.2) (hd : 0 < qval I.2.1.1) :
    ∀ r ∈ inequalities I, 0 < bv r.2.2.2.2 := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    simp only [scaledRow, prodQ, wordQ, bv_mulB]
    exact Nat.mul_pos (positive_den hθ) (Nat.pos_of_ne_zero (rows1_den _ _ hu))
  · have hh : 0 < qval (qmulE I.2.1.1 (qOfRat (1/2))) := by
      simp only [qval_qmulE, qval_qOfRat]; positivity
    simp only [squareRows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact show 0 < bv wz.2 by decide
    · exact positive_den hh
    · exact show 0 < bv wz.2 by decide
    · exact positive_den hh

/-- The output inequalities cut out exactly the domain used in the search
relation, including feasibility of all comparison points. -/
theorem inequalities_iff (hθ : 0 < qval I.2.2) (hd : 0 < qval I.2.1.1)
    (x : Fin n ⊕ Fin 2 → ℝ) :
    (∀ r ∈ inequalities I, Holds r x) ↔ x ∈ domain I n := by
  have ht : (qval I.2.2 : ℝ) ≠ 0 := by exact_mod_cast hθ.ne'
  have scaled : (∀ r ∈ (rows1 I.1).map (scaledRow I.2.2), Holds r x) ↔
      decode (qval I.2.2) x ∈ polyOf ((rows1 I.1).map decP) := by
    constructor
    · rintro h _ hu
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu
      exact (scaledRow_iff hθ r x (Nat.pos_of_ne_zero (rows1_den _ _ hr))).mp
        (h _ (List.mem_map_of_mem hr))
    · rintro h _ hu
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu
      exact (scaledRow_iff hθ r x (Nat.pos_of_ne_zero (rows1_den _ _ hr))).mpr
        (h _ (List.mem_map_of_mem hr))
  rw [inequalities, List.forall_mem_append, scaled, squareRows_iff _ _ hd]
  refine ⟨fun h => ⟨⟨_, h.1, ?_⟩, h.2⟩, fun h => ⟨(decode_mem ht h).1, h.2⟩⟩
  rw [decode, smul_smul, mul_inv_cancel₀ ht, one_smul]

end Lemmata.PolyhedralPPAD.Performative.Lower
