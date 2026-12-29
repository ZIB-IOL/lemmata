module

public import Lemmata.SparseEquilibria.FinBits
public import Lemmata.SparseEquilibria.FinSound

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Polynomial bit length of the serialized rational game

Bound the strict-law floor, forcing scale and empirical interactions. Combine them
with the concrete projector height and count the actual bits of both `tableQ` lists.
The final statement includes the size of the game used by `FinSound`.
-/

open Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD Lemmata.PolyhedralPPAD.Exact
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax
open Asm Size

/-! ### Payoff scales -/

lemma fullR_mass_bits (A : FullInstance) {b : ℕ} (hζ : RatBits b (A.ζ : ℝ)) :
    RatBits ((fullRows A).length * (A.n * (0 + 1) + 1) +
      (fullRows A).length * (b + 1 + 1) + 1) (fullR A).mass := by
  have ha (j : Fin (fullRows A).length) (i : Fin A.n) : RatBits 0 |(fullR A).α j i| := by
    apply RatBits.abs
    change RatBits 0 (((fullRows A).get j).α i)
    rcases (fullRows_entries A _ (List.get_mem _ j)).1 i with h | h | h <;> rw [h]
    · exact RatBits.zero _
    · exact RatBits.one _
    · exact (RatBits.one _).neg
  have hb (j : Fin (fullRows A).length) : RatBits (b + 1) |(fullR A).β j| := by
    apply RatBits.abs
    change RatBits _ (((fullRows A).get j).β)
    rcases (fullRows_entries A _ (List.get_mem _ j)).2 with h | h | h | h <;> rw [h]
    · exact RatBits.zero _
    · exact RatBits.one _
    · simpa only [zero_add] using (RatBits.one 0).add hζ
    · simpa only [add_zero] using hζ.sub (RatBits.one 0)
  simpa only [Fintype.card_fin, Rows.mass] using
    (RatBits.univSum fun j => RatBits.univSum (ha j)).add (RatBits.univSum hb)

lemma polyRat_fullR_mass : PolyRat fun E => (fullR (instF E)).mass := by
  obtain ⟨b, pb, hb⟩ := polyRat_ζ
  refine ⟨fun E => (fullRows (instF E)).length * ((instF E).n * (0 + 1) + 1) +
    (fullRows (instF E)).length * (b E + 1 + 1) + 1, ?_, fun E => fullR_mass_bits _ (hb E)⟩
  have := poly_fullRows
  have := poly_nF
  polyN

lemma polyRat_finδ (H : ℕ) : PolyRat fun E => finδ (instF E) H := by
  have h1 := PolyRat.const (one_mem ratS)
  have h4 := PolyRat.const (ofNat_mem ratS 4)
  have he := h1.div ((PolyRat.const (ofNat_mem ratS 2)).mul (polyRat_fullR_mass.add h1))
  exact ((h1.div h4).pow H).mul
    (((polyRat_ζ.div h4).min he).min (PolyRat.const (dLow_rat H)))

lemma polyRat_βStar (H : ℕ) : PolyRat fun E => βStar (instF E) H := by
  have hd := polyRat_finδ H
  exact (((polyRat_scale H).mul (hd.min (PolyRat.const (one_mem ratS)))).min
    ((polyRat_finγ H).mul hd)).min
      (PolyRat.const (ratS.div_mem (ofNat_mem ratS 3) (ofNat_mem ratS 8)))

lemma polyRat_finDbar (H : ℕ) : PolyRat fun E => finDbar (instF E) H :=
  (polyRat_mBar H).mul (PolyRat.const (pow_mem (mul_mem (ofNat_mem ratS 16) (capB_rat H)) 2))

lemma polyRat_finEps (H lam : ℕ) : PolyRat fun E => finEps (instF E) H lam := by
  have hd := polyRat_finDbar H
  have hν := (PolyRat.const (one_mem ratS)).div ((PolyRat.const (ofNat_mem ratS 100)).mul hd)
  exact (hν.mul (((polyRat_βStar H).pow lam).pow 2)).div
    ((PolyRat.const (ofNat_mem ratS 8)).mul (hd.add (PolyRat.const finE0_rat)))

lemma polyRat_finTol (H lam : ℕ) : PolyRat fun E => (finTol (instF E) H lam : ℝ) := by
  simp only [finTol_cast]
  exact ((polyRat_finEps H lam).mul (PolyRat.const finE0_rat)).div (PolyRat.const (ofNat_mem ratS 4))

/-! ### The two entries at each pair of strings -/

variable {A : FullInstance} {H lam : ℕ}

lemma emp_bits {Λ : Type*} (s : Str Λ lam) (l : Λ) : RatBits (lam + lam) (emp s l) := by
  unfold emp
  refine RatBits.div ((RatBits.nat _).mono ?_) (RatBits.nat _)
  exact (card_le_univ _).trans (Fintype.card_fin _).le

def pairBits (n H lam : ℕ) : ℕ :=
  Fintype.card (Addr n H) * (Fintype.card (Table H) * (lam + lam + (lam + lam) + 1) + 1)

lemma pairD_bits (i j : FStr A H lam) :
    RatBits (pairBits A.n H lam) (pairD1 (emp i) (emp j)) ∧
    RatBits (pairBits A.n H lam) (pairD2 (emp i) (emp j)) := by
  unfold pairBits pairD1 pairD2
  constructor <;> exact RatBits.univSum fun _ => RatBits.univSum fun _ =>
    (emp_bits i _).mul (emp_bits j _)

/-- A single polynomial bounds both rescaled real payoff tables, uniformly over actions. -/
theorem polyBits_rescaled (H lam : ℕ) :
    ∃ b : EndOfLine → ℕ, PolyN b ∧ ∀ E (i j : FStr (instF E) H lam),
      RatBits (b E) (finA01 (instF E) H lam i j) ∧ RatBits (b E) (finB01 (instF E) H lam i j) := by
  obtain ⟨p, pp, hp⟩ := polyBits_finΨ H lam
  obtain ⟨e, pe, he⟩ := polyRat_finEps H lam
  obtain ⟨d, pd, hd⟩ := polyRat_finDbar H
  obtain ⟨a, ha⟩ := RatBits.exists_of_mem (ofNat_mem ratS 2)
  obtain ⟨c, hc⟩ := RatBits.exists_of_mem (ofNat_mem ratS 4)
  have pg : PolyN fun E => pairBits (instF E).n H lam :=
    (poly_cardAddr H).mul (PolyN.const _)
  refine ⟨fun E => p E + (e E + (d E + pairBits (instF E).n H lam)) + 1 + a + 1 + c,
    by polyN, fun E i j => ?_⟩
  obtain ⟨h₁, h₂⟩ := pairD_bits i j
  exact ⟨(((hp E i j).sub ((he E).mul ((hd E).mul h₁))).add ha).div hc,
    (((hp E i j).neg.sub ((he E).mul ((hd E).mul h₂))).add ha).div hc⟩

/-- The selected rational entries have the same height bound in the numbered game. -/
theorem polyBits_pay (H lam : ℕ) :
    ∃ b : EndOfLine → ℕ, PolyN b ∧ ∀ E (i j : Fin (finN (instF E) H lam)),
      RatBits (b E) (finQA H lam (instF_pos E) i j : ℝ) ∧
      RatBits (b E) (finQB H lam (instF_pos E) i j : ℝ) := by
  obtain ⟨b, pb, hb⟩ := polyBits_rescaled H lam
  refine ⟨b, pb, fun E i j => ?_⟩
  rw [finQA, finQB, ratPay_cast, ratPay_cast]
  exact hb E _ _

/-! ### Binary encoding -/

open Superstring.BitCode PaperMembership

lemma RatBits.sizes {q : ℚ} {b : ℕ} (h : RatBits b (q : ℝ)) :
    q.num.natAbs.size ≤ b + 1 ∧ q.den.size ≤ b + 1 := by
  have hlt : (2 : ℕ) ^ b < 2 ^ (b + 1) := by
    rw [pow_succ]
    have : 0 < (2 : ℕ) ^ b := by positivity
    omega
  exact ⟨Nat.size_le.mpr (h.reduced.1.trans_lt hlt), Nat.size_le.mpr (h.reduced.2.trans_lt hlt)⟩

lemma RatBits.binaryRat_size {q : ℚ} {b : ℕ} (h : RatBits b (q : ℝ)) :
    bitSize (binaryRat q) ≤ 4 * b + 7 := by
  have hs : bitSize (decide (q.num < 0)) = 1 := rfl
  obtain ⟨hn, hd⟩ := RatBits.sizes h
  simp only [binaryRat, binaryNat, bitSize_prod, hs, Complexity.bitSize_bools, Circ.length_bitsL]
  omega

lemma tableQ_size {n b : ℕ} (M : SparseVI.Pay n) (h : ∀ i j, RatBits b (M i j : ℝ)) :
    bitSize (tableQ M) ≤ n * n * (4 * b + 7 + 1) + 1 := by
  have hl : (tableQ M).length = n * n := by rw [tableQ, List.length_ofFn]
  rw [← hl]
  apply Circ.bitSize_list_le
  intro q hq
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
  exact RatBits.binaryRat_size (h _ _)

/-- Polynomial bit length for the actual pair of tables and its unary action count. -/
theorem poly_finGame_size (H lam : ℕ) :
    PolyN fun E => bitSize (finGame H lam (instF_pos E)) := by
  obtain ⟨b, pb, hb⟩ := polyBits_pay H lam
  let n := fun E => finN (instF E) H lam
  have pn : PolyN n := poly_finN H lam
  let t := fun E => n E * n E * (4 * b E + 7 + 1) + 1
  have pt : PolyN t := by unfold t; polyN
  refine PolyN.mono ((pn.add (PolyN.const 1)).add (pt.add pt)) fun E => ?_
  rw [finGame, bitSize_prod, bitSize_nat, bitSize_prod]
  exact Nat.add_le_add_left (Nat.add_le_add (tableQ_size _ (fun i j => (hb E i j).1))
    (tableQ_size _ (fun i j => (hb E i j).2))) _

/-- For each positive rank bound the sound game has polynomial encoded size.
This bounds the output length independently of the cost of computing it. -/
theorem fin_eol_size_sound {T : ℕ} (hT : 0 < T) :
    ∃ H lam c : ℕ, 0 < H ∧ 0 < lam ∧ 0 < c ∧
      (PolyN fun E => finN (instF E) H lam) ∧
      (PolyN fun E => bitSize (finGame H lam (instF_pos E))) ∧ FinSound T H lam c := by
  obtain ⟨H, lam, c, hH, hl, hc, pn, hs⟩ := fin_eol_sound hT
  exact ⟨H, lam, c, hH, hl, hc, pn, poly_finGame_size H lam, hs⟩

end Lemmata.SparseEquilibria.Exchange
