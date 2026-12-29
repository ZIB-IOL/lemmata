module

public import Lemmata.SparseEquilibria.FiniteProgram

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The finite reduction in each sparse answer format

Expand a supplied mixture to its joint table by exact rational arithmetic.
The ordinary rank bound follows directly from the two factors. This lets
the same decoder handle CE and CCE in all the formats of membership.
-/

open Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD Lemmata.PolyhedralPPAD.Exact
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax
open Asm Size
open Superstring.BitCode Superstring.BitCode.Poly Ranked Enum NumE
open Complexity PaperMembership
open OutF
open PDDec AllowE
open SparseVI

variable {n t : ℕ} {π : Law n}

def uniformMix (t : ℕ) (us : Uniform) : Weighted :=
  us.map fun a => (binaryRat (1 / (t : ℚ)), a)

theorem poly_uniformMix (t : ℕ) : Poly (uniformMix t) :=
  mapFn ((const (binaryRat (1 / (t : ℚ)))).pair snd) Poly.id

theorem uniformMix_ok (ht : 0 < t) {us : Uniform} (hu : UniformOK us π t) :
    WeightedOK (uniformMix t us) π t := by
  have hw := binaryRat_ok (1 / (t : ℚ))
  refine ⟨by simp [uniformMix, hu.1], ?_, ?_, ?_⟩
  · intro w hw'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw'
    exact ⟨hw.1, by rw [hw.2]; positivity, hu.2.1 a ha⟩
  · simp only [uniformMix, List.map_map, Function.comp_def, hw.2]
    simp [hu.1, nsmul_eq_mul, ht.ne']
  · intro i j
    rw [← hu.2.2 i j, uniformMix, List.map_map, ← List.ofFn_get us, List.map_ofFn,
      List.map_ofFn, List.sum_ofFn, List.sum_ofFn, sum_div]
    exact sum_congr rfl fun k _ => by
      simp only [Function.comp_apply, hw.2, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
      ring

theorem weighted_rank {ws : Weighted} (h : WeightedOK ws π t) : NonnegRankLE π t := by
  let U := Matrix.of fun i (k : Fin ws.length) =>
    (qval (ws.get k).1 : ℝ) * ptOf (ws.get k).2.1 n i
  let V := Matrix.of fun (k : Fin ws.length) j => ptOf (ws.get k).2.2 n j
  have hw (k : Fin ws.length) := h.2.1 (ws.get k) (List.get_mem ws k)
  refine ⟨ws.length, h.1, U, V, fun i k =>
    mul_nonneg (by exact_mod_cast (hw k).2.1) ((hw k).2.2.2.2.1.1 i),
    fun k j => (hw k).2.2.2.2.2.1 j, ?_⟩
  ext i j
  have he := h.2.2.2 i j
  conv_lhs at he => rw [← List.ofFn_get ws, List.map_ofFn, List.sum_ofFn]
  simpa only [Matrix.mul_apply, U, V, Matrix.of_apply, mul_assoc, Function.comp_apply,
    pairLaw, product_apply] using he

def mixEntry (i j : ℕ) (w : QEnt × PairCode) :=
  timesQ w.1 (timesQ (Complexity.entry w.2.1 i) (Complexity.entry w.2.2 j))

def mixTable (z : ℕ × Weighted) : List QEnt :=
  bytes2 z.1 z.1 fun i j => packFrac (addList (z.2.map (mixEntry i j)))

theorem poly_mixTable : Poly mixTable := by
  unfold mixTable
  apply poly_bytes2 fst fst
  have hm : Poly (fun p : (((ℕ × Weighted) × ℕ) × ℕ) × (QEnt × PairCode) =>
      mixEntry p.1.1.2 p.1.2 p.2) := by unfold mixEntry; fun_prop
  exact poly_packFrac (poly_addList.comp (mapFn hm (snd.comp (fst.comp fst))))

lemma mixEntry_ok {ws : Weighted} (h : WeightedOK ws π t) (i j : Fin n) :
    Represents (addList (ws.map (mixEntry i j))) (π i j) := by
  have hp : ∀ q ∈ ws.map (mixEntry i j), 0 < bv q.2 := by
    intro q hq
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
    obtain ⟨ha, _, hb, hc, _⟩ := h.2.1 w hw
    exact timesQ_pos ha (timesQ_pos (ent_pos hb i) (ent_pos hc j))
  have hs := addList_ok _ hp
  rw [← h.2.2.2 i j]
  simpa only [List.map_map, Function.comp_def, mixEntry, timesQ_val, Rat.cast_mul,
    pairLaw, product_apply, ptOf] using hs

theorem mixTable_ok {ws : Weighted} (h : WeightedOK ws π t) : TableOK (mixTable (n, ws)) π := by
  have hs (i j : Fin n) := (mixEntry_ok h i j).signed
  exact ⟨Matrix.of fun i j => qval (packFrac (addList (ws.map (mixEntry i j)))),
    table_of_bytes (fun i j => ⟨(hs i j).1, rfl⟩), fun i j => (hs i j).2⟩

def mixDecoder (build : List Bool → Game) (decode : List Bool × List QEnt → List Bool)
    (z : List Bool × Weighted) :=
  decode (z.1, mixTable ((build z.1).1, z.2))

theorem poly_mixDecoder {build : List Bool → Game} {decode : List Bool × List QEnt → List Bool}
    (hb : Poly build) (hd : Poly decode) : Poly (mixDecoder build decode) :=
  hd.comp (fst.pair (poly_mixTable.comp ((fst.comp (hb.comp fst)).pair snd)))

def solvesCode (E : EndOfLine) (v : List Bool) : Prop :=
  ∃ x, E.IsSolution x ∧ v = List.ofFn x

/-- Hardness on the exact answer relations of membership. The builder, exponent
and three decoders work simultaneously for both equilibrium notions. -/
def HardFormats (c t : ℕ) : Prop :=
  ∃ (build : List Bool → Game) (dt : List Bool × List QEnt → List Bool)
    (dw : List Bool × Weighted → List Bool) (du : List Bool × Uniform → List Bool),
    Poly build ∧ Poly dt ∧ Poly dw ∧ Poly du ∧ ∀ E : EndOfLine,
    let g := build E.encode
    ∃ (n : ℕ) (A B : Pay n), GameOK g A B ∧ ∀ π : Law n,
      (CE A B π (target c g) ∨ CCE A B π (target c g)) →
      (∀ xs, TableOK xs π → (π.rank ≤ t ∨ NonnegRankLE π t) → solvesCode E (dt (E.encode,xs))) ∧
      (∀ ws, WeightedOK ws π t → solvesCode E (dw (E.encode,ws))) ∧
      (∀ us, UniformOK us π t → solvesCode E (du (E.encode,us)))

theorem sparse_hardness (ht : 0 < t) : ∃ c : ℕ, 0 < c ∧ HardFormats c t := by
  obtain ⟨H, lam, c, _, _, hc, g, dt, pg, pt, hg⟩ := finite_uniform_reduction ht
  let dw := mixDecoder g dt
  have pw := poly_mixDecoder pg pt
  refine ⟨c, hc, g, dt, dw, fun z => dw (z.1, uniformMix t z.2), pg, pt, pw,
    pw.comp (fst.pair ((poly_uniformMix t).comp snd)), fun E => ?_⟩
  obtain ⟨hok, hd⟩ := hg E
  refine ⟨_, _, _, hok, fun π he => ?_⟩
  have hce := he.elim ce_cce id
  have hw (ws : Weighted) (h : WeightedOK ws π t) : solvesCode E (dw (E.encode,ws)) := by
    unfold dw mixDecoder
    dsimp only
    rw [hok.1]
    exact hd _ π (mixTable_ok h) hce (rank_of_nonneg (weighted_rank h))
  exact ⟨fun xs hx hr => hd xs π hx hce (hr.elim id rank_of_nonneg),
    hw, fun us hu => hw _ (uniformMix_ok ht hu)⟩

/-- End-of-Line reductions in both directions for every fixed positive
sparsity, at the same inverse polynomial tolerance in every format. -/
theorem sparse_completeness (ht : 0 < t) :
    ∃ c : ℕ, 0 < c ∧ HardFormats c t ∧
      Poly (instanceBytes c) ∧ Poly (readW c) ∧ Poly (readU t c) ∧ Poly (readT c) ∧
      AllFormats c t := by
  obtain ⟨c, hc, hh⟩ := sparse_hardness ht
  exact ⟨c, hc, hh, sparse_membership c t ht⟩

end Lemmata.SparseEquilibria.Exchange
