module

public import Lemmata.PolyhedralPPAD.Complexity.PDBinData

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Binary data, part 4: membership and completeness of `thm:core` with binary fractions

* **`matching_reduction`**: for an integer system `D = aug Ai bi` with bounded feasible set `F`
  in the cube, a feasible `u₀`, a matching `M` (`J = srcZ M`) and `2^{-r} ≤ ρ`, `emit` is an
  End-of-Line encoding whose every solution is decoded by `recover` to a `ρ`-VI solution
  (`PDDec.FromEOL`); the dimension-zero case uses `PDDec.dummyE`.
* `makeB`, `readB` (**`poly_makeB`**, **`poly_readB`**) and **`memberB`**: uniform membership of
  class (2) for every `BCode` with `BAgree q A` and every valid binary tolerance (`TolOK`).
* `pack` (`expand_pack`, `poly_pack`), `hardB = pack ∘ OutF.build2` (**`poly_hardB`**),
  `ClassBAt`, `classB_of_class2`.
* **`core_binary_complete`**: class (1) as in `PDDec.core_uniform_complete` and class (2) with
  binary data, at the same fixed `ρ : ℚ` and binary tolerance `t` as `core_uniform_complete`.

Encodings: dimensions, indices, set lists and sources unary (`Coded ℕ`); `ζ`, `x0`, the
tolerance and the witness numerators/denominators binary.
-/

namespace Lemmata.PolyhedralPPAD.PDBin

open Superstring.BitCode Superstring.BitCode.Poly PDDec WeakBits WeakEOL WeakCirc Circ
open Complexity (bv QEnt qval)
open PDColour PDRepair Repair PDScales
open PDCirc (blk sum_blk mem_blk tval_lt sum_lt_pow wval_eq lsum_fin blkFn)

variable {α : Type} [Coded α] {d w n m : ℕ}
variable {G : (Fin d → ℝ) → Fin d → ℝ} {e : ℕ} {A : Mat}
variable {D J : Mat} {Ai : Fin m → Fin n → ℤ} {bi : Fin m → ℤ}
open PDSign PDData PDSystems


/-! A genuine polynomial-time reduction on binary data, at arbitrary binary precision. -/

theorem matching_reduction {M : Matching (Fin n)} (hD : PDDec.Rep D (aug Ai bi))
    (hJ : PDDec.Rep J (srcZ M)) {F : Set (Fin n → ℝ)}
    (hF : ∀ y, (∀ j, resid Ai bi y j ≤ 0) ↔ y ∈ F)
    (hbox : ∀ y : Fin n → ℝ, (∀ j, resid Ai bi y j ≤ 0) → y ∈ cube (Fin n))
    {u₀ : Fin n → ℝ} (hu₀ : ∀ j, resid Ai bi u₀ j ≤ 0)
    {r : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hr : 1 / 2^r ≤ ρ) :
    FromEOL (emit n m 0 r D J) (recover n m r D) F M ρ := by
  let l := bLen n m D
  let e := nE n m l r
  let b := PDScales.bE n m l r
  dsimp only [emit]
  by_cases hz : n + m = 0
  · simp only [hz, decide_true, ↓reduceIte]
    refine ⟨dummyE, rfl, fun w _ => ?_⟩
    have hn : n = 0 := by omega
    have hy : (recover n m r D (List.ofFn w)).length = n := by
      simp only [recover, solve, points_length]
    have hnil := List.eq_nil_of_length_eq_zero (hy.trans hn)
    exact ⟨hy, by simp [hnil], empty_ok hn ⟨u₀,(hF _).mp hu₀⟩ M hρ _⟩
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hd := Nat.pos_of_ne_zero hz
    have hN : 0 < (2 : ℕ) ^ e := by positivity
    have hs := signs_matching hD hJ b e
    let C := affCirc hs
    refine ⟨doorEOL (sCol_colouring hN) hN hd C,
      doorEOL_encode _ _ _ _ (rep_aff hs) (bv_powBits _), fun w hw => ?_⟩
    obtain ⟨x, -, hv, -, he, hf, -, hg⟩ := doorEOL_qDec _ _ hd C (bv_powBits e) w hw
    obtain ⟨hl, hn, hm⟩ := len_ok n m D
    obtain ⟨hA,hb⟩ := data_bound hD
    have hq := gridOfMap (n := n) (m := m) hg
    obtain ⟨hy,hp,hfeas,hgain⟩ := solve_ok M hD hq (l := l) (r := r)
      hl hn hm (by positivity) le_rfl hA hb hbox hu₀ hv he hf
    exact ⟨hy, hp, (hF _).mp hfeas, fun u hu =>
      gain_le_of_Gain hρ (hgain u ((hF _).mpr hu)) hr⟩

def makeB (q : BCode × Tol) : BitString :=
  emit q.1.1 (nRows q.1) 0 q.2.2.length (rowsMat q.1) (srcMat q.1.1 q.1.2.2.2.1)

def readB (q : (BCode × Tol) × BitString) : List QEnt :=
  recover q.1.1.1 (nRows q.1.1) q.1.2.2.length (rowsMat q.1.1) q.2

@[fun_prop] theorem poly_rowsFn {q : α → BCode} (hq : Poly q) :
    Poly (fun z => rowsMat (q z)) := poly_rowsMat.comp hq

theorem poly_makeB : Poly makeB := by unfold makeB; fun_prop
theorem poly_readB : Poly readB := by unfold readB; fun_prop

def MemberB : Prop :=
  ∀ {q : BCode} {A : FullInstance}, BAgree q A →
    ∀ {t : Tol} {ρ : ℝ}, TolOK t ρ →
      FromEOL (makeB (q,t)) (fun w => readB ((q,t),w)) A.polytope A.M ρ

theorem memberB : MemberB := by
  intro q A ha t ρ ht
  change OutF.Agree2 (expand q) A at ha
  have hd := agree_toPD2 ha
  have hn : q.1 = A.n := hd.dim
  have hm : nRows q = mOf A.n A.sets.length := pdM_eq hd
  have hJ : PDDec.Rep (srcMat A.n q.2.2.2.1) (srcZ A.M) := rep_src (fun i => srcC_eq hd i)
  obtain ⟨hρ,hr⟩ := tol_small ht
  dsimp only [makeB,readB]
  rw [hn,hm]
  exact matching_reduction (rep_rowsMat hd) hJ (feas2g A ha.ζ_den ha.ζ)
    (fun _ h => sys_box _ h) (x0_feas2g ha) hρ hr


/-! Encode the hard instances with binary fractions as well. -/

def packFrac (q : ℕ × ℕ) : Tol := (bitsL (Nat.size q.1) q.1, bitsL (Nat.size q.2) q.2)

theorem unpack_packFrac (q : ℕ × ℕ) : unpack (packFrac q) = q := by
  simp [unpack, packFrac, bv_bitsL, Nat.mod_eq_of_lt (Nat.lt_size_self _)]

def pack (q : OutF.FCode) : BCode :=
  (q.1,q.2.1,packFrac q.2.2.1,q.2.2.2.1,q.2.2.2.2.map packFrac)

theorem expand_pack (q : OutF.FCode) : expand (pack q) = q := by
  have he : unpack ∘ packFrac = id := funext unpack_packFrac
  simp [expand, pack, unpack_packFrac, List.map_map, he]

theorem poly_packFrac : Poly packFrac := by unfold packFrac; fun_prop

theorem poly_pack : Poly pack := by
  have hp : Poly (fun q : OutF.FCode => q.2.2.1) := by fun_prop
  have hx : Poly (fun q : OutF.FCode => q.2.2.2.2) := by fun_prop
  exact fst.pair ((fst.comp snd).pair ((poly_packFrac.comp hp).pair
    ((fst.comp (snd.comp (snd.comp snd))).pair ((Superstring.BitCode.Poly.map poly_packFrac).comp hx))))

noncomputable def hardB (x : BitString) : BCode := pack (OutF.build2 x)

theorem poly_hardB : Poly hardB := poly_pack.comp OutF.poly_build2

def ClassBAt (E : EndOfLine) (ρ : ℝ) : Prop :=
  Asm.PrefixF E (NumE.πF E) ∧ BAgree (hardB E.encode) (OutF.outF E) ∧
    ∀ xs : List QEnt, OutF.GoodA (OutF.outF E) xs ρ →
      ∃ s : Fin E.n → Bool, E.IsSolution s ∧ Asm.uDecF (E.encode, xs) = List.ofFn s

theorem classB_of_class2 {E : EndOfLine} {ρ : ℝ} (h : OutF.Class2At E ρ) : ClassBAt E ρ := by
  refine ⟨h.1, ?_, h.2.2⟩
  rw [BAgree, hardB, expand_pack]
  exact h.2.1


/-- Both reductions for both core classes with binary rational data, binary tolerance and
binary rational witnesses. Dimensions, indices and incidence counts remain unary. -/
theorem core_binary_complete :
    Poly (make toPD1 genCol) ∧ Poly (readSol toPD1) ∧ Member1 genCol ∧
    Poly makeB ∧ Poly readB ∧ MemberB ∧
    Poly OutE.build1 ∧ Poly hardB ∧ Poly Asm.uDecE ∧ Poly Asm.uDecF ∧
    ∃ (ρ : ℚ) (t : Tol), 0 < ρ ∧ TolOK t ρ ∧
      ∀ E : EndOfLine, OutF.Class1At E ρ ∧ ClassBAt E ρ := by
  obtain ⟨h1,h2,h3,-,-,-,h4,-,h5,h6,ρ,t,hρ,ht,h⟩ := core_uniform_complete
  exact ⟨h1,h2,h3,poly_makeB,poly_readB,memberB,h4,poly_hardB,h5,h6,ρ,t,hρ,ht,
    fun E => ⟨(h E).1, classB_of_class2 (h E).2⟩⟩

end Lemmata.PolyhedralPPAD.PDBin
