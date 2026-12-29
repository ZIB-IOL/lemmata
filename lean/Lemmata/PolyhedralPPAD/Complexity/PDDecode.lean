module

public import Lemmata.PolyhedralPPAD.Complexity.PDDecWindow

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Repair decoder, part 3: the concrete decoder of a `PDCode` door solution

`dataMat d` (rows of `codeA`/`codeB`, `rep_dataMat`), `base d r bs = qDec … (powBits (pdN (d,r)))
bs`, `post`, and **`decode (d, r, bs)`**; **`poly_decode`** (all inputs, including malformed
codes); **`decode_ok`**, **`door_ok`** (for every agreeing code, every colour circuit with the
prescribed colouring and every door solution: `n` entries, positive binary denominators, and a
`ρ`-VI solution when `2^{-r} ≤ ρ`); `Decodes` and its instances **`class1`** (matching class,
`OutE.Agree1`) and **`class2`** (full class, `OutF.Agree2`).
-/

namespace Lemmata.PolyhedralPPAD.PDDec

open Superstring.BitCode Superstring.BitCode.Poly Complexity Circ

variable {α : Type} [Coded α]
variable {m n p : ℕ}
open Recurrence Matrix
open PDRepair PDData PDScales PDSystems PDColour WeakEOL Repair
variable {Ai : Fin m → Fin n → ℤ} {bi : Fin m → ℤ} {xs : Grid}
  {x : Node (n + m)} {D : Mat} {e t h k : ℕ}

/-! Concrete coded data for both classes. -/

variable {d : PDCode} {s : ℕ} {M : Matching (Fin n)} {S : Fin s → Finset (Fin n)}
    {c U V : ℤ}

def dataMat (d : PDCode) : Mat :=
  table (pdM d) (d.1 + 1) fun j i =>
    if decide (i = d.1) then wneg (intW (codeB d j)) else intW (codeA d j i)
def post (d : PDCode) (r : ℕ) (xs : Grid) : List QEnt :=
  solve d.1 (pdM d) (pdN (d,r)) (tE d.1 (pdM d) (pdL d) r) (kE d.1 (pdL d)) xs (dataMat d)
def base (d : PDCode) (r : ℕ) (bs : List Bool) : Grid :=
  WeakCirc.qDec (d.1 + pdM d) (powBits (pdN (d,r))) bs
def decode (q : PDCode × ℕ × List Bool) : List QEnt :=
  post q.1 q.2.1 (base q.1 q.2.1 q.2.2)

lemma pdM_eq (ha : PDAgree d n s M S c U V) : pdM d = mOf n s := by
  rw [pdM, ha.dim, ha.len]
lemma pdL_eq (ha : PDAgree d n s M S c U V) : pdL d = lOf n s c U V := by
  rw [pdL, ha.dim, ha.len, ha.cc, ha.cU, ha.cV]
theorem rep_dataMat (ha : PDAgree d n s M S c U V) :
    Rep (dataMat d) (aug (sysA c S) (sysB U V)) := by
  intro j i
  rw [dataMat, pdM_eq ha, ha.dim, mOf, entry_table _ j.isLt i.isLt]
  refine Fin.lastCases ?_ (fun u => ?_) i
  · simp [aug, show codeB d j.val = sysB U V j from codeB_eq ha j]
  · simp [aug, show codeA d j.val u.val = sysA c S j u from codeA_eq ha j u,
      Nat.ne_of_lt u.isLt]

theorem poly_pdM : Poly pdM := by unfold pdM mOf; fun_prop
theorem poly_pdL : Poly pdL := by unfold pdL lOf mOf hOf; fun_prop

theorem poly_dataMat : Poly dataMat := by
  have hn : Poly (fun d : PDCode => d.1 + 1) := by fun_prop
  refine poly_table (f := fun d j i =>
    if decide (i = d.1) then wneg (intW (codeB d j)) else intW (codeA d j i)) poly_pdM hn ?_
  have hb : Poly (fun q : (PDCode × ℕ) × ℕ => codeB q.1.1 q.1.2) := poly_codeB.comp fst
  have ha : Poly (fun q : (PDCode × ℕ) × ℕ => codeA q.1.1 q.1.2 q.2) :=
    poly_codeA.comp ((fst.comp fst).pair ((snd.comp fst).pair snd))
  exact Poly.ite (by fun_prop) (poly_neg (poly_intW hb)) (poly_intW ha)

theorem poly_post : Poly (fun q : PDCode × ℕ × Grid => post q.1 q.2.1 q.2.2) := by
  have hm : Poly (fun q : PDCode × ℕ × Grid => pdM q.1) := poly_pdM.comp fst
  have hl : Poly (fun q : PDCode × ℕ × Grid => pdL q.1) := poly_pdL.comp fst
  have he : Poly (fun q : PDCode × ℕ × Grid => pdN (q.1,q.2.1)) :=
    poly_pdN.comp (fst.pair (fst.comp snd))
  have ht : Poly (fun q : PDCode × ℕ × Grid => tE q.1.1 (pdM q.1) (pdL q.1) q.2.1) := by
    unfold tE dE kE wE; fun_prop
  have hk : Poly (fun q : PDCode × ℕ × Grid => kE q.1.1 (pdL q.1)) := by
    unfold kE wE; fun_prop
  exact poly_solve (fst.comp fst) hm he ht hk (snd.comp snd) (poly_dataMat.comp fst)

theorem poly_base : Poly (fun q : PDCode × ℕ × List Bool => base q.1 q.2.1 q.2.2) := by
  have ht : Poly (fun q : PDCode × ℕ × List Bool => q.1.1 + pdM q.1) :=
    Poly.add.comp ((fst.comp fst).pair (poly_pdM.comp fst))
  have he : Poly (fun q : PDCode × ℕ × List Bool => pdN (q.1,q.2.1)) :=
    poly_pdN.comp (fst.pair (fst.comp snd))
  have hb : Poly (fun q : PDCode × ℕ × List Bool => q.2.2) := snd.comp snd
  have hw := WeakCirc.poly_qDec.comp (ht.pair ((poly_powBits he).pair hb))
  simp only [Function.comp_def] at hw
  unfold base
  exact hw

theorem poly_decode : Poly decode := by
  have hw := poly_post.comp (fst.pair ((fst.comp snd).pair poly_base))
  simp only [Function.comp_def] at hw
  unfold decode
  exact hw

lemma gridOfMap {x : Node (n+m)} (hg : xs.map bv = List.ofFn x.q) : GridRep xs x := by
  intro i
  have he := congrArg (fun ys => ys[i.val]?) hg
  have hi : i.val < n + m := by omega
  simp only [List.getElem?_map, List.getElem?_ofFn, hi, ↓reduceDIte] at he
  cases h : xs[i.val]? with
  | none => rw [h] at he; contradiction
  | some a =>
    rw [h, Option.map_some, Option.some.injEq] at he
    rw [show (⟨i.val,hi⟩ : Fin (n+m)) = Fin.castAdd m i from Fin.ext rfl] at he
    simpa [qx] using congrArg (fun v : ℕ => (v : ℤ)) he

theorem decode_ok (ha : PDAgree d n s M S c U V) (r : ℕ) {bs : List Bool}
    {u₀ : Fin n → ℝ} (hu₀ : ∀ j, resid (sysA c S) (sysB U V) u₀ j ≤ 0)
    {x : Node (n + mOf n s)} (hx : Valid (2 ^ pdN (d,r)) x) (he : x.e = n + mOf n s)
    (hfc : FC (sCol (pdF M.apply (rA (sysA c S)) (rb (sysB U V))
      (2 ^ pdB (d,r))) (2 ^ pdN (d,r))) x)
    (hbase : (base d r bs).map bv = List.ofFn x.q) :
    let ys := decode (d,r,bs)
    ys.length = n ∧ (∀ q ∈ ys, 0 < bv q.2) ∧
    (∀ j, resid (sysA c S) (sysB U V) (Asm.ptOf ys n) j ≤ 0) ∧
    ∀ u : Fin n → ℝ, (∀ j, resid (sysA c S) (sysB U V) u j ≤ 0) →
      Gain M (Asm.ptOf ys n) u ≤ 1 / 2^r := by
  have hg := gridOfMap (n := n) (m := mOf n s) hbase
  rw [pdN_eq ha] at hx hfc
  rw [pdB_eq ha] at hfc
  obtain ⟨hl, hn, hm, hH⟩ := pdL_bounds n s c U V
  have cast_le : ∀ z : ℤ, z.natAbs ≤ hOf c U V → |(z : ℝ)| ≤ (hOf c U V : ℝ) :=
    fun z h => by rw [← natAbs_real]; exact_mod_cast h
  obtain ⟨hA, hb⟩ := sys_bound (c := c) (U := U) (V := V) (S := S) (H := (hOf c U V : ℝ))
    (by exact_mod_cast (show 1 ≤ hOf c U V by simp [hOf]))
    (cast_le c (by unfold hOf; omega)) (cast_le U (by unfold hOf; omega))
    (cast_le V (by unfold hOf; omega))
  dsimp only [decode, post]
  rw [pdN_eq ha, ha.dim, pdM_eq ha, pdL_eq ha]
  exact solve_ok M (rep_dataMat ha) hg (l := lOf n s c U V) (r := r) hl hn hm
    (Nat.cast_nonneg _) (by exact_mod_cast hH) hA hb (fun _ h => sys_box _ h) hu₀ hx he hfc

/-- For any correct colouring circuit, every solution of the actual
door instance decodes to a valid explicit vector in the prescribed order. -/
theorem door_ok (ha : PDAgree d n s M S c U V) (r : ℕ)
    {u₀ : Fin n → ℝ} (hu₀ : ∀ j, resid (sysA c S) (sysB U V) u₀ j ≤ 0)
    {F : Set (Fin n → ℝ)} (hF : ∀ y, (∀ j, resid (sysA c S) (sysB U V) y j ≤ 0) ↔ y ∈ F)
    {ρ : ℝ} (hρ : 0 < ρ) (hr : 1 / 2 ^ r ≤ ρ)
    (hd : 0 < n + mOf n s)
    (C : WeakCirc.ColCirc (n + mOf n s) (2 ^ pdN (d,r))
      (sCol (pdF M.apply (rA (sysA c S)) (rb (sysB U V)) (2 ^ pdB (d,r))) (2 ^ pdN (d,r))))
    (w : WeakBits.Word (WeakBits.width (n + mOf n s) (2 ^ pdN (d,r))))
    (hw : (WeakCirc.doorEOL (sCol_colouring (Nat.pos_of_ne_zero (by positivity)))
      (Nat.pos_of_ne_zero (by positivity)) hd C).IsSolution w) :
    let ys := decode (d,r,List.ofFn w)
    ys.length = n ∧ (∀ q ∈ ys, 0 < bv q.2) ∧ SolvesVI F M ρ (Asm.ptOf ys n) := by
  obtain ⟨x, -, hv, -, he, hf, -, hg⟩ :=
    WeakCirc.doorEOL_qDec _ _ hd C (bv_powBits (pdN (d,r))) w hw
  have hb : (base d r (List.ofFn w)).map bv = List.ofFn x.q := by
    rw [base, ha.dim, pdM_eq ha]; exact hg
  obtain ⟨hl, hp, hfeas, hgain⟩ := decode_ok ha r hu₀ hv he hf hb
  exact ⟨hl, hp, (hF _).mp hfeas, fun u hu =>
    gain_le_of_Gain hρ (hgain u ((hF _).mpr hu)) hr⟩

/-- Specialize to either representation without using an existential vector. -/
def Decodes (d : PDCode) (r : ℕ) {n m : ℕ} (M : Matching (Fin n))
    (Ai : Fin m → Fin n → ℤ) (bi : Fin m → ℤ) (F : Set (Fin n → ℝ)) (ρ : ℝ) : Prop :=
  ∀ (hd : 0 < n+m)
    (C : WeakCirc.ColCirc (n+m) (2 ^ pdN (d,r))
      (sCol (pdF M.apply (rA Ai) (rb bi) (2 ^ pdB (d,r))) (2 ^ pdN (d,r))))
    (w : WeakBits.Word (WeakBits.width (n+m) (2 ^ pdN (d,r)))),
    (WeakCirc.doorEOL (sCol_colouring (Nat.pos_of_ne_zero (by positivity)))
      (Nat.pos_of_ne_zero (by positivity)) hd C).IsSolution w →
    let ys := decode (d,r,List.ofFn w)
    ys.length = n ∧ (∀ q ∈ ys, 0 < bv q.2) ∧ SolvesVI F M ρ (Asm.ptOf ys n)

theorem class1 {a : OutE.MICode} {A : MatchingInstance} (ha : OutE.Agree1 a A)
    {ρ : ℝ} (hρ : 0 < ρ) (r : ℕ) (hr : 1 / 2 ^ r ≤ ρ) :
    Decodes (toPD1 a) r A.M (A1 A) (b1 A) A.H.matchingPolytope ρ :=
  door_ok (agree_toPD1 ha) r (pm_feas A) (feas1 A) hρ hr

theorem class2 {a : OutF.FCode} {A : FullInstance} (ha : OutF.Agree2 a A)
    {ρ : ℝ} (hρ : 0 < ρ) (r : ℕ) (hr : 1 / 2 ^ r ≤ ρ) :
    Decodes (toPD2 a) r A.M (sysA (a.2.2.1.2 : ℤ) (sets2 A))
      (sysB ((a.2.2.1.2 : ℤ) + a.2.2.1.1) ((a.2.2.1.1 : ℤ) - a.2.2.1.2)) A.polytope ρ :=
  door_ok (agree_toPD2 ha) r (x0_feas2g ha) (feas2g A ha.ζ_den ha.ζ) hρ hr

end Lemmata.PolyhedralPPAD.PDDec
