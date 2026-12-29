module

public import Lemmata.PolyhedralPPAD.Complexity.PDDecode

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Uniform PPAD membership and completeness for the two coded core classes

Input encodings covered (exactly those of the existing coded classes):
* class 1: `OutE.MICode` with `OutE.Agree1 a A` (matching instance `A`, polytope
  `A.H.matchingPolytope`, matching `A.M`), converted by `PDData.toPD1`;
* class 2: `OutF.FCode` with `OutF.Agree2 a A` (full instance `A`, polytope `A.polytope`,
  matching `A.M`), converted by `PDData.toPD2`.
All natural-number fields of both codes are **unary**, including the rational pairs of `FCode`
(fractions with unary numerator and denominator). These are promise classes: the results assume
the agreement predicate; arbitrary rational matrices and polytopes are **not** covered.

The tolerance `t : Tol = (p, q)` is a **binary** rational with `0 < bv p`, `0 < bv q`,
`bv p / bv q = ρ` (`TolOK`, leading zeros allowed); the reduction uses the precision exponent
`r = q.length` (`tol_small`: `2^{-r} ≤ ρ`). Witness outputs are `List QEnt`: binary numerators
(sign, magnitude) and positive binary denominators (`Asm.ptOf`).

* `make toD gen (a, t)`: EOL bytes (`build`; the constant instance `dummyE` in dimension zero,
  `empty_ok`); `readSol toD ((a, t), w)`: `decode (toD a, t.2.length, w)`.
* `FromEOL bytes out F M ρ`: some `EndOfLine` has encoding `bytes` and every solution `w` gives
  `out w` of length `n`, positive denominators and solving the `ρ`-VI over `F`.
* `Generates gen`: for every agreeing `PDCode`, a colour circuit with the sign colouring whose
  gate code is `gen (d, r)`. `genCol` uses `PDCirc.pdColR` (`generates_col`, `genCol_poly`).
* **`core_uniform_membership`**: `Poly` of both transformations, and `Member1`/`Member2` for every
  valid binary tolerance.
* **`core_uniform_complete`**: additionally `OutF.core_uniform_hardness` (`Poly` of
  `OutE.build1`, `OutF.build2`, `Asm.uDecE`, `Asm.uDecF`), with one rational `ρ > 0` and a binary
  tolerance `t` for it fixed before the instance, at which both classes are hard and members.
-/

namespace Lemmata.PolyhedralPPAD.PDDec

open Superstring.BitCode Superstring.BitCode.Poly Complexity PDData PDSystems PDColour PDRepair
open WeakCirc

/-! A constant one-bit instance for dimension zero. -/

def oneSucc : BooleanCircuit 1 where
  gateCount := 1
  gate := fun i => .not ⟨0, by omega⟩
  output := fun _ => ⟨1, by decide⟩
def onePred : BooleanCircuit 1 where
  gateCount := 2
  gate := fun i => if h : i.val = 0 then .not ⟨0, by omega⟩ else .and ⟨0, by omega⟩ ⟨1, by omega⟩
  output := fun _ => ⟨2, by decide⟩

lemma onePred_eq (x : Fin 1 → Bool) : onePred.eval x = (fun _ => false) := by
  funext i
  change onePred.wireValue x 2 = false
  rw [BooleanCircuit.wireValue]
  simp [onePred, BooleanGate.eval, BooleanCircuit.wireValue]
lemma oneSucc_ne : oneSucc.eval (fun _ => false) ≠ (fun _ => false) := by
  intro h
  have hh := congrFun h 0
  change oneSucc.wireValue (fun _ => false) 1 = false at hh
  rw [BooleanCircuit.wireValue] at hh
  simp [oneSucc, BooleanGate.eval, BooleanCircuit.wireValue] at hh

def dummyE : EndOfLine := ⟨1, by decide, oneSucc, onePred, onePred_eq _, oneSucc_ne, onePred_eq _⟩

theorem empty_ok {n : ℕ} (hn : n = 0) {F : Set (Fin n → ℝ)} (hF : F.Nonempty)
    (M : Matching (Fin n)) {ρ : ℝ} (hρ : 0 < ρ) (x : Fin n → ℝ) : SolvesVI F M ρ x := by
  subst n
  obtain ⟨y, hy⟩ := hF
  have he : x = y := funext fun i => Fin.elim0 i
  refine ⟨he.symm ▸ hy, fun z _ => ?_⟩
  rw [gain_eq, Fintype.card_fin, Nat.cast_zero, div_zero]
  exact hρ.le

/-! A binary rational tolerance may have arbitrary leading zeros. -/
abbrev Tol := List Bool × List Bool
def TolOK (t : Tol) (ρ : ℝ) : Prop :=
  0 < bv t.1 ∧ 0 < bv t.2 ∧ (bv t.1 : ℝ) / bv t.2 = ρ
theorem tol_small {t : Tol} {ρ : ℝ} (ht : TolOK t ρ) :
    0 < ρ ∧ 1 / 2 ^ t.2.length ≤ ρ := by
  obtain ⟨hp,hq,rfl⟩ := ht
  have hi : (1 : ℝ) ≤ bv t.1 := by exact_mod_cast hp
  have hj : (0 : ℝ) < bv t.2 := by exact_mod_cast hq
  have hd : (bv t.2 : ℝ) < 2 ^ t.2.length := by exact_mod_cast Circ.bv_lt t.2
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) hj]
  nlinarith [show (0 : ℝ) < 2 ^ t.2.length by positivity]

theorem tol_exists {ρ : ℚ} (hρ : 0 < ρ) : ∃ t, TolOK t ρ := by
  refine ⟨(Circ.bitsL ρ.num.natAbs ρ.num.natAbs, Circ.bitsL ρ.den ρ.den), ?_⟩
  have h := Rat.num_pos.mpr hρ
  have he : (ρ.num.natAbs : ℝ) = ρ.num := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos h]
  simp only [TolOK, Circ.bv_bitsL, Nat.mod_eq_of_lt Nat.lt_two_pow_self]
  refine ⟨by omega, ρ.den_pos, ?_⟩
  rw [he, ← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]

/-! Interface of the colour generator and of the reduction. -/
abbrev Generator := PDCode × ℕ → Circ.RC
def Generates (gen : Generator) : Prop :=
  ∀ {d : PDCode} {n s : ℕ} {M : Matching (Fin n)} {S : Fin s → Finset (Fin n)}
    {c U V : ℤ}, PDAgree d n s M S c U V → ∀ r : ℕ, 0 < n + mOf n s →
    ∃ C : ColCirc (n + mOf n s) (2 ^ pdN (d,r))
      (sCol (pdF M.apply (rA (sysA c S)) (rb (sysB U V)) (2 ^ pdB (d,r))) (2 ^ pdN (d,r))),
      Circ.Rep C.G (fun p => p.1.val * Nat.size (2 ^ pdN (d,r)) + p.2.val) Fin.val (gen (d,r))

def build (gen : Generator) (d : PDCode) (r : ℕ) : BitString :=
  if decide (d.1 + pdM d = 0) then dummyE.encode
  else eolEnc (d.1 + pdM d) (powBits (pdN (d,r))) (gen (d,r))

def FromEOL {n : ℕ} (bytes : BitString) (out : BitString → List QEnt)
    (F : Set (Fin n → ℝ)) (M : Matching (Fin n)) (ρ : ℝ) : Prop :=
  ∃ E : EndOfLine, E.encode = bytes ∧ ∀ w, E.IsSolution w →
    let ys := out (List.ofFn w)
    ys.length = n ∧ (∀ q ∈ ys, 0 < bv q.2) ∧ SolvesVI F M ρ (Asm.ptOf ys n)

theorem fromEOL {d : PDCode} {n s : ℕ} {M : Matching (Fin n)} {S : Fin s → Finset (Fin n)}
    {c U V : ℤ} {gen : Generator} (hg : Generates gen) (ha : PDAgree d n s M S c U V)
    {r : ℕ} {F : Set (Fin n → ℝ)} (hF : F.Nonempty) {ρ : ℝ} (hρ : 0 < ρ)
    (hs : Decodes d r M (sysA c S) (sysB U V) F ρ) :
    FromEOL (build gen d r) (fun bs => decode (d,r,bs)) F M ρ := by
  unfold build
  rw [ha.dim, pdM_eq ha]
  by_cases hz : n + mOf n s = 0
  · simp only [hz, decide_true, ↓reduceIte]
    refine ⟨dummyE, rfl, fun w _ => ?_⟩
    have hn : n = 0 := by omega
    have hy : (decode (d,r,List.ofFn w)).length = n := by
      simp only [decode, post, solve, points_length, ha.dim]
    have hnil := List.eq_nil_of_length_eq_zero (hy.trans hn)
    exact ⟨hy, by simp [hnil], empty_ok hn hF M hρ _⟩
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hd := Nat.pos_of_ne_zero hz
    obtain ⟨C,hC⟩ := hg ha r hd
    have hN : 0 < (2 : ℕ) ^ pdN (d,r) := by positivity
    refine ⟨doorEOL (sCol_colouring hN) hN hd C,
      doorEOL_encode _ _ _ _ hC (bv_powBits _), ?_⟩
    exact hs hd C

lemma poly_zero_test : Poly (fun n : ℕ => decide (n = 0)) := by fun_prop

theorem poly_build {gen : Generator} (hg : Poly gen) :
    Poly (fun q : PDCode × ℕ => build gen q.1 q.2) := by
  have hn : Poly (fun q : PDCode × ℕ => q.1.1 + pdM q.1) :=
    Poly.add.comp ((fst.comp fst).pair (poly_pdM.comp fst))
  have he := poly_eolEnc.comp (hn.pair ((poly_powBits poly_pdN).pair hg))
  simp only [Function.comp_def] at he
  unfold build
  exact Poly.ite (poly_zero_test.comp hn) (const dummyE.encode) he

/-! Both input transformations and both witness transformations. -/

variable {β : Type} [Coded β]

def make (toD : β → PDCode) (gen : Generator) (q : β × Tol) : BitString :=
  build gen (toD q.1) q.2.2.length
def readSol (toD : β → PDCode) (q : (β × Tol) × BitString) : List QEnt :=
  decode (toD q.1.1, q.1.2.2.length, q.2)

theorem poly_make {toD : β → PDCode} {gen : Generator} (ht : Poly toD) (hg : Poly gen) :
    Poly (make toD gen) := by
  have hp : Poly (fun q : β × Tol => q.2.2.length) := Poly.length.comp (snd.comp snd)
  have hh := (poly_build hg).comp ((ht.comp fst).pair hp)
  simp only [Function.comp_def] at hh
  exact hh
theorem poly_readSol {toD : β → PDCode} (ht : Poly toD) : Poly (readSol toD) := by
  have hp : Poly (fun q : (β × Tol) × BitString => q.1.2.2.length) :=
    Poly.length.comp (snd.comp (snd.comp fst))
  have hh := poly_decode.comp ((ht.comp (fst.comp fst)).pair (hp.pair snd))
  simp only [Function.comp_def] at hh
  exact hh

def Member1 (gen : Generator) : Prop :=
  ∀ {a : OutE.MICode} {A : MatchingInstance}, OutE.Agree1 a A →
    ∀ {t : Tol} {ρ : ℝ}, TolOK t ρ →
      FromEOL (make toPD1 gen (a,t)) (fun w => readSol toPD1 ((a,t),w)) A.H.matchingPolytope A.M ρ
def Member2 (gen : Generator) : Prop :=
  ∀ {a : OutF.FCode} {A : FullInstance}, OutF.Agree2 a A →
    ∀ {t : Tol} {ρ : ℝ}, TolOK t ρ →
      FromEOL (make toPD2 gen (a,t)) (fun w => readSol toPD2 ((a,t),w)) A.polytope A.M ρ

theorem member1 {gen : Generator} (hg : Generates gen) : Member1 gen := by
  intro a A ha t ρ ht
  obtain ⟨hρ,hr⟩ := tol_small ht
  have hf : A.H.matchingPolytope.Nonempty := ⟨pmPt A, (feas1 A _).mp (pm_feas A)⟩
  exact fromEOL hg (agree_toPD1 ha) hf hρ (class1 ha hρ _ hr)
theorem member2 {gen : Generator} (hg : Generates gen) : Member2 gen := by
  intro a A ha t ρ ht
  obtain ⟨hρ,hr⟩ := tol_small ht
  have hf : A.polytope.Nonempty := ⟨_, (feas2g A ha.ζ_den ha.ζ _).mp (x0_feas2g ha)⟩
  exact fromEOL hg (agree_toPD2 ha) hf hρ (class2 ha hρ _ hr)

/-- The only remaining parameter is a uniform, correct sign circuit generator. -/
theorem conditional_membership {gen : Generator} (hp : Poly gen) (hg : Generates gen) :
    Poly (make toPD1 gen) ∧ Poly (readSol toPD1) ∧ Member1 gen ∧
    Poly (make toPD2 gen) ∧ Poly (readSol toPD2) ∧ Member2 gen :=
  ⟨poly_make poly_toPD1 hp, poly_readSol poly_toPD1, member1 hg,
    poly_make poly_toPD2 hp, poly_readSol poly_toPD2, member2 hg⟩

/-- Both directions share a positive rational threshold fixed before the input.
Membership also works uniformly at every positive tolerance in binary. -/
theorem conditional_core {gen : Generator} (hp : Poly gen) (hg : Generates gen) :
    Poly (make toPD1 gen) ∧ Poly (readSol toPD1) ∧ Member1 gen ∧
    Poly (make toPD2 gen) ∧ Poly (readSol toPD2) ∧ Member2 gen ∧
    Poly OutE.build1 ∧ Poly OutF.build2 ∧ Poly Asm.uDecE ∧ Poly Asm.uDecF ∧
    ∃ (ρ : ℚ) (t : Tol), 0 < ρ ∧ TolOK t ρ ∧
      ∀ E : EndOfLine, OutF.Class1At E ρ ∧ OutF.Class2At E ρ := by
  obtain ⟨hb1, hd1, hm1, hb2, hd2, hm2⟩ := conditional_membership hp hg
  obtain ⟨hu1, hu2, hv1, hv2, ρ, hρ, hs⟩ := OutF.core_uniform_hardness
  obtain ⟨t, ht⟩ := tol_exists hρ
  exact ⟨hb1, hd1, hm1, hb2, hd2, hm2, hu1, hu2, hv1, hv2, ρ, t, hρ, ht, hs⟩

end Lemmata.PolyhedralPPAD.PDDec

namespace Lemmata.PolyhedralPPAD.PDDec

open Superstring.BitCode PDData

def genCol : Generator := fun q => PDCirc.pdColR q.1 q.2
theorem generates_col : Generates genCol := by
  intro d n s M S c U V ha r _
  exact ⟨PDCirc.pdColCirc ha r, PDCirc.rep_pdColCirc ha r⟩

theorem genCol_poly : Poly genCol := PDCirc.poly_pdColR

theorem core_uniform_membership :
    Poly (make toPD1 genCol) ∧ Poly (readSol toPD1) ∧ Member1 genCol ∧
    Poly (make toPD2 genCol) ∧ Poly (readSol toPD2) ∧ Member2 genCol :=
  conditional_membership genCol_poly generates_col

theorem core_uniform_complete :
    Poly (make toPD1 genCol) ∧ Poly (readSol toPD1) ∧ Member1 genCol ∧
    Poly (make toPD2 genCol) ∧ Poly (readSol toPD2) ∧ Member2 genCol ∧
    Poly OutE.build1 ∧ Poly OutF.build2 ∧ Poly Asm.uDecE ∧ Poly Asm.uDecF ∧
    ∃ (ρ : ℚ) (t : Tol), 0 < ρ ∧ TolOK t ρ ∧
      ∀ E : EndOfLine, OutF.Class1At E ρ ∧ OutF.Class2At E ρ :=
  conditional_core genCol_poly generates_col

end Lemmata.PolyhedralPPAD.PDDec
