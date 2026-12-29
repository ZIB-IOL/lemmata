module

public import Lemmata.PolyhedralPPAD.Complexity.WeakColour
public import Lemmata.PolyhedralPPAD.Complexity.FiniteTM
public import Lemmata.PolyhedralPPAD.Complexity.ParseEOL

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Uniform weak fixed points by End-of-Line

The map is given by instance data for a fixed polynomial-time rational
evaluator. The dimension is explicit. Both the Lipschitz majorant and
the positive tolerance are binary fractions. The decoder returns the base
of a fully coloured simplex, with the same bound as at the zero-colour vertex.
-/

noncomputable section

namespace Lemmata.PolyhedralPPAD.WeakCompiler

open Superstring.BitCode Superstring.BitCode.Poly Circ

open Complexity WeakBits WeakFP WeakEOL WeakCirc

open PDDec (Tol TolOK powBits bv_powBits dummyE)

variable {α : Type} [Coded α] {n N : ℕ} {L η : ℝ}

def Bound (l : Fr) (L : ℝ) : Prop :=
  0 < bv l.2 ∧ L ≤ (bv l.1 : ℝ) / bv l.2

def mesh (l : Fr) (t : Tol) := powBits (l.1.length + t.2.length)

theorem mesh_ok {l : Fr} {t : Tol} (hl : Bound l L) (ht : TolOK t η) :
    0 < bv (mesh l t) ∧ (1+L) * (1 / (bv (mesh l t) : ℝ)) ≤ η := by
  have hd : (1 : ℝ) ≤ bv l.2 := by exact_mod_cast hl.1
  have hl' : L ≤ (bv l.1 : ℝ) :=
    hl.2.trans (div_le_self (Nat.cast_nonneg _) hd)
  have he : (bv l.1 : ℝ) + 1 ≤ 2 ^ l.1.length := by exact_mod_cast bv_lt l.1
  rw [mesh, bv_powBits]
  refine ⟨by positivity, le_trans ?_ (PDDec.tol_small ht).2⟩
  push_cast
  rw [pow_add, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (show 1+L ≤ 2 ^ l.1.length by linarith)
    (show (0 : ℝ) ≤ 2 ^ t.2.length by positivity)]

/-- A direct two-sided estimate at any vertex avoids searching for the
zero-colour vertex in the decoder and loses no precision. -/
theorem vertex_residual {T : (Fin n → ℝ) → Fin n → ℝ}
    (hT : SupLip T L) (hc : ∀ x ∈ cube (Fin n), T x ∈ cube (Fin n))
    (hN : 0 < N) {q : Fin n → ℕ} (hq : ∀ i, q i < N) {π : Equiv.Perm (Fin n)}
    (hfull : FullyColoured T N q π) (k : ℕ) :
    SupLE (T (vtx N q π k) - vtx N q π k) ((1+L) * (1 / N)) := by
  intro i
  obtain ⟨j,_,hj⟩ := hfull 0 (Nat.zero_le _)
  obtain ⟨m,_,hm⟩ := hfull (i.val+1) i.isLt
  have hu := (le_of_colour_zero (vtx_cube hq π j) hj i).2
  have hl := le_T_of_colour (hc _ (vtx_cube hq π m)) (i := i) hm
  have ht (r : ℕ) := abs_le.mp (hT _ (vtx_cube hq π k) _ (vtx_cube hq π r)
    _ (vtx_near hN q π k r) i)
  have hx (r : ℕ) := abs_le.mp (vtx_near hN q π k r i)
  have h₁ := (ht j).2
  have h₂ := (hx j).1
  have h₃ := (ht m).1
  have h₄ := (hx m).2
  simp only [Pi.sub_apply] at h₁ h₂ h₃ h₄ ⊢
  exact abs_le.mpr ⟨by linarith, by linarith⟩

abbrev Instance (α : Type) := α × ℕ × Fr × Tol

def build (gen : Data α → RC) (q : Instance α) : BitString :=
  let d := mesh q.2.2.1 q.2.2.2
  if decide (q.2.1 = 0) then dummyE.encode
  else eolEnc q.2.1 d (gen (q.1,q.2.1,d))

def answer (n : ℕ) (d bs : List Bool) :=
  (qDec n d bs).map fun u => frac u d

def decode (p : Instance α × BitString) : List QEnt :=
  if decide (p.1.2.1 = 0) then []
  else answer p.1.2.1 (mesh p.1.2.2.1 p.1.2.2.2) p.2

theorem poly_mesh : Poly (fun q : Fr × Tol => mesh q.1 q.2) := by
  unfold mesh
  fun_prop

theorem poly_build {gen : Data α → RC} (hg : Poly gen) : Poly (build gen) := by
  have hn := fst.comp (snd (α := α) (β := ℕ × Fr × Tol))
  have hd := poly_mesh.comp (snd.comp (snd (α := α) (β := ℕ × Fr × Tol)))
  have H := Poly.ite (eqFn hn (const 0)) (const dummyE.encode)
    (poly_eolEnc.comp (hn.pair (hd.pair (hg.comp (fst.pair (hn.pair hd))))))
  simp only [Function.comp_def] at H
  exact H

theorem poly_answer : Poly (fun p : ℕ × List Bool × List Bool =>
    answer p.1 p.2.1 p.2.2) :=
  mapFn (f := fun q : (ℕ × List Bool × List Bool) × List Bool =>
    frac q.2 q.1.2.1) (by unfold frac; fun_prop) poly_qDec

theorem poly_decode : Poly (decode (α := α)) := by
  have hn := fst.comp (snd.comp (fst (α := Instance α) (β := BitString)))
  have hd := poly_mesh.comp (snd.comp (snd.comp (fst (α := Instance α) (β := BitString))))
  exact Poly.ite (eqFn hn (const 0)) (const []) (poly_answer.comp (hn.pair (hd.pair snd)))

theorem answer_ok {d bs : List Bool} (hd : bv d = N) (hN : 0 < N)
    {q : Fin n → ℕ} (hq : (qDec n d bs).map bv = List.ofFn q) (π : Equiv.Perm (Fin n)) :
    Point (answer n d bs) (vtx N q π 0) := by
  have he := congrArg List.length hq
  simp only [List.length_map, List.length_ofFn] at he
  refine ⟨by simp [answer, he], ?_, ?_⟩
  · intro r hr
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hr
    exact hd.symm ▸ hN
  · funext i
    have hi : i.val < (qDec n d bs).length := by rw [he]; exact i.isLt
    have hx := congrArg (fun l : List ℕ => l[i.val]?) hq
    simp [hi] at hx
    simp [Asm.ptOf, entry, answer, hi, frac_real, hx, hd, vtx]

def Reduces (bytes : BitString) (out : BitString → List QEnt)
    (T : (Fin n → ℝ) → Fin n → ℝ) (η : ℝ) : Prop :=
  ∃ E : EndOfLine, E.encode = bytes ∧ ∀ w, E.IsSolution w →
    ∃ x ∈ cube (Fin n), Point (out (List.ofFn w)) x ∧ SupLE (T x - x) η


/-- One finite program per transformation. The same polynomial in the
original instance length bounds steps plus output length for either run.
For decoding this holds for every word of the correct EOL width. -/
def Budget (make : Instance α → BitString) (P : Polynomial ℕ) : Prop :=
  (∃ (K : Type) (_ : DecidableEq K) (_ : Fintype K) (i o : K) (b : Block K),
    ∀ q, ∃ s, b.Exec (single i (bits q)) (single o (bits (make q))) s ∧
      s + bitSize (make q) ≤ P.eval (bitSize q)) ∧
  (∃ (K : Type) (_ : DecidableEq K) (_ : Fintype K) (i o : K) (b : Block K),
    ∀ q (E : EndOfLine), E.encode = make q → ∀ w : Fin E.n → Bool,
      let a := (q,List.ofFn w)
      ∃ s, b.Exec (single i (bits a)) (single o (bits (decode a))) s ∧
        s + bitSize (decode a) ≤ P.eval (bitSize q))

theorem reduction_cost {make : Instance α → BitString} (hm : Poly make) :
    ∃ P, Budget make P := by
  obtain ⟨B,hB⟩ := hm.output_size
  obtain ⟨D,hD⟩ := poly_decode (α := α) |>.output_size
  obtain ⟨K,d,k,i,o,b,A,hA⟩ := finite_program make hm
  obtain ⟨R,e,r,j,u,c,C,hC⟩ := finite_program decode (poly_decode (α := α))
  refine ⟨(A + B) + (C + D).comp (Polynomial.X + B),
    ⟨K,d,k,i,o,b,fun q => ?_⟩, ⟨R,e,r,j,u,c,fun q E he w => ?_⟩⟩
  · obtain ⟨s,hs,h⟩ := hA q
    refine ⟨s,h,?_⟩
    rw [Polynomial.eval_add, Polynomial.eval_add]
    exact (Nat.add_le_add hs (hB q)).trans (Nat.le_add_right _ _)
  · have hn := ParseEOL.n_le_circuit E.S
    have hw : bitSize (List.ofFn w) ≤ B.eval (bitSize q) := by
      refine le_trans ?_ (hB q)
      rw [← he, bitSize_bools, bitSize_bools, List.length_ofFn, EndOfLine.encode,
        List.length_append]
      omega
    let a := (q,List.ofFn w)
    have ha : bitSize a ≤ bitSize q + B.eval (bitSize q) := by
      rw [show bitSize a = _ from bitSize_prod q (List.ofFn w)]
      exact Nat.add_le_add_left hw _
    obtain ⟨s,hs,h⟩ := hC a
    refine ⟨s,h,?_⟩
    rw [Polynomial.eval_add, Polynomial.eval_comp]
    refine le_trans ?_ (Nat.le_add_left _ _)
    have hc := eval_mono_nat (C+D) ha
    simp only [Polynomial.eval_add] at hc
    simpa only [Polynomial.eval_add, Polynomial.eval_X] using
      (Nat.add_le_add hs (hD a)).trans hc

/-- `lem:weakfp`. One pair of transformations works for every instance
of the evaluator family, every valid supplied bound and every positive
binary rational tolerance. No colouring circuit occurs as a hypothesis. -/
theorem weakfp {f : α × List QEnt → List QEnt} (hf : Poly f) :
    ∃ gen : Data α → RC, Poly gen ∧ Poly (build gen) ∧ Poly (decode (α := α)) ∧
      FiniteTM (build gen) ∧ FiniteTM (decode (α := α)) ∧ (∃ P, Budget (build gen) P) ∧
      ∀ (a : α) (n : ℕ) (l : Fr) (t : Tol) (T : (Fin n → ℝ) → Fin n → ℝ)
        (L η : ℝ), Bound l L → TolOK t η →
        Evaluates f a T → (∀ x ∈ cube (Fin n), T x ∈ cube (Fin n)) → SupLip T L →
        Reduces (build gen (a,n,l,t)) (fun w => decode ((a,n,l,t),w)) T η := by
  obtain ⟨gen,hg,hc⟩ := colour_circuit hf
  refine ⟨gen, hg, poly_build hg, poly_decode, (poly_build hg).finiteTM,
    poly_decode.finiteTM, reduction_cost (poly_build hg), ?_⟩
  intro a n l t T L η hl ht he hcube hLip
  by_cases hn : n = 0
  · subst n
    refine ⟨dummyE, by simp [build], fun _ _ => ?_⟩
    refine ⟨Asm.ptOf [] 0, fun i => Fin.elim0 i, ?_, fun i => Fin.elim0 i⟩
    simp [Point, decode]
  have hn' := Nat.pos_of_ne_zero hn
  let d := mesh l t
  obtain ⟨hN,hη⟩ := mesh_ok hl ht
  obtain ⟨C,hC⟩ := hc a d T rfl hN he
  have hcol := gridColour_colouring hcube hN
  refine ⟨doorEOL hcol hN hn' C, ?_, ?_⟩
  · simp only [build, hn, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact doorEOL_encode _ _ _ _ hC rfl
  intro w hw
  obtain ⟨x,_,hv,_,hx,hfc,_,hq⟩ := doorEOL_qDec hcol hN hn' C (nb := d) rfl w hw
  have hb : ∀ i, x.q i < bv d := fun i => hv.q_lt i (by rw [hx]; exact i.isLt)
  have hr := vertex_residual hLip hcube hN hb ((fc_iff x hx).mp hfc) 0
  refine ⟨_, vtx_cube hb x.π 0, ?_, fun i => (hr i).trans hη⟩
  simp only [decode, hn, decide_false, Bool.false_eq_true, ↓reduceIte]
  exact answer_ok rfl hN hq x.π

/-- Canonical binary fields witness that the input promises cover all
nonnegative rational bounds and all positive rational tolerances. -/
def binary (r : ℚ) : Fr :=
  (bitsL (Nat.size r.num.natAbs) r.num.natAbs, bitsL (Nat.size r.den) r.den)

theorem binary_fields (r : ℚ) (hr : 0 ≤ r) :
    bv (binary r).1 = r.num.natAbs ∧ bv (binary r).2 = r.den ∧
    (bv (binary r).1 : ℝ) / bv (binary r).2 = r := by
  have he : (r.num.natAbs : ℝ) = r.num := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg (Rat.num_nonneg.mpr hr)]
  simp only [binary, bv_bitsL, Nat.mod_eq_of_lt (Nat.lt_size_self _), true_and]
  rw [he, ← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]

theorem parameters (l t : ℚ) (hl : 0 ≤ l) (ht : 0 < t) :
    Bound (binary l) l ∧ TolOK (binary t) t := by
  obtain ⟨_,h₁,h₂⟩ := binary_fields l hl
  obtain ⟨h₃,h₄,h₅⟩ := binary_fields t ht.le
  exact ⟨⟨by rw [h₁]; exact l.den_pos, h₂.ge⟩,
    by rw [h₃]; have := Rat.num_pos.mpr ht; omega, by rw [h₄]; exact t.den_pos, h₅⟩

end Lemmata.PolyhedralPPAD.WeakCompiler
