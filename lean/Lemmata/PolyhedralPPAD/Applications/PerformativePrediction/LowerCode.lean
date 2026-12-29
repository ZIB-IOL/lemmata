module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.LowerTasks
public import Lemmata.PolyhedralPPAD.Applications.CoupledMinMax.EncSize
public import Lemmata.PolyhedralPPAD.Complexity.FiniteTM

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
Binary encoding for the deterministic quadratic subclass in `thm:perflower`.

* The core incidence list gives the unscaled inequality rows (`rows1`), the source
  array of the matching, and the bits of a feasible centre. The product with the
  last square and the additional directed pair are fixed parts of the format.
* The remaining fields are `D, s, α, θ`, all signed binary fractions. The cutoff is
  a constant of the search problem. The same reduction works for any of the tasks.
* A deployment is one flat list of `n+2` binary fractions. Only its first `n`
  entries, multiplied by the binary reciprocal of `θ`, go to the VI decoder.
-/

noncomputable section
namespace Lemmata.PolyhedralPPAD.Performative.Lower
open Superstring.BitCode Superstring.BitCode.Poly Complexity Asm OutE MinMax

abbrev Parameters := QEnt × QEnt × QEnt
abbrev Input := List Bool × Parameters
abbrev Code := MICode × Parameters × QEnt

def Legal (p : Parameters) : Prop :=
  0 < qval p.1 ∧ 0 < qval p.2.1 ∧ qval p.2.1 ≤ 1 ∧ 0 < qval p.2.2

def scale (n : ℕ) (D : QEnt) : QEnt := qmulE D (invE (mulB four (qbOf n)))

def pack (b : MICode) (p : Parameters) : Code := (b, p, scale b.2.1 p.1)

def build (z : Input) : Code := pack (build1 z.1) z.2

def reciprocal (q : QEnt) : QEnt := ((q.1.1, q.2), q.1.2)

def times (q : QEnt) (xs : List QEnt) : List QEnt := xs.map (qmulE q)

def unscale (I : Code) (xs : List QEnt) : List QEnt :=
  times (reciprocal I.2.2) (xs.take I.1.2.1)

def reader (z : Input × List QEnt) : List Bool :=
  uDecE (z.1.1, unscale (build z.1) z.2)

def liftW (q : QEnt) (ys : List QEnt) : List QEnt :=
  times q ys ++ [qOfRat 0, qOfRat 0]

theorem poly_scale : Poly (fun p : ℕ × QEnt => scale p.1 p.2) := by
  have h := poly_qbOf
  exact poly_qmulE.comp (snd.pair (by fun_prop))

theorem poly_pack : Poly (fun z : MICode × Parameters => pack z.1 z.2) :=
  fst.pair (snd.pair (poly_scale.comp
    ((fst.comp (snd.comp fst)).pair (fst.comp snd))))

attribute [local irreducible] OutE.build1 Asm.uDecE

theorem poly_build : Poly build := by
  unfold build
  exact poly_pack.comp ((poly_build1.comp fst).pair snd)

theorem poly_times : Poly (fun z : QEnt × List QEnt => times z.1 z.2) :=
  mapFn (f := fun z : (QEnt × List QEnt) × QEnt => qmulE z.1.1 z.2)
    (poly_qmulE.comp ((fst.comp fst).pair snd)) snd

theorem poly_unscale : Poly (fun z : Code × List QEnt => unscale z.1 z.2) := by
  exact poly_times.comp ((by unfold reciprocal; fun_prop :
    Poly (fun z : Code × List QEnt => reciprocal z.1.2.2)).pair (by fun_prop))

attribute [local irreducible] build in
theorem poly_reader : Poly reader := by
  unfold reader
  exact poly_uDecE.comp ((fst.comp fst).pair (poly_unscale.comp ((poly_build.comp fst).pair snd)))

theorem poly_liftW : Poly (fun z : QEnt × List QEnt => liftW z.1 z.2) :=
  Poly.append.comp (poly_times.pair (const _))

lemma scale_value (n : ℕ) (D : QEnt) :
    (qval (scale n D) : ℝ) = qval D / (4 * ⌈Real.sqrt n⌉₊) := by
  rw [scale, qval_qmulE, Rat.cast_mul, qval_invE, bv_mulB, bv_four, bv_qbOf]
  push_cast
  ring

lemma scale_pos {n : ℕ} (hn : 0 < n) {D : QEnt} (hD : 0 < qval D) :
    0 < qval (scale n D) := by
  have hd : (0 : ℝ) < qval D := by exact_mod_cast hD
  have hq := ceil_sqrt_pos hn
  suffices (0 : ℝ) < qval (scale n D) by exact_mod_cast this
  rw [scale_value]
  positivity

lemma positive_den {q : QEnt} (h : 0 < qval q) : 0 < bv q.2 := by
  by_contra! h'
  simp [qval, Nat.eq_zero_of_le_zero h'] at h

lemma reciprocal_value (q : QEnt) : qval (reciprocal q) = (qval q)⁻¹ := by
  unfold reciprocal qval
  split <;> simp [inv_div, neg_div]

variable {n : ℕ} {xs : List QEnt}

lemma rat_times {q : QEnt} (hq : 0 < qval q) (h : RatW n xs) :
    RatW n (times q xs) := by
  refine ⟨by simp [times, h.1], fun v hv => ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
  exact (bv_mulB q.2 r.2).symm ▸ Nat.mul_pos (positive_den hq) (h.2 r hr)

lemma rat_liftW {q : QEnt} (hq : 0 < qval q) (h : RatW n xs) :
    RatW (n + 2) (liftW q xs) := by
  have ht := rat_times hq h
  refine ⟨by simp [liftW, ht.1], fun v hv => ?_⟩
  rcases List.mem_append.mp hv with h' | h'
  · exact ht.2 v h'
  · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at h'
    subst v
    simp [qOfRat, bv_bitsL_self]

lemma pt_times (q : QEnt) (ys : List QEnt) (n : ℕ) :
    ptOf (times q ys) n = (qval q : ℝ) • ptOf ys n := by
  funext i
  simp only [ptOf, Pi.smul_apply, smul_eq_mul, entry, times, List.getElem?_map]
  cases ys[i.val]? with
  | none => simp [dflt, qval]
  | some r => simp

/-- Left block followed by the two extra coordinates. -/
def point (n : ℕ) (ys : List QEnt) : Fin n ⊕ Fin 2 → ℝ :=
  Sum.elim (ptOf ys n) (ptOf (ys.drop n) 2)

lemma point_liftW (q : QEnt) (h : RatW n xs) :
    point n (liftW q xs) = joinPoint (qval q) (ptOf xs n) 0 := by
  have hl : (times q xs).length = n := by simp [times, h.1]
  funext i
  cases i with
  | inl j =>
    change ptOf (liftW q xs) n j = ((qval q : ℝ) • ptOf xs n) j
    rw [← pt_times]
    have hj : j.val < (times q xs).length := hl.symm ▸ j.isLt
    simp only [ptOf, entry, liftW, List.getElem?_append_left hj]
  | inr j =>
    have hd : (liftW q xs).drop n = [qOfRat 0, qOfRat 0] := by
      rw [liftW, ← hl, List.drop_left]
    change ptOf ((liftW q xs).drop n) 2 j = 0
    rw [hd]
    fin_cases j <;> simp [ptOf, entry]

theorem unscale_value (I : Code) (hn : I.1.2.1 = n) (ys : List QEnt) :
    ptOf (unscale I ys) n = decode (qval I.2.2) (point n ys) := by
  rw [unscale, pt_times, reciprocal_value, Rat.cast_inv, hn]
  have e : ptOf (ys.take n) n = ptOf ys n := by
    funext j
    simp [ptOf, entry, j.isLt]
  rw [e]
  rfl

theorem unscale_valid (I : Code) (hn : I.1.2.1 = n) (hq : 0 < qval I.2.2)
    (h : RatW (n + 2) xs) : RatW n (unscale I xs) := by
  unfold unscale
  rw [hn]
  apply rat_times (by rw [reciprocal_value]; exact inv_pos.mpr hq)
  exact ⟨by simp [h.1], fun r hr => h.2 r (List.mem_of_mem_take hr)⟩

end Lemmata.PolyhedralPPAD.Performative.Lower
