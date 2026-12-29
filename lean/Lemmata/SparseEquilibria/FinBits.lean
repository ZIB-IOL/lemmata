module

public import Lemmata.SparseEquilibria.ProjBits
public import Lemmata.SparseEquilibria.FinSize

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Polynomial height of the concrete projectors in `thm:finite`

All bounds are uniform over End-of-Line instances. At fixed horizon the score lines
contribute a finite set of rational constants. The variable inputs are controlled by
`fullBits`, the lift dimensions and the lengths of its rows.
-/

open Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD Lemmata.PolyhedralPPAD.Exact
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax
open Asm Size

/-- Rational reals with polynomially bounded numerator and denominator bit lengths. -/
def PolyRat (f : EndOfLine → ℝ) : Prop :=
  ∃ b : EndOfLine → ℕ, PolyN b ∧ ∀ E, RatBits (b E) (f E)

namespace PolyRat
variable {f g : EndOfLine → ℝ}

lemma const {x : ℝ} (h : x ∈ ratS) : PolyRat fun _ => x := by
  obtain ⟨b, hb⟩ := RatBits.exists_of_mem h
  exact ⟨_, PolyN.const b, fun _ => hb⟩

lemma nat {n : EndOfLine → ℕ} (h : PolyN n) : PolyRat fun E => n E :=
  ⟨n, h, fun _ => RatBits.nat _⟩

lemma add (hf : PolyRat f) (hg : PolyRat g) : PolyRat fun E => f E + g E := by
  obtain ⟨_, hb, h⟩ := hf
  obtain ⟨_, hc, k⟩ := hg
  exact ⟨_, (hb.add hc).add (PolyN.const 1), fun E => (h E).add (k E)⟩

lemma mul (hf : PolyRat f) (hg : PolyRat g) : PolyRat fun E => f E * g E := by
  obtain ⟨_, hb, h⟩ := hf
  obtain ⟨_, hc, k⟩ := hg
  exact ⟨_, hb.add hc, fun E => (h E).mul (k E)⟩

lemma div (hf : PolyRat f) (hg : PolyRat g) : PolyRat fun E => f E / g E := by
  obtain ⟨_, hb, h⟩ := hf
  obtain ⟨_, hc, k⟩ := hg
  exact ⟨_, hb.add hc, fun E => (h E).div (k E)⟩

lemma pow (hf : PolyRat f) (k : ℕ) : PolyRat fun E => f E ^ k := by
  obtain ⟨_, hb, h⟩ := hf
  exact ⟨_, (PolyN.const k).mul hb, fun E => (h E).pow _⟩

lemma abs (hf : PolyRat f) : PolyRat fun E => |f E| := by
  obtain ⟨_, hb, h⟩ := hf
  exact ⟨_, hb, fun E => (h E).abs⟩

lemma min (hf : PolyRat f) (hg : PolyRat g) : PolyRat fun E => min (f E) (g E) := by
  obtain ⟨_, hb, h⟩ := hf
  obtain ⟨_, hc, k⟩ := hg
  exact ⟨_, hb.add hc, fun E =>
    ((h E).mono (Nat.le_add_right _ _)).min ((k E).mono (Nat.le_add_left _ _))⟩

end PolyRat

/-! ### Sizes of the input coefficients and dimensions -/

lemma poly_fullBits : PolyN fun E => fullBits (instF E) := by
  have ha : PolyN fun E => (zetaE E).num.natAbs :=
    PolyN.mono poly_zeta_den fun E => (zetaE_den_le E).2
  exact ((ha.add poly_zeta_den).add poly_nF).add (PolyN.const 16)

lemma poly_cardAddr (H : ℕ) : PolyN fun E => Fintype.card (Addr (instF E).n H) := by
  simp only [Addr, Fintype.card_fun, Fintype.card_fin]
  exact poly_nF.pow H

lemma card_homDim (A : FullInstance) (H : ℕ) :
    Fintype.card (Option (FVar A H ⊕ FVar A H)) ≤
      22 * sizeG (devLines H) A.n H (fullRows A).length + 1 := by
  rw [Fintype.card_option, Fintype.card_sum]
  have hv := card_LVar (n := A.n) (m := (fullRows A).length) (devLines H)
  unfold FVar
  omega

lemma poly_homDim (H : ℕ) :
    PolyN fun E => Fintype.card (Option (FVar (instF E) H ⊕ FVar (instF E) H)) :=
  PolyN.mono (((PolyN.const 22).mul (poly_sizeG H)).add (PolyN.const 1))
    (fun E => card_homDim (instF E) H)

lemma poly_cardAlph (H : ℕ) : PolyN fun E => Fintype.card (FinAlph (instF E) H) :=
  PolyN.mono (((PolyN.const 50).mul (poly_sizeG H)).add (PolyN.const 1))
    fun _ => card_finAlph _ _

lemma poly_projBits {n b : EndOfLine → ℕ} (hn : PolyN n) (hb : PolyN b) :
    PolyN fun E => projBits (n E) (b E) := by
  unfold projBits detBits gramBits
  polyN

lemma fixedCoef_bits (H : ℕ) : ∃ b, ∀ x ∈ fixedCoef (devLines H), RatBits b x := by
  have h : ∀ x ∈ fixedCoef (devLines H), ∃ b, RatBits b x :=
    fun x hx => RatBits.exists_of_mem (mem_ratS.mpr (fixedCoef_rat _ x hx))
  choose! k hk using h
  obtain ⟨b, hb⟩ := ((fixedCoef_finite (devLines H)).image k).bddAbove
  exact ⟨b, fun x hx => (hk x hx).mono (hb (Set.mem_image_of_mem k hx))⟩

/-- The row property used for coefficient collection, slack scaling and evaluation. -/
def RowsBits {V : Type*} (rs : List (SRow V)) (s b : ℕ) : Prop :=
  ∀ r ∈ rs, r.terms.length ≤ s ∧ RatBits b r.rhs ∧ ∀ t ∈ r.terms, RatBits b t.2

lemma finRows_bits (H : ℕ) :
    ∃ s b : EndOfLine → ℕ, PolyN s ∧ PolyN b ∧
      ∀ E, RowsBits (finRows (instF E) H) (s E) (b E) := by
  obtain ⟨k, hk⟩ := fixedCoef_bits H
  refine ⟨_, _, poly_rowCap H, (PolyN.const k).add poly_fullBits, fun E => ?_⟩
  apply finRows_forall (P := RatBits (k + fullBits (instF E)))
  · exact fun x hx => (hk x hx).mono (Nat.le_add_right _ _)
  · intro x hx
    obtain ⟨q, rfl, a, d, hd, ha, hd', rfl⟩ := fullCoef_small _ (instF_pos E) _ hx
    have hp := (Nat.lt_two_pow_self (n := fullBits (instF E))).le
    apply RatBits.mono (b := fullBits (instF E)) _ (Nat.le_add_left _ _)
    exact ⟨a, d, by exact_mod_cast hd.ne', ha.trans hp, by simpa using hd'.trans hp, by push_cast; rfl⟩

lemma polyRat_ζ : PolyRat fun E => ((instF E).ζ : ℝ) := by
  refine ⟨_, poly_fullBits, fun E => RatBits.of_rat _ ?_ ?_⟩ <;> unfold fullBits <;> omega

lemma polyRat_mBar (H : ℕ) : PolyRat fun E => mBar (instF E) H :=
  (PolyRat.nat (poly_cardAddr H)).mul (PolyRat.const (natCast_mem_ratS _))

lemma polyRat_scale (H : ℕ) : PolyRat fun E => finScale (instF E) H :=
  (PolyRat.const (one_mem _)).div (((PolyRat.const (ofNat_mem ratS 16)).mul
    (PolyRat.const (capB_rat H))).mul (polyRat_mBar H))

lemma polyRat_finK (H : ℕ) : PolyRat fun E => finK (instF E) H := by
  have h4 := ofNat_mem ratS 4
  have h12 := ofNat_mem ratS 12
  have hc : coordCap (devLines H) 0 ∈ ratS := by
    unfold coordCap
    rw [div_zero, add_zero]
    exact add_mem (add_mem (add_mem (ofNat_mem ratS 7)
      (add_mem ((devLines H).plus.cap_rat (neg_mem h4) h4)
        ((devLines H).minus.cap_rat (neg_mem h4) h4)))
      ((devLines H).quad.cap_rat (neg_mem h12) h12))
      ((devLines H).rest.cap_rat (dLow_rat H) (add_mem (natCast_mem_ratS _) (one_mem _)))
  have he (A : FullInstance) : finK A H = coordCap (devLines H) 0 + 7 / ((A.ζ : ℝ) / 4) := by
    unfold finK coordCap
    rw [div_zero]; ring
  simp only [he]
  exact (PolyRat.const hc).add ((PolyRat.const (ofNat_mem ratS 7)).div
    (polyRat_ζ.div (PolyRat.const h4)))

variable {V : Type*} {rs : List (SRow V)} {s b k : ℕ}

lemma RowsBits.weight (hr : RowsBits rs s b) {K : ℝ} (hk : RatBits k K) :
    RatBits (rs.length * (b + (k + s * (b + 1)) + 1 + 1)) (rowWeight rs K) := by
  unfold rowWeight
  apply RatBits.listSum
  intro r h
  obtain ⟨hl, hb, ht⟩ := hr r h
  exact hb.abs.add (hk.mul ((RatBits.listSum (f := fun t => |t.2|) (fun t h => (ht t h).abs)).mono
    (Nat.mul_le_mul_right _ hl)))

lemma polyRat_finγ (H : ℕ) : PolyRat fun E => finγ (instF E) H := by
  obtain ⟨_, _, ps, pb, hr⟩ := finRows_bits H
  obtain ⟨_, pk, hk⟩ := polyRat_finK H
  have hw : PolyRat fun E => rowWeight (finRows (instF E) H) (finK (instF E) H) := by
    exact ⟨_, (poly_finRows H).mul
      (((pb.add (pk.add (ps.mul (pb.add (PolyN.const 1))))).add (PolyN.const 1)).add (PolyN.const 1)),
      fun E => (hr E).weight (hk E)⟩
  exact (PolyRat.const (one_mem _)).div ((PolyRat.const (ofNat_mem ratS 4)).mul
    (hw.abs.add (PolyRat.const (one_mem _))))

/-! ### Evaluating the letter map on bounded rational vectors -/

lemma RowsBits.hom [Fintype V] (hr : RowsBits rs s b) (f : Option V → ℝ) (hf : f ∈ homRows rs)
    (i : Option V) : RatBits (b + s * (b + 1)) (f i) := by
  obtain ⟨r, hr', _, rfl⟩ := mem_homRows.mp hf
  obtain ⟨hl, hb, ht⟩ := hr r hr'
  cases i with
  | none => exact hb.neg.mono (Nat.le_add_right _ _)
  | some v =>
    change RatBits _ (coefV r.terms v)
    unfold coefV
    refine RatBits.mono (b := r.terms.length * (b + 1)) ?_
      ((Nat.mul_le_mul_right _ hl).trans (Nat.le_add_left _ _))
    apply RatBits.listSum
    intro t h
    split
    · exact ht t h
    · exact RatBits.zero _

lemma RowsBits.slack (hr : RowsBits rs s b) {z : V → ℝ} (hz : ∀ i, RatBits k (z i))
    (j : Ineq rs) : RatBits (b + s * (b + k + 1) + 1) (slackOf rs j z) := by
  obtain ⟨hl, hb, ht⟩ := hr _ (List.get_mem rs j.1)
  exact hb.sub ((RatBits.listSum (f := fun t => t.2 * z t.1)
    (fun t h => (ht t h).mul (hz _))).mono (Nat.mul_le_mul_right _ hl))

/-- Height budget for a sum of the sign, quadratic and remaining score terms. -/
def uBits (H k c : ℕ) : ℕ :=
  Fintype.card (Fin H) * (Fintype.card (Signs H) * (k + k + 1 + (c + k) + 1 + 1) + 1)
    + Fintype.card (Signs H) * (k + 1) + 1

variable {H : ℕ} {A : FullInstance}

lemma ULin_bits {n m c : ℕ} {x : LVar n H m → ℝ} (hx : ∀ i, RatBits k (x i))
    (hc : RatBits c (2 * cS)) (ι : Addr n H) (φ : Table H) :
    RatBits (uBits H k c) (ULin ι φ x) := by
  rw [ULin_apply]
  unfold Lift.U uBits
  refine RatBits.add (RatBits.univSum fun _ => RatBits.univSum fun _ => ?_)
    (RatBits.univSum fun _ => hx _)
  split_ifs
  · exact ((hx _).add (hx _)).sub (hc.mul (hx _))
  · exact RatBits.zero _

lemma finVis_bits {c a d : ℕ} (hc : RatBits c (2 * cS)) (ha : RatBits a (capB H))
    (hd : RatBits d (finScale A H)) {z : FVar A H ⊕ FVar A H → ℝ}
    (hz : ∀ i, RatBits k (z i)) (v : FinVis A H) :
    RatBits (d + Fintype.card (Table H) + k + (d + (a + uBits H k c + 1)))
      (finVisL A H v z + finVisC A H v) := by
  rcases v with ⟨p, _ | _, ι, φ⟩
  · rw [finVis_law]
    exact ((hd.mul (RatBits.nat _)).mul (hz _)).mono (Nat.le_add_right _ _)
  · rw [finVis_U]
    have hu := ULin_bits (x := z ∘ finSide p) (fun i => hz _) hc ι φ
    exact (hd.mul (ha.sub hu)).mono (Nat.le_add_left _ _)

/-- The last letter uses a sum over each of the visible and slack blocks. -/
def letterBits (n v w : ℕ) : ℕ := v + w + (0 + n * (v + 1) + 1 + n * (w + 1) + 1)

lemma finLetter_bits {v w : ℕ} {z : FVar A H ⊕ FVar A H → ℝ}
    (hv : ∀ i, RatBits v (finVisL A H i z + finVisC A H i))
    (hw : ∀ j, RatBits w (finγ A H * slackOf (finRows A H) j z))
    (i : FinAlph A H) :
    RatBits (letterBits (Fintype.card (FinAlph A H)) v w) ((finLetter A H).p z i) := by
  let n := Fintype.card (FinAlph A H)
  have hcard : n = Fintype.card (FinVis A H) + (Fintype.card (Ineq (finRows A H)) + 1) := by
    simp only [n, Fintype.card_sum, Fintype.card_unit]
  rcases i with i | j | u
  · exact (hv i).mono ((Nat.le_add_right v w).trans (Nat.le_add_right _ _))
  · rw [finLetter, mkLetter_slack]
    exact (hw j).mono ((Nat.le_add_left w v).trans (Nat.le_add_right _ _))
  · rw [finLetter, mkLetter_last]
    have hv' := (RatBits.univSum hv).mono
      (Nat.mul_le_mul_right _ (show Fintype.card (FinVis A H) ≤ n by omega))
    have hw' := (RatBits.univSum hw).mono
      (Nat.mul_le_mul_right _ (show Fintype.card (Ineq (finRows A H)) ≤ n by omega))
    exact (((RatBits.one 0).sub hv').sub hw').mono (Nat.le_add_left _ _)

lemma homP_bits {Λ : Type*} [Fintype Λ] {d : ℕ} (P : LetterMap rs Λ)
    (hp : ∀ z, (∀ i, RatBits k (z i)) → ∀ i, RatBits d (P.p z i))
    (y : Option V → ℝ) (hy : ∀ i, RatBits k (y i)) (i : Λ) :
    RatBits (d + d + 1 + (k + d) + 1) (homP P y i) := by
  have h0 := hp 0 (fun _ => RatBits.zero _) i
  have hlin : ∀ z, P.p.linear z = P.p z - P.p 0 := fun z => by
    rw [AffineMap.decomp' P.p]; rfl
  rw [homP_apply, hlin]
  exact ((hp (fun v => y (some v)) (fun v => hy _) i).sub h0).add ((hy none).mul h0)

/-- At every polynomial input height the affine letter map has polynomial output height. -/
theorem polyBits_finLetter (H : ℕ) {k : EndOfLine → ℕ} (pk : PolyN k) :
    ∃ d : EndOfLine → ℕ, PolyN d ∧ ∀ E z, (∀ i, RatBits (k E) (z i)) →
      ∀ i, RatBits (d E) ((finLetter (instF E) H).p z i) := by
  obtain ⟨s, b, ps, pb, hr⟩ := finRows_bits H
  obtain ⟨a, ha⟩ := RatBits.exists_of_mem (capB_rat H)
  obtain ⟨c, hc⟩ := RatBits.exists_of_mem (show 2 * cS ∈ ratS from
    mul_mem (ofNat_mem ratS 2) (ratS.div_mem (one_mem _) (ofNat_mem ratS 256)))
  obtain ⟨d, pd, hd⟩ := polyRat_scale H
  obtain ⟨g, pg, hg⟩ := polyRat_finγ H
  let v := fun E => d E + Fintype.card (Table H) + k E + (d E + (a + uBits H (k E) c + 1))
  let w := fun E => g E + (b E + s E * (b E + k E + 1) + 1)
  have pv : PolyN v := by unfold v uBits; polyN
  have pw : PolyN w := by unfold w; polyN
  have pn := poly_cardAlph H
  refine ⟨fun E => letterBits (Fintype.card (FinAlph (instF E) H)) (v E) (w E), ?_,
    fun E z hz => finLetter_bits (finVis_bits hc ha (hd E) hz)
      (fun j => (hg E).mul ((hr E).slack hz j))⟩
  unfold letterBits
  polyN

/-- Polynomial height of the actual one-letter projection on the equality slice. -/
theorem polyBits_finSlice (H : ℕ) :
    ∃ b : EndOfLine → ℕ, PolyN b ∧ ∀ E (i j : FinAlph (instF E) H),
      RatBits (b E) (projEntry (finLetter (instF E) H).sliceE i j) := by
  obtain ⟨s, b, ps, pb, hr⟩ := finRows_bits H
  have ph := pb.add (ps.mul (pb.add (PolyN.const 1)))
  have pk := (poly_projBits (poly_homDim H) ph).add (PolyN.const 1)
  obtain ⟨d, pd, hp⟩ := polyBits_finLetter H pk
  have pl := (((pd.add pd).add (PolyN.const 1)).add (pk.add pd)).add (PolyN.const 1)
  refine ⟨_, poly_projBits (poly_cardAlph H) pl, fun E => ?_⟩
  exact projP_slice_bits (finLetter (instF E) H)
    (satAll_eqSet (finStrict_mem (H := H) (instF_pos E))) le_rfl le_rfl
    (hr E).hom (homP_bits (finLetter (instF E) H) (hp E))

/-- Polynomial height of every entry of the concrete string forcing projector. -/
theorem polyBits_finΨ (H lam : ℕ) :
    ∃ b : EndOfLine → ℕ, PolyN b ∧ ∀ E (i j : FStr (instF E) H lam),
      RatBits (b E) (finΨ (instF E) H lam i j) := by
  obtain ⟨_, pb, hp⟩ := polyBits_finSlice H
  exact ⟨_, ((PolyN.const lam).mul pb).add (PolyN.const 1),
    fun E => projΨ_tensPow_bits (E := (finLetter (instF E) H).sliceE) (hp E)⟩

end Lemmata.SparseEquilibria.Exchange
