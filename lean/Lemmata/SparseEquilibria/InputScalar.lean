module

public import Lemmata.SparseEquilibria.MeanCode

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Input coefficients and forcing parameters on codes

Read the signed support rows in compiler order and sum their absolute
coefficients. The only lift-dependent input needed for the scalar part of
the game is the row weight.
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

attribute [local irreducible] inputCode

variable {I A : Type} [Coded A] {e : I → A} {E : I → FullInput}
  {j : ∀ i, Fin (fullRows (fullA (E i))).length} {k : ∀ i, Fin (fullA (E i)).n}

theorem RealOn.fixed {x : ℝ} (hx : x ∈ ratS) : RealOn e (fun _ => x) := by
  obtain ⟨q, rfl⟩ := mem_ratS.mp hx
  exact RealOn.const q

theorem RealOn.minVal {x y : I → ℝ} (hx : RealOn e x) (hy : RealOn e y) :
    RealOn e (fun i => min (x i) (y i)) := by
  have ht : RealOn e (fun _ => 2) := (RealOn.const 2).congr (by norm_num)
  exact (((hx.add hy).sub (hx.sub hy).abs).div ht).congr fun i => by
    rcases le_total (x i) (y i) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

theorem POn.inputRow (he : POn e (fun i => (E i).encode))
    (hj : POn e (fun i => (rowOrder (E i) (j i)).val)) :
    POn e (fun i => orderedRow (E i) (j i)) :=
  ((he.comp poly_binaryRows).atD hj (false,false,[])).congr fun i =>
    by rw [inputRows_at]; rfl

theorem RealOn.boolChoice {b : I → Bool} {x y : I → ℝ} (hb : POn e b)
    (hx : RealOn e x) (hy : RealOn e y) : RealOn e (fun i => if b i then x i else y i) :=
  RealOn.pick (hb.test (POn.const true)) hx hy

theorem RealOn.alphaCode (he : POn e (fun i => (E i).encode))
    (hj : POn e (fun i => (rowOrder (E i) (j i)).val))
    (hk : POn e (fun i => (fullπ (E i) (k i)).val)) :
    RealOn e (fun i => (fullR (fullA (E i))).α (j i) (k i)) := by
  have h := POn.inputRow he hj
  have hm := (hk.pair h.snd.snd).comp (memFn Poly.fst Poly.snd)
  exact (RealOn.pick hm (RealOn.boolChoice h.snd.fst RealOn.one.neg RealOn.one)
    RealOn.zero).congr fun i => orderedRow_alpha _ _ _

theorem RealOn.zeta (he : POn e (fun i => (E i).encode)) :
    RealOn e (fun i => ((fullA (E i)).ζ : ℝ)) :=
  (POn.binCast (he.comp poly_inputCode).snd.snd.fst).congr fun i =>
    congrArg Rat.cast (E i).agree.ζ

theorem RealOn.betaCode (he : POn e (fun i => (E i).encode))
    (hj : POn e (fun i => (rowOrder (E i) (j i)).val)) :
    RealOn e (fun i => (fullR (fullA (E i))).β (j i)) := by
  have h := POn.inputRow he hj
  have hz := RealOn.zeta he
  exact (RealOn.boolChoice h.fst
    (RealOn.boolChoice h.snd.fst (hz.sub RealOn.one) (RealOn.one.add hz))
    (RealOn.boolChoice h.snd.fst RealOn.zero RealOn.one)).congr fun i => orderedRow_beta _ _

def rowCode (F : FullInput) (j : Fin (fullRows (fullA F)).length) := rk (rowOrder F j)

theorem RealOn.alphaSum (he : POn e (fun i => (E i).encode))
    (hj : POn e (fun i => (rowOrder (E i) (j i)).val)) :
    RealOn e (fun i => ∑ k, |(fullR (fullA (E i))).α (j i) k|) := by
  let c := fun i => coordCode (E i)
  refine RealOn.enumSum (c := c) (z := fun i k => |(fullR (fullA (E i))).α (j i) k|)
    (he.comp enumCoord.poly) (fun i => order_spec (fullπ (E i))
      (enumCoord.nodup _) (enumCoord.mem _)) ?_
  exact (RealOn.alphaCode (I := Σ i, Fin (fullA (E i)).n) (e := inputWith e c)
    (E := fun p => E p.1) (j := fun p => j p.1) (k := fun p => p.2)
    (POn.base c he) (POn.base c hj) (POn.num (POn.arg e c))).abs

theorem RealOn.massCode (he : POn e (fun i => (E i).encode)) :
    RealOn e (fun i => (fullR (fullA (E i))).mass) := by
  let c := fun i => rowCode (E i)
  have hj : POn (inputWith e c) (fun p => (rowOrder (E p.1) p.2).val) :=
    POn.num (POn.arg e c)
  have hc : ∀ i, Number.Spec (c i) [] (enumConstraint.f (E i).encode) :=
    fun i => order_spec (rowOrder (E i)) (enumConstraint.nodup _) (enumConstraint.mem _)
  have hl := he.comp enumConstraint.poly
  have ha := RealOn.alphaSum (I := Σ i, Fin (fullRows (fullA (E i))).length)
    (e := inputWith e c) (E := fun p => E p.1) (j := fun p => p.2) (POn.base c he) hj
  have hb := RealOn.betaCode (I := Σ i, Fin (fullRows (fullA (E i))).length)
    (e := inputWith e c) (E := fun p => E p.1) (j := fun p => p.2) (POn.base c he) hj
  exact (RealOn.enumSum (z := fun i j => ∑ k, |(fullR (fullA (E i))).α j k|) hl hc ha).add
    (RealOn.enumSum (z := fun i j => |(fullR (fullA (E i))).β j|) hl hc hb.abs)

theorem RealOn.deltaCode (H : ℕ) (he : POn e (fun i => (E i).encode)) :
    RealOn e (fun i => finδ (fullA (E i)) H) := by
  have h4 : RealOn e (fun _ => 4) := (RealOn.const 4).congr (by norm_num)
  have h2 : RealOn e (fun _ => 2) := (RealOn.const 2).congr (by norm_num)
  have hr := RealOn.one.div (h2.mul ((RealOn.massCode he).add RealOn.one))
  exact ((RealOn.one.div h4).pow H).mul
    (RealOn.minVal (RealOn.minVal ((RealOn.zeta he).div h4) hr) (RealOn.fixed (dLow_rat H)))

theorem RealOn.capCode (H : ℕ) (he : POn e (fun i => (E i).encode)) :
    RealOn e (fun i => finK (fullA (E i)) H) := by
  have h4 := ofNat_mem ratS 4
  have h12 := ofNat_mem ratS 12
  have h7 : RealOn e (fun _ => 7) := RealOn.fixed (ofNat_mem ratS 7)
  have hz := (RealOn.zeta he).div (RealOn.fixed h4)
  have hs := (h7.add (h7.div hz)).add (RealOn.fixed
    (add_mem ((devLines H).plus.cap_rat (neg_mem h4) h4)
      ((devLines H).minus.cap_rat (neg_mem h4) h4)))
  exact (hs.add (RealOn.fixed ((devLines H).quad.cap_rat (neg_mem h12) h12))).add
    (RealOn.fixed ((devLines H).rest.cap_rat (dLow_rat H) (add_mem (natCast_mem_ratS _) (one_mem _))))

theorem RealOn.gammaCode {H : ℕ}
    (hw : RealOn e (fun i => rowWeight (finRows (fullA (E i)) H) (finK (fullA (E i)) H))) :
    RealOn e (fun i => finγ (fullA (E i)) H) :=
  RealOn.one.div ((RealOn.fixed (ofNat_mem ratS 4)).mul (hw.abs.add RealOn.one))

theorem RealOn.scalePay {H : ℕ} (lam : ℕ) (he : POn e (fun i => (E i).encode))
    (hg : RealOn e (fun i => finγ (fullA (E i)) H)) :
    RealOn e (fun i => finEps (fullA (E i)) H lam * finDbar (fullA (E i)) H) := by
  have ht := RealOn.deltaCode H he
  have hb : RealOn e (fun i => βStar (fullA (E i)) H) :=
    RealOn.minVal (RealOn.minVal ((RealOn.scaleCode H he).mul (RealOn.minVal ht RealOn.one)) (hg.mul ht))
      (RealOn.fixed (ratS.div_mem (ofNat_mem ratS 3) (ofNat_mem ratS 8)))
  have hd := RealOn.dbarCode H he
  have hn := RealOn.one.div ((RealOn.fixed (ofNat_mem ratS 100)).mul hd)
  have h0 := RealOn.one.div (RealOn.fixed (e := e) (ofNat_mem ratS 16))
  exact ((hn.mul ((hb.pow lam).pow 2)).div
    ((RealOn.fixed (ofNat_mem ratS 8)).mul (hd.add h0))).mul hd

end Lemmata.SparseEquilibria.Exchange
