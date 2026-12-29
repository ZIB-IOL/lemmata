module

public import Lemmata.SparseEquilibria.MatchCode
public import Lemmata.SparseEquilibria.ColumnCode

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Computing a repaired marginal

Compute the interaction scale, the forcing matrix entries, and the two
polynomial-size sums in the decoder. Cancel the lower bound on the strict
law before computing its weight.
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

set_option synthInstance.maxSize 4000

variable {H lam : ℕ}

lemma strictWeight_eq {F : FullInstance} (hn : 0 < F.n) :
    strictWeight F H lam = 1 / (400 * finDbar F H) := by
  have hd := finDbar_pos (H := H) hn
  have hb := βStar_pos (H := H) hn
  unfold strictWeight finH finEps forceε finNu finE0
  field_simp
  ring

variable {I A : Type} [Coded A] {e : I → A} {E : I → FullInput}

theorem RealOn.ofNat (n : ℕ) : RealOn e (fun _ => (n : ℝ)) :=
  RealOn.nat (POn.const n)

theorem RealOn.mBarCode (H : ℕ) (he : POn e (fun i => (E i).encode)) :
    RealOn e (fun i => mBar (fullA (E i)) H) := by
  have h := RealOn.nat (he.comp ((Poly.length.comp (enumAddr H).poly)))
  refine (h.mul (RealOn.ofNat (Fintype.card (Table H)))).congr fun i => ?_
  have hspec := order_spec (ordAddr H (fullπ (E i))) ((enumAddr H).nodup (E i))
      ((enumAddr H).mem (E i))
  simp only [Function.comp_apply, ← hspec.card, mBar]

theorem RealOn.scaleBase (H : ℕ) : RealOn e (fun _ => 16 * capB H) := by
  have hb : RealOn e (fun _ => capB H) := RealOn.ofNat _
  exact ((RealOn.const 16).mul hb).congr (by norm_num)

theorem RealOn.scaleCode (H : ℕ) (he : POn e (fun i => (E i).encode)) :
    RealOn e (fun i => finScale (fullA (E i)) H) :=
  RealOn.one.div ((RealOn.scaleBase H).mul (RealOn.mBarCode H he))

theorem RealOn.dbarCode (H : ℕ) (he : POn e (fun i => (E i).encode)) :
    RealOn e (fun i => finDbar (fullA (E i)) H) :=
  (RealOn.mBarCode H he).mul ((RealOn.scaleBase H).pow 2)

theorem RealOn.weightCode (H lam : ℕ) (he : POn e (fun i => (E i).encode)) :
    RealOn e (fun i => strictWeight (fullA (E i)) H lam) :=
  (RealOn.one.div ((RealOn.const 400).mul (RealOn.dbarCode H he))).congr
    (fun i => by rw [strictWeight_eq (fullPos _)]; norm_num)

variable {ys : I → List QEnt} {q : ∀ i, SparseVI.Actions (finN (fullA (E i)) H lam)}
  {s t : ∀ i, FStr (fullA (E i)) H lam}

theorem RealOn.marginal (he : POn e (fun i => (E i).encode))
    (hy : POn e ys) (hv : ∀ i, SparseVI.VectorOK (ys i) (q i))
    (hs : POn e (fun i => actionCode H lam (E i) (s i))) :
    RealOn e (fun i => (q i ∘ actionIndex H lam (E i)) (s i)) :=
  RealOn.vector (k := fun i => actionIndex H lam (E i) (s i)) hy hv
    (((he.pair hs).comp (poly_actionPos H lam)).congr fun i => actionPos_eq H lam (E i) (s i))

lemma DataSpec.force {F : FullInput} {d : LetterData} (hd : DataSpec H lam F d)
    (a b : FStr (fullA F) H lam) :
    Represents (runForce H lam ((F.encode, d.1, d.2.1, d.2.2.1),
      actionCode H lam F a, actionCode H lam F b)) (finΨ (fullA F) H lam a b) := by
  obtain ⟨L, B, hx, hy, ht⟩ := hd.1
  obtain ⟨hp, he⟩ := runForce_ok H lam F hx hy ht a b
  refine ⟨hp, (div_eq_iff ?_).mpr (he.trans (mul_comm _ _))⟩
  exact_mod_cast hp.ne'

variable {data : List Bool → LetterData}

theorem RealOn.forceEntry (hd : Poly data)
    (hd' : ∀ E : FullInput, DataSpec H lam E (data E.encode))
    (he : POn e (fun i => (E i).encode))
    (hs : POn e (fun i => actionCode H lam (E i) (s i)))
    (ht : POn e (fun i => actionCode H lam (E i) (t i))) :
    RealOn e (fun i => finΨ (fullA (E i)) H lam (s i) (t i)) := by
  have g := he.comp hd
  have v := he.pair (g.fst.pair (g.snd.fst.pair g.snd.snd.fst))
  exact ((v.pair (hs.pair ht)).comp (poly_runForce H lam)).rep
    (fun i => (hd' (E i)).force _ _)

theorem RealOn.projected (hd : Poly data)
    (hd' : ∀ E : FullInput, DataSpec H lam E (data E.encode))
    (he : POn e (fun i => (E i).encode))
    (hy : POn e ys) (hv : ∀ i, SparseVI.VectorOK (ys i) (q i))
    (hs : POn e (fun i => actionCode H lam (E i) (s i))) :
    RealOn e (fun i => projectedCol (q i ∘ actionIndex H lam (E i)) (s i)) := by
  let c := fun i => actionCode H lam (E i)
  apply (RealOn.marginal he hy hv hs).sub
  refine RealOn.enumSum (c := c) (z := fun i t =>
    finΨ (fullA (E i)) H lam (s i) t * (q i ∘ actionIndex H lam (E i)) t)
    (he.comp (enumAction H lam).poly) (fun i => actionSpec H lam (E i)) ?_
  have hf := RealOn.forceEntry hd hd' (I := Σ i, FStr (fullA (E i)) H lam) (e := inputWith e c)
    (H := H) (lam := lam) (E := fun p => E p.1)
    (s := fun p => s p.1) (t := fun p => p.2) (POn.base c he) (POn.base c hs) (POn.arg e c)
  exact hf.mul (RealOn.marginal (I := Σ i, FStr (fullA (E i)) H lam) (e := inputWith e c)
    (H := H) (lam := lam) (E := fun p => E p.1) (s := fun p => p.2)
    (q := fun p => q p.1) (POn.base c he) (POn.base c hy) (fun p => hv p.1) (POn.arg e c))

variable {u : ∀ i, Addr (fullA (E i)).n H}

theorem RealOn.empirical (hs : POn e (fun i => actionCode H lam (E i) (s i)))
    (hu : POn e (fun i => rk (ordAddr H (fullπ (E i)) (u i)))) (φ : Table H) :
    RealOn e (fun i => emp (s i) (.inl (true, false, u i, φ))) := by
  have ha := ((hu.pair (POn.const (rk φ))).comp poly_pc).comp (poly_visCode true false)
  have hc := (hs.pair ha).comp (poly_occurrences lam Poly.fst Poly.snd)
  exact (hc.word.div (RealOn.ofNat lam)).congr fun i =>
    occurrences_emp (letterSpec H (E i)).inj (s i) (.inl (true, false, u i, φ))

theorem RealOn.repaired (hd : Poly data)
    (hd' : ∀ E : FullInput, DataSpec H lam E (data E.encode))
    (he : POn e (fun i => (E i).encode))
    (hy : POn e ys) (hv : ∀ i, SparseVI.VectorOK (ys i) (q i))
    (hu : POn e (fun i => rk (ordAddr H (fullπ (E i)) (u i)))) (φ : Table H) :
    RealOn e (fun i => directMean (q i ∘ actionIndex H lam (E i)) (u i) φ) := by
  let c := fun i => actionCode H lam (E i)
  have ht := RealOn.projected (I := Σ i, FStr (fullA (E i)) H lam) (e := inputWith e c)
    (H := H) (lam := lam) (E := fun p => E p.1) (s := fun p => p.2)
    (q := fun p => q p.1) hd hd' (POn.base c he) (POn.base c hy) (fun p => hv p.1) (POn.arg e c)
  have hm := RealOn.empirical (I := Σ i, FStr (fullA (E i)) H lam) (e := inputWith e c)
    (H := H) (lam := lam) (E := fun p => E p.1) (s := fun p => p.2)
    (u := fun p => u p.1) (POn.arg e c) (POn.base c hu) φ
  have hl := he.comp (enumAction H lam).poly
  have hn := fun i => actionSpec H lam (E i)
  have hs := RealOn.enumSum (c := c) (z := fun i t =>
    projectedCol (q i ∘ actionIndex H lam (E i)) t) hl hn ht
  have hp := RealOn.enumSum (c := c) (z := fun i t =>
    projectedCol (q i ∘ actionIndex H lam (E i)) t * emp t (.inl (true, false, u i, φ)))
    hl hn (ht.mul hm)
  have hw := RealOn.weightCode H lam he
  have hb := (RealOn.scaleCode H he).mul (RealOn.ofNat (Fintype.card (Table H)))
  exact ((hs.add hw).inv.mul (hp.add (hw.mul (hb.mul (RealOn.strictLaw he hu φ))))).div hb

end Lemmata.SparseEquilibria.Exchange
