module

public import Lemmata.TspBounds.TspKit.Ten.Small
public import Lemmata.TspBounds.TspKit.Ten.Mark

@[expose] public section

namespace Lemmata.TspBounds

/-! Interpretation of the small integer certificate as additive features. -/
noncomputable section
namespace Prism.Tensor.Pack.Ten
open TspKit FiniteCheck Finset Conditional
open scoped BigOperators
set_option maxHeartbeats 2200000
abbrev K := Fin 5
abbrev L := Fin 2
abbrev Phase := Fin 4

def channel (k : K) (l : L) := fuse 2 k.val l.val
def feature (g : ℕ → ℤ) : Feature A C :=
  ⟨fun i => (g i.val : ℝ), fun j => (g (nextC j.val) : ℝ)⟩
def model (c : ℕ) : Model A C (Fin 5) (Fin 6) where
  f := feature (affAt c)
  pos r := feature (fun i => posAt i r.val)
  neg r := feature (fun i => negAt c i r.val)
def touch (d : Phase) (c : ℕ) (r : Fin 6) := (tipAt d.val c r.val : ℝ)
def bill (d : Phase) (z : Z) := (billAt d.val z.1.val z.2.val : ℝ)

lemma sumZ_eq (n : ℕ) (f : ℕ → ℤ) :
    (sumZ n f : ℝ) = ∑ i : Fin n, (f i.val : ℝ) := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih =>
    rw [sumZ,Int.cast_add,ih,Fin.sum_univ_castSucc]
    rfl

lemma tile_value {c i j g} (h : tileTest c i j g = true) :
    (block c i j : ℝ) = 288230376151711744 + (g:ℝ) +
    (∑ r : Fin 5, (posAt i r.val : ℝ) * posAt j r.val) -
    (∑ r : Fin 6, (negAt c i r.val : ℝ) * negAt c j r.val) := by
  have he := of_decide_eq_true h
  have hh := congrArg (Int.cast (R := ℝ)) he
  simpa only [value,Int.cast_natCast,Int.cast_add,Int.cast_sub,Int.cast_ofNat,sumZ_eq,
    Int.cast_mul] using hh

lemma entry_eq (k : K) (l : L) (a b : A) (u v : C) :
    (entry k.val l.val a.val b.val u.val v.val : ℝ) =
      1152921504606846976 + (model (channel k l)).coeff (a,u) (b,v) := by
  have h : checkTiles (channel k l) = true := atFin (atFin entries_ok k) l
  rw [checkTiles,Bool.and_eq_true] at h
  have ha := (Bool.and_eq_true _ _).mp (atFin h.1 a)
  have hu := (Bool.and_eq_true _ _).mp (atFin h.2 u)
  have hab := tile_value (atFin ha.1 b)
  have hav := tile_value (atFin ha.2 v)
  have hub := tile_value (atFin hu.1 b)
  have huv := tile_value (atFin hu.2 v)
  simp only [entry,Nat.add_eq,Nat.cast_add,channel] at hab hav hub huv ⊢
  rw [hab,hav,hub,huv]
  simp only [Model.coeff,model,feature,Feature.val,add_mul,mul_add,sum_add_distrib,Int.cast_zero]
  ring

lemma price_le (d : Phase) (k : K) (l : L) (z : Z) :
    (model (channel k l)).tangent (touch d (channel k l)) z ≤ 262144 * bill d z := by
  have h : billTest d.val (channel k l) z.1.val z.2.val = true :=
    atFin (atFin (atFin (atFin (atFin prices_ok d) k) l) z.1) z.2
  have hh := (Int.cast_le (R := ℝ)).mpr (of_decide_eq_true h)
  simpa only [slopeValue,Int.cast_add,Int.cast_neg,Int.cast_mul,Int.cast_ofNat,sumZ_eq,
    Model.tangent,feature,Feature.val,model,touch,sq,bill] using hh

theorem entry_bound (d : Phase) (k : K) (l : L) (p : LawZ) :
    four p (fun z w => (entry k.val l.val z.1.val w.1.val z.2.val w.2.val : ℝ)) ≤
      1152921504606846976 + 262144 * p.integrate (bill d) := by
  simp only [entry_eq,four_add]
  have h := (majorize p (model (channel k l)) (touch d (channel k l))).trans
    (p.integrate_le (price_le d k l))
  rw [Law.integrate_mul] at h
  have he : four p (fun _ _ => 1152921504606846976) = 1152921504606846976 := by
    simp only [four,Law.const_integrate]
  rw [he]
  exact add_le_add le_rfl h

end Prism.Tensor.Pack.Ten
