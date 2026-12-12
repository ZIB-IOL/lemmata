module

public import Lemmata.PerfectComm.Weighted.Localize

/-! One-move estimates. We halve weights only above a relative cutoff so
that the recorded sets also have small unweighted degree. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Weighted
open Finset Classical
variable {α : Type} {G : SimpleGraph α} {P : Promise α} {l : Logbook α}
  {V A B : Finset α} {k C e j i : ℕ} {c r m : ℝ}

lemma mass_card (l : Logbook α) (V : Finset α) : mass (weight l) V ≤ V.card := by
  have h := sum_le_sum (s:=V) (fun x _ => weight_le l x)
  simpa only [mass,sum_const,nsmul_eq_mul,mul_one] using h

lemma subset_card (av : A ⊆ V) (h : (V.card : ℝ) ≤ m) : (A.card : ℝ) ≤ m :=
  (Nat.cast_le.mpr (card_le_card av)).trans h

lemma record_move (p : Rates c r k C e) (pm : 0 < m) (vm : (V.card : ℝ) ≤ m)
    (pw : 0 < mass (weight l) V) (bound : Bounded G (allowance c r m) l)
    {b : Bool} (spot : Spot (color G b) (weight l) V
      (c*mass (weight l) V) (mass (weight l) V / r)) :
    ∃ D : Finset α, Bounded G (allowance c r m) ((b,D)::l) ∧
      mass (weight ((b,D)::l)) V ≤ mass (weight l) V * shrink c := by
  obtain ⟨U,uv,um,lo⟩ := spot
  let W := mass (weight l) V
  have pc := p.pc
  have pr := p.pr
  have wp : 0 < W := pw
  let z := c*W/(2*m)
  have zp : 0 < z := by unfold z; positivity
  let D := U.filter fun x => z ≤ weight l x
  have du : D ⊆ U := filter_subset ..
  have dv := du.trans uv
  have dm : c*W/2 ≤ mass (weight l) D := by
    have sub : (U \ D).card ≤ V.card := card_le_card (sdiff_subset.trans uv)
    have cm : ((U \ D).card : ℝ) ≤ m := (Nat.cast_le.mpr sub).trans vm
    have excess : mass (weight l) (U \ D) ≤ c*W/2 := by
      have low (x) (hx : x ∈ U \ D) : weight l x ≤ z := by
        obtain ⟨xu,xd⟩ := mem_sdiff.mp hx
        exact (lt_of_not_ge (fun h => xd (mem_filter.mpr ⟨xu,h⟩))).le
      have est := sum_le_sum low
      rw [sum_const,nsmul_eq_mul] at est
      apply (est.trans (mul_le_mul_of_nonneg_right cm zp.le)).trans_eq
      unfold z
      field_simp
    change c*W ≤ _ at um
    linarith only [um,excess,(weight_nn l).diff U D]
  refine ⟨D,bound.add ?_,?_⟩
  · intro x hx
    let H := nbr (color G b) D x
    have low (y) (hy : y ∈ H) : z ≤ weight l y := (mem_filter.mp (mem_nbr.mp hy).1).2
    have est := sum_le_sum low
    rw [sum_const,nsmul_eq_mul] at est
    have cap : mass (weight l) H ≤ W/r :=
      ((weight_nn l).dmono _ du x).trans (lo x (du hx))
    change (H.card : ℝ) ≤ allowance c r m
    apply le_of_mul_le_mul_right _ zp
    apply (est.trans cap).trans_eq
    unfold z allowance
    field_simp
  · rw [mass_add l b dv,shrink]
    unfold W at dm
    linarith only [dm]

lemma big_move (av : A ⊆ V) (large : c*mass (weight l) V ≤ mass (weight l) A) :
    mass (weight l) (V \ A) ≤ mass (weight l) V * shrink c := by
  have eq : mass (weight l) (V \ A) + mass (weight l) A = mass (weight l) V :=
    sum_sdiff av
  unfold shrink
  linarith only [eq,large,(weight_nn l).pos A]

lemma small_move (p : Rates c r k C e) (pm : 0 ≤ m) (bv : B ⊆ V)
    (large : target k m < mass (weight l) V)
    (paid : mass (weight l) V * 2^e ≤ ((i+1:ℕ):ℝ)*m)
    (sideB : c*mass (weight l) V / r^5 ≤ mass (weight l) B) :
    mass (weight l) (V \ B) * 2^e ≤ (i:ℝ)*m := by
  have eq : mass (weight l) (V \ B) + mass (weight l) B = mass (weight l) V :=
    sum_sdiff bv
  have enough := (p.position pm large).trans
    (mul_le_mul_of_nonneg_right sideB (by positivity))
  push_cast at paid
  linarith only [paid,enough,congrArg (fun x : ℝ => x*2^e) eq]

end Lemmata.PerfectComm.Weighted
