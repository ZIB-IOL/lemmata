module

public import Lemmata.PerfectComm.Iterated.Attenuate
public import Lemmata.PerfectComm.Weighted.Rates

/-! Base reduction with arbitrary initial weights. When a sparse set is
recorded, discard points too light relative to their initial weights.
This makes the degree bound valid for the initial weights as well. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Iterated
open Finset Classical Weighted
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ} {l : Logbook α}
  {V A B : Finset α} {k C e i : ℕ} {c r m : ℝ}

lemma record_base (p : Rates c r k C e) (nn : NN w) (pm : 0 < m)
    (vm : Weighted.mass w V ≤ m) (pw : 0 < Weighted.mass (damp w 1 l) V)
    (bound : Logged G w (allowance c r m) l) {b : Bool}
    (spot : Spot (color G b) (damp w 1 l) V
      (c*Weighted.mass (damp w 1 l) V) (Weighted.mass (damp w 1 l) V / r)) :
    ∃ D : Finset α, Logged G w (allowance c r m) ((b,D)::l) ∧
      Weighted.mass (damp w 1 ((b,D)::l)) V ≤ Weighted.mass (damp w 1 l) V * shrink c := by
  obtain ⟨U,uv,um,lo⟩ := spot
  let W := Weighted.mass (damp w 1 l) V
  have pc := p.pc
  have pr := p.pr
  have wp : 0 < W := pw
  let z := c*W/(2*m)
  have zp : 0 < z := by unfold z; positivity
  let D := U.filter fun x => w x*z ≤ damp w 1 l x
  have du : D ⊆ U := filter_subset ..
  have dv := du.trans uv
  have dm : c*W/2 ≤ Weighted.mass (damp w 1 l) D := by
    have cm : Weighted.mass w (U \ D) ≤ m := (nn.mono (sdiff_subset.trans uv)).trans vm
    have excess : Weighted.mass (damp w 1 l) (U \ D) ≤ c*W/2 := by
      have low (x) (hx : x ∈ U \ D) : damp w 1 l x ≤ w x*z := by
        obtain ⟨xu,xd⟩ := mem_sdiff.mp hx
        exact (lt_of_not_ge (fun h => xd (mem_filter.mpr ⟨xu,h⟩))).le
      have est := sum_le_sum low
      rw [← sum_mul] at est
      apply (est.trans (mul_le_mul_of_nonneg_right cm zp.le)).trans_eq
      unfold z
      field_simp
    change c*W ≤ _ at um
    linarith only [um,excess,(damp_nn nn 1 l).diff U D]
  refine ⟨D,bound.cons ?_,?_⟩
  · intro x hx
    let H := nbr (color G b) D x
    have low (y) (hy : y ∈ H) : w y*z ≤ damp w 1 l y := (mem_filter.mp (mem_nbr.mp hy).1).2
    have est := sum_le_sum low
    rw [← sum_mul] at est
    have cap : Weighted.mass (damp w 1 l) H ≤ W/r :=
      ((damp_nn nn 1 l).dmono _ du x).trans (lo x (du hx))
    change Weighted.mass w H ≤ allowance c r m
    apply le_of_mul_le_mul_right _ zp
    apply (est.trans cap).trans_eq
    unfold z allowance
    field_simp
  · rw [damp_half w l b dv,shrink]
    unfold W at dm
    linarith only [dm]

lemma large_delete (nn : NN w) (av : A ⊆ V) (large : c*Weighted.mass w V ≤ Weighted.mass w A) :
    Weighted.mass w (V \ A) ≤ Weighted.mass w V * shrink c := by
  have eq : Weighted.mass w (V \ A) + Weighted.mass w A = Weighted.mass w V :=
    sum_sdiff av
  unfold shrink
  linarith only [eq,large,nn.pos A]

lemma small_delete (p : Rates c r k C e) (pm : 0 ≤ m) (bv : B ⊆ V)
    (large : target k m < Weighted.mass w V)
    (paid : Weighted.mass w V * 2^e ≤ ((i+1:ℕ):ℝ)*m)
    (sideB : c*Weighted.mass w V / r^5 ≤ Weighted.mass w B) :
    Weighted.mass w (V \ B) * 2^e ≤ (i:ℝ)*m := by
  have eq : Weighted.mass w (V \ B) + Weighted.mass w B = Weighted.mass w V :=
    sum_sdiff bv
  have enough := (p.position pm large).trans
    (mul_le_mul_of_nonneg_right sideB (by positivity))
  push_cast at paid
  linarith only [paid,enough,congrArg (fun x : ℝ => x*2^e) eq]

end Lemmata.PerfectComm.Iterated
