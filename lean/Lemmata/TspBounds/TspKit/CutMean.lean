module

public import Lemmata.TspBounds.TspKit.CutMask

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! For a row subset, transport its marked triple slots across the
random matching. The mask is uniform among bit vectors of this weight. -/
noncomputable section
namespace TspKit.Cut
open Finset TspCount FixedHost.Rank
open scoped BigOperators
variable {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype V] [DecidableEq V] {s d R t : ℕ}

omit [DecidableEq I] [DecidableEq J] in
lemma ones_map (e : J ≃ I) (x : Cube I) : ones (x ∘ e) = ones x := by
  rw [ones,ones,card_filter,card_filter]
  exact Equiv.sum_comp e (fun i => if x i then 1 else 0)

def rare (d : ℕ) (x : Mask J) : ℝ :=
  if ones (split x) ≤ d then 1 else 0

def laid (w : I ≃ V) (q : J × Bool ≃ V) (x : Cube I) : Mask J :=
  x ∘ w.symm ∘ q

lemma distribution [Nonempty (I ≃ V)] (q : J × Bool ≃ V) (x : Cube I) (hx : ones x = 3*s) (d : ℕ) :
    ((2*Fintype.card J).choose (3*s):ℝ) * (𝔼 w : I ≃ V, rare d (laid w q x)) =
    #(bad J s d) := by
  obtain ⟨e⟩ := ‹Nonempty (I ≃ V)›
  let y := laid e q x
  have he : ones y = 3*s := (ones_map (q.trans e.symm) x).trans hx
  have hg : (𝔼 w : I ≃ V, rare d (laid w q x)) =
      𝔼 π : Equiv.Perm (J × Bool), rare d (y ∘ π) := by
    let a := (Equiv.equivCongr (q.trans e.symm) q).symm.trans (Equiv.inv (Equiv.Perm (J × Bool)))
    exact Fintype.expect_equiv a _ _ (by
      intro w
      congr 1
      funext i
      change x (w.symm (q i)) = x (e.symm (q (q.symm (e (w.symm (q i))))))
      simp)
  have hc : mult y = ((2*Fintype.card J).choose (3*s):ℝ) := by
    rw [mult,he,Fintype.card_prod,Fintype.card_bool,mul_comm]
  rw [hg,← hc,shuffle_eq,he]
  simp [rare,bad,filter_filter]

lemma small_prob [Nonempty (I ≃ V)] (q : J × Bool ≃ V) (x : Cube I)
    (hx : ones x = 3*s) (hc : 2*Fintype.card J = 3*R) (hs : 2*s ≤ R)
    (hd : d ≤ Fintype.card J) (ht : 2*t ≤ s) :
    2^t * ((R.choose s:ℝ) * (𝔼 w : I ≃ V, rare d (laid w q x))) ≤
      (3*(s:ℝ)+1)*(d+1)*(↑((2*Fintype.card J).choose d):ℝ) := by
  let m := Fintype.card J
  have ha : 3*s ≤ Fintype.card J := by omega
  have hq : (0:ℝ) < (m.choose (3*s/2):ℝ) := by
    exact_mod_cast Nat.choose_pos (by unfold m; omega)
  apply le_of_mul_le_mul_left _ hq
  have he : (0:ℝ) ≤ 𝔼 w : I ≃ V, rare d (laid w q x) :=
    expect_nonneg fun _ _ => by unfold rare; split <;> norm_num
  have hh : (2:ℝ)^t * ((R.choose s:ℝ) * m.choose (3*s/2)) ≤ (2*m).choose (3*s) := by
    exact_mod_cast decay hc hs ht
  refine le_trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hh he)) ?_
  · ring
  rw [distribution q x hx d]
  have hb : #(bad J s d) ≤ m.choose (3*s/2) * ((3*s+1)*(d+1)*(2*m).choose d) := by
    refine le_trans (bad_card ha hd) ?_
    calc
      _ ≤ (3*s+1)*m.choose (3*s/2) * ((d+1)*(2*m).choose d) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring
  exact_mod_cast hb

end TspKit.Cut
