module

public import Lemmata.SpanningTreeXcLowerBound.Cap.TwoGround

@[expose] public section
/-! Likelihood of two observed grounds when the ordered spine varies.  All five-state
coordinates, including the three ignored ones, are integrated in the fiber. -/
namespace Lemmata.SpanningTreeXcLowerBound.Cap
open Lemmata.SpanningTreeXcLowerBound
open scoped Classical
noncomputable section

abbrev GX := Bool × Bool
def gx (l : Fin 5) : GX := (obsG l, obsX l)

def pinned {n : ℕ} (s : Spine n) (i : Fin n) : GX := (decide (i ≠ s.a), true)
def view {n : ℕ} (s : Spine n) (i : Fin n) (l : Fin 5) : GX := if i ∈ tags s then pinned s i else gx l
def fits {n : ℕ} (s : Spine n) (o : Fin n → GX) := ∀ i ∈ tags s, o i = pinned s i

theorem weight_sum (p : ℝ) : ∑ l : Fin 5, weight p l = 1 := by
  simp [weight, mixed, Fin.sum_univ_succ]; ring

theorem gx_atom (p : ℝ) (o : GX) : (∑ l : Fin 5, if gx l = o then weight p l else 0) = obsMass p o.1 o.2 := by
  rcases o with ⟨g,x⟩; cases g <;> cases x <;> norm_num [Fin.sum_univ_succ,gx,obsG,obsX,weight,obsMass,overlap]

def viewMass {n : ℕ} (p : ℝ) (s : Spine n) (o : Fin n → GX) :=
  ∑ z : Fin n → Fin 5, if ∀ i, view s i (z i) = o i then ∏ i, weight p (z i) else 0

/-- The probability of the two grounds given an admissible spine. -/
theorem viewMass_eq {n : ℕ} (p : ℝ) (s : Spine n) (o : Fin n → GX) (h : fits s o) :
    viewMass p s o = ∏ i ∈ (tags s)ᶜ, obsMass p (o i).1 (o i).2 := by
  classical
  have H := cylinder (fun _ : Fin n => weight p) (fun i l => view s i l = o i)
  unfold viewMass
  calc
    _ = ∏ i, ∑ l : Fin 5, if view s i l = o i then weight p l else 0 := by
      convert H using 1
      · apply Finset.sum_congr (Finset.ext fun i => by simp); intro z _; split_ifs <;> rfl
      · apply Finset.prod_congr rfl; intro i _; apply Finset.sum_congr rfl; intro l _; split_ifs <;> rfl
    _ = ∏ i, if i ∈ (tags s)ᶜ then obsMass p (o i).1 (o i).2 else 1 := by
      apply Finset.prod_congr rfl; intro i _; by_cases ht : i ∈ tags s
      · simp [view,ht,h i ht,weight_sum]
      · simpa [view,ht] using gx_atom p (o i)
    _ = _ := Fintype.prod_ite_mem ..

theorem viewMass_invalid {n : ℕ} (p : ℝ) (s : Spine n) (o : Fin n → GX) (h : ¬ fits s o) :
    viewMass p s o = 0 := by
  have bad (z : Fin n → Fin 5) : ¬ ∀ i, view s i (z i) = o i := by
    intro H; apply h; intro i hi; simpa [view,hi] using (H i).symm
  simp [viewMass,bad]

def pinMass (p : ℝ) := obsMass p false true * (obsMass p true true)^2

theorem pinMass_pos {p : ℝ} (hp : 0 < p) (hb : p ≤ 1/16) : 0 < pinMass p := by
  have h := (theta_spec hp hb).2.1; have h' := overlap_pos hp hb
  have h₁ : 0 < 1-p := by linarith
  simp only [pinMass,obsMass, Bool.false_eq_true, ite_false, ite_true]; positivity

/-- Scaled form has no division by a random cardinality. The RHS contains no
spine, so this gives equal likelihood for *all* eligible ordered (b,t) at fixed a. -/
theorem viewMass_cancel {n : ℕ} (p : ℝ) (s : Spine n) (o : Fin n → GX) (h : fits s o) :
    viewMass p s o * pinMass p = ∏ i, obsMass p (o i).1 (o i).2 := by
  classical
  have ha := h s.a (by simp [tags]); have hb := h s.b (by simp [tags]); have ht := h s.t (by simp [tags])
  have cost : (∏ i ∈ tags s, obsMass p (o i).1 (o i).2) = pinMass p := by
    simp [tags, s.ab, s.bt, s.at', ha,hb,ht,pinned,s.ab.symm,s.at'.symm,pinMass,pow_two]
  rw [viewMass_eq p s o h, ← cost, mul_comm, Finset.prod_mul_prod_compl]

theorem ordered_tag_posterior {n : ℕ} {p : ℝ} (hp : 0 < p) (hb : p ≤ 1/16)
    (s t : Spine n) (o : Fin n → GX) (hs : fits s o) (ht : fits t o) :
    viewMass p s o = viewMass p t o := by
  exact mul_right_cancel₀ (pinMass_pos hp hb).ne' ((viewMass_cancel p s o hs).trans (viewMass_cancel p t o ht).symm)

end
end Lemmata.SpanningTreeXcLowerBound.Cap
