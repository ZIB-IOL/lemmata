module

public import Lemmata.ThreeSpaceColorBounds.SharpCertificate
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # The complete graph on ten vertices cannot meet the weighted certificate

An affine dependence forces some incident row of squared-distance errors to sum
to at least one, even after capping individual errors at one. Removing that
vertex and applying induction gives a bound for the whole drawing.
-/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Clique
open Lemmata.ThreeSpaceColoring Real
open scoped Classical RealInnerProductSpace
noncomputable section

def deviation {n : ℕ} (p : Fin n → Space) (i j : Fin n) : ℝ :=
  if i=j then 0 else dist (p i) (p j)^2-1

def capped {n : ℕ} (p : Fin n → Space) (i j : Fin n) : ℝ := min 1 |deviation p i j|

private theorem symm_dev {n : ℕ} (p : Fin n → Space) (i j) : deviation p i j = deviation p j i := by
  by_cases h : i=j
  · subst j; rfl
  · simp [deviation,h,Ne.symm h,dist_comm]

private theorem energy_pair (a b t : ℝ) : 2*(a*b*t) ≤ (a^2+b^2)*|t| := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]; nlinarith [mul_nonneg (sq_nonneg (a-b)) ht]
  · rw [abs_of_nonpos ht]; nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (a+b)) ht]

private theorem heavy_vertex {n : ℕ} (p : Fin n → Space) (hn : 4 < n) :
    ∃ i, 1 ≤ ∑ j, capped p i j := by
  by_contra! h
  have raw (i j) : |deviation p i j| < 1 := by
    by_contra! H
    have H' := Finset.single_le_sum (s := Finset.univ) (f := capped p i)
      (fun a _ => le_min zero_le_one (abs_nonneg _)) (Finset.mem_univ j)
    rw [capped,min_eq_left H] at H'
    exact (h i).not_ge H'
  have row (i) : ∑ j, |deviation p i j| < 1 := by
    simpa [capped,fun j => min_eq_right (raw i j).le] using h i
  have dep : ¬ AffineIndependent ℝ p := by
    intro hi
    have lim := hi.card_le_finrank_succ
    have H := (vectorSpan ℝ (Set.range p)).finrank_le
    simp [Space] at H lim
    omega
  rw [affineIndependent_iff_of_fintype] at dep
  push Not at dep
  obtain ⟨w,hs,hv,i,hi⟩ := dep
  rw [Finset.weightedVSub_eq_linear_combination _ hs] at hv
  have D : ∑ i, ∑ j, w i*w j*dist (p i) (p j)^2 = 0 := by
    have HH := inner_sum_smul_sum_smul_of_sum_eq_zero p hs p hs
    rw [hv,inner_zero_left] at HH
    simp only [←sq,←dist_eq_norm] at HH
    linarith
  have energy : ∑ i, ∑ j, w i*w j*deviation p i j = ∑ i, w i^2 := by
    have he (i j) : w i*w j*deviation p i j = w i*w j*dist (p i) (p j)^2 - w i*w j +
        (if i=j then w i^2 else 0) := by
      by_cases hh : i=j
      · subst j; simp [deviation]; ring
      · simp [deviation,hh]; ring
    simp_rw [he,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    simp [D,←Finset.mul_sum,hs]
  let R (i) := ∑ j, |deviation p i j|
  have sum2 : (∑ i, ∑ j, (w i^2+w j^2)*|deviation p i j|) = 2*(∑ i, w i^2*R i) := by
    simp_rw [add_mul,Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => w j^2*|deviation p i j|)]
    have exchange (i j) : w i^2*|deviation p j i| = w i^2*|deviation p i j| :=
      congrArg (fun t : ℝ => w i^2*|t|) (symm_dev p j i)
    simp_rw [exchange]
    simp only [R,two_mul]
    simp_rw [Finset.mul_sum]
  have est := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => energy_pair (w i) (w j) (deviation p i j)
  simp_rw [← Finset.mul_sum] at est
  rw [energy,sum2] at est
  have strict : ∑ i, w i^2*R i < ∑ i, w i^2 := by
    apply Finset.sum_lt_sum
    · exact fun j _ => mul_le_of_le_one_right (sq_nonneg _) (row j).le
    · exact ⟨i,Finset.mem_univ _,mul_lt_of_lt_one_right (sq_pos_of_ne_zero hi) (row i)⟩
  linarith

/-- Each unordered pair is counted twice. The sum over unordered pairs is at
least n−4, even for coincident points. -/
theorem sum_capped {n : ℕ} (p : Fin n → Space) :
    2*((n:ℝ)-4) ≤ ∑ i, ∑ j, capped p i j := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases hn : 4 < n+1
    · obtain ⟨i,hi⟩ := heavy_vertex p hn
      let q := p ∘ i.succAbove
      have symm (j) : capped p (i.succAbove j) i = capped p i (i.succAbove j) := by
        rw [capped,capped,symm_dev]
      have he (j l) : capped p (i.succAbove j) (i.succAbove l) = capped q j l := by
        simp [capped,deviation,q]
      have eq : (∑ j, ∑ l, capped p j l) = 2*(∑ j, capped p i j) + (∑ j, ∑ l, capped q j l) := by
        rw [Fin.sum_univ_succAbove (fun j => ∑ l, capped p j l) i]
        simp_rw [Fin.sum_univ_succAbove (fun l => capped p (i.succAbove _) l) i,
          Finset.sum_add_distrib,he,symm]
        rw [Fin.sum_univ_succAbove (fun j => capped p i j) i]
        simp [capped,deviation]; ring
      rw [eq]
      push_cast
      linarith [ih q]
    · have hsmall : (n:ℝ)+1 ≤ 4 := by exact_mod_cast not_lt.mp hn
      have hnon : 0 ≤ ∑ i, ∑ j, capped p i j :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_min zero_le_one (abs_nonneg _)
      push_cast; linarith

/-- The factor converting capped squared-distance error into asymmetric edge cost. -/
noncomputable def factor : ℝ := (3/4)*(1-1/√2)

private theorem factor_bounds : 0 < factor ∧ factor ≤ 7/24 ∧ 1 < 6*factor := by
  let u := √2
  have hu : 0 < u := sqrt_pos.2 (by norm_num)
  have he : u^2=2 := sq_sqrt (by norm_num)
  have lo : (7/5:ℝ) < u := by nlinarith
  have hi : u < (3/2:ℝ) := by nlinarith
  change 0 < 3/4*(1-1/u) ∧ 3/4*(1-1/u) ≤ 7/24 ∧ 1 < 6*(3/4*(1-1/u))
  constructor
  · field_simp; linarith
  constructor <;> field_simp <;> linarith

theorem cost_ge_capped {r : ℝ} (hr : 0 < r) : factor * min 1 |r^2-1| ≤ edgeCost r := by
  let u := √2
  have hu : 0 < u := sqrt_pos.2 (by norm_num)
  have he : u^2=2 := sq_sqrt (by norm_num)
  have hF := factor_bounds.1
  have balance : factor*(u*(1+u))=3/4 := by
    change 3/4*(1-1/u)*(u*(1+u))=3/4
    field_simp
    nlinarith [congrArg (fun t : ℝ => t*u) he]
  rcases le_total r 1 with h|h
  · rw [compressed_cost hr h]
    apply (mul_le_mul_of_nonneg_left (min_le_right ..) hF.le).trans
    rw [abs_of_nonpos (by nlinarith [pow_le_one₀ hr.le h (n:=2)] : r^2-1 ≤ 0)]
    have hb : factor*(r*(1+r)) ≤ 7/12 := calc
      _ ≤ factor*(1*(1+1)) := by gcongr
      _ ≤ _ := by linarith [factor_bounds.2.1]
    have H := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h)
    field_simp [hr.ne']
    linarith
  · rw [stretched_cost hr h]
    by_cases hru : r ≤ u
    · apply (mul_le_mul_of_nonneg_left (min_le_right ..) hF.le).trans
      rw [abs_of_nonneg (by nlinarith [sq_nonneg (r-1)] : 0 ≤ r^2-1)]
      have hb : factor*(r*(1+r)) ≤ 3/4 := balance ▸ (show factor*(r*(1+r)) ≤ factor*(u*(1+u)) by gcongr)
      have H := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h)
      field_simp [hr.ne']
      linarith
    · have hrec : 1/r ≤ 1/u := one_div_le_one_div_of_le hu (le_of_not_ge hru)
      calc
        _ ≤ factor*1 := mul_le_mul_of_nonneg_left (min_le_left ..) hF.le
        _ ≤ 3/4*(1-1/r) := by change 3/4*(1-1/u)*1 ≤ _; linarith

/-- In a ten-vertex clique, the sum of costs over the 45 unordered edges is
at least (9/2)(1−1/√2), which exceeds one. The ordered sum is divided by two. -/
theorem k10_cost_lower (p : Fin 10 → Space) (hn : ∀ i j, i ≠ j → p i ≠ p j) :
    6*factor ≤ (∑ i, ∑ j, if i=j then 0 else edgeCost (dist (p i) (p j)))/2 := by
  have H := sum_capped p
  norm_num at H
  have hp (i j) : factor*capped p i j ≤ (if i=j then 0 else edgeCost (dist (p i) (p j))) := by
    by_cases h : i=j
    · subst j; simp [capped,deviation]
    · simpa [capped,deviation,h] using cost_ge_capped (dist_pos.mpr (hn i j h))
  have HH := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hp i j
  simp_rw [← Finset.mul_sum] at HH
  nlinarith [mul_le_mul_of_nonneg_left H factor_bounds.1.le]

/-- Every pair in a ten-vertex clique can be the sole monochromatic edge of
some nine-color assignment. -/
theorem identify_exact_pair (a b : Fin 10) (hab : a ≠ b) :
    ∃ c : Fin 10 → Fin 9, ∀ i j, c i = c j ↔ i=j ∨ (i=a ∧ j=b) ∨ (i=b ∧ j=a) := by
  let S := (Finset.univ : Finset (Fin 10)).erase b
  let e : S ≃ Fin 9 := Fintype.equivOfCardEq (by simp [S])
  let f (i : Fin 10) := if i=b then a else i
  have hf (i) : f i ∈ S := by dsimp [f,S]; split <;> simp_all
  refine ⟨fun i => e ⟨f i,hf i⟩,fun i j => ?_⟩
  simp only [Equiv.apply_eq_iff_eq,Subtype.mk.injEq]
  dsimp [f]
  split <;> split <;> grind

/-- For nonnegative symmetric weights, the least available single-edge
conflict bounds the conflict minimum from above. Every ten-clique drawing
therefore fails the strict weighted budget. Both sides use unordered edges. -/
theorem k10_weighted_exclusion (p : Fin 10 → Space) (hn : ∀ i j, i ≠ j → p i ≠ p j)
    (w : Fin 10 → Fin 10 → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i j, w i j=w j i)
    {m : ℝ} (hmin : ∀ c : Fin 10 → Fin 9,
      m ≤ (∑ i, ∑ j, if i ≠ j ∧ c i=c j then w i j else 0)/2) :
    m ≤ (∑ i, ∑ j, if i=j then 0 else w i j*edgeCost (dist (p i) (p j)))/2 := by
  have low (a b : Fin 10) (hab : a ≠ b) : m ≤ w a b := by
    obtain ⟨c,hc⟩ := identify_exact_pair a b hab
    have H := hmin c
    have pair (i j) : (if i ≠ j ∧ c i=c j then w i j else 0) =
        (if i=a ∧ j=b then w a b else 0) + (if i=b ∧ j=a then w b a else 0) := by
      simp only [hc]
      split_ifs <;> grind
    simp_rw [pair, Finset.sum_add_distrib, ite_and] at H
    simpa [hs b a] using H
  let cost (i j : Fin 10) := if i=j then 0 else edgeCost (dist (p i) (p j))
  have nonneg (i j : Fin 10) (h : i ≠ j) : 0 ≤ edgeCost (dist (p i) (p j)) :=
    (mul_nonneg factor_bounds.1.le (le_min zero_le_one (abs_nonneg _))).trans (cost_ge_capped (dist_pos.mpr (hn i j h)))
  by_cases hm : m ≤ 0
  · apply hm.trans
    exact div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      split <;> rename_i h; exact le_rfl; exact mul_nonneg (hw ..) (nonneg i j h)) (by norm_num)
  have lew (i j) : m*cost i j ≤ (if i=j then 0 else w i j*edgeCost (dist (p i) (p j))) := by
    by_cases h : i=j
    · simp [cost,h]
    · simpa [cost,h] using mul_le_mul_of_nonneg_right (low i j h) (nonneg i j h)
  have H := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => lew i j
  simp_rw [← Finset.mul_sum] at H
  have htotal : 1 < (∑ i, ∑ j, cost i j)/2 := factor_bounds.2.2.trans_le (k10_cost_lower p hn)
  nlinarith [mul_lt_mul_of_pos_left htotal (lt_of_not_ge hm)]

end
end Lemmata.ThreeSpaceColorBounds.Clique
