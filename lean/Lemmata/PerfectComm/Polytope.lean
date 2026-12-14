module

public import Lemmata.PerfectComm.Perfect
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.SpecificLimits.Basic

/-! The exact clique description over the reals, obtained from integer
weighted coloring by approximating from below. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm
open Finset Classical Filter Topology
variable {α : Type} {G : SimpleGraph α}

def inc (S : Finset α) (v : α) : ℝ := bit (v ∈ S)
def points (G : SimpleGraph α) : Set (α → ℝ) :=
  {x | ∃ S : Finset α, G.IsIndepSet (S : Set α) ∧ inc S = x}

lemma inc_sum {K S : Finset α} (hk : G.IsClique (K : Set α))
    (hs : G.IsIndepSet (S : Set α)) :
    (∑ v ∈ K, inc S v) + (if Disjoint K S then (1:ℝ) else 0) = 1 := by
  have h := one_common hk hs
  have e : (∑ v ∈ K, inc S v) = (num K (fun x => x ∈ S) : ℝ) := by
    simp only [inc,num,Nat.cast_sum]
  rw [e]
  by_cases d : Disjoint K S
  · have eq : num K (fun x => x ∈ S) = 0 := by
      exact sum_eq_zero fun x hx => by simp [bit,disjoint_left.mp d hx]
    simp [eq,d]
  · have ne : 0 < num K (fun x => x ∈ S) := by
      rw [disjoint_left] at d
      push Not at d
      obtain ⟨x,hx,hsx⟩ := d
      exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨x,hx,by simp [bit,hsx]⟩
    rw [show num K (fun x => x ∈ S) = 1 by omega]
    simp [d]

private theorem mean_mem {w : α → ℕ} {k : ℕ} (hk : 0 < k) (hc : Coloring G w k) :
    (fun v => (w v : ℝ) / k) ∈ convexHull ℝ (points G) := by
  obtain ⟨C,stable,cov⟩ := hc
  let z (i : ℕ) := inc (C i)
  let t (_i : ℕ) := (k:ℝ)⁻¹
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have one : ∑ i ∈ range k, t i = 1 := by
    simp [t, nsmul_eq_mul,hp.ne']
  have mem : ∀ i ∈ range k, z i ∈ convexHull ℝ (points G) :=
    fun i hi => subset_convexHull ℝ (points G) ⟨C i,stable i hi,rfl⟩
  have avg := (convex_convexHull ℝ (points G)).sum_mem
    (fun i _ => show 0 ≤ t i by unfold t; positivity) one mem
  have eq : (fun v => (w v : ℝ) / k) = ∑ i ∈ range k, t i • z i := by
    funext v
    rw [Finset.sum_apply,cov v,Nat.cast_sum,div_eq_inv_mul,mul_sum]
    simp only [Pi.smul_apply,smul_eq_mul,t,z,inc]
  rw [eq]
  exact avg

variable [Fintype α]

theorem Perfect.from_cliques (pg : Perfect G) {x : α → ℝ}
    (pos : ∀ v, 0 ≤ x v) (cl : ∀ K : Finset α, G.IsClique (K : Set α) → ∑ v ∈ K, x v ≤ 1) :
    x ∈ convexHull ℝ (points G) := by
  let w (k : ℕ) (v : α) := ⌊x v * k⌋₊
  let y (k : ℕ) (v : α) := (w k v : ℝ) / k
  have load (k : ℕ) : Load G (w k) k := by
    intro K hk
    have le : (↑(∑ v ∈ K, w k v) : ℝ) ≤ k := by
      rw [Nat.cast_sum]
      calc
        _ ≤ ∑ v ∈ K, x v * (k:ℝ) :=
          sum_le_sum fun v _ => Nat.floor_le (mul_nonneg (pos v) (Nat.cast_nonneg k))
        _ = (∑ v ∈ K, x v) * k := (sum_mul ..).symm
        _ ≤ 1 * (k:ℝ) := mul_le_mul_of_nonneg_right (cl K hk) (Nat.cast_nonneg _)
        _ = _ := one_mul _
    exact_mod_cast le
  have finite : (points G).Finite := by
    apply (Set.finite_range (inc (α:=α))).subset
    rintro _ ⟨S,_,rfl⟩
    exact ⟨S,rfl⟩
  have lim : Tendsto y atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro v
    exact (tendsto_nat_floor_mul_div_atTop (pos v)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply (finite.isClosed_convexHull ℝ).mem_of_tendsto lim
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact mean_mem hk (pg.weighted (load k))

end Lemmata.PerfectComm
