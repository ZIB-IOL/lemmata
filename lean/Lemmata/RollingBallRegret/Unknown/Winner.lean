module

public import Lemmata.RollingBallRegret.Unknown.Disk
public import Mathlib.Tactic

/-! Winning node identities in the fixed tie order. A replay may remove
arbitrary losing nodes, even ones that tied, without changing the reply. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open Minimax
open scoped RealInnerProductSpace
variable {n : ℕ} {ι : Type}

namespace Ordered
variable (q b : Space n) (x : ι → Space n)

/-- The fallback is the disk. List order determines all ties, including
ties between different names with identical displayed coordinates. -/
noncomputable def winner : List ι → Option ι
  | [] => none
  | i :: is =>
    if ⟪q, x i⟫ ≤ ⟪q, Hull.select q b (is.map x)⟫ then some i else winner is

theorem winner_eq (is : List ι) :
    Hull.select q b (is.map x) = ((winner q b x is).map x).getD b := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons, Hull.select, winner]
    split_ifs
    · rfl
    exact ih

theorem winner_mem {is : List ι} {i : ι} (h : winner q b x is = some i) : i ∈ is := by
  induction is with
  | nil => simp [winner] at h
  | cons j js ih =>
    rw [winner] at h
    split_ifs at h
    · simp [Option.some.inj h]
    exact List.mem_cons_of_mem _ (ih h)

theorem filtered_min (is : List ι) (keep : ι → Bool) :
    ⟪q, Hull.select q b (is.map x)⟫ ≤ ⟪q, Hull.select q b ((is.filter keep).map x)⟫ := by
  apply Hull.select_min
  rcases List.mem_cons.mp (Hull.select_mem q b ((is.filter keep).map x)) with he | hm
  · exact List.mem_cons.mpr (Or.inl he)
  obtain ⟨i, hi, he⟩ := List.mem_map.mp hm
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, (List.mem_filter.mp hi).1, he⟩)

theorem winner_filter (is : List ι) (keep : ι → Bool)
    (h : ∀ i, winner q b x is = some i → keep i = true) :
    winner q b x (is.filter keep) = winner q b x is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [winner] at h ⊢
    by_cases hw : ⟪q, x i⟫ ≤ ⟪q, Hull.select q b (is.map x)⟫
    · rw [ite_eq_left hw] at h ⊢
      rw [List.filter_cons, h i rfl, ite_eq_left rfl, winner, ite_eq_left (hw.trans (filtered_min q b x is keep))]
    rw [ite_eq_right hw] at h ⊢
    rw [List.filter_cons]
    split_ifs
    · rw [winner, winner_eq q b x (is.filter keep), ih h, ← winner_eq, ite_eq_right hw]
    exact ih h

/-- Only the points kept in the replay have to agree with the originals. -/
theorem delete (is : List ι) (keep : ι → Bool) (x' : ι → Space n)
    (stable : ∀ i ∈ is, keep i = true → x' i = x i)
    (h : ∀ i, winner q b x is = some i → keep i = true) :
    Hull.select q b ((is.filter keep).map x') = Hull.select q b (is.map x) := by
  have he : (is.filter keep).map x' = (is.filter keep).map x := by
    apply List.map_congr_left
    intro i hi
    exact stable i (List.mem_filter.mp hi).1 (List.mem_filter.mp hi).2
  rw [he, winner_eq, winner_filter q b x is keep h, ← winner_eq]

end Ordered

namespace DiskCore
variable (K : DiskCore n)

/-- A node can beat the disk only for a strictly upward query normal. -/
theorem upward {v x : Space n} (hv : ‖v‖ = 1) (hx : x ∈ K.nodes)
    (best : ∀ z ∈ K.core, ⟪v, z⟫ ≤ ⟪v, x⟫) : 1 / 2 < ⟪K.e, v⟫ := by
  have h := (real_inner_le_norm v (x - (12 : ℝ) • K.e)).trans
    (by rw [hv, one_mul]; exact K.near x hx : ‖v‖ * ‖x - (12 : ℝ) • K.e‖ ≤ 5)
  rw [inner_sub_right, real_inner_smul_right, real_inner_comm K.e v] at h
  have hz := best 0 (K.disk_mem ⟨by simp, by simp⟩)
  rw [inner_zero_right] at hz
  have hs := best _ (K.disk_mem (diskPoint_mem K.vertical (by norm_num) (-v)))
  have he := diskPoint_val K.vertical (by norm_num : (0 : ℝ) ≤ 24) (-v)
  rw [inner_neg_left] at he
  have hn : ‖horizontal K.e (-v)‖ ^ 2 = 1 - ⟪K.e, v⟫ ^ 2 := by
    rw [horizontal, norm_sub_sq_real, norm_neg, norm_smul, K.vertical, hv,
      real_inner_smul_right, real_inner_comm K.e (-v), inner_neg_right, Real.norm_eq_abs,
      mul_one, sq_abs]
    ring
  by_contra! hle
  have hlo : -(1 / 2 : ℝ) ≤ ⟪K.e, v⟫ := by linarith
  have hsq := mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hlo)
  have ht : ‖horizontal K.e (-v)‖ ≤ 1 / 2 := by linarith
  nlinarith only [hn, hsq, pow_le_pow_left₀ (norm_nonneg _) ht 2]

/-- Disjunction for an arbitrary nonzero query. In the node branch we keep
the full support comparison against every other core candidate. -/
theorem answer {a : ℝ} (ha : 0 ≤ a) {q : Space n} (hq : q ≠ 0) :
    let v := -unitDirection q
    let x := Hull.select q (diskPoint K.e 24 q) K.nodes
    (K.oracle ha).answer q = x + a • v ∧ ‖v‖ = 1 ∧
      (x ∈ disk K.e 24 ∨ (x ∈ K.nodes ∧ 1 / 2 < ⟪K.e, v⟫ ∧
        ∀ z ∈ K.core, ⟪v, z⟫ ≤ ⟪v, x⟫)) := by
  intro v x
  have hv : ‖v‖ = 1 := by rw [show v = -unitDirection q from rfl, norm_neg, norm_unitDirection hq]
  refine ⟨?_, hv, ?_⟩
  · change parallelSelector 0 a (fun z => Hull.select z (diskPoint K.e 24 z) K.nodes) q = _
    rw [parallelSelector, ite_eq_right hq]
    simp only [x, v, smul_neg, sub_eq_add_neg]
  rcases List.mem_cons.mp (Hull.select_mem q (diskPoint K.e 24 q) K.nodes) with he | hn
  · left
    rw [show x = _ from he]
    exact diskPoint_mem K.vertical (by norm_num) q
  have hb (z) (hz : z ∈ K.core) : ⟪v, z⟫ ≤ ⟪v, x⟫ := by
    simp only [v, unitDirection, inner_neg_left, real_inner_smul_left, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (hull_min K.vertical (by norm_num) K.nodes q z hz) (by positivity)
  exact Or.inr ⟨hn, K.upward hv hn hb, hb⟩

end DiskCore
end Lemmata.RollingBallRegret.Unknown
