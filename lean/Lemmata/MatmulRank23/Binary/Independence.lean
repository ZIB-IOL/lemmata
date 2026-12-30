module

public import Lemmata.MatmulRank23.Binary.Minimum

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Finset

variable {a b c : Labels}

/-- A relation between pairs can be used to eliminate any of its positions.
Here the coefficients vanish on padding, so the resulting scheme is shorter. -/
theorem Minimal.no_relation (h : Minimal a b c) (g : Word)
    (hg : supp g ⊆ live a)
    (hr : ∀ j k, ∑ i, g i * b i j * c i k = 0) : g = 0 := by
  funext p
  by_contra hp
  change g p ≠ 0 at hp
  have hp1 := (show ∀ x : F₂, x ≠ 0 → x = 1 by decide) _ hp
  let v : Labels := fun i => a i + g i • a p
  have hs : Decomposes 3 22 v b c := by
    intro i j k
    calc
      _ = ∑ s, (a s i * b s j * c s k + a p i * (g s * b s j * c s k)) := by
        apply sum_congr rfl
        intro s _
        simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      _ = _ := by rw [sum_add_distrib, ← mul_sum, hr, mul_zero, add_zero, h.scheme i j k]
  have hl : live v ⊆ live a := by
    intro i hi
    by_contra hn
    have hg0 : g i = 0 := by
      by_contra he
      exact hn (hg (mem_supp.mpr he))
    exact hn (by simpa [v,hg0] using hi)
  have he := eq_of_subset_of_card_le hl (h.least _ _ _ hs)
  have hm := hg (mem_supp.mpr hp)
  rw [← he] at hm
  simp [v,hp1,ZModModule.add_self] at hm

/-- Independence of all genuine pairs, in the coordinates of the last two slots. -/
theorem Minimal.independent_pairs (h : Minimal a b c) :
    LinearIndependent F₂ (fun i : live a => fun p : Coord × Coord =>
      b i.val p.1 * c i.val p.2) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  let w : Word := fun i => if hi : i ∈ live a then g ⟨i,hi⟩ else 0
  have hw : supp w ⊆ live a := by
    intro i hi
    by_contra hn
    simp [-mem_live, w, hn] at hi
  have hz : w = 0 := by
    apply h.no_relation _ hw
    intro j k
    have he := congrFun hg (j,k)
    rw [Finset.sum_apply] at he
    rw [← sum_subset (subset_univ (live a)) (by
      intro i _ hi
      simp [-mem_live, w,hi])]
    rw [← sum_coe_sort]
    simpa [-mem_live, w, mul_assoc] using he
  intro i
  simpa [-mem_live, w] using congrFun hz i.val

end Lemmata.MatmulRank23.Binary
