module

public import Lemmata.MatmulRank23.Binary.FromCaps

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open TensorRank Finset

def live (a : Labels) : Positions := univ.filter (fun i => a i ≠ 0)

@[simp] theorem mem_live {a : Labels} {i : Fin 22} : i ∈ live a ↔ a i ≠ 0 := by
  simp [live]

/-- Minimize the number of genuine products, keeping 22 coordinates
and using zero triples in every unused position. -/
structure Minimal (a b c : Labels) : Prop where
  scheme : Decomposes 3 22 a b c
  ab : live a = live b
  ac : live a = live c
  least : ∀ a' b' c' : Labels, Decomposes 3 22 a' b' c' → (live a).card ≤ (live a').card

variable {a b c : Labels}

theorem Minimal.rotate (h : Minimal a b c) : Minimal b c a :=
  ⟨h.scheme.rotate, h.ab.symm.trans h.ac, h.ab.symm, by rw [← h.ab]; exact h.least⟩

theorem minimal_exists (hr : Tensor.rank (matmulTensor 3) ≤ 22) :
    ∃ a b c, Minimal a b c := by
  classical
  obtain ⟨a₀,b₀,c₀,h₀⟩ := (rankLE_iff_decomposes 3 22).mp ((Tensor.rank_le_iff _ _).mp hr)
  let P (n : ℕ) := ∃ a b c : Labels, Decomposes 3 22 a b c ∧ (live a).card = n
  have hex : ∃ n, P n := ⟨_,a₀,b₀,c₀,h₀,rfl⟩
  obtain ⟨a,b,c,h,he⟩ := Nat.find_spec hex
  have hl (a' b' c' : Labels) (h' : Decomposes 3 22 a' b' c') :
      (live a).card ≤ (live a').card := he.le.trans (Nat.find_min' hex ⟨a',b',c',h',rfl⟩)
  let trim (v : Labels) : Labels := fun i => if a i = 0 then 0 else v i
  have ht (v : Labels) : live (trim v) ⊆ live a := by
    intro i hi
    by_contra hn
    simp [trim, show a i = 0 by simpa using hn] at hi
  have hh : Decomposes 3 22 a (trim b) (trim c) := by
    intro i j k
    rw [← h i j k]
    apply sum_congr rfl
    intro s _
    by_cases hz : a s = 0 <;> simp [trim,hz]
  exact ⟨a,trim b,trim c,hh,(eq_of_subset_of_card_le (ht _) (hl _ _ _ hh.rotate)).symm,
    (eq_of_subset_of_card_le (ht _) (hl _ _ _ hh.rotate.rotate)).symm,hl⟩

/-- It suffices to establish the three capacities on minimum schemes. -/
theorem rank_iff_minimal_caps :
    23 ≤ Tensor.rank (matmulTensor 3) ↔ ∀ a b c, Minimal a b c → ThreeCaps a := by
  constructor
  · intro hr a b c h
    have := (Tensor.rank_le_iff _ _).mpr ((rankLE_iff_decomposes 3 22).mpr ⟨a,b,c,h.scheme⟩)
    omega
  · intro hc
    by_contra! h
    obtain ⟨a,b,c,hm⟩ := minimal_exists (by omega)
    have hl (u v w : Labels) (hu : Minimal u v w) :=
      hu.scheme.caps_local (hc v w u hu.rotate) (hc w u v hu.rotate.rotate)
    exact hm.scheme.impossible (hl a b c hm) (hl b c a hm.rotate) (hl c a b hm.rotate.rotate)

end Lemmata.MatmulRank23.Binary
