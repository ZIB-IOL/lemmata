module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Triple

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
The witness masks use independent bits outside the two excluded
labels of their branch. Conditioning costs at most a factor of 64.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {f g : Finset V → ℝ} {z : V} {α : ℝ}

lemma ber_plus (G : Finset V) (f g : Finset V → ℝ) :
    ber G (7/8) (fun R => f R + g R) = ber G (7/8) f + ber G (7/8) g := by
  simp [ber,mul_add,sum_add_distrib]

lemma ber_swap_avg {Ω : Type} [Fintype Ω] (N : Finset V) (f : Ω → Finset V → ℝ) :
    avg (fun w => ber N (7/8) (f w)) = ber N (7/8) (fun R => avg (fun w => f w R)) := by
  unfold avg ber
  rw [sum_comm,sum_div]
  exact sum_congr rfl (fun R _ => by rw [← mul_sum,mul_div_assoc])

lemma ber_pick (h : ber G (7/8) f < α) : ∃ R ⊆ G, f R < α := by
  by_contra! hn
  exact not_lt.mpr ((ber_const G (7/8) α).ge.trans
    (ber_mono (by norm_num) (by norm_num) hn)) h

lemma ber_erase_le (G : Finset V) (z : V) (hf : ∀ R, 0 ≤ f R) :
    ber (G.erase z) (7/8) f ≤ 8*ber G (7/8) f := by
  by_cases hz : z ∈ G
  · conv => rhs; rw [← insert_erase hz,ber_insert (notMem_erase _ _)]
    have h := ber_nonneg (G := G.erase z) (p := 7/8) (by norm_num) (by norm_num)
      (f := fun W => f (insert z W)) (fun _ _ => hf _)
    linarith
  · rw [erase_eq_of_notMem hz]
    linarith [ber_nonneg (G := G) (p := 7/8) (by norm_num) (by norm_num)
      (f := f) (fun _ _ => hf _)]

lemma ber_hit (G : Finset V) (z : V) :
    ber G (7/8) (fun R => test (z ∈ R)) ≤ 7/8 := by
  have hz₀ (H : Finset V) (hh : z ∉ H) :
      ber H (7/8) (fun R => test (z ∈ R)) = 0 := by
    unfold ber
    exact sum_eq_zero fun R hr => by
      simp only [no (fun h => hh (mem_powerset.mp hr h)),mul_zero]
  by_cases hz : z ∈ G
  · rw [← insert_erase hz,ber_insert (notMem_erase _ _),hz₀ _ (notMem_erase _ _)]
    simp only [yes (mem_insert_self _ _),ber_const]
    norm_num
  · rw [hz₀ _ hz]
    norm_num

def maskGround (G : Finset V) (a b : V) := (G.erase a).erase b

lemma mask_bound (G : Finset V) (a b : V) (hf : ∀ R, 0 ≤ f R) :
    ber (maskGround G a b) (7/8) f ≤ 64*ber G (7/8) f := by
  unfold maskGround
  linarith [ber_erase_le G a hf,ber_erase_le (G.erase a) b hf]

lemma mask_omit {a b : V} (h : S ⊆ maskGround G a b) : a ∉ S ∧ b ∉ S :=
  ⟨fun hs => notMem_erase _ _ (erase_subset _ _ (h hs)),
   fun hs => notMem_erase _ _ (h hs)⟩

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
