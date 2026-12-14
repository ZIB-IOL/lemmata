module

public import Lemmata.PerfectComm.Colored.Sample

/-! Candidate color classes, their low-degree subsets and the decrease of total
weight on removing the neighbors of one vertex from one class. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Colored
open Finset Classical Weighted Iterated
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ} {V S X : Finset α}
  {b t r : ℕ} {p : ℝ}

abbrev Palette (α : Type) (b : ℕ) := Fin b → Finset α

def low (G : SimpleGraph α) (w : α → ℝ) (p : ℝ) (U : Finset α) :=
  U.filter fun x => deg G w U x ≤ p

def thin (G : SimpleGraph α) (C : Palette α b) (i : Fin b) (x : α) : Palette α b :=
  fun j => if j = i then C j \ nbr G (C j) x else C j

def volume (w : α → ℝ) (C : Palette α b) := ∑ i, Weighted.mass w (C i)

lemma low_sparse (nn : NN w) (G : SimpleGraph α) (p : ℝ) (U : Finset α) :
    Sparse G w (low G w p U) p :=
  fun x hx => (nn.dmono G (filter_subset ..) x).trans (mem_filter.mp hx).2

variable {C : Palette α b} {x : α} {i : Fin b}

lemma thin_subset (G : SimpleGraph α) (C : Palette α b) (i : Fin b) (x : α) (j : Fin b) :
    thin G C i x j ⊆ C j := by
  unfold thin
  split
  · exact sdiff_subset
  · exact le_rfl

lemma thin_volume (w : α → ℝ) (G : SimpleGraph α) (C : Palette α b) (i : Fin b) (x : α) :
    volume w (thin G C i x) + deg G w (C i) x = volume w C := by
  have eq (j : Fin b) : Weighted.mass w (thin G C i x j) +
      (if j = i then deg G w (C i) x else 0) = Weighted.mass w (C j) := by
    by_cases ji : j = i
    · subst j
      simp only [thin,ite_true,deg,Weighted.mass]
      exact sum_sdiff (nbr_sub ..)
    · simp [thin,ji]
  have h := sum_congr (s₁:=univ) rfl (fun j _ => eq j)
  simpa only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,volume] using h

lemma volume_nn (nn : NN w) (C : Palette α b) : 0 ≤ volume w C :=
  sum_nonneg fun _ _ => nn.pos _

end Lemmata.PerfectComm.Colored
