module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Hit

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Each branch has four positions. The centers form a path. Edges on
the three interior positions per branch are indexed by children.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}
variable {k : ℕ}

abbrev Pos (k : ℕ) := Fin k ⊕ (Fin k ⊕ Fin k)
abbrev Role (k : ℕ) := Pos k ⊕ Fin k
abbrev c : Fin k → Pos k := Sum.inl
abbrev y (i : Fin k) : Pos k := Sum.inr (Sum.inl i)
abbrev x (i : Fin k) : Pos k := Sum.inr (Sum.inr i)
abbrev mid : Pos k → Role k := Sum.inl
abbrev ep : Fin k → Role k := Sum.inr

def pair (i : Fin k) : Finset (Role k) := {mid (x i),mid (y i)}
def rest (i : Fin k) : Finset (Role k) := univ \ {ep i,mid (x i),mid (y i)}
def others (i : Fin k) : Finset (Role k) := univ \ pair i

@[simp] lemma card_interior (k : ℕ) : Fintype.card (Pos k) = 3*k := by simp [Pos]; omega
@[simp] lemma card_role (k : ℕ) : Fintype.card (Role k) = 4*k := by simp [Role]; omega
@[simp] lemma card_pair (i : Fin k) : (pair i).card = 2 := by simp [pair,mid,x,y]

@[simp] lemma card_rest (i : Fin k) : (rest i).card = 4*k-3 := by
  rw [rest,card_sdiff_of_subset (subset_univ _),card_univ,card_role]
  simp [ep,mid,x,y]

@[simp] lemma rest_pair (i : Fin k) : Disjoint (rest i) (pair i) := by
  simp [disjoint_right,rest,pair,ep,mid,x,y]

lemma separate {i j : Fin k} (h : i ≠ j) : Disjoint (pair i) (pair j) := by
  simp [disjoint_left,pair,mid,x,y,h]

@[simp] lemma ep_others (i : Fin k) : ep i ∈ others i := by simp [others,pair,ep,mid]

lemma rest_others (i : Fin k) : rest i ⊆ others i := by
  intro p hp
  exact mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (rest_pair _) hp⟩

def back (i : Fin k) : Fin k := ⟨i.val-1,by omega⟩

def parent : Pos k → Pos k
  | .inl i => c (back i)
  | .inr (.inl i) => c i
  | .inr (.inr i) => y i

def level : Pos k → ℕ
  | .inl i => i.val
  | .inr (.inl i) => i.val+1
  | .inr (.inr i) => i.val+2

def Tip (p : Pos k) := ∃ i, p = x i

@[simp] lemma tip_x (i : Fin k) : Tip (x i) := ⟨i,rfl⟩
@[simp] lemma no_tip_c (i : Fin k) : ¬ Tip (c i) := by simp [Tip,c,x]
@[simp] lemma no_tip_y (i : Fin k) : ¬ Tip (y i) := by simp [Tip,y,x]

variable [NeZero k]

abbrev center (k : ℕ) [NeZero k] : Pos k := c 0
def edges (k : ℕ) [NeZero k] := univ.erase (center k)
def ends (p : Pos k) : Finset (Pos k) := {p,parent p}
def inc (p : Pos k) := (edges k).filter (fun q => p ∈ ends q)

@[simp] lemma in_edges (p : Pos k) : p ∈ edges k ↔ p ≠ center k := by simp [edges]
@[simp] lemma edges_card (k : ℕ) [NeZero k] : (edges k).card = 3*k-1 := by
  simp [edges]
  omega

lemma lower {p : Pos k} (h : p ∈ edges k) : level (parent p) < level p := by
  rcases p with i | (i | i)
  · have hi : i ≠ 0 := by simpa [center,c] using h
    have ht : i.val ≠ 0 := fun he => hi (Fin.ext he)
    simp only [parent,c,level,back]
    omega
  · simp [parent,c,level]
  · simp [parent,y,level]

lemma distinct {p : Pos k} (h : p ∈ edges k) : p ≠ parent p :=
  fun he => ne_of_lt (lower h) (congrArg level he.symm)

lemma ends_card {p : Pos k} (h : p ∈ edges k) : (ends p).card = 2 := by
  simp [ends,distinct h]

lemma ends_inj {p q : Pos k} (hp : p ∈ edges k) (hq : q ∈ edges k)
    (he : ends p ⊆ ends q) : p = q := by
  have hs := he (show p ∈ ends p by simp [ends])
  have ht := he (show parent p ∈ ends p by simp [ends])
  simp only [ends,mem_insert,mem_singleton] at hs ht
  rcases hs with h | h
  · exact h
  · have hh := ht.resolve_right (fun hh => distinct hp (h.trans hh.symm))
    have hz := lower hp
    rw [hh, h] at hz
    exact (not_lt.mpr (lower hq).le hz).elim

lemma inc_x (i : Fin k) : inc (x i) = {x i} := by
  ext q
  rcases q with j | (j | j) <;> simp [inc,ends,parent,center,x,y,c,eq_comm]

lemma inc_nonempty (p : Pos k) : (inc p).Nonempty := by
  by_cases he : p = center k
  · subst p
    exact ⟨y 0,by simp [inc,ends,center,y,c,parent]⟩
  · exact ⟨p,by simp [inc,ends,he]⟩

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
