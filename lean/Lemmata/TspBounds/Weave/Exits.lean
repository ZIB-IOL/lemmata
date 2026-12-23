module

public import Lemmata.TspBounds.Weave.Paths

@[expose] public section

namespace Lemmata.TspBounds

/-! The projection to the two arms retains all cuts that we need.
A mark asks for the cost of a doubled link. Every nonempty set of
marks has a positive list edge leaving it. -/
noncomputable section
namespace Weave
open Finset TspCount TspCount.Road
open TspWeighted (odd odd_false odd_add)
variable {J E F : Type} {k : ℕ}
variable {G : Road (End J) E} {H : Road (End J) F} {t : J → Bool}
  {a : Segment k J → ℕ} {r : End J → ℕ} {m : E → ℕ} {p : F → ℕ}

def total (u : End J → ℕ) (i : J) := u (i,false)+u (i,true)

lemma part_le (u : End J → ℕ) (x : End J) : u x ≤ total u x.1 := by
  rcases x with ⟨i,b⟩
  cases b <;> simp [total]

lemma projected (h : (assembly k G H t).Linked (counts a r m p))
    (f : J → Bool → Prop)
    (hr : ∀ i, 0 < total r i → (f i false ↔ f i true))
    (hm : ∀ e, 0 < m e → (f (G.src e).1 false ↔ f (G.dst e).1 false))
    (hp : ∀ e, 0 < p e → (f (H.src e).1 true ↔ f (H.dst e).1 true))
    (i j : J) (b d : Bool) : f i b ↔ f j d := by
  let g (x : Point k J) := f x.1.1 x.1.2
  have he : (assembly k G H t).Stable (counts a r m p) g := by
    rintro (e|e|e|e) h₁
    · exact Iff.rfl
    · exact hr e.1 (lt_of_lt_of_le h₁ (part_le r e))
    · exact hm e h₁
    · exact hp e h₁
  exact h g he ((i,b),0) ((j,d),0)

variable [DecidableEq J] [Fintype F]

lemma exits (h : (assembly k G H t).Linked (counts a r m p)) (i : J) :
    0 < total r i + total (H.deg p) i := by
  by_contra! hz
  let f (j : J) (b : Bool) := j = i ∧ b = true
  have hr (j) (hj : 0 < total r j) : f j false ↔ f j true := by
    have hu : j ≠ i := by rintro rfl; omega
    simp [f,hu]
  have hp (e) (he : 0 < p e) : f (H.src e).1 true ↔ f (H.dst e).1 true := by
    have hne (z) (ha : H.src e = z ∨ H.dst e = z) : z.1 ≠ i := by
      have hh := he.trans_le ((H.deg_at p e z ha).trans (part_le _ _))
      intro hx; rw [hx] at hh; omega
    simp [f,hne _ (Or.inl rfl),hne _ (Or.inr rfl)]
  have he := projected h f hr (by intros; simp [f]) hp i i false true
  simp [f] at he

variable [Fintype E]

structure Lists (G : Road (End J) E) : Prop where
  parity : ∀ (m : E → ℕ) x, G.deg (fun e => m e % 2) x = G.deg m x % 2
  split : ∀ i : J, ∃ B : J → Prop, B i ∧ (∃ j, ¬B j) ∧ ∀ e, B (G.src e).1 ↔ B (G.dst e).1

def marked (G : Road (End J) E) (H : Road (End J) F) (r : End J → ℕ)
    (m : E → ℕ) (p : F → ℕ) (i : J) :=
  claim (G.deg m (i,false)) (G.deg m (i,true)) (total r i) (total (H.deg p) i)

def boundary (G : Road (End J) E) (L : Finset J) (e : E) :=
  ((G.src e).1 ∈ L ∧ (G.dst e).1 ∉ L) ∨ ((G.dst e).1 ∈ L ∧ (G.src e).1 ∉ L)

lemma crossing (h : (assembly k G H t).Linked (counts a r m p)) (hg : Lists G)
    (L : Finset J) (hl : ∀ i ∈ L, marked G H r m p i) (hne : L.Nonempty) :
    ∃ e, 0 < m e ∧ boundary G L e := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨B,hb,⟨j,hj⟩,hs⟩ := hg.split i
  let f (u : J) (b : Bool) := u ∈ L ∧ B u ∧ (b = false ∨ 0 < total r u)
  have hr (u) (hu : 0 < total r u) : f u false ↔ f u true := by simp [f,hu]
  have hp (e) (he : 0 < p e) : f (H.src e).1 true ↔ f (H.dst e).1 true := by
    have hne (z) (ha : H.src e = z ∨ H.dst e = z) : ¬ f z.1 true := by
      have hh := he.trans_le ((H.deg_at p e z ha).trans (part_le _ _))
      rintro ⟨hu,_,hb'|hr'⟩
      · contradiction
      have hh' := (hl z.1 hu).2.2
      omega
    exact iff_of_false (hne _ (Or.inl rfl)) (hne _ (Or.inr rfl))
  by_contra! hn
  have hm (e) (he : 0 < m e) : f (G.src e).1 false ↔ f (G.dst e).1 false := by
    have ht := hn e he
    unfold boundary at ht
    simp only [f,hs,eq_self,true_or,and_true]
    tauto
  exact hj (((projected h f hr hm hp i j false false).mp ⟨hi,hb,Or.inl rfl⟩).2.1)

end Weave
