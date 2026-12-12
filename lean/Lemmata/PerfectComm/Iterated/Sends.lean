module

public import Lemmata.PerfectComm.Iterated.Log

/-! Continuations for a deterministic reduction. The book may be public
and very large. Only the index of one member is transmitted. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Iterated
open Finset Classical Weighted
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ} {P : Promise α}
  {V : Finset α} {a b m d : ℕ} {F H : Promise α → Prop}

def Sends (P : Promise α) (a : ℕ) (F : Promise α → Prop) :=
  ∀ ⦃t : ℕ⦄, (∀ Q : Promise α, Q ≤ P → F Q → Can Q t) → Can P (a+t)

lemma Sends.now (ok : F P) : Sends P a F := by
  intro t cont
  exact (cont P le_rfl ok).pad (by omega)

lemma Sends.mono (h : Sends P a F) (le : a ≤ b) (f : ∀ Q, Q ≤ P → F Q → H Q) :
    Sends P b H := by
  intro t cont
  exact (h (fun Q sub x => cont Q sub (f Q sub x))).pad (by omega)

lemma Sends.pad (h : Sends P a F) (le : a ≤ b) : Sends P b F :=
  h.mono le (fun _ _ => id)

lemma Sends.bind (h : Sends P a F) (next : ∀ Q, Q ≤ P → F Q → Sends Q b H) :
    Sends P (a+b) H := by
  intro t cont
  rw [add_assoc]
  exact h (fun Q sub hq => next Q sub hq (fun R r => cont R (r.trans sub)))

def Covered (f : Bool) (pred : Finset α → Prop) (V : Finset α) (Q : Promise α) :=
  ∃ U, pred U ∧ ∀ K S, Q K S → side f K S ∩ V ⊆ U

theorem Book.send {f : Bool} {pred : Finset α → Prop}
    (h : Book (color G f) pred V m) (size : m ≤ 2^a) (legal : P ≤ game G) :
    Sends P a (Covered f pred V) := by
  obtain ⟨L,sz,good,hit⟩ := h
  have cap : Fintype.card ↥L ≤ 2^a := by simpa using sz.trans size
  let name (x : ↥L) : Fin (2^a) :=
    ⟨(Fintype.equivFin ↥L x).val,(Fintype.equivFin ↥L x).isLt.trans_le cap⟩
  let msg (I : Finset α) : Fin (2^a) :=
    if hx : ∃ x : ↥L, I ∩ V ⊆ x.val then name hx.choose else ⟨0,by positivity⟩
  have ok (K S) (hp : P K S) : ∃ x : ↥L, side f K S ∩ V ⊆ x.val := by
    obtain ⟨U,hU,sub⟩ := hit (side f K S)
      (fun _ hx _ hy ne => side_clique (legal K S hp) f hx hy ne)
    exact ⟨⟨U,hU⟩,sub⟩
  intro t cont
  apply Can.ask f msg
  intro i
  by_cases valid : ∃ x : ↥L, name x = i
  · obtain ⟨x,xi⟩ := valid
    apply cont _ (fun _ _ h => h.1)
    refine ⟨x.val,good _ x.property,?_⟩
    rintro K S ⟨hp,hm⟩
    have hx := ok K S hp
    simp only [msg,dite_eq_left hx] at hm
    have eq : hx.choose = x := (Fintype.equivFin ↥L).injective
      (Fin.ext (congrArg (fun u : Fin (2^a) => u.val) (hm.trans xi.symm)))
    exact eq ▸ hx.choose_spec
  · apply vacuous
    rintro K S ⟨hp,hm⟩
    have hx := ok K S hp
    exact valid ⟨hx.choose,by simpa only [msg,dite_eq_left hx] using hm⟩

lemma Depth.empty (G : SimpleGraph α) (w : α → ℝ) (p : ℝ) (b : ℕ) :
    Depth G w p b ∅ := by
  cases b <;> simp [Depth]

lemma Reduced.tiny {p : ℝ} (inside : Inside P V) (small : Weighted.mass w V ≤ p) :
    Reduced G w V p b P := by
  exact ⟨V,le_rfl,∅,empty_subset _,∅,empty_subset _,small,Depth.empty ..,Depth.empty ..,
    by simpa using inside⟩

/-- Uniform weighted reduction at scale z n^d. Neither the depth b nor
the leading bit coefficient C depends on the graph or the input weights.
In particular b is independent of z. -/
def Family (d b : ℕ) : Prop :=
  ∀ z : ℕ, 0 < z → ∃ C : ℕ, ∀ n : ℕ, 0 < n →
  ∀ {α : Type} [Fintype α] {G : SimpleGraph α} {w : α → ℝ} {V : Finset α} {P : Promise α},
    Clean G → NN w → P ≤ game G → Inside P V →
    Sends P (C*n^(d+1)) (Reduced G w V (Weighted.mass w V / 2^(z*n^d)) b)

end Lemmata.PerfectComm.Iterated
