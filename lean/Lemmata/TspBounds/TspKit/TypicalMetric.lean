module

public import Lemmata.TspBounds.TspKit.TypicalCycles
public import Lemmata.TspBounds.TspKit.Padding

@[expose] public section

namespace Lemmata.TspBounds

/-! The cubic row graph connects all ordinary switches, and every
junction reaches one of them. All twists give ordinary integer
shortest path metrics, with a bounded local change on each edge. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace Typical
open Finset TspCount TspCount.Road TspKit
open Weave (Color Name name_card)
variable {k n : ℕ} {σ : Route k n} {w : Wiring k n}

def Connected (w : Wiring k n) :=
  ∀ S, boundary w S = ∅ → S = ∅ ∨ S = univ

lemma along_row {f : Node k n → Prop} (h : Holds (checks σ w) (fun _ => 1) f)
    (i : Row k n) (c : Color) :
    f (.inl (source w (i,0))) = f (.inl (source w (i,c))) := by
  have ha := on_check h i 0 Nat.zero_lt_one
  have hb := on_check h i 1 Nat.zero_lt_one
  fin_cases c
  · rfl
  · exact ha
  exact ha.trans hb

lemma fixed_switches {f : Node k n → Prop} (hw : Connected w)
    (h : Holds (checks σ w) (fun _ => 1) f) (j l : Switch k n) :
    f (.inl j) = f (.inl l) := by
  classical
  let S := univ.filter fun i => f (.inl (source w (i,0)))
  have he (z : Switch k n × Bool) : mask w S z = decide (f (.inl z.1)) := by
    rw [mask_at]
    apply decide_eq_decide.mpr
    rw [show (w.symm (join k n z)).1 ∈ S ↔ _ from mem_filter, and_iff_right (mem_univ _)]
    refine Iff.of_eq ((along_row h _ (w.symm (join k n z)).2).trans ?_)
    simp [source,join]
  have hb : boundary w S = ∅ := by ext; simp [boundary,border,Cut.split,he]
  have eqmask : mask w S (j,false) = mask w S (l,false) := by
    rw [mask_at,mask_at]
    rcases hw S hb with ht|ht <;> simp [ht]
  rw [he,he] at eqmask
  exact propext (decide_eq_decide.mp eqmask)

lemma linked (σ : Route k n) (hw : Connected w) (y : Twists k n) :
    (physical w σ y).Linked (fun _ => 1) := by
  refine all_linked _ _ _ _ fun f hm hp i j => ?_
  have hi (x : Node k n) : ∃ a, f (.inl a) = f x := by
    rcases x with a|⟨v,u⟩
    · exact ⟨a,rfl⟩
    exact ⟨_,on_link hm v u false false Nat.zero_lt_one⟩
  obtain ⟨a,ha⟩ := hi i
  obtain ⟨b,hb⟩ := hi j
  exact ha.symm.trans ((fixed_switches hw hp a b).trans hb)

def key (i : Node k n) : Switch k n :=
  i.elim id fun z => (z.1,index k (z.2,false))

lemma local_bit (s t : Twists k n) (i : Node k n)
    (h : s (key i) = t (key i)) : lift s i = lift t i := by
  cases i
  · exact h
  rfl

lemma within_bounds (i : Node k n) : Within inner half (device i) := by
  cases i
  · exact ordinary_within
  exact junction_within

def side : ℕ := 4*half

def family [NeZero k] [NeZero n] (σ : Route k n) (hw : Connected w) :
    Family (Switch k n) (City k n) (Edge k n) 4 side :=
  from_network (links σ) (checks σ w) device (by decide : 0 < half) within_bounds
    key lift local_bit (linked σ hw) (four_degree σ w)

lemma city_card (k n : ℕ) :
    Fintype.card (City k n) = 18*k*(inner+2)*n := by
  rw [Fintype.card_prod,Fintype.card_prod,node_card,Fintype.card_bool,Fintype.card_fin]
  ring

theorem tour_cost [NeZero k] [NeZero n] {t : Twists k n}
    (hw : Connected w) (ht : standard w t) (hz : threshold k n * Z w σ t < 1)
    (C : Tour (City k n)) :
    minimum k n ≤ C.cost ((family σ hw).dist t) := by
  let : DecidableEq (Edge k n) := Classical.typeDecidableEq _
  obtain ⟨m,hm,he⟩ := expand_weighted ((family σ hw).routes t) C
  exact le_trans (walk_cost ht hz hm) he.le

end Typical
