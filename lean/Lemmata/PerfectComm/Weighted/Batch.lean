module

public import Lemmata.PerfectComm.Weighted.Alternative

/-! Communication primitives. A batch contains a public string of possible
default steps. The two first-deviation indices cost one message per player. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Weighted
open Finset Classical
variable {α : Type} {P : Promise α} {G : SimpleGraph α}
  {A B : Finset α} {n t e : ℕ} {b : Bool}

def Batch (P : Promise α) (n t : ℕ) :=
  ∃ f : Bool → Finset α → ℕ, (∀ b I, f b I < n) ∧
    ∀ i : Bool → ℕ, Can (fun K S => P K S ∧ ∀ b, f b (side b K S) = i b) t

lemma Batch.stop (h : Can P t) : Batch P (n+1) t :=
  ⟨fun _ _ => 0,fun _ _ => Nat.succ_pos _,fun _ => h.weaken (fun _ _ hp => hp.1) le_rfl⟩

lemma Batch.prepend (b : Bool) (test : Finset α → Prop)
    (early : Can (fun K S => P K S ∧ test (side b K S)) t)
    (later : Batch (fun K S => P K S ∧ ¬test (side b K S)) n t) :
    Batch P (n+1) t := by
  obtain ⟨f,lt,rest⟩ := later
  let msg (u : Bool) (I : Finset α) := if u = b ∧ test I then 0 else f u I + 1
  refine ⟨msg,?_,?_⟩
  · intro u I
    unfold msg
    split
    · exact Nat.succ_pos _
    · exact Nat.succ_lt_succ (lt u I)
  intro i
  by_cases first : i b = 0
  · apply early.weaken _ le_rfl
    rintro K S ⟨hp,h⟩
    refine ⟨hp,?_⟩
    by_contra no
    have := h b
    simp [msg,no,first] at this
  · apply (rest (fun u => i u - 1)).weaken _ le_rfl
    rintro K S ⟨hp,h⟩
    have no : ¬test (side b K S) := by
      intro yes
      exact first (by simpa [msg,yes] using (h b).symm)
    refine ⟨⟨hp,no⟩,?_⟩
    intro u
    have hne : ¬(u = b ∧ test (side u K S)) := by rintro ⟨rfl,hu⟩; contradiction
    rw [← h u]
    simp [msg,hne]

lemma Batch.send (h : Batch P n t) (cap : n ≤ 2^e) : Can P (e + (e + t)) := by
  obtain ⟨f,lt,rest⟩ := h
  let g (b : Bool) (I : Finset α) : Fin (2^e) := ⟨f b I,(lt b I).trans_le cap⟩
  apply Can.ask true (g true)
  intro i
  apply Can.ask false (g false)
  intro j
  apply (rest (fun b => if b then i.val else j.val)).weaken _ le_rfl
  rintro K S ⟨⟨hp,hi⟩,hj⟩
  refine ⟨hp,?_⟩
  intro b
  cases b
  · exact congrArg Fin.val hj
  · exact congrArg Fin.val hi

lemma common_side {K S : Finset α} {y : α} (yk : y ∈ K) (ys : y ∈ S) (b : Bool) :
    y ∈ side b K S := by cases b <;> assumption

lemma side_clique {K S : Finset α} (hg : game G K S) (b : Bool)
    {x y : α} (hx : x ∈ side b K S) (hy : y ∈ side b K S) (ne : x ≠ y) :
    (color G b).Adj x y := by
  cases b
  · exact (G.compl_adj _ _).mpr ⟨ne,hg.2 hx hy ne⟩
  · exact hg.1 hx hy ne

lemma delete_left {V : Finset α} (hin : Inside P V) (b : Bool) (A : Finset α) :
    Inside (fun K S => P K S ∧ Disjoint (side b K S) A) (V \ A) := by
  rintro K S ⟨hp,miss⟩ y yk ys
  exact mem_sdiff.mpr ⟨hin K S hp y yk ys,
    disjoint_left.mp miss (common_side yk ys b)⟩

lemma delete_right {V : Finset α} (hin : Inside P V) (legal : P ≤ game G)
    (anti : Anti (color G b) A B) :
    Inside (fun K S => P K S ∧ ¬Disjoint (side b K S) A) (V \ B) := by
  rintro K S ⟨hp,hit⟩ y yk ys
  refine mem_sdiff.mpr ⟨hin K S hp y yk ys,?_⟩
  intro yb
  obtain ⟨x,hx,xa⟩ := not_disjoint_iff.mp hit
  have h := anti x xa y yb
  exact other h (side_clique (legal K S hp) b hx (common_side yk ys b) h.ne)

/-- A vertex name or a sentinel from the chosen side, followed by the
membership check by the other side. -/
lemma ask_name [Fintype α] (b : Bool) (T : α → Prop)
    (hn : Fintype.card α ≤ 2^n)
    (miss : Can (fun K S => P K S ∧ ¬ ∃ x ∈ side b K S, T x) t)
    (next : ∀ x, T x → Can (fun K S =>
      P K S ∧ x ∈ side b K S ∧ x ∉ side (!b) K S) t) :
    Can P ((n+2) + t) := by
  let pick (I : Finset α) : Option α :=
    if h : ∃ x ∈ I, T x then some h.choose else none
  have enough : Fintype.card (Option α) ≤ 2^(n+1) := by
    rw [Fintype.card_option,pow_succ]
    have : 0 < (2:ℕ)^n := by positivity
    omega
  let encode (o : Option α) : Fin (2^(n+1)) :=
    ⟨(Fintype.equivFin (Option α) o).val,(Fintype.equivFin (Option α) o).isLt.trans_le enough⟩
  have inj : Function.Injective encode := by
    intro x y he
    exact (Fintype.equivFin (Option α)).injective (Fin.ext (congrArg (fun i : Fin (2^(n+1)) => i.val) he))
  rw [show n + 2 + t = n + 1 + (1+t) by omega]
  apply Can.ask b (fun I => encode (pick I))
  intro i
  by_cases has : ∃ x, T x ∧ encode (some x) = i
  · obtain ⟨x,tx,hi⟩ := has
    have name (I : Finset α) (e : encode (pick I) = i) : x ∈ I := by
      have eq := inj (e.trans hi.symm)
      by_cases hh : ∃ y ∈ I, T y
      · have he : hh.choose = x := by simpa [pick,hh] using eq
        exact he ▸ hh.choose_spec.1
      · simp [pick,hh] at eq
    let msg (I : Finset α) : Fin (2^1) := if x ∈ I then 1 else 0
    apply Can.ask (!b) msg
    intro j
    by_cases hit : j = 1
    · apply Can.pad (a:=0) _ (Nat.zero_le _)
      apply Can.leaf False
      rintro K S ⟨⟨_,e⟩,m⟩
      have one := name _ e
      have two : x ∈ side (!b) K S := by
        by_contra h
        simp [msg,h,hit] at m
      simp only [iff_false]
      intro dis
      cases b
      · exact disjoint_left.mp dis two one
      · exact disjoint_left.mp dis one two
    · apply (next x tx).weaken _ le_rfl
      rintro K S ⟨⟨hp,e⟩,m⟩
      refine ⟨hp,name _ e,fun h => hit ?_⟩
      simpa [msg,h] using m.symm
  · apply miss.weaken _ (by omega)
    rintro K S ⟨hp,e⟩
    refine ⟨hp,fun h => has ⟨h.choose,h.choose_spec.2,?_⟩⟩
    simpa only [pick,dite_eq_left h] using e

end Lemmata.PerfectComm.Weighted
