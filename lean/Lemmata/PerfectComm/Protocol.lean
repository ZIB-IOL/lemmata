module

public import Lemmata.PerfectComm.Choice

/-! Communication with a promise. Each message depends only on the indicated
player's input and the preceding public transcript. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm
open Finset Classical
variable {α : Type}

abbrev Promise (α : Type) := Finset α → Finset α → Prop
def side (b : Bool) (K S : Finset α) := if b then K else S

/-- A deterministic bit protocol for disjointness on P. The constructor ask
groups a fixed number of consecutive bits into a single message. -/
inductive Can : Promise α → ℕ → Prop
  | leaf {P : Promise α} (z : Prop) (h : ∀ K S, P K S → (Disjoint K S ↔ z)) : Can P 0
  | ask {P : Promise α} {a b : ℕ} (who : Bool)
      (msg : Finset α → Fin (2^a))
      (children : ∀ i, Can (fun K S => P K S ∧ msg (side who K S) = i) b) :
      Can P (a+b)
  | weaken {P Q : Promise α} {a b : ℕ} (h : Can P a)
      (sub : Q ≤ P) (cost : a ≤ b) : Can Q b

lemma Can.pad {P : Promise α} {a b : ℕ} (h : Can P a) (cost : a ≤ b) : Can P b :=
  h.weaken le_rfl cost

lemma vacuous {P : Promise α} {b : ℕ} (h : ∀ K S, ¬ P K S) : Can P b :=
  (Can.leaf True (P:=P) (fun K S hp => (h K S hp).elim)).pad (Nat.zero_le _)

def Inside (P : Promise α) (V : Finset α) : Prop :=
  ∀ K S, P K S → ∀ y, y ∈ K → y ∈ S → y ∈ V

def Legal (P : Promise α) (A : Bool → RelationOn α) : Prop :=
  ∀ K S, P K S → ∀ b x, x ∈ side b K S → ∀ y, y ∈ K → y ∈ S → x ≠ y → A b x y

lemma inside_empty {P : Promise α} {V : Finset α} (hin : Inside P V)
    (h : V.card = 0) : Can P 0 := by
  apply Can.leaf True
  intro K S hp
  simp only [iff_true, disjoint_left]
  intro y yk ys
  have := hin K S hp y yk ys
  simp [card_eq_zero.mp h] at this

/-- Only the restricted promise matters after the message is fixed. -/
private lemma send_choice {P : Promise α} {b : Bool} {a c : ℕ}
    (T : Finset α) (label : α → Fin (2^a))
    (h0 : Can (fun K S => P K S ∧ ¬∃ x ∈ T, x ∈ side b K S) c)
    (h1 : ∀ x ∈ T, Can (fun K S => P K S ∧
       ∃ z ∈ T, z ∈ side b K S ∧ label z = label x) c) : Can P ((a+1)+c) := by
  let msg (I : Finset α) : Fin (2^(a+1)) :=
    if h : ∃ x ∈ T, x ∈ I then
      ⟨(label h.choose).val + 1, by
        have := (label h.choose).isLt
        rw [pow_succ]; omega⟩
    else ⟨0, by positivity⟩
  apply Can.ask b msg
  intro i
  by_cases zero : i.val = 0
  · apply h0.weaken _ le_rfl
    rintro K S ⟨hP,h⟩
    refine ⟨hP,fun hx => ?_⟩
    have := congrArg Fin.val h
    simp [msg,hx,zero] at this
  by_cases ex : ∃ x ∈ T, (label x).val+1 = i.val
  · obtain ⟨x,xt,xi⟩ := ex
    apply (h1 x xt).weaken _ le_rfl
    rintro K S ⟨hP,h⟩
    refine ⟨hP,?_⟩
    have hh := congrArg Fin.val h
    by_cases hz : ∃ z ∈ T, z ∈ side b K S
    · refine ⟨hz.choose,hz.choose_spec.1,hz.choose_spec.2,Fin.ext ?_⟩
      simp only [msg,dite_eq_left hz] at hh
      omega
    · simp [msg,hz] at hh
      exact (zero hh.symm).elim
  · apply vacuous
    rintro K S ⟨_,h⟩
    have hh := congrArg Fin.val h
    by_cases hz : ∃ z ∈ T, z ∈ side b K S
    · apply ex
      refine ⟨hz.choose,hz.choose_spec.1,?_⟩
      simpa only [msg,dite_eq_left hz] using hh
    · simp [msg,hz] at hh
      exact zero hh.symm

private lemma send_name [Fintype α] {P : Promise α} {N c : ℕ} {b : Bool}
    (hN : Fintype.card α ≤ 2^N) (T : α → Prop)
    (h : ∀ K S, P K S → ∃ z, T z ∧ z ∈ side b K S)
    (sub : ∀ z, T z → Can (fun K S => P K S ∧ z ∈ side b K S) c) :
    Can P (N+c) := by
  let name (z : α) : Fin (2^N) :=
    ⟨(Fintype.equivFin α z).val, (Fintype.equivFin α z).isLt.trans_le hN⟩
  let msg (I : Finset α) : Fin (2^N) :=
    if p : ∃ z, T z ∧ z ∈ I then name p.choose else ⟨0,by positivity⟩
  apply Can.ask b msg
  intro i
  by_cases ex : ∃ z, T z ∧ name z = i
  · obtain ⟨z,tz,hi⟩ := ex
    apply (sub z tz).weaken _ le_rfl
    rintro K S ⟨hp,hm⟩
    have ht := h K S hp
    simp only [msg,dite_eq_left ht] at hm
    have he : ht.choose = z := (Fintype.equivFin α).injective
      (Fin.ext (congrArg (fun u : Fin (2^N) => u.val) (hm.trans hi.symm)))
    exact ⟨hp, he ▸ ht.choose_spec.2⟩
  · apply vacuous
    rintro K S ⟨hp,hm⟩
    have ht := h K S hp
    apply ex
    exact ⟨ht.choose,ht.choose_spec.1,by simpa only [msg,dite_eq_left ht] using hm⟩

private lemma compare_name {P : Promise α} {b : Bool} {c : ℕ} (z : α)
    (sub : Can (fun K S => P K S ∧ z ∈ side b K S ∧ z ∉ side (!b) K S) c) :
    Can (fun K S => P K S ∧ z ∈ side b K S) (1+c) := by
  let msg (I : Finset α) : Fin (2^1) := if z ∈ I then 1 else 0
  apply Can.ask (!b) msg
  intro i
  by_cases hi : i = 1
  · apply Can.pad (a:=0) _ (Nat.zero_le _)
    apply Can.leaf False
    rintro K S ⟨⟨_,own⟩,ans⟩
    have other : z ∈ side (!b) K S := by
      by_contra h
      simp [msg,h,hi] at ans
    simp only [iff_false]
    intro dis
    cases b
    · exact disjoint_left.mp dis other own
    · exact disjoint_left.mp dis own other
  · apply sub.weaken _ le_rfl
    rintro K S ⟨⟨h,own⟩,ans⟩
    refine ⟨h,own,fun hother => hi ?_⟩
    simpa [msg,hother] using ans.symm

/-- If the script fails, only its labels have been sent. On success we pay
for the names in reverse order, adding one error set per name. -/
theorem attempt [Fintype α] {A : Bool → RelationOn α}
    {V : Finset α} {r D N q : ℕ} (L : ∀ b, Labels V (A b) r D)
    (hN : Fintype.card α ≤ 2^N)
    {bs : List Bool} {P : Promise α} {W : α → Prop} {budget : ℕ}
    (legal : Legal P A) (inside : Inside P V)
    (win : ForceAt q V (fun b => (L b).pred) r bs W)
    (pay : bs.length * (N+1) ≤ budget)
    (miss : ∀ Q : Promise α, Q ≤ P → ∀ T : Finset α, T ⊆ V →
      V.card ≤ q*r*T.card → Inside Q (V \ T) → Can Q budget)
    (success : ∀ Q : Promise α, Q ≤ P → ∀ U : Finset α, r*U.card ≤ (bs.length+1)*V.card →
      (∀ K S, Q K S → ∀ y, y ∈ K → y ∈ S → W y → y ∈ U) →
      Can Q (budget - bs.length * (N+1))) :
    Can P (bs.length * (D+1) + budget) := by
  induction bs generalizing P W with
  | nil =>
    simp only [ForceAt,num_eq] at win
    simp only [List.length_nil,zero_mul,zero_add,tsub_zero,one_mul] at success ⊢
    exact success P le_rfl _ win (fun K S hp y yk ys hy =>
      mem_filter.mpr ⟨inside K S hp y yk ys,hy⟩)
  | cons b bs ih =>
    let Z (x : α) := ForceAt q V (fun i => (L i).pred) r bs (keep W (L b).pred x)
    let T := V.filter Z
    let label (x : α) : Fin (2^D) := ⟨(L b).code x, (L b).bound x⟩
    have big : V.card ≤ q*r*T.card := by
      rw [ForceAt,num_eq] at win
      exact win
    simp only [List.length_cons, Nat.succ_mul] at pay success ⊢
    rw [show bs.length * (D + 1) + (D + 1) + budget =
      (D+1) + (bs.length * (D+1) + budget) by omega]
    apply send_choice (b:=b) T label
    · apply Can.pad (a:=budget) _ (by omega)
      apply miss _ (fun _ _ hp => hp.1) T (filter_subset ..) big
      intro K S hp y yk ys
      apply mem_sdiff.mpr
      refine ⟨inside K S hp.1 y yk ys,fun yt => hp.2 ⟨y,yt,?_⟩⟩
      cases b
      · exact ys
      · exact yk
    · intro x xt
      let P' : Promise α := fun K S => P K S ∧ ∃ z ∈ T, z ∈ side b K S ∧ label z = label x
      have sub : P' ≤ P := fun _ _ hp => hp.1
      refine ih (P:=P') (W:=keep W (L b).pred x)
        (fun K S hp => legal K S hp.1) (fun K S hp => inside K S hp.1)
        (mem_filter.mp xt).2 (by omega) (fun Q hQ => miss Q (hQ.trans sub)) ?_
      intro Q hQ U hU cap
      let Good (z : α) := z ∈ T ∧ label z = label x
      have existsName : ∀ K S, Q K S → ∃ z, Good z ∧ z ∈ side b K S := by
        intro K S hp
        obtain ⟨z,hz,zi,hh⟩ := (hQ K S hp).2
        exact ⟨z,⟨hz,hh⟩,zi⟩
      apply Can.pad (a:=N+(1+(budget-(bs.length*(N+1)+(N+1))))) _ (by omega)
      apply send_name hN Good existsName
      intro z hz
      apply compare_name z
      have same := (L b).same z x (congrArg Fin.val hz.2)
      let E := V.filter (fun y => A b z y ∧ ¬(L b).pred z y)
      have small : r*E.card ≤ V.card := by
        have h := (L b).errors z
        rw [num_eq] at h
        convert h using 2
        congr 1
        ext y
        simp [E]
      apply success _ (fun K S hp => sub K S (hQ K S hp.1)) (U ∪ E)
      · have hb := Nat.mul_le_mul_left r (card_union_le U E)
        rw [mul_add] at hb
        rw [Nat.succ_mul] at hU
        omega
      · intro K S hp y yk ys wy
        have hP := sub K S (hQ K S hp.1)
        apply mem_union.mpr
        by_cases hy : (L b).pred z y
        · exact Or.inl (cap K S hp.1 y yk ys ⟨wy, same ▸ hy⟩)
        · exact Or.inr (mem_filter.mpr ⟨inside K S hP y yk ys,
            legal K S hP b z hp.2.1 y yk ys (by
              intro hzy; apply hp.2.2; subst y; cases b
              · exact yk
              · exact ys),hy⟩)

end Lemmata.PerfectComm
