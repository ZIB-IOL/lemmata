module

public import Lemmata.PerfectComm.Patterns
public import Lemmata.PerfectComm.Choice

/-! Greedy embedding when no short sequence succeeds. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.General
open Finset Classical Function
variable {α : Type} {h : ℕ}

private def script (B : Template) (k j : ℕ) :=
  (List.range' k (j-k)).map (fun i => B i j)

private def avail (B : Template) (P : Bool → RelationOn α)
    (k : ℕ) (f : Word α h) (j : Fin h) (x : α) :=
  ∀ i : Fin h, i.val < k → P (B i j) (f i) x

private def alive (V : Finset α) (B : Template) (P : Bool → RelationOn α)
    (r k : ℕ) (f : Word α h) : Prop :=
  ∀ j : Fin h,
    (j.val < k → avail B P j.val f j (f j)) ∧
    (k ≤ j.val → ¬ForceAt (2*h) V P r (script B k j) (avail B P k f j))

private theorem plenty {V : Finset α} {r : ℕ} (W : α → Prop) (bad : Fin h → α → Prop)
    (hp : 0 < h) (hw : V.card < r*num V W)
    (low : ∀ j, 2*h*r*num V (bad j) < V.card) :
    V.card ≤ 2*r*num V (fun x => W x ∧ ∀ j, ¬bad j x) := by
  let T (x : α) := W x ∧ ∀ j, ¬bad j x
  have cover : num V W ≤ num V T + ∑ j, num V (bad j) := by
    unfold num
    rw [sum_comm (s:=univ) (t:=V),← sum_add_distrib]
    apply sum_le_sum
    intro x _
    by_cases w : W x
    · by_cases b : ∀ j, ¬bad j x
      · simp [bit,T,w,b]
      push Not at b
      obtain ⟨j,hj⟩ := b
      have t := single_le_sum (s:=univ) (f:=fun i => bit (bad i x))
        (fun _ _ => Nat.zero_le _) (mem_univ j)
      exact le_trans (by simp [bit,w,hj] : bit (W x) ≤ bit (bad j x))
        (t.trans (Nat.le_add_left ..))
    · simp [bit,w]
  have lowSum : 2*h*r*(∑ j, num V (bad j)) ≤ h * V.card := by
    rw [mul_sum]
    simpa using sum_le_sum (s:=univ) (fun j _ => (low j).le)
  rw [show 2*h*r = h*(2*r) by ring,mul_assoc] at lowSum
  have small := Nat.le_of_mul_le_mul_left lowSum hp
  have bound := Nat.mul_le_mul_left r cover
  rw [mul_add] at bound
  rw [mul_assoc] at small
  change V.card ≤ 2*r*num V T
  rw [mul_assoc]
  omega

private lemma extend {B : Template} {V : Finset α} {P : Bool → RelationOn α}
    {r k : ℕ} {f : Word α h} (hk : k < h) (ha : alive V B P r k f) :
    V.card ≤ 2*r*num V (fun x => alive V B P r (k+1) (update f ⟨k,hk⟩ x)) := by
  let i : Fin h := ⟨k,hk⟩
  let bad (j : Fin h) (x : α) := k < j.val ∧
    ForceAt (2*h) V P r (script B (k+1) j) (keep (avail B P k f j) (P (B k j)) x)
  have hw : V.card < r*num V (avail B P k f i) := by
    have := (ha i).2 le_rfl
    simpa [i,script,ForceAt] using this
  have low (j : Fin h) : 2*h*r*num V (bad j) < V.card := by
    by_cases hj : k < j.val
    · have eq : script B k j = B k j :: script B (k+1) j := by
        unfold script
        rw [show j.val-k = j.val-(k+1)+1 by omega,List.range'_succ,List.map_cons]
      have hh := (ha j).2 hj.le
      rw [eq,ForceAt,not_le] at hh
      simpa only [bad,hj,true_and] using hh
    · have := lt_of_le_of_lt (Nat.zero_le _) hw
      have : 0 < V.card := by
        by_contra hv
        have := num_le V (avail B P k f i)
        have eq : V.card = 0 := by omega
        have nz : num V (avail B P k f i) = 0 := by omega
        rw [nz,mul_zero] at hw
        omega
      simpa [bad,hj,num,bit] using this
  refine (plenty _ bad (by omega) hw low).trans (Nat.mul_le_mul_left _ (num_mono ?_))
  rintro x _ ⟨hx,avoid⟩ j
  constructor
  · intro hj a al
    have ai : a ≠ i := by intro e; have : a.val = k := congrArg Fin.val e; omega
    rw [update_of_ne ai]
    by_cases ji : j = i
    · subst j; rw [update_self]; exact hx a al
    · rw [update_of_ne ji]
      have lt : j.val < k := by have : j.val ≠ k := fun he => ji (Fin.ext he); omega
      exact (ha j).1 lt a al
  · intro hj hbad
    apply avoid j
    refine ⟨hj,?_⟩
    have eq : avail B P (k+1) (update f i x) j = keep (avail B P k f j) (P (B k j)) x := by
      funext y
      apply propext
      constructor
      · intro hh
        constructor
        · intro a ak
          have ai : a ≠ i := fun e => (ne_of_lt ak) (congrArg Fin.val e)
          simpa only [update_of_ne ai] using hh a (by omega)
        · simpa only [update_self] using hh i (Nat.lt_succ_self k)
      · rintro ⟨old,last⟩ a al
        by_cases ai : a = i
        · subst a; rw [update_self]; exact last
        · rw [update_of_ne ai]
          exact old a (by have : a.val ≠ k := fun he => ai (Fin.ext he); omega)
    rw [← eq]
    exact hbad

private lemma grow {B : Template} {V : Finset α} {P : Bool → RelationOn α}
    {r : ℕ} (pos : 0 < V.card) (k : ℕ) (hk : k < h) :
    num (box V h) (alive V B P r k) ≤ 2*r*num (box V h) (alive V B P r (k+1)) := by
  let i : Fin h := ⟨k,hk⟩
  have step (f : Word α h) : V.card * bit (alive V B P r k f) ≤
      2*r*∑ x ∈ V, bit (alive V B P r (k+1) (update f i x)) := by
    by_cases yes : alive V B P r k f
    · rw [show bit (alive V B P r k f) = 1 by simp [bit,yes], mul_one]
      exact extend hk yes
    · simp [bit,yes]
  have hsum := sum_le_sum (s:=box V h) (fun f _ => step f)
  rw [← mul_sum, ← mul_sum,resample V i (fun g => bit (alive V B P r (k+1) g)),
      mul_left_comm (2*r) V.card] at hsum
  exact Nat.le_of_mul_le_mul_left hsum pos

theorem script_exists {V : Finset α} {P : Bool → RelationOn α} {r : ℕ}
    (B : Template) (pos : 0 < V.card)
    (few : (2*r)^h * num (box V h) (Fits B P) < V.card^h) :
    ∃ bs : List Bool, bs.length ≤ h ∧ ForceAt (2*h) V P r bs (fun _ => True) := by
  by_contra! hno
  have start (f : Word α h) : alive V B P r 0 f := by
    intro j
    refine ⟨fun hj => (Nat.not_lt_zero _ hj).elim,fun _ => ?_⟩
    have eq : avail B P 0 f j = (fun _ => True) := by funext x; simp [avail]
    rw [eq]
    exact hno _ (by simp [script])
  have step (k : ℕ) (hk : k ≤ h) :
      V.card^h ≤ (2*r)^k * num (box V h) (alive V B P r k) := by
    induction k with
    | zero => simp [num,bit,start]
    | succ k ih =>
      rw [pow_succ,mul_assoc]
      exact (ih (by omega)).trans (Nat.mul_le_mul_left _ (grow pos k hk))
  apply few.not_ge
  refine (step h le_rfl).trans (Nat.mul_le_mul_left _ (num_mono ?_))
  intro f _ ha i j ij
  exact (ha j).1 j.isLt i ij

end Lemmata.PerfectComm.General
