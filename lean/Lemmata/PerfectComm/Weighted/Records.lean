module

public import Lemmata.PerfectComm.Weighted.Batch

/-! The recorded sparse sets may overlap. A greedy representative removes
all records containing it in its color. After k or more new records per
representative there are at most C names in a list of length at most C*k.
This version allows an extra linear factor in k in the degree estimate. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Weighted
open Finset Classical
variable {α : Type} {G : SimpleGraph α} {P : Promise α}
  {k C n t : ℕ} {d : ℝ}

abbrev Logbook (α : Type) := List (Bool × Finset α)

def hits (b : Bool) (x : α) : Logbook α → ℕ
  | [] => 0
  | (c,D) :: l => (if b = c ∧ x ∈ D then 1 else 0) + hits b x l

def Bounded (G : SimpleGraph α) (d : ℝ) (l : Logbook α) :=
  ∀ b D, (b,D) ∈ l → ∀ x ∈ D, ((nbr (color G b) D x).card : ℝ) ≤ d

variable {l : Logbook α}

lemma hits_nil (b : Bool) (x : α) : hits b x [] = 0 := rfl

lemma hits_le (l : Logbook α) (b : Bool) (x : α) : hits b x l ≤ l.length := by
  induction l with
  | nil => simp [hits]
  | cons i l ih =>
    rcases i with ⟨c,D⟩
    simp only [hits,List.length_cons]
    split <;> omega

lemma Bounded.add {D : Finset α} {b : Bool} (h : Bounded G d l)
    (lo : ∀ x ∈ D, ((nbr (color G b) D x).card : ℝ) ≤ d) :
    Bounded G d ((b,D)::l) := by
  intro c E he
  rcases List.mem_cons.mp he with eq | hl
  · cases eq; exact lo
  · exact h c E hl

lemma Bounded.tail {i : Bool × Finset α} (h : Bounded G d (i::l)) : Bounded G d l :=
  fun b D hd => h b D (List.mem_cons.mpr (.inr hd))

lemma real_union (X Y : Finset α) :
    ((X ∪ Y).card : ℝ) ≤ (X.card : ℝ) + (Y.card : ℝ) := by
  exact_mod_cast card_union_le X Y

/-- Removed records pay for all possible neighbors of the named vertex
which would lose an incidence when the logbook is shortened. -/
lemma strip (bound : Bounded G d l) (b : Bool) (x : α) :
    ∃ l' : Logbook α, ∃ Y : Finset α,
      Bounded G d l' ∧ l'.length + hits b x l = l.length ∧
      (Y.card : ℝ) ≤ (hits b x l : ℝ) * d ∧
      ∀ y, (color G b).Adj x y → y ∉ Y → hits b y l' = hits b y l := by
  induction l with
  | nil => exact ⟨[],∅,bound,rfl,by simp [hits],fun _ _ _ => rfl⟩
  | cons i l ih =>
    obtain ⟨c,D⟩ := i
    obtain ⟨m,Y,low,len,small,same⟩ := ih bound.tail
    by_cases incl : b = c ∧ x ∈ D
    · obtain ⟨rfl,xd⟩ := incl
      let H := nbr (color G b) D x
      have hs : (H.card : ℝ) ≤ d := bound _ _ (by simp) _ xd
      refine ⟨m,Y ∪ H,low,?_,?_,?_⟩
      · simp only [hits,xd,true_and,ite_true,List.length_cons]; omega
      · simp only [hits,xd,true_and,ite_true]
        push_cast
        linarith only [real_union Y H,small,hs]
      · intro y xy yn
        have ny : y ∉ Y := fun h => yn (mem_union.mpr (.inl h))
        have nd : y ∉ D := fun h => yn (mem_union.mpr (.inr (mem_nbr.mpr ⟨h,xy⟩)))
        simp [hits,nd,same y xy ny]
    · refine ⟨(c,D)::m,Y,low.add (bound c D (by simp)),?_,?_,?_⟩
      · simp only [hits,ite_eq_right incl,List.length_cons]; omega
      · simpa only [hits,ite_eq_right incl,zero_add] using small
      · intro y xy yn
        simp only [hits,same y xy yn]

def Captures (P : Promise α) (l : Logbook α) (b : Bool) (k : ℕ) (Y : Finset α) :=
  ∀ K S, P K S → ∀ y, y ∈ K → y ∈ S → k ≤ hits b y l → y ∈ Y

/-- Send a bounded number of names in a single color. A match ends the
protocol. Otherwise, pass a publicly bounded set of candidates to the
continuation. -/
lemma names [Fintype α] (hn : Fintype.card α ≤ 2^n) (b : Bool) (pk : 0 < k)
    (pd : 0 ≤ d) (legal : P ≤ game G) (bound : Bounded G d l)
    (len : l.length ≤ C*k)
    (cont : ∀ Q : Promise α, Q ≤ P → ∀ Y : Finset α, (Y.card : ℝ) ≤ l.length * d →
      Captures Q l b k Y → Can Q t) :
    Can P (C*(n+2) + t) := by
  induction C generalizing l P with
  | zero =>
    rw [zero_mul,zero_add]
    apply cont P le_rfl ∅ (by simp; positivity)
    intro K S hp y yk ys hh
    have := hits_le l b y
    rw [zero_mul] at len
    omega
  | succ C ih =>
    rw [Nat.succ_mul,add_comm (C*(n+2)),add_assoc]
    apply ask_name b (fun x => k ≤ hits b x l) hn
    · apply Can.pad (a:=t) _ (by omega)
      apply cont _ (fun _ _ h => h.1) ∅ (by simp; positivity)
      rintro K S ⟨_,miss⟩ y yk ys hy
      exact (miss ⟨y,common_side yk ys b,hy⟩).elim
    · intro x hx
      obtain ⟨m,Y,low,eq,small,same⟩ := strip bound b x
      rw [Nat.succ_mul] at len
      have ml : m.length ≤ C*k := by omega
      refine ih (P:=fun K S => P K S ∧ x ∈ side b K S ∧ x ∉ side (!b) K S)
        (fun K S h => legal K S h.1) low ml ?_
      intro Q hQ Z zs cap
      apply cont Q (fun K S h => (hQ K S h).1) (Y ∪ Z)
      · rw [← eq,Nat.cast_add]
        linarith only [small,zs,real_union Y Z]
      · intro K S hp y yk ys hy
        apply mem_union.mpr
        by_cases yy : y ∈ Y
        · exact .inl yy
        · obtain ⟨orig,own,no⟩ := hQ K S hp
          have ne : x ≠ y := by rintro rfl; exact no (common_side yk ys (!b))
          have adj := side_clique (legal K S orig) b own (common_side yk ys b) ne
          exact .inr (cap K S hp y yk ys (by rwa [same y adj yy]))

def freq (l : Logbook α) (x : α) := hits true x l + hits false x l
def weight (l : Logbook α) (x : α) := 1 / (2:ℝ)^(freq l x)

lemma weight_nn (l : Logbook α) : NN (weight l) := fun x => by unfold weight; positivity

lemma weight_le (l : Logbook α) (x : α) : weight l x ≤ 1 := by
  unfold weight
  rw [div_le_iff₀ (by positivity),one_mul]
  exact one_le_pow₀ (by norm_num)

lemma freq_add (l : Logbook α) (b : Bool) (D : Finset α) (x : α) :
    freq ((b,D)::l) x = freq l x + if x ∈ D then 1 else 0 := by
  cases b <;> by_cases h : x ∈ D <;> simp [freq,hits,h] <;> omega

lemma weight_add (l : Logbook α) (b : Bool) (D : Finset α) (x : α) :
    weight ((b,D)::l) x = weight l x - (if x ∈ D then weight l x / 2 else 0) := by
  unfold weight
  rw [freq_add]
  by_cases h : x ∈ D
  · simp only [ite_eq_left h,pow_succ]
    field_simp
    ring
  · simp [h]

lemma mass_add (l : Logbook α) (b : Bool) {D V : Finset α} (dv : D ⊆ V) :
    mass (weight ((b,D)::l)) V = mass (weight l) V - mass (weight l) D / 2 := by
  have filt : (V.filter fun x => x ∈ D) = D := by
    ext x
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun h => dv h
  unfold mass
  simp only [weight_add,sum_sub_distrib,← sum_filter,filt,sum_div]

end Lemmata.PerfectComm.Weighted
