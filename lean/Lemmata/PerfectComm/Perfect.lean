module

public import Lemmata.PerfectComm.Bound

/-! Perfection in its coloring definition, the five-cycle obstruction and
a proof of the integer weighted coloring property. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm
open Finset Classical
variable {α : Type} {G : SimpleGraph α}

/-- Every induced subgraph whose cliques have size at most k admits a proper
coloring with colors in {0,...,k-1}. Colors outside U are immaterial. -/
def Perfect (G : SimpleGraph α) : Prop :=
  ∀ (U : Finset α) (k : ℕ),
    (∀ K : Finset α, K ⊆ U → G.IsClique (K : Set α) → K.card ≤ k) →
    ∃ f : α → ℕ, (∀ x ∈ U, f x < k) ∧
      ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → f x ≠ f y

lemma num_inter (K S : Finset α) :
    num K (fun x => x ∈ S) = (K ∩ S).card := by
  rw [num_eq]
  congr 1
  ext x
  simp

theorem Perfect.noPentagon (pg : Perfect G) : NoPentagon G := by
  intro a b c d e hab hac had hae hbc hbd hbe hcd hce hde ab bc cd de ae ac ad bd be ce
  let U : Finset α := {a,b,c,d,e}
  have bound : ∀ K : Finset α, K ⊆ U → G.IsClique (K : Set α) → K.card ≤ 2 := by
    intro K sub kl
    have H (u v : α) (ne : u ≠ v) (no : ¬G.Adj u v) : bit (u ∈ K) + bit (v ∈ K) ≤ 1 := by
      have hh : u ∈ K → v ∈ K → False := fun x y => no (kl x y ne)
      by_cases x : u ∈ K <;> by_cases y : v ∈ K <;> first | exact (hh x y).elim | simp [bit,x,y]
    have h1 := H a c hac ac
    have h2 := H a d had ad
    have h3 := H b d hbd bd
    have h4 := H b e hbe be
    have h5 := H c e hce ce
    have eq : K.card = num U (fun x => x ∈ K) := by
      rw [num_inter, inter_eq_right.mpr sub]
    rw [eq]
    unfold num U
    simp only [sum_insert (show a ∉ ({b,c,d,e} : Finset α) by simp [hab,hac,had,hae]),
      sum_insert (show b ∉ ({c,d,e} : Finset α) by simp [hbc,hbd,hbe]),
      sum_insert (show c ∉ ({d,e} : Finset α) by simp [hcd,hce]),
      sum_insert (show d ∉ ({e} : Finset α) by simp [hde]), sum_singleton]
    omega
  obtain ⟨f,less,proper⟩ := pg U 2 bound
  have ha : a ∈ U := by simp [U]
  have hb : b ∈ U := by simp [U]
  have hc : c ∈ U := by simp [U]
  have hd : d ∈ U := by simp [U]
  have he : e ∈ U := by simp [U]
  have := less a ha
  have := less b hb
  have := less c hc
  have := less d hd
  have := less e he
  have := proper a ha b hb ab
  have := proper b hb c hc bc
  have := proper c hc d hd cd
  have := proper d hd e he de
  have := proper a ha e he ae
  omega

theorem perfect_communication [Fintype α] (pg : Perfect G) :
    Can (game G) (bits (Fintype.card α)) :=
  induced_five_cycle_free pg.noPentagon

lemma one_common {K S : Finset α} (hk : G.IsClique (K : Set α))
    (hs : G.IsIndepSet (S : Set α)) : num K (fun x => x ∈ S) ≤ 1 := by
  rw [num_inter,card_le_one]
  intro a ha b hb
  obtain ⟨ak,as'⟩ := mem_inter.mp ha
  obtain ⟨bk,bs⟩ := mem_inter.mp hb
  exact by_contra fun h => hs as' bs h (hk ak bk h)

def Load (G : SimpleGraph α) (w : α → ℕ) (k : ℕ) : Prop :=
  ∀ K : Finset α, G.IsClique (K : Set α) → (∑ x ∈ K, w x) ≤ k

def Coloring (G : SimpleGraph α) (w : α → ℕ) (k : ℕ) : Prop :=
  ∃ S : ℕ → Finset α, (∀ i ∈ range k, G.IsIndepSet (S i : Set α)) ∧
    ∀ x, w x = ∑ i ∈ range k, bit (x ∈ S i)

variable [Fintype α]
private lemma binary_coloring (pg : Perfect G) {w : α → ℕ} {k : ℕ}
    (load : Load G w k) (bin : ∀ x, w x ≤ 1) : Coloring G w k := by
  let U := univ.filter (fun x => w x = 1)
  have bound : ∀ K : Finset α, K ⊆ U → G.IsClique (K : Set α) → K.card ≤ k := by
    intro K sub hk
    have eq : ∑ x ∈ K, w x = K.card * 1 := sum_const_nat fun _ hx => (mem_filter.mp (sub hx)).2
    simpa [eq] using load K hk
  obtain ⟨f,hf,prop⟩ := pg U k bound
  refine ⟨fun i => U.filter (fun x => f x = i), ?_, ?_⟩
  · intro i _ a ha b hb _ adj
    obtain ⟨au,ai⟩ := mem_filter.mp ha
    obtain ⟨bu,bi⟩ := mem_filter.mp hb
    exact prop a au b bu adj (ai.trans bi.symm)
  · intro x
    by_cases h : x ∈ U
    · have h1 : w x = 1 := (mem_filter.mp h).2
      have hi := hf x h
      simp [bit,h, h1,hi, sum_ite_eq]
    · have h0 : w x = 0 := by
        have hx := bin x
        have : w x ≠ 1 := fun he => h (mem_filter.mpr ⟨mem_univ _,he⟩)
        omega
      simp [bit,h,h0]


/- Deleting a color that contains the repeated vertex leaves clique load
at most k-1. For a clique missing that vertex, use the smaller coloring. -/
omit [Fintype α] in
private lemma peel {w u : α → ℕ} {k : ℕ} {v : α}
    (load : Load G w k) (hle : ∀ x, u x ≤ w x)
    (same : ∀ x, x ≠ v → u x = w x) (pos : 0 < u v)
    (col : Coloring G u k) :
    ∃ S : Finset α, G.IsIndepSet (S : Set α) ∧ v ∈ S ∧ 0 < k ∧
      (∀ x, bit (x ∈ S) ≤ w x) ∧ Load G (fun x => w x - bit (x ∈ S)) (k-1) := by
  obtain ⟨C,stable,cov⟩ := col
  rw [cov] at pos
  obtain ⟨i,hi,vi⟩ := (sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp pos
  have vmem : v ∈ C i := by by_contra h; simp [bit,h] at vi
  have lew (x : α) : bit (x ∈ C i) ≤ w x := by
    refine le_trans ?_ (hle x)
    rw [cov]
    exact single_le_sum (f:=fun j => bit (x ∈ C j)) (fun _ _ => Nat.zero_le _) hi
  refine ⟨C i,stable i hi,vmem,lt_of_le_of_lt (Nat.zero_le _) (mem_range.mp hi),lew,?_⟩
  intro K hk
  let f (x : α) := w x - bit (x ∈ C i)
  have heq : (∑ x ∈ K, f x) + num K (fun x => x ∈ C i) = ∑ x ∈ K, w x := by
    rw [num,← sum_add_distrib]
    exact sum_congr rfl fun x _ => Nat.sub_add_cancel (lew x)
  change ∑ x ∈ K, f x ≤ k - 1
  by_cases hv : v ∈ K
  · have one : 0 < num K (fun x => x ∈ C i) :=
      sum_pos' (fun _ _ => Nat.zero_le _) ⟨v,hv,vi⟩
    have := load K hk
    omega
  · have bound : ∑ x ∈ K, w x = ∑ j ∈ range k, num K (fun x => x ∈ C j) := by
      unfold num
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx
      exact (same x (by rintro rfl; contradiction)).symm.trans (cov x)
    have cap : (∑ j ∈ range k, num K (fun x => x ∈ C j)) +
        (∑ j ∈ range k, if j = i then 1 else 0) ≤
        (∑ _j ∈ range k, 1) + num K (fun x => x ∈ C i) := by
      have aux : ∀ j ∈ range k, num K (fun x => x ∈ C j) + (if j = i then 1 else 0)
          ≤ 1 + (if j = i then num K (fun x => x ∈ C i) else 0) := by
        intro j hj
        by_cases ji : j = i
        · subst j; simp [add_comm]
        · simpa [ji] using one_common hk (stable j hj)
      have := sum_le_sum aux
      rw [sum_add_distrib,sum_add_distrib,sum_ite_eq' _ i (fun _ => num K (fun x => x ∈ C i)),
        ite_eq_left hi] at this
      exact this
    rw [← bound,sum_ite_eq' _ i (fun _ => 1), ite_eq_left hi] at cap
    simp only [sum_const,card_range,smul_eq_mul,mul_one] at cap
    omega

/-- Integer weighted coloring, by induction on total demand. -/
theorem Perfect.weighted (pg : Perfect G) {w : α → ℕ} {k : ℕ}
    (load : Load G w k) : Coloring G w k := by
  suffices ∀ n : ℕ, ∀ (w : α → ℕ) (k : ℕ), (∑ x, w x) ≤ n → Load G w k → Coloring G w k from
    this _ w k le_rfl load
  intro n
  induction n with
  | zero =>
    intro w k ht hk
    apply binary_coloring pg hk
    intro x
    have hh := single_le_sum (s:=univ) (f:=w) (fun _ _ => Nat.zero_le _) (mem_univ x)
    omega
  | succ n ih =>
    intro w k total hk
    by_cases small : ∀ x, w x ≤ 1
    · exact binary_coloring pg hk small
    push Not at small
    obtain ⟨v,hv⟩ := small
    let u (x : α) := w x - bit (x = v)
    have hle (x : α) : u x ≤ w x := Nat.sub_le ..
    have same (x : α) (h : x ≠ v) : u x = w x := by simp [u,bit,h]
    have hu : u v = w v - 1 := by simp [u,bit]
    have drop : ∑ x, u x < ∑ x, w x :=
      sum_lt_sum (fun x _ => hle x) ⟨v,mem_univ _,by omega⟩
    have col := ih u k (by omega) (fun K hK => (sum_le_sum (fun x _ => hle x)).trans (hk K hK))
    obtain ⟨S,hS,vS,kp,hleS,hload⟩ := peel hk hle same (by omega) col
    let w' (x : α) := w x - bit (x ∈ S)
    have drop' : ∑ x, w' x < ∑ x, w x := by
      apply sum_lt_sum (fun _ _ => Nat.sub_le ..)
      refine ⟨v,mem_univ _,?_⟩
      simp only [bit,ite_eq_left vS]
      omega
    obtain ⟨C,stable,cov⟩ := ih w' (k-1) (by omega) hload
    let D (j : ℕ) := if j = k-1 then S else C j
    refine ⟨D,?_,?_⟩
    · intro j hj
      by_cases last : j = k-1
      · simpa [D,last] using hS
      · have : j ∈ range (k-1) := mem_range.mpr (by have := mem_range.mp hj; omega)
        simpa [D,last] using stable j this
    · intro x
      have eq : range k = range ((k-1)+1) := by rw [Nat.sub_add_cancel kp]
      rw [eq,sum_range_succ]
      have hsum : ∑ j ∈ range (k-1), bit (x ∈ D j) = w' x := by
        rw [cov x]
        apply sum_congr rfl
        intro j hj
        simp [D,(mem_range.mp hj).ne]
      rw [hsum]
      simpa only [D,ite_true,w'] using (Nat.sub_add_cancel (hleS x)).symm

end Lemmata.PerfectComm
