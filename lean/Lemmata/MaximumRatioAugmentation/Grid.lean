module

public import Lemmata.MaximumRatioAugmentation.Budget
public import Mathlib.Data.Nat.Dist

@[expose] public section

/-! Port the elementary unary identities to the current project. Both embeddings
use exactly the image of the supplied feasible set, never the entire target cube. -/
namespace Lemmata.MaximumRatioAugmentation.Grid
open Finset
abbrev Point (n k : ℕ) := Fin n → Fin (k+1)
def dist {n k} (a b : Point n k) : ℕ := ∑ j, Nat.dist (a j).val (b j).val
def val {n k} (c : Fin n → ℝ) (x : Point n k) := ∑ j, c j*(x j).val
lemma dist_eq_l1 {n k} (a b : Point n k) : (dist a b:ℝ)=∑ j, |((a j).val:ℝ)-(b j).val| := by
  simp only [dist,Nat.cast_sum]; apply sum_congr rfl; intro j _
  rcases le_total (a j).val (b j).val with h|h
  · rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]; ring
  · rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

def unary {n k} (a : Point n k) : Vertex (n*k) := fun j => decide ((finProdFinEquiv.symm j).2.val < (a (finProdFinEquiv.symm j).1).val)
def repeatCost {R : Type*} {n k : ℕ} (c : Fin n → R) (j : Fin (n*k)) := c (finProdFinEquiv.symm j).1
private lemma pref (k a : ℕ) (ha:a≤k) : (∑ t : Fin k, if t.val<a then 1 else 0 : ℕ)=a := by
  rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => if t<a then (1:ℕ) else 0)]
  have he : (range k).filter (fun t => t<a)=range a := by ext t; simp; omega
  rw [←sum_filter,he]; simp
private lemma pd_le {k a b : ℕ} (ha:a≤k) (hb:b≤k) (hab:a≤b) :
    (∑ t : Fin k, if decide (t.val<a)=decide (t.val<b) then 0 else 1 : ℕ)=Nat.dist a b := by
  have p (t : Fin k) : (if decide (t.val<a)=decide (t.val<b) then 0 else 1 : ℕ)+(if t.val<a then 1 else 0)=(if t.val<b then 1 else 0) := by
    by_cases h : t.val<a
    · simp [h,lt_of_lt_of_le h hab]
    · by_cases hh : t.val<b <;> simp [h,hh]
  have hs := Finset.sum_congr (s₁:=univ) rfl (fun t _ => p t)
  rw [sum_add_distrib,pref k a ha,pref k b hb] at hs; rw [Nat.dist_eq_sub_of_le hab]; omega
@[simp] lemma unary_dist {n k} (a b : Point n k) : hamming (unary a) (unary b)=dist a b := by
  unfold hamming unary dist; rw [←Equiv.sum_comp (@finProdFinEquiv n k),Fintype.sum_prod_type]; simp only [Equiv.symm_apply_apply]
  apply sum_congr rfl; intro j _
  rcases le_total (a j).val (b j).val with h|h
  · exact pd_le (by omega) (by omega) h
  · simpa only [eq_comm,Nat.dist_comm] using pd_le (k:=k) (by omega) (by omega) h
@[simp] lemma unary_val {n k} (c : Fin n → ℝ) (x : Point n k) : value (repeatCost c) (unary x)=val c x := by
  unfold value repeatCost unary val; rw [←Equiv.sum_comp (@finProdFinEquiv n k),Fintype.sum_prod_type]; simp only [Equiv.symm_apply_apply]
  apply sum_congr rfl; intro j _; rw [←mul_sum]; congr 1
  simpa [bit] using congrArg (fun t : ℕ => (t:ℝ)) (pref k (x j).val (by omega))

/-- The actual grid metric and real-objective comparisons (ties permitted). -/
def Step {n k} (S : Finset (Point n k)) (c : Fin n → ℝ) (x y : Point n k) :=
  y∈S ∧ val c x<val c y ∧ ∀ z∈S, (val c z-val c x)*dist x y≤(val c y-val c x)*dist x z
def Run {n k} (S : Finset (Point n k)) (c : Fin n → ℝ) (x : ℕ → Point n k) (T : ℕ) :=
  x 0∈S ∧ (∀ i<T, Step S c (x i) (x (i+1))) ∧ ∀ w∈S,val c w≤val c (x T)

lemma Run.card {n k T} {S : Finset (Point n k)} {c x} (run : Run S c x T) : T+1 ≤ S.card := by
  apply strict_run_card S (val c) x T
  · intro i hi
    cases i with
    | zero => exact run.1
    | succ i => exact (run.2.1 i (by omega)).1
  · intro i hi
    exact (run.2.1 i hi).2.1

lemma unary_step {n k} {S : Finset (Point n k)} {c x y} (s:Step S c x y) :
    RealStep (S.image unary) (repeatCost c) (unary x) (unary y) := by
  refine ⟨mem_image_of_mem _ s.1,by simpa using s.2.1,?_⟩
  intro z hz; obtain ⟨w,hw,rfl⟩ := mem_image.mp hz; simpa using s.2.2 w hw

def incl {n k} (hk:1≤k) (x : Vertex n) : Point n k := fun j => ⟨(x j).toNat,by cases x j <;> simp <;> omega⟩
@[simp] lemma incl_val {n k} (hk:1≤k) (c : Fin n → ℝ) (x : Vertex n) : val c (incl hk x)=value c x := by
  unfold val value; apply sum_congr rfl; intro j _; cases hz:x j <;> simp [incl,bit,hz]
@[simp] lemma incl_dist {n k} (hk:1≤k) (x y : Vertex n) : dist (incl hk x) (incl hk y)=hamming x y := by
  unfold dist hamming; apply sum_congr rfl; intro j _; cases hx:x j <;> cases hy:y j <;> simp [incl,hx,hy,Nat.dist]
lemma incl_walk {n k} (hk:1≤k) {S : Finset (Vertex n)} {c a z T} (p:Walk S c a z T) :
    ∃ x, Run (S.image (incl hk)) c x T := by
  obtain ⟨f,_,_,hm,hs,ho⟩ := p.to_run
  refine ⟨fun i => incl hk (f i),mem_image_of_mem _ hm,?_,?_⟩
  · intro i hi; obtain ⟨mem,hp,hb⟩ := hs i hi; refine ⟨mem_image_of_mem _ mem,by simpa using hp,?_⟩
    intro w hw; obtain ⟨v,hv,rfl⟩ := mem_image.mp hw; simpa using hb v hv
  · intro w hw; obtain ⟨v,hv,rfl⟩ := mem_image.mp hw; simpa using ho v hv

def lengths (n k : ℕ) : Set ℕ := {T | ∃ (S : Finset (Point n k)) (c : Fin n → ℝ) (x : ℕ → Point n k), c≠0 ∧ Run S c x T}
def budgetLengths (n k κ : ℕ) : Set ℕ := {T | ∃ (S : Finset (Point n k)) (c : Fin n → ℤ) (x : ℕ → Point n k), c≠0 ∧ (∀ j, |c j|≤(2:ℤ)^κ) ∧ Run S (fun j => (c j:ℝ)) x T}
noncomputable def A (n k : ℕ) := sSup (lengths n k)
noncomputable def Aκ (n k κ : ℕ) := sSup (budgetLengths n k κ)
private lemma subset_budget {n k κ} : budgetLengths n k κ ⊆ lengths n k := by
  rintro T ⟨S,c,x,ne,_,h⟩; refine ⟨S,_,x,?_,h⟩
  intro eq; apply ne; funext j; have h : (c j:ℝ)=0 := congrFun eq j; exact_mod_cast h
private lemma card_bound {n k T} (p:T∈lengths n k) : T+1≤2^(n*k) := by
  obtain ⟨S,c,x,_,_,hs,_⟩ := p; exact run_cardinality (fun i hi => unary_step (hs i hi))
private lemma bdd (n k) : BddAbove (lengths n k) := ⟨2^(n*k),fun _ h => (Nat.le_succ _).trans (card_bound h)⟩
private lemma nonempty {n k} (hn:1≤n) (hk:1≤k) (κ : ℕ) : (budgetLengths n k κ).Nonempty := by
  obtain ⟨S,c,a,z,cap,path⟩ := unit_blocks n κ
  obtain ⟨x,run⟩ := incl_walk hk path
  exact ⟨n,_,c,x,path.nonzero_of_pos hn,cap,run⟩
private lemma max_budget {n k} (hn:1≤n) (hk:1≤k) (κ) : Aκ n k κ ∈ budgetLengths n k κ := Nat.sSup_mem (nonempty hn hk κ) ((bdd ..).mono subset_budget)
private lemma max_dim {n k} (hn:1≤n) (hk:1≤k) : A n k ∈ lengths n k := Nat.sSup_mem ((nonempty hn hk 0).mono subset_budget) (bdd ..)

/-- Strict lower bounds are retained: saturation is necessary if κ exceeds n. -/
theorem lower_budget {n k : ℕ} (hn:1≤n) (hk:1≤k) (κ : ℕ) : (n:ℝ)*Real.sqrt (min κ n : ℕ)/86 < Aκ n k κ := by
  obtain ⟨T,p,ct⟩ := budget_lower hn (min_le_right κ n)
  obtain ⟨S,c,a,z,cap,path⟩ := p.mono (min_le_left κ n); obtain ⟨x,run⟩ := incl_walk hk path
  have nn : 0≤(n:ℝ)*Real.sqrt (min κ n : ℕ) := by positivity
  have pos : 0<T := by exact_mod_cast (show (0:ℝ)<T by linarith)
  have lb : T≤Aκ n k κ := le_csSup ((bdd ..).mono subset_budget) ⟨_,c,x,path.nonzero_of_pos pos,cap,run⟩
  exact (div_lt_iff₀ (by norm_num)).mpr (by linarith [show (T:ℝ)≤Aκ n k κ by exact_mod_cast lb])
theorem lower_dimension {n k : ℕ} (hn:1≤n) (hk:1≤k) : (n:ℝ)*Real.sqrt n/86 < A n k := by
  have h := lower_budget hn hk n; rw [min_self] at h
  have le : Aκ n k n≤A n k := le_csSup (bdd ..) (subset_budget (max_budget hn hk n)); exact h.trans_le (by exact_mod_cast le)

theorem upper_dimension {n k : ℕ} (dim:2≤n*k) : (A n k:ℝ)≤3*(n*k:ℕ)^2*Real.log (n*k:ℕ)/2 := by
  obtain ⟨S,c,x,_,mem,hs,_⟩ := max_dim (Nat.pos_of_mul_pos_right (by omega : 0<n*k)) (Nat.pos_of_mul_pos_left (by omega : 0<n*k))
  exact upper_all_ties dim (S.image unary) (repeatCost c) (fun i => unary (x i)) _ (mem_image_of_mem _ mem) (fun i hi => unary_step (hs i hi))
theorem upper_budget {n k κ : ℕ} (dim:1≤n*k) : (Aκ n k κ:ℝ)≤ (⌈(n*k:ℕ)*(κ:ℝ)*Real.log 2⌉₊:ℝ)+(n*k:ℕ) := by
  obtain ⟨S,c,x,_,cap,mem,hs,_⟩ := max_budget (Nat.pos_of_mul_pos_right dim) (Nat.pos_of_mul_pos_left dim) κ
  have h := ratio_prefix_coefficient_bound dim (S.image unary) (repeatCost c) (fun i => unary (x i)) _ (mem_image_of_mem _ mem)
    (fun i hi => real_step_int_iff.mp (unary_step (hs i hi))) ((2:ℝ)^κ) (one_le_pow₀ (by norm_num)) (fun j => by exact_mod_cast cap ((finProdFinEquiv.symm j).1))
  simpa only [Real.log_pow,←mul_assoc] using h
/-- The dimension-only logarithmic formula must *not* be applied at nk=1. -/
theorem unit_grid (κ : ℕ) : A 1 1=1 ∧ Aκ 1 1 κ=1 := by
  have lo := lower_dimension (n:=1) (k:=1) (by decide) (by decide)
  have le := card_bound (max_dim (n:=1) (k:=1) (by decide) (by decide)); norm_num at lo le
  have pos : 0<Aκ 1 1 κ := by
    have h := lower_budget (n:=1) (k:=1) (by decide) (by decide) κ
    have nn := Real.sqrt_nonneg (min κ 1:ℕ); exact_mod_cast (show (0:ℝ)<Aκ 1 1 κ by nlinarith)
  have pa : 0<A 1 1 := by exact_mod_cast (show (0:ℝ)<A 1 1 by linarith)
  have le' := card_bound (subset_budget (max_budget (n:=1) (k:=1) (by decide) (by decide) κ)); norm_num at le'; constructor <;> omega
/-- The extrema as printed, with at least three feasible points. -/
def threeLengths (n k : ℕ) : Set ℕ := {T | ∃ (S : Finset (Point n k)) (c : Fin n → ℝ) (x : ℕ → Point n k),
  3≤S.card ∧ c≠0 ∧ Run S c x T}
def threeBudgetLengths (n k κ : ℕ) : Set ℕ := {T | ∃ (S : Finset (Point n k)) (c : Fin n → ℤ) (x : ℕ → Point n k),
  3≤S.card ∧ c≠0 ∧ (∀ j, |c j|≤(2:ℤ)^κ) ∧ Run S (fun j => (c j:ℝ)) x T}
noncomputable def AThree (n k : ℕ) := sSup (threeLengths n k)
noncomputable def AκThree (n k κ : ℕ) := sSup (threeBudgetLengths n k κ)

private lemma three_subset (n k : ℕ) : threeLengths n k ⊆ lengths n k := by
  rintro T ⟨S,c,x,_,ne,run⟩; exact ⟨S,c,x,ne,run⟩
private lemma three_budget_subset (n k κ : ℕ) : threeBudgetLengths n k κ ⊆ budgetLengths n k κ := by
  rintro T ⟨S,c,x,_,ne,cap,run⟩; exact ⟨S,c,x,ne,cap,run⟩

/-- The unit-cost cube has `n` moves in the grid, within even the smallest
budget. A maximizer therefore visits at least three points if `n ≥ 2`. -/
theorem three_extrema_eq {n k : ℕ} (hn:2≤n) (hk:1≤k) (κ : ℕ) :
    AThree n k=A n k ∧ AκThree n k κ=Aκ n k κ := by
  have hn1 : 1≤n := by omega
  obtain ⟨S,c,a,z,cap,path⟩ := unit_blocks n κ
  obtain ⟨x,run⟩ := incl_walk hk path
  have b : BddAbove (budgetLengths n k κ) := (bdd ..).mono subset_budget
  have u : n ∈ budgetLengths n k κ := ⟨_,c,x,path.nonzero_of_pos hn1,cap,run⟩
  have lowB : n≤Aκ n k κ := le_csSup b u
  have lowD : n≤A n k := le_csSup (bdd ..) (subset_budget u)
  have wB : Aκ n k κ ∈ threeBudgetLengths n k κ := by
    obtain ⟨S,c,x,ne,cap,run⟩ := max_budget hn1 hk κ
    exact ⟨S,c,x,by have := run.card; omega,ne,cap,run⟩
  have wD : A n k ∈ threeLengths n k := by
    obtain ⟨S,c,x,ne,run⟩ := max_dim hn1 hk
    exact ⟨S,c,x,by have := run.card; omega,ne,run⟩
  have bD := (bdd n k).mono (three_subset n k)
  have bB := b.mono (three_budget_subset n k κ)
  constructor
  · exact le_antisymm (le_csSup (bdd ..) (three_subset n k (Nat.sSup_mem ⟨_,wD⟩ bD))) (le_csSup bD wD)
  · exact le_antisymm (le_csSup b (three_budget_subset n k κ (Nat.sSup_mem ⟨_,wB⟩ bB))) (le_csSup bB wB)

/-- Both printed grid bounds for the restricted extrema and `κ ≤ n`. -/
theorem three_grid_bounds {n k κ : ℕ} (hn:2≤n) (hk:1≤k) (hκ:κ≤n) :
    (n:ℝ)*Real.sqrt n/86 < AThree n k ∧ (AThree n k:ℝ) ≤ 3*(n*k:ℕ)^2*Real.log (n*k:ℕ)/2 ∧
    (n:ℝ)*Real.sqrt κ/86 < AκThree n k κ ∧ (AκThree n k κ:ℝ) ≤ (⌈(n*k:ℕ)*(κ:ℝ)*Real.log 2⌉₊:ℝ)+(n*k:ℕ) := by
  have h : 2≤n*k := hn.trans (by simpa using Nat.mul_le_mul_left n hk)
  have hn1 : 1≤n := by omega
  have eq := three_extrema_eq hn hk κ
  rw [eq.1,eq.2]
  exact ⟨lower_dimension hn1 hk, upper_dimension h, by simpa [min_eq_left hκ] using lower_budget hn1 hk κ,
    upper_budget (by omega)⟩

end Lemmata.MaximumRatioAugmentation.Grid
