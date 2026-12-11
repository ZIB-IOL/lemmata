module

public import Lemmata.MaximumRatioAugmentation.Products

@[expose] public section

/-! Fixed lower witnesses only: no exhaustive small-dimensional maxima are used. -/
namespace Lemmata.MaximumRatioAugmentation
open Finset

def BudgetRun (n κ T : ℕ) : Prop := ∃ (S : Finset (Vertex n)) (c : Fin n → ℤ) (a z : Vertex n),
  (∀ j, |c j|≤(2:ℤ)^κ) ∧ Walk S (fun j => (c j:ℝ)) a z T
lemma BudgetRun.mono {n k l T} (p:BudgetRun n k T) (h:k≤l) : BudgetRun n l T := by
  obtain ⟨S,c,a,z,cap,hp⟩ := p; exact ⟨S,c,a,z,fun j => (cap j).trans (pow_le_pow_right₀ (by decide) h),hp⟩
lemma BudgetRun.add {n m k T V} (p:BudgetRun n k T) (q:BudgetRun m k V) : BudgetRun (n+m) k (T+V) := by
  obtain ⟨S,c,a,z,hc,hp⟩ := p; obtain ⟨U,d,b,w,hd,hq⟩ := q
  refine ⟨prodSet S U,Fin.append c d,Fin.append a b,Fin.append z w,?_,?_⟩
  · intro j; exact Fin.addCases (fun i => by simpa using hc i) (fun i => by simpa using hd i) j
  · have eq : (fun j => ((Fin.append c d j:ℤ):ℝ))=Fin.append (fun j => (c j:ℝ)) (fun j => (d j:ℝ)) := by
      funext j; exact Fin.addCases (fun _ => by simp) (fun _ => by simp) j
    rw [eq]; exact product_walk hp hq
lemma BudgetRun.repeat {n k T} (p:BudgetRun n k T) (q:ℕ) : BudgetRun (n*q) k (T*q) := by
  induction q with
  | zero =>
    let x : Vertex 0 := fun _ => false
    exact ⟨{x},0,x,x,fun j => Fin.elim0 j,.stop (by simp) (by simp)⟩
  | succ q ih => simpa only [Nat.mul_succ] using ih.add p
lemma BudgetRun.le_max {n k T} (p:BudgetRun n k T) : T≤maxLength n := by
  obtain ⟨S,c,a,z,_,hp⟩ := p; exact le_csSup (lengths_bdd n) ⟨S,_,a,z,hp⟩

-- Masks use the typeset binary strings (most significant coordinate first).
private def row (n : ℕ) (rows : List ℕ) (i : ℕ) : Vertex n := fun j => (rows.getD i 0).testBit (n-1-j.val)
private def coeff (cs : List ℤ) {n : ℕ} (j : Fin n) : ℤ := cs.getD j.val 0
private theorem table {n T κ} (x : ℕ → Vertex n) (c : Fin n → ℤ) (cap : ∀ j, |c j|≤(2:ℤ)^κ)
    (pos : ∀ i : Fin T, 0<gain c (x i.val) (x (i.val+1)))
    (rows : ∀ (i : Fin T) (j : Fin (T+1)), gain c (x i.val) (x j.val)*(hamming (x i.val) (x (i.val+1)):ℤ) ≤ gain c (x i.val) (x (i.val+1))*(hamming (x i.val) (x j.val):ℤ)) : BudgetRun n κ T := by
  let S := (range (T+1)).image x
  have mem (i) (hi:i≤T) : x i∈S := mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩
  have mono : StrictMono (fun i : Fin (T+1) => objective c (x i)) := Fin.strictMono_iff_lt_succ.mpr (fun i => sub_pos.mp (pos i))
  refine ⟨S,c,x 0,x T,cap,Walk.of_run x T (mem _ (by omega)) ?_ ?_⟩
  · intro i hi; apply real_step_int_iff.mpr; refine ⟨mem _ (by omega),pos ⟨i,hi⟩,?_⟩
    intro z hz; obtain ⟨j,hj,rfl⟩ := mem_image.mp hz; exact rows ⟨i,hi⟩ ⟨j,mem_range.mp hj⟩
  · intro z hz; obtain ⟨j,hj,rfl⟩ := mem_image.mp hz; simp only [value_int,Int.cast_le]; exact mono.monotone (a:=⟨j,mem_range.mp hj⟩) (b:=⟨T,by omega⟩) (Nat.le_of_lt_succ (mem_range.mp hj))

private theorem unit : BudgetRun 1 0 1 := table (row 1 [0,1]) (coeff [1]) (by decide) (by decide) (by decide)
lemma unit_blocks (n k : ℕ) : BudgetRun n k n := by simpa using (unit.mono (Nat.zero_le k)).repeat n

/-- Allowing trivial zero-length transcripts when taking a supremum does not
alter the paper's maximum: at positive dimension it is reached with nonzero
cost and at least two feasible points. -/
theorem maxLength_attained {n : ℕ} (hn:1≤n) : ∃ (S : Finset (Vertex n)) (c : Fin n → ℝ) (a z : Vertex n),
    c≠0 ∧ 1<S.card ∧ Walk S c a z (maxLength n) := by
  obtain ⟨S,c,a,z,p⟩ := Nat.sSup_mem (lengths_nonempty n) (lengths_bdd n)
  obtain ⟨x,_,_,hm,hs,_⟩ := p.to_run
  have step := hs 0 (show 0<maxLength n from hn.trans (unit_blocks n 0).le_max)
  refine ⟨S,c,a,z,?_,Finset.one_lt_card.mpr ⟨_,hm,_,step.1,fun e => step.2.1.ne (congrArg (value c) e)⟩,p⟩
  rintro rfl; simpa [value] using step.2.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem seven : BudgetRun 7 18 11 := table (row 7 [0b0000000,0b1000000,0b1100000,0b1110000,0b1111000,0b1111100,0b0110110,0b0100111,0b0101011,0b1001011,0b1010011,0b0011111]) (coeff [1042,1033,538,535,508,1941,619]) (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem ten : BudgetRun 10 18 17 := table (row 10 [0b0000000000,0b0000000001,0b0000000101,0b0001000101,0b0001001101,0b0001011101,0b0001111101,0b0001110111,0b0011110111,0b0011101111,0b0111101110,0b0110100111,0b0110111011,0b0111111001,0b0111010011,0b0101001011,0b1101101011,0b1100010111]) (coeff [-33875,200358,6786,115623,33876,74878,81671,156293,115572,198315]) (by decide) (by decide) (by decide)

/-- `cor:linear-lower` with the bit cap needed later. Only the displayed 7- and
10-dimensional feasible runs, not their maximality, enter the proof. -/
theorem linear_blocks {n : ℕ} (hn:10≤n) : ∃ T, BudgetRun n 18 T ∧ 3*n≤2*T := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases large : 20≤n
    · obtain ⟨t,p,h⟩ := ih (n-10) (by omega) (by omega)
      exact ⟨t+17,by simpa [Nat.sub_add_cancel (show 10≤n by omega)] using p.add ten,by omega⟩
    by_cases low : n≤14
    · exact ⟨17+(n-10),by simpa [Nat.add_sub_of_le hn] using ten.add (unit_blocks (n-10) 18),by omega⟩
    by_cases mid : n≤16
    · have h : 14≤n := by omega
      exact ⟨22+(n-14),by simpa [Nat.add_sub_of_le h] using (seven.add seven).add (unit_blocks (n-14) 18),by omega⟩
    · have h : 17≤n := by omega
      exact ⟨28+(n-17),by simpa [Nat.add_sub_of_le h] using (ten.add seven).add (unit_blocks (n-17) 18),by omega⟩

theorem linear_lower {n : ℕ} (hn:10≤n) : (3:ℝ)*n/2≤maxLength n := by
  obtain ⟨t,p,h⟩ := linear_blocks hn; have he := h.trans (Nat.mul_le_mul_left 2 p.le_max); exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (show 3*n≤maxLength n*2 by omega))
end Lemmata.MaximumRatioAugmentation
