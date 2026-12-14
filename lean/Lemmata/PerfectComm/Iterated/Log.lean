module

public import Lemmata.PerfectComm.Iterated.Depth
public import Lemmata.PerfectComm.Weighted.Records

/-! Combining records. We use all pairs which share a record, so an extra
factor equal to the logbook length appears in the degree bound. Thresholds
chosen later absorb this factor. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Iterated
open Finset Classical Weighted
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ} {q p : ℝ}
  {V S : Finset α} {l : Logbook α} {k b : ℕ}

def Logged (G : SimpleGraph α) (w : α → ℝ) (q : ℝ) (l : Logbook α) :=
  ∀ f T, (f,T) ∈ l → Sparse (color G f) w T q

lemma Logged.cons {f : Bool} (h : Logged G w q l) (ok : Sparse (color G f) w S q) :
    Logged G w q ((f,S)::l) := by
  intro g T ht
  rcases List.mem_cons.mp ht with eq | later
  · cases eq; exact ok
  · exact h _ _ later

lemma Logged.tail {i : Bool × Finset α} (h : Logged G w q (i::l)) : Logged G w q l :=
  fun f T ht => h f T (List.mem_cons.mpr (.inr ht))

lemma Logged.mono (h : Logged G w q l) (le : q ≤ p) : Logged G w p l :=
  fun f T ht x hx => (h f T ht x hx).trans le

private lemma spend (nn : NN w) (ok : Logged G w q l) (f : Bool) (x : α) :
    ∃ L : Logbook α, ∃ E : Finset α, Logged G w q L ∧
      L.length + hits f x l = l.length ∧
      Weighted.mass w E ≤ (hits f x l : ℝ)*q ∧
      ∀ y, (color G f).Adj x y → y ∉ E → hits f y L = hits f y l := by
  induction l with
  | nil => exact ⟨[],∅,ok,rfl,by simp [Weighted.mass,hits],fun _ _ _ => rfl⟩
  | cons i l ih =>
    obtain ⟨g,T⟩ := i
    obtain ⟨L,E,good,len,low,keep⟩ := ih ok.tail
    by_cases inT : f = g ∧ x ∈ T
    · obtain ⟨rfl,hx⟩ := inT
      let H := nbr (color G f) T x
      have small : Weighted.mass w H ≤ q := ok _ T (by simp) x hx
      refine ⟨L,E ∪ H,good,?_,?_,?_⟩
      · simp only [hits,hx,true_and,ite_true,List.length_cons]; omega
      · simp only [hits,hx,true_and,ite_true]
        push_cast
        linarith only [nn.join E H,low,small]
      · intro y xy ny
        have ne : y ∉ E := fun e => ny (mem_union.mpr (.inl e))
        have nt : y ∉ T := fun t => ny (mem_union.mpr (.inr (mem_nbr.mpr ⟨t,xy⟩)))
        simp [hits,nt,keep y xy ne]
    · refine ⟨(g,T)::L,E,good.cons (ok _ T (by simp)),?_,?_,?_⟩
      · simp only [hits,ite_eq_right inT,List.length_cons]; omega
      · simpa only [hits,ite_eq_right inT,zero_add] using low
      · intro y xy ny
        simp only [hits,keep y xy ny]

theorem depth_of_log (nn : NN w) (pq : 0 ≤ q) (ok : Logged G w q l)
    (f : Bool) (pk : 0 < k) (len : l.length ≤ b*k)
    (full : ∀ x ∈ V, k ≤ hits f x l) :
    Depth (color G f) w (l.length*q) b V := by
  induction b generalizing V l with
  | zero =>
    rw [Depth]
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    rw [zero_mul] at len
    have := hits_le l f x
    have := full x hx
    omega
  | succ b ih =>
    rw [Depth]
    intro x hx
    obtain ⟨L,E,good,eq,low,keep⟩ := spend nn ok f x
    refine ⟨E,low.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hits_le l f x) pq),?_⟩
    rw [Nat.succ_mul] at len
    have h := full x hx
    have ll : L.length ≤ b*k := by omega
    apply Depth.sub (ih (V:=nbr (color G f) V x \ E) good ll _) le_rfl
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) pq
    · intro y hy
      obtain ⟨hn,he⟩ := mem_sdiff.mp hy
      obtain ⟨yv,xy⟩ := mem_nbr.mp hn
      rw [keep y xy he]
      exact full y yv

/-- Reduction output. V is the initial candidate set, W is a public
upper bound on its total weight. E is the small exceptional part. -/
structure Reduced (G : SimpleGraph α) (w : α → ℝ) (V : Finset α) (p : ℝ)
    (b : ℕ) (P : Promise α) : Prop where
  result : ∃ E ⊆ V, ∃ A ⊆ V, ∃ B ⊆ V, Weighted.mass w E ≤ p ∧
    Depth G w p b A ∧ Depth Gᶜ w p b B ∧ Inside P (E ∪ (A ∪ B))

variable {P : Promise α} {U : Finset α}

theorem combine (nn : NN w) (pq : 0 ≤ q) (ok : Logged G w q l)
    (pk : 0 < k) (len : l.length ≤ b*k) (allow : (l.length:ℝ)*q ≤ p)
    (uv : U ⊆ V) (hin : Inside P U)
    (rare : Weighted.mass w (U.filter fun x => freq l x < 2*k) ≤ p) :
    Reduced G w V p b P := by
  let X (f : Bool) := U.filter (fun x => k ≤ hits f x l)
  have sub (f) : X f ⊆ V := (filter_subset ..).trans uv
  have dp (f) : Depth (color G f) w p b (X f) :=
    (depth_of_log nn pq ok f pk len (V:=X f) (fun _ hx => (mem_filter.mp hx).2)).sub
      le_rfl allow
  refine ⟨_,(filter_subset ..).trans uv,X true,sub true,X false,sub false,rare,
    dp true,dp false,?_⟩
  intro K S h y yk ys
  have yu := hin K S h y yk ys
  by_cases z : freq l y < 2*k
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨yu,z⟩))
  · unfold freq at z
    apply mem_union.mpr
    right
    simp only [mem_union,mem_filter,X,yu,true_and]
    omega

end Lemmata.PerfectComm.Iterated
