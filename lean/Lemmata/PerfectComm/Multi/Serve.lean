module

public import Lemmata.PerfectComm.Multi.High

/-! Refine one orientation at a time. Discarding omitted vertices is
safe since each removed vertex is absent from the specified input. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Multi
open Finset Classical Weighted Iterated Colored
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ} {V X : Finset α}
  {P : Promise α} {b e : ℕ} {p q : ℝ} {f : Bool} {d : α → ℕ}

lemma record {C : Palette α b} (f : Bool) (good : ∀ i, Sparse (color G f) w (C i) q) :
    ∃ l : Logbook α, Logged G w q l ∧ (∀ g, slots g l = if g = f then b else 0) ∧
      ∀ x, freq l x = count C x := by
  suffices h : ∀ I : Finset (Fin b), ∃ l : Logbook α, Logged G w q l ∧
      (∀ g, slots g l = if g = f then I.card else 0) ∧ ∀ x, freq l x = ∑ i ∈ I, bit (x ∈ C i) by
    simpa [count] using h univ
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨[],by simp [Logged],by simp [slots],by simp [freq,hits]⟩
  | @insert i I ni ih =>
    obtain ⟨l,ok,len,countl⟩ := ih
    refine ⟨(f,C i)::l,ok.cons (good i),?_,?_⟩
    · intro g
      rw [slots,len,card_insert_of_notMem ni]
      split <;> omega
    · intro x
      rw [freq_add,countl,sum_insert ni,add_comm (bit _)]
      simp [bit]

structure Served (G : SimpleGraph α) (w : α → ℝ) (X : Finset α)
    (f : Bool) (d : α → ℕ) (p q : ℝ) (b : ℕ) (P : Promise α) : Prop where
  result : ∃ U ⊆ X, ∃ E : Finset α, ∃ l : Logbook α, Weighted.mass w E ≤ (1+24*(b:ℝ))*p ∧
    Logged G w q l ∧ (∀ g, slots g l = if g = f then b else 0) ∧ Inside P U ∧
    ∀ x ∈ U, x ∉ E → d x ≤ freq l x

theorem serve [Fintype α] (clean : Short (color G f)) (nn : NN w) (legal : P ≤ game G)
    (pq : 0 < q) (le : q ≤ p) (pe : 0 < e) (cap : Weighted.mass w V ≤ (2:ℝ)^e*q)
    (xv : X ⊆ V) (live : Inside P X) (near : Enough d (color G f) w p b X) :
    Sends P (23*b*e) (Served G w X f d p q b) := by
  obtain ⟨C,good,except⟩ := near
  have hr : 2 ≤ (2:ℕ)^e :=
    (pow_one (2:ℕ)).symm.le.trans (Nat.pow_le_pow_right (by decide) pe)
  have cp : Weighted.mass w V ≤ ((2^e:ℕ):ℝ)*q := by simpa using cap
  have size : (((2:ℕ)^e)^23)^b ≤ 2^(23*b*e) := by
    rw [← pow_mul,← pow_mul,show e*(23*b)=23*b*e by ring]
  have cat := refine_book clean nn pq le hr cp (C:=C)
    (fun i => ⟨(good i).1.trans xv,(good i).2⟩)
  apply (cat.send size legal).mono le_rfl
  rintro Q sub ⟨H,hm,cover⟩
  let Y := allHigh (color G f) w q C
  let Z := shortage d X C
  let U := X \ (Y \ H)
  obtain ⟨l,logs,slotsl,eq⟩ := record (C:=trim (color G f) w q C) f
    (fun _ => low_sparse nn _ _ _)
  refine ⟨U,sdiff_subset,Z ∪ H,l,?_,logs,slotsl,?_,?_⟩
  · linarith only [nn.join Z H,show Weighted.mass w Z ≤ p from except,hm]
  · intro K S hp y ky sy
    refine mem_sdiff.mpr ⟨live K S (sub K S hp) y ky sy,?_⟩
    intro bad
    have onside : y ∈ side f K S := by cases f <;> assumption
    exact (mem_sdiff.mp bad).2 (cover K S hp (mem_inter.mpr ⟨onside,(mem_sdiff.mp bad).1⟩))
  · intro x xu xe
    have no := notMem_union.mp xe
    have un : x ∉ Y := fun xy => (mem_sdiff.mp xu).2 (mem_sdiff.mpr ⟨xy,no.2⟩)
    rw [eq]
    apply le_trans _ (preserve un)
    exact le_of_not_gt fun miss => no.1 (mem_filter.mpr ⟨(mem_sdiff.mp xu).1,miss⟩)

end Lemmata.PerfectComm.Multi
