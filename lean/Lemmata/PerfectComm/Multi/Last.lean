module

public import Lemmata.PerfectComm.Multi.Increase

/-! At unit weights every survivor occurs, and Alice's clique and Bob's
stable set each meet a set on the corresponding list at most once. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Multi
open Finset Classical Weighted Iterated Colored
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ} [Fintype α]
  {P : Promise α} {b a t e c n : ℕ} {l : Logbook α} {p : ℝ}

omit [Fintype α] in
lemma item {x : α} {U : Finset α} (nn : NN w) (hx : x ∈ U) :
    w x ≤ Weighted.mass w U :=
  single_le_sum (s:=U) (f:=w) (fun y _ => nn y) hx

lemma names (ord : Fintype.card α ≤ 2^n) (legal : P ≤ game G)
    (logs : Logged G (fun _ => 1) p l) (small : p < 1)
    (cover : ∀ K S, P K S → ∀ y, y ∈ K → y ∈ S → 1 ≤ freq l y) :
    Can P (l.length*(n+2)) := by
  induction l generalizing P with
  | nil =>
    rw [List.length_nil,zero_mul]
    apply Can.leaf True
    intro K S hp
    simp only [iff_true,disjoint_left]
    intro y yk ys
    have := cover K S hp y yk ys
    simp [freq,hits] at this
  | cons i l ih =>
    obtain ⟨f,T⟩ := i
    rw [List.length_cons,Nat.succ_mul,add_comm]
    apply ask_name f (fun x => x ∈ T) ord
    · apply ih (fun K S h => legal K S h.1) logs.tail
      rintro K S ⟨hp,no⟩ y yk ys
      have out : y ∉ T := fun yt => no ⟨y,common_side yk ys f,yt⟩
      simpa [freq_add,out] using cover K S hp y yk ys
    · intro x xt
      apply ih (fun K S h => legal K S h.1) logs.tail
      rintro K S ⟨hp,own,no⟩ y yk ys
      have out : y ∉ T := by
        intro yt
        have ne : x ≠ y := by rintro rfl; exact no (common_side yk ys (!f))
        have adj := side_clique (legal K S hp) f own (common_side yk ys f) ne
        have nn : NN (fun _ : α => 1) := fun _ => zero_le_one
        have low := item nn (mem_nbr.mpr ⟨yt,adj⟩)
        exact small.not_ge (low.trans (logs f T (by simp) x xt))
      simpa [freq_add,out] using cover K S hp y yk ys

theorem conclude (go : CanDiscount G b a t e c)
    (ord : Fintype.card α < 2^n) (tn : n ≤ t) (en : n ≤ e) :
    Can (game G) (c+2*b*(n+2)) := by
  let w := fun _ : α => (1:ℝ)
  have nn : NN w := fun _ => zero_le_one
  have unit : Weighted.mass w univ = (Fintype.card α:ℝ) := by simp [w,Weighted.mass]
  have small (z : ℕ) (nz : n ≤ z) : Weighted.mass w univ / 2^z < 1 := by
    rw [unit,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast ord.trans_le (Nat.pow_le_pow_right (by decide) nz)
  have inside : Inside (game G) univ := fun _ _ _ _ _ _ => mem_univ _
  apply go nn le_rfl inside
  intro P legal st
  obtain ⟨U,_,l,ok,len,live,low⟩ := st.result
  have bl : l.length ≤ 2*b := by
    rw [slot_total,two_mul]
    exact Nat.add_le_add (len true) (len false)
  apply Can.pad _ (Nat.mul_le_mul_right (n+2) bl)
  apply names ord.le legal ok (small _ en)
  intro K S hp y yk ys
  have bound := ((item (damp_nn nn a l) (live K S hp _ yk ys)).trans low).trans_lt (small _ tn)
  by_contra h
  have z : freq l y = 0 := by omega
  simp [damp,z,w] at bound

end Lemmata.PerfectComm.Multi
