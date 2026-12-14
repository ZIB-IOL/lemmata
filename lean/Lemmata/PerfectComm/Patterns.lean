module

public import Lemmata.PerfectComm.Labels
public import Mathlib.Data.Fintype.Pi

/-! Supplemental result for a forbidden induced graph of arbitrary order.
A template is specified by its upper triangular Boolean array. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.General
open Finset Classical Function
variable {α : Type} {h : ℕ}

abbrev Template := ℕ → ℕ → Bool
abbrev Word (α : Type) (h : ℕ) := Fin h → α
def box (V : Finset α) (h : ℕ) : Finset (Word α h) :=
  Fintype.piFinset (fun _ => V)

@[simp] theorem box_card (V : Finset α) (h : ℕ) : (box V h).card = V.card ^ h := by
  simp [box,Fintype.card_piFinset]

theorem resample (V : Finset α) (i : Fin h) (g : Word α h → ℕ) :
    (∑ f ∈ box V h, ∑ x ∈ V, g (update f i x)) = V.card * ∑ f ∈ box V h, g f := by
  let T (a : Word α h × α) := (update a.1 i a.2, a.1 i)
  have inv (a : Word α h × α) : T (T a) = a := by
    simp [T, update_idem]
  let B := box V h ×ˢ V
  have maps (a : Word α h × α) (ha : a ∈ B) : T a ∈ B := by
    obtain ⟨hf,hx⟩ := mem_product.mp ha
    have inV := Fintype.mem_piFinset.mp hf
    apply mem_product.mpr
    refine ⟨Fintype.mem_piFinset.mpr ?_,inV i⟩
    intro j
    by_cases hj : j = i
    · subst j; simpa [T] using hx
    · simp [T,update_of_ne hj,inV j]
  have z : ∑ a ∈ B, g (T a).1 = ∑ a ∈ B, g a.1 :=
    sum_bij' (fun a _ => T a) (fun a _ => T a) maps maps
      (fun a _ => inv a) (fun a _ => inv a) (fun _ _ => rfl)
  simpa only [B,sum_product,T,sum_const,smul_eq_mul,← mul_sum] using z

def Fits (B : Template) (R : Bool → RelationOn α) (f : Word α h) :=
  ∀ i j : Fin h, i < j → R (B i j) (f i) (f j)

private def Mix (B : Template) (A P : Bool → RelationOn α)
    (s : Finset (Fin h × Fin h)) (f : Word α h) :=
  ∀ i j : Fin h, i < j →
    (if (i,j) ∈ s then P else A) (B i j) (f i) (f j)

private theorem fiber {V : Finset α} {A : Bool → RelationOn α} {r D : ℕ}
    (L : ∀ b, Labels V (A b) r D) (B : Template)
    {s : Finset (Fin h × Fin h)} {i j : Fin h} (ij : i < j) (out : (i,j) ∉ s)
    (f : Word α h) :
    let M := Mix B A (fun b => (L b).pred)
    (∑ x ∈ V, ∑ y ∈ V, bit (M (insert (i,j) s) (update (update f i x) j y))) ≤
      r * (∑ x ∈ V, ∑ y ∈ V, bit (M s (update (update f i x) j y))) + V.card^2 / D := by
  let P (b : Bool) := (L b).pred
  let w (x y : α) := update (update f i x) j y
  let R (a b : Fin h) := (if (a,b) ∈ s then P else A) (B a b)
  let O (x y : α) := ∀ a b : Fin h, a < b → (a,b) ≠ (i,j) →
    R a b (w x y a) (w x y b)
  let X (x : α) := ∃ y, O x y
  let Y (y : α) := ∃ x, O x y
  have proj (x y : α) : O x y ↔ X x ∧ Y y := by
    refine ⟨fun ho => ⟨⟨y,ho⟩,⟨x,ho⟩⟩,?_⟩
    rintro ⟨⟨y',u⟩,⟨x',v⟩⟩ a b ab ne
    by_cases g : a = j ∨ b = j
    · have h1 : a ≠ i := by
        intro ai
        rcases g with h1|h1
        · exact ij.ne (ai.symm.trans h1)
        · exact ne (Prod.ext ai h1)
      have h2 : b ≠ i := by
        intro bi
        rcases g with g|g
        · subst a; subst b; exact (lt_asymm ab ij)
        · exact ij.ne (bi.symm.trans g)
      rw [show w x y a = w x' y a by simp [w,update_apply,h1],
          show w x y b = w x' y b by simp [w,update_apply,h2]]
      exact v a b ab ne
    · push Not at g
      simpa only [w,update_of_ne g.1,update_of_ne g.2] using u a b ab ne
  have describe (t : Finset (Fin h × Fin h)) (ht : ∀ a b, (a,b) ≠ (i,j) →
      ((a,b) ∈ t ↔ (a,b) ∈ s)) (x y : α) :
      Mix B A P t (w x y) ↔ X x ∧ Y y ∧
        (if (i,j) ∈ t then P else A) (B i j) x y := by
    rw [← and_assoc,← proj]
    constructor
    · intro m
      refine ⟨?_,by simpa only [w,update_of_ne ij.ne,update_self] using m i j ij⟩
      intro a b ab ne
      simpa only [R,ht a b ne] using m a b ab
    · rintro ⟨o,xy⟩ a b ab
      by_cases eq : (a,b) = (i,j)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        simpa only [w,update_of_ne ij.ne,update_self] using xy
      · simpa only [R,ht a b eq] using o a b ab eq
  have ins (a b : Fin h) (ne : (a,b) ≠ (i,j)) : (a,b) ∈ insert (i,j) s ↔ (a,b) ∈ s :=
    by simp [ne]
  have e1 (x y : α) : Mix B A P (insert (i,j) s) (w x y) ↔
      X x ∧ Y y ∧ P (B i j) x y := by simpa using describe _ ins x y
  have e0 (x y : α) : Mix B A P s (w x y) ↔ X x ∧ Y y ∧ A (B i j) x y :=
    by simpa [out] using describe s (fun _ _ _ => Iff.rfl) x y
  change (∑ x ∈ V, ∑ y ∈ V, bit (Mix B A P (insert (i,j) s) (w x y))) ≤
    r * (∑ x ∈ V, ∑ y ∈ V, bit (Mix B A P s (w x y))) + _
  simp only [e1,e0]
  exact (L (B i j)).rect X Y

private theorem double {V : Finset α} (i j : Fin h) (M : Word α h → Prop) :
    (∑ f ∈ box V h, ∑ x ∈ V, ∑ y ∈ V, bit (M (update (update f i x) j y))) =
      V.card^2 * num (box V h) M := by
  rw [resample V i (fun g => ∑ y ∈ V, bit (M (update g j y))),
      resample V j (fun g => bit (M g))]
  simp only [num,pow_two,mul_assoc]

private theorem transfer {V : Finset α} {A : Bool → RelationOn α} {r D : ℕ}
    (L : ∀ b, Labels V (A b) r D) (B : Template)
    {s : Finset (Fin h × Fin h)} {i j : Fin h} (ij : i < j) (out : (i,j) ∉ s) :
    let M := Mix B A (fun b => (L b).pred)
    V.card^2 * num (box V h) (M (insert (i,j) s)) ≤
      r * (V.card^2 * num (box V h) (M s)) + V.card^h * (V.card^2 / D) := by
  have hh := sum_le_sum (s:=box V h) (fun f _ => fiber L B ij out f)
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,box_card,
      double i j, double i j] at hh
  exact hh

def depth (h : ℕ) := 4*h^2

private theorem scale {h r k : ℕ} (hh : 2 ≤ h) (hr : h ≤ r) (hk : k ≤ h^2) :
    (2*r)^h * (k*r^k) < r^(depth h) := by
  have rp : 1 < r := by omega
  have h2 : h ≤ h^2 := by nlinarith
  calc
    _ ≤ (r*r)^h * (r^2*r^k) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _)
        (Nat.mul_le_mul_right _ (hk.trans (Nat.pow_le_pow_left hr _)))
    _ = r ^ (h+h+2+k) := by rw [Nat.mul_pow]; simp only [pow_add,mul_assoc]
    _ < _ := by
      apply Nat.pow_lt_pow_right rp
      unfold depth
      nlinarith

/-- Predicted copies are rare if no actual assignment satisfies all the tests. -/
theorem rare {V : Finset α} {A : Bool → RelationOn α} {r : ℕ}
    (L : ∀ b, Labels V (A b) r (r^(depth h))) (B : Template)
    (hh : 2 ≤ h) (hr : h ≤ r) (pos : 0 < V.card)
    (free : ∀ f : Word α h, ¬Fits B A f) :
    (2*r)^h * num (box V h) (Fits B (fun b => (L b).pred)) < V.card^h := by
  let D := r^(depth h)
  let P (b : Bool) := (L b).pred
  let M := Mix B A P (h:=h)
  let e := V.card^h * (V.card^2 / D)
  have rp : 0 < r := by omega
  have dp : 0 < D := by unfold D; positivity
  have aux (s : Finset (Fin h × Fin h)) (good : ∀ p ∈ s, p.1 < p.2) :
      V.card^2 * num (box V h) (M s) ≤ s.card * r^s.card * e := by
    induction s using Finset.induction_on with
    | empty =>
      have no (f : Word α h) : ¬ M ∅ f := by
        intro fit
        apply free f
        intro i j ij
        simpa using fit i j ij
      simp [num,no,bit]
    | @insert p s out ih =>
      have prev := ih (fun q hq => good q (mem_insert_of_mem hq))
      obtain ⟨i,j⟩ := p
      have step := transfer L B (show i < j from good (i,j) (mem_insert_self ..)) out
      rw [card_insert_of_notMem out]
      refine step.trans ?_
      calc
        _ ≤ r * (s.card*r^s.card*e) + e := Nat.add_le_add_right (Nat.mul_le_mul_left r prev) _
        _ ≤ r * (s.card*r^s.card*e) + r^(s.card+1)*e :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_left e (by positivity)) _
        _ = _ := by ring
  let S := (univ : Finset (Fin h × Fin h)).filter (fun p => p.1 < p.2)
  have eq : M S = Fits B P (h:=h) := by
    funext f
    apply propext
    constructor <;> intro H i j ij <;> simpa [S,ij] using H i j ij
  have upper := aux S (fun _ hp => (mem_filter.mp hp).2)
  rw [eq] at upper
  have hs : S.card ≤ h^2 := by simpa [pow_two] using card_le_univ S
  have lt : (2*r)^h * (S.card*r^S.card) < D := scale hh hr hs
  have vp : 0 < V.card^h * V.card^2 := by positivity
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (D*V.card^2))
  calc
    _ = D * ((2*r)^h * (V.card^2 * num (box V h) (Fits B P))) := by unfold P; ring
    _ ≤ D * ((2*r)^h * (S.card*r^S.card*e)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ upper)
    _ = ((2*r)^h * (S.card*r^S.card)) * (V.card^h * (V.card^2 / D * D)) := by unfold e; ring
    _ ≤ ((2*r)^h * (S.card*r^S.card)) * (V.card^h * V.card^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..))
    _ < D * (V.card^h * V.card^2) := Nat.mul_lt_mul_of_pos_right lt vp
    _ = _ := by ring
end Lemmata.PerfectComm.General
