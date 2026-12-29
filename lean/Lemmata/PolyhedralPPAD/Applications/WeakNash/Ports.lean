module

public import Lemmata.PolyhedralPPAD.Applications.WeakNash.Rounding

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Disjoint coordinate copies for eq:weakports. A ticket is one of Q
possible copies of a nonnegative payoff entry. Negative incentives are
represented by action zero. A fixed alphabet can split an action into
several labels whose masses add to its probability. -/

open Finset
open scoped Classical
noncomputable section
namespace Lemmata.PolyhedralPPAD.WeakNash
open Compiler

variable {m Q n : ℕ} {A : Type} [Fintype A]

abbrev Ticket (A : Type) (Q : ℕ) := A × A × Fin Q
abbrev Wire (m : ℕ) (A : Type) (Q : ℕ) := (Seat m × Ticket A Q) × Bool
abbrev Slot (A : Type) (Q : ℕ) := (Fin 3 × Ticket A Q) × Bool

/-- A ticket is used precisely when its index is below the rounded
payoff count for the two actions carried by its labels. -/
def live (G : Game m) (act : A → Bool) (s : Seat m) (t : Ticket A Q) : Prop :=
  t.2.2.val < ticks Q (G.pay s (act t.1) (act t.2.1))

def link (G : Game m) (act : A → Bool) (Q : ℕ) : Matching (Wire m A Q) where
  src w := if w.2 = true ∧ live G act w.1.1 w.1.2 then some ((G.rev w.1.1,w.1.2),false) else none
  inj := by
    rintro ⟨⟨s,t⟩,b⟩ ⟨⟨s',t'⟩,b'⟩ j h h'
    split at h <;> try contradiction
    split at h' <;> try contradiction
    have e := Prod.mk.inj (Prod.mk.inj (Option.some.inj (h.trans h'.symm))).1
    have : s = s' := G.rev.injective e.1
    have : t = t' := e.2
    simp_all
  sq_zero := by
    intro i j h
    split at h <;> try contradiction
    cases Option.some.inj h
    simp

def value (p : Fin m → A → ℝ) (w : Wire m A Q) :=
  p w.1.1.1 (if w.2 then w.1.2.1 else w.1.2.2.1)

def Mass (act : A → Bool) (x : Fin m → ℝ) (p : Fin m → A → ℝ) : Prop :=
  ∀ i (f : Bool → ℝ), (∑ a, p i a * f (act a)) = mix (x i) f

def edgeScore (G : Game m) (Q : ℕ) (x : Fin m → ℝ) (s : Seat m) (z : ℝ) :=
  mix z (fun a => mix (x (G.rev s).1) (fun b => ticks Q (G.pay s a b)))

lemma score_sum (G : Game m) (Q : ℕ) (x z : Fin m → ℝ) :
    score G Q x z = ∑ s : Seat m, (edgeScore G Q x s (z s.1) - edgeScore G Q x s (x s.1)) := by
  simp only [score,edgeScore,rounded,mix,Fintype.sum_prod_type,mul_sum,mul_add,sum_add_distrib,
    sum_sub_distrib]

lemma sum_tickets {k : ℕ} (h : k ≤ Q) (c : ℝ) :
    (∑ r : Fin Q, if r.val < k then c else 0) = c * k := by
  have he : (range Q).filter (fun j => j < k) = range k := by ext; simp; omega
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < k then c else 0),← sum_filter,he]
  simp [mul_comm]

variable {act : A → Bool} {x z : Fin m → ℝ} {p u : Fin m → A → ℝ}

lemma mass_dot (G : Game m) (Q : ℕ) (hp : Mass act x p) (hu : Mass act z u) (s : Seat m) :
    (∑ a, ∑ b, (u s.1 a * p (G.rev s).1 b) * ticks Q (G.pay s (act a) (act b))) =
      edgeScore G Q x s (z s.1) := by
  simp only [mul_assoc,← mul_sum]
  have h (a : A) := hp (G.rev s).1 (fun b => ticks Q (G.pay s (act a) b))
  simp_rw [h]
  exact hu s.1 (fun a => mix (x (G.rev s).1) (fun b => ticks Q (G.pay s a b)))

/-- Each rounded payoff unit contributes one gain term. -/
theorem weakports (G : Game m) (Q : ℕ) (hp : Mass act x p) (hu : Mass act z u) :
    Gain (link G act Q) (value p) (value u) = score G Q x z := by
  rw [score_sum]
  unfold Gain dot
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  rw [← mass_dot G Q hp hu,← mass_dot G Q hp hp]
  simp only [Ticket,Fintype.sum_prod_type,← sum_sub_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have hq := tick_le (q := Q) (u := G.pay s (act a) (act b))
    ⟨(pay_range G s _ _).1,(pay_range G s _ _).2.trans (by norm_num)⟩
  rw [← sub_mul,← sub_mul,← sum_tickets hq]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j.val < ticks Q (G.pay s (act a) (act b)) <;>
    simp [link,Matching.apply,value,live,h]

/-- The action-payoff difference after rounding the four entries in each
incident table to multiples of 1/Q. -/
def roundedField (G : Game m) (Q : ℕ) (x : Fin m → ℝ) (i : Fin m) :=
  (rounded G Q x i true - rounded G Q x i false) / Q

lemma score_dot (G : Game m) (hQ : 0 < Q) (x z : Fin m → ℝ) :
    score G Q x z = Q * dot (z-x) (roundedField G Q x) := by
  have hp : (0 : ℝ) < Q := by positivity
  rw [score,dot,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [Pi.sub_apply,mix,roundedField]
  field_simp
  ring

/-- Equation weakports in the unnormalized dot-product convention. -/
theorem weakports_dot (G : Game m) (hQ : 0 < Q) (hp : Mass act x p) (hu : Mass act z u) :
    Gain (link G act Q) (value p) (value u) = Q * dot (z-x) (roundedField G Q x) :=
  (weakports G Q hp hu).trans (score_dot G hQ x z)

/-- The normalized error budget used in the paper. -/
theorem round_loss (G : Game m) (hm : 0 < m) (hQ : 0 < Q) {κ : ℝ}
    (hk : 24 ≤ Q*κ) (hx : x ∈ cube _) (hz : z ∈ cube _) :
    |ndot (z-x) (field G x) - ndot (z-x) (roundedField G Q x)| ≤ κ/8 := by
  have he := round_score G Q hx hz
  simp only [changePay_eq,score_dot G hQ,dot,Pi.sub_apply,← mul_sub,abs_mul,
    Nat.abs_cast] at he
  simp only [ndot,Fintype.card_fin,dot,Pi.sub_apply,← sub_div,abs_div,Nat.abs_cast]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < m)]
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < Q by positivity)
  linarith [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) m)]

/-- Pull a coordinate injection back to one entry per wire. -/
def wireMap {E : Type} (block : Fin m × E ↪ Fin n) (slot : Slot A Q ↪ E) :
    Wire m A Q ↪ Fin n where
  toFun w := block (w.1.1.1,slot ((w.1.1.2,w.1.2),w.2))
  inj' := by
    rintro ⟨⟨⟨i,j⟩,t⟩,b⟩ ⟨⟨⟨i',j'⟩,t'⟩,b'⟩ h
    simpa [Prod.mk.injEq,and_assoc] using h

def wired {E : Type} (G : Game m) (act : A → Bool) (block : Fin m × E ↪ Fin n)
    (slot : Slot A Q ↪ E) := Reindex.push (wireMap block slot) (link G act Q)

/-- A perturbation of the current point costs at most twice its coordinate
error per ambient coordinate. The comparison point stays exact. -/
lemma perturb {ι : Type} [Fintype ι] (M : Matching ι) {x y z : ι → ℝ}
    (hy : y ∈ cube ι) (hx : x ∈ cube ι) (hz : z ∈ cube ι)
    {δ : ℝ} (hd : 0 ≤ δ) (h : ∀ i, |x i - y i| ≤ δ) :
    Gain M x z ≤ Gain M y z + Fintype.card ι * (2 * δ) := by
  rw [Gain,Gain,dot,dot,← nsmul_eq_mul,← card_univ,← sum_const,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hs : |M.apply x i - M.apply y i| ≤ δ := by
    unfold Matching.apply
    cases M.src i <;> simp [h,hd]
  have ha := mul_le_mul (cube_sub_supLE hx hz i) hs (abs_nonneg _) zero_le_one
  have hb := mul_le_mul (h i) (show |M.apply y i| ≤ 1 by
    rw [abs_of_nonneg (M.apply_mem_cube hy i).1]; exact (M.apply_mem_cube hy i).2)
    (abs_nonneg _) hd
  rw [← abs_mul] at ha hb
  simp only [Pi.sub_apply] at *
  linarith [(abs_le.mp ha).2,(abs_le.mp hb).1]

theorem score_bound {E : Type} {block : Fin m × E ↪ Fin n} {slot : Slot A Q ↪ E}
    {G : Game m} {v y : Fin n → ℝ} {P : Set (Fin n → ℝ)} {ρ d : ℝ}
    (hn : 0 < n) (hv : v ∈ cube _) (hy : y ∈ cube _) (hs : P ⊆ cube _)
    (hd : 0 ≤ d) (had : ∀ i, |y i-v i| ≤ d)
    (hgap : GapLE P (wired G act block slot) v ρ)
    (hp : Mass act x p) (he : ∀ w, y (wireMap block slot w) = value p w)
    (hlift : ∀ z ∈ cube (Fin m), ∃ z' ∈ P, ∃ u, Mass act z u ∧
      ∀ w, z' (wireMap block slot w) = value u w) :
    ∀ z ∈ cube (Fin m), score G Q x z ≤ ρ*n+n*(2*d) := by
  intro z hz
  obtain ⟨z',hz',u,hu,hu'⟩ := hlift z hz
  have hb := hgap _ hz'
  rw [gain_eq,Fintype.card_fin,div_le_iff₀ (by positivity)] at hb
  have ht := perturb (wired G act block slot) hv hy (hs hz') hd had
  rw [Fintype.card_fin] at ht
  apply le_trans _ (ht.trans (add_le_add_left hb _))
  rw [wired,Reindex.Gain_push,funext he,funext hu',weakports G Q hp hu]

end Lemmata.PolyhedralPPAD.WeakNash
