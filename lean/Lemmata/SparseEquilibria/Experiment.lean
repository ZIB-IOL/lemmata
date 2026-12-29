module

public import Lemmata.SparseEquilibria.Transcript

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The experiment of `app:exchange` and `lem:read`

`H` rounds; in round `k` a fresh address `ι k ∈ [n]` is drawn and both players give a sign.
A *table* of a player gives a sign at every internal node of the binary tree of depth `H`; a
node at depth `k` is a prefix (of length `k`) of the *opposing* signs (`Table H`). An address
list is `ι : Fin H → Fin n`. A table law is a probability on tables for every list `ι`
(`ActionLaw.law`; the manuscript's density is `2^{k_H}` times it, and the relative entropy of
densities against the uniform reference equals `KLlaw`).

An action law is constrained exactly as in the manuscript: the probability `reach` that the
table produces the own signs `mine` along the opposing signs `theirs` below round `k`, followed
by a plus at the next node, is `reach · p(z_v i)` with `p(θ) = 1/2 + θ/16`, where `z` is a
vector field on histories `v = (addresses, own signs, opposing signs below k)` and `i = ι k` is
the fresh address (`ActionLaw.plus`). Independence of `reach` from the completion of `ι` is a
consequence (`ActionLaw.reach_prefix`). The sign field `z` is the own vector `x_v` (row) or
`J y_v` (column); here only `|z| ≤ 4` is used.

Given laws `a`, `b` and a list `ι`, the tables are drawn independently and play
simultaneously (`run`); a transcript `w = (s, o)` is a pair of full sign sequences.

Main results:
* `read_identity` (`lem:read`, identity): `KL(b‖b') = E_ι Σ_w a_w b_w KL(b_{|w} ‖ b'_{|w}) +
  E_{a,b} Σ_v KL(Ber p(z_v i) ‖ Ber p(z'_v i))`;
* `read_bound` (`lem:read`, inequality): `KL(b‖b') ≥ (1/128) E_{a,b} Σ_v ‖z_v − z'_v‖_n²`;
* `uniformLaw`: the uniform table law is an action law with sign field `0` (`p(0) = 1/2`),
  which is the case `b' ≡ 1` of the lemma.
-/

open Real Finset
open scoped Classical
noncomputable section
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse

variable {n H : ℕ}

/-- Address lists `ι ∈ [n]^H`. -/
abbrev Addr (n H : ℕ) := Fin H → Fin n
/-- Full sign sequences. -/
abbrev Signs (H : ℕ) := Fin H → Bool
/-- A table: a sign at every node of the binary tree of depth `H`, nodes at depth `k` being
the prefixes of length `k` of the opposing signs. -/
abbrev Table (H : ℕ) := (k : Fin H) → (Fin k → Bool) → Bool

/-- The prefix of length `k` of a sequence. -/
def pre {α : Type*} (s : Fin H → α) (k : Fin H) : Fin k → α :=
  fun j => s (Fin.castLE k.isLt.le j)

lemma pre_congr {α : Type*} {s s' : Fin H → α} {k : Fin H}
    (h : ∀ j : Fin H, j.val < k.val → s j = s' j) : pre s k = pre s' k := by
  funext j
  exact h _ (by simp)

/-- The table agrees with the own signs `mine` along the opposing signs `theirs` below `m`. -/
def Agrees (θ : Table H) (mine theirs : Signs H) (m : ℕ) : Prop :=
  ∀ j : Fin H, j.val < m → θ j (pre theirs j) = mine j

/-- The reach probability of a prefix under a table law. -/
def reach (law : Table H → ℝ) (mine theirs : Signs H) (m : ℕ) : ℝ :=
  ∑ θ, if Agrees θ mine theirs m then law θ else 0

lemma agrees_succ {θ : Table H} {mine theirs : Signs H} (k : Fin H) :
    Agrees θ mine theirs (k.val + 1) ↔
      Agrees θ mine theirs k.val ∧ θ k (pre theirs k) = mine k := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega), h k (by omega)⟩
  · rintro ⟨h, hk⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · exact h j hj
    · have : j = k := Fin.ext hj
      subst this
      exact hk

lemma agrees_congr {θ : Table H} {s s' o o' : Signs H} {m : ℕ}
    (hs : ∀ j : Fin H, j.val < m → s j = s' j) (ho : ∀ j : Fin H, j.val < m → o j = o' j) :
    Agrees θ s o m ↔ Agrees θ s' o' m := by
  have hp (j : Fin H) (hj : j.val < m) : pre o j = pre o' j :=
    pre_congr fun i hi => ho i (by omega)
  constructor
  · intro h j hj; rw [← hs j hj, ← hp j hj]; exact h j hj
  · intro h j hj; rw [hs j hj, hp j hj]; exact h j hj

/-- A vector field on histories: `z k (addresses < k) (own signs < k) (opposing signs < k) i`. -/
abbrev HField (n H : ℕ) :=
  (k : Fin H) → (Fin k → Fin n) → (Fin k → Bool) → (Fin k → Bool) → Fin n → ℝ

/-- The value of a history field at round `k` of `(ι, mine, theirs)` and the fresh address. -/
def HField.at (z : HField n H) (ι : Addr n H) (mine theirs : Signs H) (k : Fin H) : ℝ :=
  z k (pre ι k) (pre mine k) (pre theirs k) (ι k)

/-- Exchange the two sign arguments (own-first notation of the other player). -/
def HField.swap (z : HField n H) : HField n H := fun k ι s o i => z k ι o s i

/-- An action law of the experiment, in own-first notation. -/
structure ActionLaw (n H : ℕ) where
  law : Addr n H → Table H → ℝ
  pos : ∀ ι θ, 0 < law ι θ
  sum_one : ∀ ι, ∑ θ, law ι θ = 1
  z : HField n H
  bound : ∀ k ι s o i, |z k ι s o i| ≤ 4
  plus : ∀ ι (mine theirs : Signs H) (k : Fin H),
    (∑ θ, if Agrees θ mine theirs k.val ∧ θ k (pre theirs k) = true then law ι θ else 0) =
      reach (law ι) mine theirs k.val * prob (z.at ι mine theirs k)

lemma split_sign (A : Prop) (b : Bool) (l : ℝ) :
    (if A then l else 0) = (if A ∧ b = true then l else 0) + (if A ∧ b = false then l else 0) := by
  by_cases hA : A <;> cases b <;> simp [hA]

lemma signProb_pos {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (σ : Bool) : 0 < signProb p σ := by
  cases σ <;> simp [signProb, hp.1, hp.2]

namespace ActionLaw
variable (a : ActionLaw n H)

lemma prob_mem (ι : Addr n H) (mine theirs : Signs H) (k : Fin H) :
    prob (a.z.at ι mine theirs k) ∈ Set.Ioo (0:ℝ) 1 := prob_in (a.bound _ _ _ _ _)

/-- The sign at the next node has the prescribed probability, for either sign. -/
theorem step (ι : Addr n H) (mine theirs : Signs H) (k : Fin H) (σ : Bool) :
    (∑ θ, if Agrees θ mine theirs k.val ∧ θ k (pre theirs k) = σ then a.law ι θ else 0) =
      reach (a.law ι) mine theirs k.val * signProb (prob (a.z.at ι mine theirs k)) σ := by
  cases σ
  · have h1 := a.plus ι mine theirs k
    have h2 : reach (a.law ι) mine theirs k.val =
        (∑ θ, if Agrees θ mine theirs k.val ∧ θ k (pre theirs k) = true then a.law ι θ else 0) +
        (∑ θ, if Agrees θ mine theirs k.val ∧ θ k (pre theirs k) = false then a.law ι θ else 0) := by
      unfold reach
      rw [← sum_add_distrib]
      exact sum_congr rfl fun θ _ => split_sign _ (θ k (pre theirs k)) _
    simp only [signProb, Bool.false_eq_true, ↓reduceIte]
    rw [mul_sub, mul_one]
    linarith
  · simpa [signProb] using a.plus ι mine theirs k

theorem reach_zero (ι : Addr n H) (mine theirs : Signs H) : reach (a.law ι) mine theirs 0 = 1 := by
  simp [reach, Agrees, a.sum_one]

theorem reach_succ (ι : Addr n H) (mine theirs : Signs H) (k : Fin H) :
    reach (a.law ι) mine theirs (k.val + 1) =
      reach (a.law ι) mine theirs k.val * signProb (prob (a.z.at ι mine theirs k)) (mine k) := by
  rw [← a.step]
  unfold reach
  simp only [agrees_succ]

theorem reach_pos (ι : Addr n H) (mine theirs : Signs H) :
    ∀ m ≤ H, 0 < reach (a.law ι) mine theirs m := by
  intro m
  induction m with
  | zero => intro _; rw [reach_zero]; norm_num
  | succ m ih =>
    intro hm
    have := a.reach_succ ι mine theirs ⟨m, hm⟩
    simp only at this
    rw [this]
    exact mul_pos (ih (by omega)) (signProb_pos (a.prob_mem _ _ _ _) _)

/-- The reach of a prefix does not depend on the completion of the address list. -/
theorem reach_prefix (mine theirs : Signs H) :
    ∀ m ≤ H, ∀ ι ι' : Addr n H, (∀ j : Fin H, j.val < m → ι j = ι' j) →
      reach (a.law ι) mine theirs m = reach (a.law ι') mine theirs m := by
  intro m
  induction m with
  | zero => intro _ ι ι' _; rw [reach_zero, reach_zero]
  | succ m ih =>
    intro hm ι ι' h
    have e := a.reach_succ ι mine theirs ⟨m, hm⟩
    have e' := a.reach_succ ι' mine theirs ⟨m, hm⟩
    simp only at e e'
    rw [e, e', ih (by omega) ι ι' (fun j hj => h j (by omega))]
    have hz : a.z.at ι mine theirs ⟨m, hm⟩ = a.z.at ι' mine theirs ⟨m, hm⟩ := by
      simp only [HField.at]
      rw [pre_congr (fun j hj => h j (by simp at hj; omega)), h ⟨m, hm⟩ (by simp)]
    rw [hz]

/-- The reach of a full sign sequence is the product of the sign probabilities. -/
theorem reach_prod (ι : Addr n H) (mine theirs : Signs H) :
    reach (a.law ι) mine theirs H =
      ∏ k : Fin H, signProb (prob (a.z.at ι mine theirs k)) (mine k) := by
  have key : ∀ m ≤ H, reach (a.law ι) mine theirs m =
      ∏ k : Fin H, if k.val < m then signProb (prob (a.z.at ι mine theirs k)) (mine k) else 1 := by
    intro m
    induction m with
    | zero => intro _; simp [reach_zero]
    | succ m ih =>
      intro hm
      have e := a.reach_succ ι mine theirs ⟨m, hm⟩
      simp only at e
      rw [e, ih (by omega)]
      have hpt (k : Fin H) :
          (if k.val < m + 1 then signProb (prob (a.z.at ι mine theirs k)) (mine k) else 1) =
          (if k.val < m then signProb (prob (a.z.at ι mine theirs k)) (mine k) else 1) *
          (if k = ⟨m, hm⟩ then signProb (prob (a.z.at ι mine theirs k)) (mine k) else 1) := by
        by_cases h1 : k.val < m
        · have : k ≠ ⟨m, hm⟩ := fun h => by rw [h] at h1; simp at h1
          simp [h1, this, show k.val < m + 1 by omega]
        · by_cases h2 : k = ⟨m, hm⟩
          · subst h2; simp
          · have : ¬ k.val < m + 1 := fun h => h2 (Fin.ext (by simp; omega))
            simp [h1, h2, this]
      rw [Fintype.prod_congr _ _ hpt, prod_mul_distrib, Fintype.prod_ite_eq']
  rw [key H le_rfl]
  exact Fintype.prod_congr _ _ fun k => by simp [k.isLt]

end ActionLaw

/-! The play of two tables. -/

/-- Simultaneous play of the own table `θ` and the opposing table `φ`: in round `k` each table
is read at the prefix of the other player's signs. -/
def run (θ φ : Table H) (k : Fin H) : Bool × Bool :=
  (θ k (fun j => (run θ φ (Fin.castLE k.isLt.le j)).2),
   φ k (fun j => (run θ φ (Fin.castLE k.isLt.le j)).1))
termination_by k.val
decreasing_by all_goals (simp only [Fin.val_castLE]; exact j.isLt)

/-- The own signs of the play. -/
def own (θ φ : Table H) : Signs H := fun k => (run θ φ k).1
/-- The opposing signs of the play. -/
def opp (θ φ : Table H) : Signs H := fun k => (run θ φ k).2

lemma own_eq (θ φ : Table H) (k : Fin H) : own θ φ k = θ k (pre (opp θ φ) k) := by
  simp only [own]; rw [run]; rfl

lemma opp_eq (θ φ : Table H) (k : Fin H) : opp θ φ k = φ k (pre (own θ φ) k) := by
  simp only [opp]; rw [run]; rfl

/-- A play has a given prefix iff both tables agree with it. -/
theorem prefix_iff {θ φ : Table H} {s o : Signs H} {m : ℕ} :
    (∀ j : Fin H, j.val < m → own θ φ j = s j ∧ opp θ φ j = o j) ↔
      Agrees θ s o m ∧ Agrees φ o s m := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [← (h j hj).1, own_eq]
      congr 1
      exact pre_congr fun i hi => ((h i (by omega)).2).symm
    · rw [← (h j hj).2, opp_eq]
      congr 1
      exact pre_congr fun i hi => ((h i (by omega)).1).symm
  · rintro ⟨hθ, hφ⟩
    suffices ∀ t, ∀ j : Fin H, j.val = t → j.val < m → own θ φ j = s j ∧ opp θ φ j = o j from
      fun j => this _ j rfl
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro j hj hjm
      have ho : pre (opp θ φ) j = pre o j :=
        pre_congr fun i hi => (ih i.val (by omega) i rfl (by omega)).2
      have hs : pre (own θ φ) j = pre s j :=
        pre_congr fun i hi => (ih i.val (by omega) i rfl (by omega)).1
      exact ⟨by rw [own_eq, ho]; exact hθ j hjm, by rw [opp_eq, hs]; exact hφ j hjm⟩

/-- The play is the unique transcript with which both tables agree. -/
theorem both_iff {θ φ : Table H} {s o : Signs H} :
    Agrees θ s o H ∧ Agrees φ o s H ↔ s = own θ φ ∧ o = opp θ φ := by
  rw [← prefix_iff]
  constructor
  · intro h
    exact ⟨funext fun j => ((h j j.isLt).1).symm, funext fun j => ((h j j.isLt).2).symm⟩
  · rintro ⟨rfl, rfl⟩ j _
    exact ⟨rfl, rfl⟩

lemma opp_at {θ φ : Table H} {s o : Signs H} {k : Fin H}
    (h : Agrees θ s o k.val ∧ Agrees φ o s k.val) : opp θ φ k = φ k (pre s k) := by
  rw [opp_eq]
  congr 1
  exact pre_congr fun i hi => ((prefix_iff.mpr h) i hi).1

/-! Decomposition of the experiment by the prefix of the play. -/

/-- The canonical representative of the prefix below `m`. -/
def canon (m : ℕ) (s : Signs H) : Signs H := fun j => if j.val < m then s j else false

lemma canon_eq_iff {m : ℕ} {x s : Signs H} :
    canon m x = s ↔ canon m s = s ∧ ∀ j : Fin H, j.val < m → x j = s j := by
  constructor
  · rintro rfl
    refine ⟨funext fun j => ?_, fun j hj => by simp [canon, hj]⟩
    by_cases hj : j.val < m <;> simp [canon, hj]
  · rintro ⟨hs, h⟩
    funext j
    by_cases hj : j.val < m
    · simp [canon, hj, h j hj]
    · rw [← hs]; simp [canon, hj]

lemma pre_canon (k : Fin H) (s : Signs H) : pre (canon k.val s) k = pre s k :=
  pre_congr fun j hj => by simp [canon, hj]

lemma sum_swap3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (X : α → β → γ → ℝ) :
    ∑ a, ∑ b, ∑ c, X a b c = ∑ c, ∑ a, ∑ b, X a b c := by
  calc ∑ a, ∑ b, ∑ c, X a b c = ∑ a, ∑ c, ∑ b, X a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, X a b c := Finset.sum_comm

lemma sum_swap4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (X : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, X a b c d = ∑ c, ∑ d, ∑ a, ∑ b, X a b c d := by
  rw [sum_swap3 (fun a b c => ∑ d, X a b c d)]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact sum_swap3 (fun a b d => X a b c d)

lemma sum_swap4' {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (X : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, X a b c d = ∑ d, ∑ a, ∑ b, ∑ c, X a b c d := by
  rw [Finset.sum_congr rfl fun a _ => sum_swap3 (X a), Finset.sum_comm]

/-- Group a sum over pairs of tables by the prefix of the play below `m`. -/
theorem decomp (m : ℕ) (ω : Table H → Table H → ℝ) (F : Signs H → Signs H → ℝ)
    (hF : ∀ s o, F s o = F (canon m s) (canon m o)) :
    ∑ θ, ∑ φ, ω θ φ * F (own θ φ) (opp θ φ) =
      ∑ s, ∑ o, if canon m s = s ∧ canon m o = o then
        F s o * ∑ θ, ∑ φ, (if Agrees θ s o m ∧ Agrees φ o s m then ω θ φ else 0) else 0 := by
  have h1 (θ φ : Table H) : ω θ φ * F (own θ φ) (opp θ φ) =
      ∑ s, ∑ o, if canon m (own θ φ) = s ∧ canon m (opp θ φ) = o then ω θ φ * F s o else 0 := by
    rw [hF (own θ φ)]
    rw [Fintype.sum_eq_single (canon m (own θ φ)) ?_]
    · rw [Fintype.sum_eq_single (canon m (opp θ φ)) ?_]
      · simp
      · intro o ho; simp [Ne.symm ho]
    · intro s hs; exact sum_eq_zero fun o _ => by simp [Ne.symm hs]
  simp_rw [h1]
  rw [sum_swap4]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun o _ => ?_
  by_cases hc : canon m s = s ∧ canon m o = o
  · rw [if_pos hc, mul_sum]
    refine sum_congr rfl fun θ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun φ _ => ?_
    have hiff : (canon m (own θ φ) = s ∧ canon m (opp θ φ) = o) ↔
        (Agrees θ s o m ∧ Agrees φ o s m) := by
      rw [canon_eq_iff (x := own θ φ), canon_eq_iff (x := opp θ φ), ← prefix_iff]
      constructor
      · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ j hj; exact ⟨h1 j hj, h2 j hj⟩
      · intro h; exact ⟨⟨hc.1, fun j hj => (h j hj).1⟩, ⟨hc.2, fun j hj => (h j hj).2⟩⟩
    by_cases hh : Agrees θ s o m ∧ Agrees φ o s m
    · rw [if_pos (hiff.mpr hh), if_pos hh]; ring
    · rw [if_neg (fun h => hh (hiff.mp h)), if_neg hh, mul_zero]
  · rw [if_neg hc]
    refine sum_eq_zero fun θ _ => sum_eq_zero fun φ _ => ?_
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hc ⟨(canon_eq_iff.mp h1).1, (canon_eq_iff.mp h2).1⟩

lemma sum_prod_ite (P : Table H → Prop) (Q : Table H → Prop) (A B : Table H → ℝ) :
    (∑ θ, ∑ φ, if P θ ∧ Q φ then A θ * B φ else 0) =
      (∑ θ, if P θ then A θ else 0) * (∑ φ, if Q φ then B φ else 0) := by
  rw [sum_mul_sum]
  refine sum_congr rfl fun θ _ => sum_congr rfl fun φ _ => ?_
  by_cases hP : P θ <;> by_cases hQ : Q φ <;> simp [hP, hQ]

/-- The weight of a prefix below `k` is the product of the two reach probabilities. -/
lemma weight_prefix (A B : Table H → ℝ) (s o : Signs H) (m : ℕ) :
    (∑ θ, ∑ φ, if Agrees θ s o m ∧ Agrees φ o s m then A θ * B φ else 0) =
      reach A s o m * reach B o s m := by
  rw [sum_prod_ite]; rfl

/-- One step of the tower property: given the history, the opposing sign at round `k` has the
law prescribed by the opposing action law. The own weights `A` are arbitrary. -/
theorem tower (A : Table H → ℝ) (b : ActionLaw n H) (ι : Addr n H) (k : Fin H)
    (G : Signs H → Signs H → Bool → ℝ)
    (hG : ∀ s o σ, G s o σ = G (canon k.val s) (canon k.val o) σ) :
    ∑ θ, ∑ φ, A θ * b.law ι φ * G (own θ φ) (opp θ φ) (opp θ φ k) =
      ∑ θ, ∑ φ, A θ * b.law ι φ *
        ∑ σ, signProb (prob (b.z.at ι (opp θ φ) (own θ φ) k)) σ * G (own θ φ) (opp θ φ) σ := by
  have hL (θ φ : Table H) : A θ * b.law ι φ * G (own θ φ) (opp θ φ) (opp θ φ k) =
      ∑ σ, (if opp θ φ k = σ then A θ * b.law ι φ else 0) * G (own θ φ) (opp θ φ) σ := by
    rw [Fintype.sum_eq_single (opp θ φ k) ?_]
    · simp
    · intro σ hσ; simp [Ne.symm hσ]
  simp_rw [hL]
  rw [sum_swap3 (fun θ φ σ => (if opp θ φ k = σ then A θ * b.law ι φ else 0) *
      G (own θ φ) (opp θ φ) σ)]
  simp_rw [fun σ => decomp k.val (fun θ φ => if opp θ φ k = σ then A θ * b.law ι φ else 0)
    (fun s o => G s o σ) (fun s o => hG s o σ)]
  have hR := decomp k.val (fun θ φ => A θ * b.law ι φ)
    (fun s o => ∑ σ, signProb (prob (b.z.at ι o s k)) σ * G s o σ) (fun s o => by
      simp only [HField.at, pre_canon]
      exact sum_congr rfl fun σ _ => by rw [hG])
  rw [hR]
  have hw (s o : Signs H) (σ : Bool) :
      (∑ θ, ∑ φ, if Agrees θ s o k.val ∧ Agrees φ o s k.val then
        (if opp θ φ k = σ then A θ * b.law ι φ else 0) else 0) =
      reach A s o k.val * (reach (b.law ι) o s k.val * signProb (prob (b.z.at ι o s k)) σ) := by
    rw [← b.step]
    conv_rhs => rw [reach]
    rw [sum_mul_sum]
    refine sum_congr rfl fun θ _ => sum_congr rfl fun φ _ => ?_
    by_cases h1 : Agrees θ s o k.val <;> by_cases h2 : Agrees φ o s k.val
    · rw [opp_at ⟨h1, h2⟩]
      by_cases hσ : φ k (pre s k) = σ <;> simp [h1, h2, hσ]
    all_goals simp [h1, h2]
  have hw0 (s o : Signs H) :
      (∑ θ, ∑ φ, if Agrees θ s o k.val ∧ Agrees φ o s k.val then A θ * b.law ι φ else 0) =
      reach A s o k.val * reach (b.law ι) o s k.val := weight_prefix _ _ _ _ _
  simp_rw [hw, hw0]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  by_cases hc : canon k.val s = s ∧ canon k.val o = o
  · simp only [if_pos hc, sum_mul]
    exact sum_congr rfl fun σ _ => by ring
  · simp [hc]

/-! The experiment averaged over the address list. -/

/-- `E_ι` of a quantity at the list. -/
def avg (f : Addr n H → ℝ) : ℝ := (∑ ι, f ι) / (n : ℝ) ^ H

/-- `E_{a,b} Σ_v F(v, i)`: expectation over the uniform list and the two independent tables,
summed over the `H` visited histories, at the fresh address. -/
def visits (a b : ActionLaw n H) (F : HField n H) : ℝ :=
  avg fun ι => ∑ θ, ∑ φ, a.law ι θ * b.law ι φ * ∑ k, F.at ι (own θ φ) (opp θ φ) k

/-- Relative entropy of the table laws, averaged over the list (`KL(b‖b')` of the densities
with respect to the uniform reference). -/
def KLlaw (b b' : ActionLaw n H) : ℝ := avg fun ι => kl (b.law ι) (b'.law ι)

/-- Indicator of the opposing tables consistent with the transcript `w = (s, o)` (`F_w`). -/
def chi (w : Signs H × Signs H) (φ : Table H) : ℝ := if Agrees φ w.2 w.1 H then 1 else 0

/-- `E_ι Σ_w a_w b_w KL(b_{|w} ‖ b'_{|w})`. -/
def hidden (a b b' : ActionLaw n H) : ℝ :=
  avg fun ι => ∑ w : Signs H × Signs H,
    reach (a.law ι) w.1 w.2 H * (reach (b.law ι) w.2 w.1 H *
      ∑ φ, chi w φ * rel (b.law ι φ / reach (b.law ι) w.2 w.1 H)
        (b'.law ι φ / reach (b'.law ι) w.2 w.1 H))

/-- The Bernoulli relative entropy of the opposing signs at a history, from the opposing laws'
fields (own-first for the opposing player, hence the swap). -/
def klField (b b' : ActionLaw n H) : HField n H :=
  fun k ι s o i => binaryKL (prob (b.z k ι o s i)) (prob (b'.z k ι o s i))

/-- `‖z_v − z'_v‖_n²` of the opposing fields at a history (independent of the fresh address). -/
def sqField (b b' : ActionLaw n H) : HField n H :=
  fun k ι s o _ => (∑ i, (b.z k ι o s i - b'.z k ι o s i) ^ 2) / n

/-- Expected log-likelihood ratio along the play, for one list. -/
theorem path_identity (a b b' : ActionLaw n H) (ι : Addr n H) :
    (∑ w : Signs H × Signs H, reach (a.law ι) w.1 w.2 H *
        rel (reach (b.law ι) w.2 w.1 H) (reach (b'.law ι) w.2 w.1 H)) =
      ∑ θ, ∑ φ, a.law ι θ * b.law ι φ * ∑ k, (klField b b').at ι (own θ φ) (opp θ φ) k := by
  -- the transcript sum is the expectation over the play
  have h1 : (∑ w : Signs H × Signs H, reach (a.law ι) w.1 w.2 H *
        rel (reach (b.law ι) w.2 w.1 H) (reach (b'.law ι) w.2 w.1 H)) =
      ∑ θ, ∑ φ, a.law ι θ * b.law ι φ *
        (log (reach (b.law ι) (opp θ φ) (own θ φ) H) -
          log (reach (b'.law ι) (opp θ φ) (own θ φ) H)) := by
    have hw (w : Signs H × Signs H) : reach (a.law ι) w.1 w.2 H *
        rel (reach (b.law ι) w.2 w.1 H) (reach (b'.law ι) w.2 w.1 H) =
        ∑ θ, ∑ φ, if w = (own θ φ, opp θ φ) then a.law ι θ * b.law ι φ *
          (log (reach (b.law ι) w.2 w.1 H) - log (reach (b'.law ι) w.2 w.1 H)) else 0 := by
      have e : ∀ θ φ, (w = (own θ φ, opp θ φ)) ↔ (Agrees θ w.1 w.2 H ∧ Agrees φ w.2 w.1 H) :=
        fun θ φ => by rw [both_iff, Prod.ext_iff]
      simp_rw [e, rel, ← mul_assoc]
      have := weight_prefix (a.law ι) (b.law ι) w.1 w.2 H
      rw [← this, sum_mul]
      refine sum_congr rfl fun θ _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun φ _ => ?_
      split_ifs <;> simp
    simp_rw [hw]
    rw [sum_comm]
    refine sum_congr rfl fun θ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun φ _ => ?_
    rw [Fintype.sum_eq_single (own θ φ, opp θ φ) (fun w hw => by simp [hw])]
    simp
  rw [h1]
  have hlog (θ φ : Table H) :
      log (reach (b.law ι) (opp θ φ) (own θ φ) H) - log (reach (b'.law ι) (opp θ φ) (own θ φ) H) =
      ∑ k, (log (signProb (prob (b.z.at ι (opp θ φ) (own θ φ) k)) (opp θ φ k)) -
        log (signProb (prob (b'.z.at ι (opp θ φ) (own θ φ) k)) (opp θ φ k))) := by
    rw [b.reach_prod, b'.reach_prod,
      log_prod (fun k _ => (signProb_pos (b.prob_mem _ _ _ _) _).ne'),
      log_prod (fun k _ => (signProb_pos (b'.prob_mem _ _ _ _) _).ne'), ← sum_sub_distrib]
  simp_rw [hlog, mul_sum]
  conv_lhs => rw [sum_swap3]
  conv_rhs => rw [sum_swap3]
  refine Finset.sum_congr rfl fun k _ => ?_
  have ht := tower (a.law ι) b ι k
    (fun s o σ => log (signProb (prob (b.z.at ι o s k)) σ) -
      log (signProb (prob (b'.z.at ι o s k)) σ))
    (fun s o σ => by simp only [HField.at, pre_canon])
  beta_reduce at ht
  rw [ht]
  refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun φ _ => ?_
  congr 1
  rw [Fintype.sum_bool]
  simp only [signProb, ↓reduceIte, Bool.false_eq_true, klField, HField.at, binaryKL]

/-- `lem:read`, identity: the relative entropy of the opposing table laws splits into the hidden
part (conditional laws on the cells `F_w`) and the Bernoulli relative entropies of the opposing
signs along the visited histories. The own law `a` is arbitrary. -/
theorem read_identity (a b b' : ActionLaw n H) :
    KLlaw b b' = hidden a b b' + visits a b (klField b b') := by
  unfold KLlaw hidden visits avg
  rw [← add_div, ← sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ι _ => ?_
  beta_reduce
  rw [← path_identity a b b' ι]
  have hc := table_chain (p := b.law ι) (q := b'.law ι) (χ := chi)
    (a := fun w => reach (a.law ι) w.1 w.2 H) (b := fun w => reach (b.law ι) w.2 w.1 H)
    (b' := fun w => reach (b'.law ι) w.2 w.1 H) (b.pos ι) (b'.pos ι)
    (fun w => b.reach_pos ι _ _ H le_rfl) (fun w => b'.reach_pos ι _ _ H le_rfl)
    (fun w => by
      unfold chi reach
      exact Finset.sum_congr rfl fun φ _ => by split_ifs <;> simp)
    (fun φ => by
      have e (w : Signs H × Signs H) : reach (a.law ι) w.1 w.2 H * chi w φ =
          ∑ θ, if w = (own θ φ, opp θ φ) then a.law ι θ else 0 := by
        unfold reach chi
        rw [sum_mul]
        refine Finset.sum_congr rfl fun θ _ => ?_
        have e : (w = (own θ φ, opp θ φ)) ↔ (Agrees θ w.1 w.2 H ∧ Agrees φ w.2 w.1 H) := by
          rw [both_iff, Prod.ext_iff]
        by_cases h1 : Agrees θ w.1 w.2 H <;> by_cases h2 : Agrees φ w.2 w.1 H <;>
          simp [h1, h2, e]
      simp_rw [e]
      rw [Finset.sum_comm]
      simp [a.sum_one])
  rw [hc, ← sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => by ring

lemma avg_nonneg {f : Addr n H → ℝ} (h : ∀ ι, 0 ≤ f ι) : 0 ≤ avg f :=
  div_nonneg (sum_nonneg fun ι _ => h ι) (by positivity)

theorem hidden_nonneg (a b b' : ActionLaw n H) : 0 ≤ hidden a b b' := by
  refine avg_nonneg fun ι => sum_nonneg fun w _ => ?_
  have ha := a.reach_pos ι w.1 w.2 H le_rfl
  have hb := b.reach_pos ι w.2 w.1 H le_rfl
  have hb' := b'.reach_pos ι w.2 w.1 H le_rfl
  have hh := hidden_bound (χ := chi w) (p := fun φ => b.law ι φ / reach (b.law ι) w.2 w.1 H)
    (d := fun φ => b'.law ι φ / reach (b'.law ι) w.2 w.1 H)
    (fun φ => by unfold chi; split_ifs <;> norm_num)
    (fun φ => div_pos (b.pos ι φ) hb) (fun φ => div_pos (b'.pos ι φ) hb')
    (by
      simp_rw [mul_div_assoc', ← sum_div]
      rw [div_eq_one_iff_eq hb.ne']
      unfold chi reach
      exact Finset.sum_congr rfl fun φ _ => by split_ifs <;> simp)
    (by
      simp_rw [mul_div_assoc', ← sum_div]
      rw [div_eq_one_iff_eq hb'.ne']
      unfold chi reach
      exact Finset.sum_congr rfl fun φ _ => by split_ifs <;> simp)
  exact mul_nonneg ha.le (mul_nonneg hb.le hh)

lemma visits_mono (a b : ActionLaw n H) {F G : HField n H}
    (h : ∀ k ι s o i, F k ι s o i ≤ G k ι s o i) : visits a b F ≤ visits a b G := by
  unfold visits avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun ι _ => sum_le_sum fun θ _ => sum_le_sum fun φ _ => ?_
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => h _ _ _ _ _)
    (mul_pos (a.pos ι θ) (b.pos ι φ)).le

lemma visits_smul (a b : ActionLaw n H) (c : ℝ) (F : HField n H) :
    visits a b (fun k ι s o i => c * F k ι s o i) = c * visits a b F := by
  unfold visits avg HField.at
  rw [mul_div_assoc', mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [mul_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [← mul_sum]
  ring

/-- Changing one coordinate of the address list. -/
lemma sum_update (k : Fin H) (f : Addr n H → ℝ) :
    ∑ i : Fin n, ∑ ι : Addr n H, f (Function.update ι k i) = n * ∑ ι, f ι := by
  let e : Equiv.Perm (Addr n H × Fin n) :=
    Function.Involutive.toPerm (fun p => (Function.update p.1 k p.2, p.1 k)) (by
      intro p
      refine Prod.ext ?_ ?_ <;> simp)
  calc ∑ i : Fin n, ∑ ι : Addr n H, f (Function.update ι k i)
      = ∑ p : Addr n H × Fin n, f (e p).1 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
    _ = ∑ p : Addr n H × Fin n, f p.1 := Equiv.sum_comp e (fun p => f p.1)
    _ = n * ∑ ι, f ι := by
        rw [Fintype.sum_prod_type, mul_sum]
        simp [mul_comm]

/-- Average a history field over the fresh address. -/
def avgF (F : HField n H) : HField n H := fun k ι s o _ => (∑ i, F k ι s o i) / n

/-- Given the history, the fresh address is uniform: the visit weights do not depend on it. -/
theorem visits_fresh (a b : ActionLaw n H) (F : HField n H) :
    visits a b F = visits a b (avgF F) := by
  unfold visits avg
  congr 1
  simp_rw [mul_sum]
  conv_lhs => rw [sum_swap4']
  conv_rhs => rw [sum_swap4']
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (Addr 0 H) := ⟨fun ι => (ι k).elim0⟩
    simp
  have hd (G : HField n H) (ι : Addr n H) :
      (∑ θ, ∑ φ, a.law ι θ * b.law ι φ * G.at ι (own θ φ) (opp θ φ) k) =
        ∑ s, ∑ o, if canon k.val s = s ∧ canon k.val o = o then
          G.at ι s o k * (reach (a.law ι) s o k.val * reach (b.law ι) o s k.val) else 0 := by
    have := decomp k.val (fun θ φ => a.law ι θ * b.law ι φ) (fun s o => G.at ι s o k)
      (fun s o => by simp only [HField.at, pre_canon])
    beta_reduce at this
    rw [this]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun o _ => ?_
    rw [weight_prefix]
  simp_rw [hd]
  conv_lhs => rw [← sum_swap3]
  conv_rhs => rw [← sum_swap3]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun o _ => ?_
  by_cases hc : canon k.val s = s ∧ canon k.val o = o
  swap
  · simp [hc]
  simp only [hc, and_self, ↓reduceIte]
  set R : Addr n H → ℝ := fun ι => reach (a.law ι) s o k.val * reach (b.law ι) o s k.val
  have hupd (ι : Addr n H) (i : Fin n) (j : Fin H) (hj : j.val < k.val) :
      Function.update ι k i j = ι j :=
    Function.update_of_ne (by intro h; rw [h] at hj; omega) _ _
  have hR (ι : Addr n H) (i : Fin n) : R (Function.update ι k i) = R ι := by
    simp only [R]
    rw [a.reach_prefix s o k.val k.isLt.le _ ι (hupd ι i),
      b.reach_prefix o s k.val k.isLt.le _ ι (hupd ι i)]
  have hpre (ι : Addr n H) (i : Fin n) : pre (Function.update ι k i) k = pre ι k :=
    pre_congr (hupd ι i)
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have key := sum_update k (fun ι => F.at ι s o k * R ι)
  simp only [HField.at, hpre, hR, Function.update_self] at key
  have e2 : ∑ ι, (avgF F).at ι s o k * R ι =
      (∑ i : Fin n, ∑ ι : Addr n H, F k (pre ι k) (pre s k) (pre o k) i * R ι) / n := by
    simp only [avgF, HField.at]
    rw [Finset.sum_comm, sum_div]
    refine Finset.sum_congr rfl fun ι _ => ?_
    simp only [sum_div, sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e2, key, mul_div_cancel_left₀ _ hn']
  rfl

/-- `lem:read`, inequality: `KL(b‖b') ≥ (1/128) E_{a,b} Σ_v ‖z_v − z'_v‖_n²`. -/
theorem read_lower (a b b' : ActionLaw n H) :
    (1 / 128) * visits a b (sqField b b') ≤ KLlaw b b' := by
  rw [read_identity a b b']
  have h1 : visits a b (fun k ι s o i => (b'.z k ι o s i - b.z k ι o s i) ^ 2 / 128) ≤
      visits a b (klField b b') :=
    visits_mono a b fun k ι s o i => Sparse.read_bound (b.bound _ _ _ _ _) (b'.bound _ _ _ _ _)
  have h2 : visits a b (fun k ι s o i => (b'.z k ι o s i - b.z k ι o s i) ^ 2 / 128) =
      (1 / 128) * visits a b (sqField b b') := by
    rw [visits_fresh, ← visits_smul]
    congr 1
    funext k ι s o i
    have e : ∀ j, (b'.z k ι o s j - b.z k ι o s j) ^ 2 / 128 =
        (1 / 128) * (b.z k ι o s j - b'.z k ι o s j) ^ 2 := fun j => by ring
    simp only [avgF, sqField, e, ← mul_sum]
    ring
  linarith [hidden_nonneg a b b']

/-! The uniform reference law `b' ≡ 1`: fair signs, i.e. sign field `0`. -/

/-- Flip the sign of a table at one node. -/
def flipAt (θ : Table H) (k : Fin H) (node : Fin k → Bool) : Table H :=
  Function.update θ k (Function.update (θ k) node (!θ k node))

lemma flipAt_flipAt (θ : Table H) (k : Fin H) (node : Fin k → Bool) :
    flipAt (flipAt θ k node) k node = θ := by
  simp [flipAt]

lemma flipAt_ne {θ : Table H} {k j : Fin H} {node : Fin k → Bool} (h : j ≠ k) :
    flipAt θ k node j = θ j := Function.update_of_ne h _ _

lemma flipAt_self (θ : Table H) (k : Fin H) (node : Fin k → Bool) :
    flipAt θ k node k node = !θ k node := by
  simp [flipAt]

lemma agrees_flipAt {θ : Table H} {mine theirs : Signs H} {k : Fin H} {node : Fin k → Bool} :
    Agrees (flipAt θ k node) mine theirs k.val ↔ Agrees θ mine theirs k.val := by
  unfold Agrees
  refine forall_congr' fun j => imp_congr_right fun hj => ?_
  rw [flipAt_ne (by intro h; rw [h] at hj; omega)]

lemma card_table_pos : 0 < Fintype.card (Table H) := Fintype.card_pos

/-- The uniform table law at every list; its signs are fair (`p(0) = 1/2`). -/
def uniformLaw (n H : ℕ) : ActionLaw n H where
  law _ _ := 1 / Fintype.card (Table H)
  pos _ _ := one_div_pos.mpr (Nat.cast_pos.mpr card_table_pos)
  sum_one _ := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    have : (Fintype.card (Table H) : ℝ) ≠ 0 := (Nat.cast_pos.mpr card_table_pos).ne'
    field_simp
  z _ _ _ _ _ := 0
  bound := by intros; simp
  plus ι mine theirs k := by
    set c : ℝ := 1 / Fintype.card (Table H)
    have hT : (∑ θ : Table H, if Agrees θ mine theirs k.val ∧ θ k (pre theirs k) = true
        then c else 0) =
        ∑ θ : Table H, if Agrees θ mine theirs k.val ∧ θ k (pre theirs k) = false then c else 0 := by
      let e : Equiv.Perm (Table H) :=
        Function.Involutive.toPerm (fun θ => flipAt θ k (pre theirs k))
          (fun θ => flipAt_flipAt θ k (pre theirs k))
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun θ _ => ?_
      change (if Agrees (flipAt θ k (pre theirs k)) mine theirs k.val ∧
          flipAt θ k (pre theirs k) k (pre theirs k) = true then c else 0) = _
      rw [flipAt_self]
      by_cases hA : Agrees θ mine theirs k.val
      · have hA' : Agrees (flipAt θ k (pre theirs k)) mine theirs k.val := agrees_flipAt.mpr hA
        cases θ k (pre theirs k) <;> simp [hA, hA']
      · have hA' : ¬ Agrees (flipAt θ k (pre theirs k)) mine theirs k.val :=
          fun h => hA (agrees_flipAt.mp h)
        simp [hA, hA']
    have hr : reach (fun _ => c) mine theirs k.val =
        (∑ θ : Table H, if Agrees θ mine theirs k.val ∧ θ k (pre theirs k) = true then c else 0) +
        ∑ θ : Table H, if Agrees θ mine theirs k.val ∧ θ k (pre theirs k) = false then c else 0 := by
      unfold reach
      rw [← sum_add_distrib]
      exact Finset.sum_congr rfl fun θ _ => split_sign _ _ _
    simp only [HField.at, prob]
    rw [hr, ← hT]
    ring

/-- `lem:read` with the uniform reference: the Bernoulli terms are against fair signs. -/
theorem read_uniform (a b : ActionLaw n H) :
    KLlaw b (uniformLaw n H) = hidden a b (uniformLaw n H) +
      visits a b (fun k ι s o i => binaryKL (prob (b.z k ι o s i)) (1 / 2)) := by
  rw [read_identity a b]
  congr 2
  funext k ι s o i
  simp [klField, uniformLaw, prob]

/-- There are `2^{k_H}` tables, `k_H = 2^H − 1` internal nodes. -/
theorem card_table (H : ℕ) : Fintype.card (Table H) = 2 ^ (2 ^ H - 1) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun k => 2 ^ k) H,
    Nat.geomSum_eq le_rfl]
  simp

end Lemmata.SparseEquilibria.Exchange
