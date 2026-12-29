module

public import Lemmata.SparseEquilibria.Experiment

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Realization of action laws (`app:exchange`, "every family `(x_v)_v` is realized")

Given a sign field `z` on histories (`HField`, `|z| ≤ 4`), the table law generated from the
root down — at each node `(k, node)` (`node` an opposing prefix of length `k`) the sign is
plus with probability `p(z_v i)`, where the history `v` consists of the addresses `ι_{<k}`, the
own signs the table itself gives along `node` (`ownAlong`) and `node`, and `i = ι k` — is

  `realLaw z ι θ = ∏_k ∏_{node} signProb (p(z_k(ι_{<k}, ownAlong θ k node, node, ι k))) (θ k node)`.

It is an `ActionLaw` with sign field `z` (`realize`): normalization and the plus constraint are
proved by peeling the depth layers of the tree (`sum_part`: summing out a layer that a
quantity does not see divides by the number of choices on that layer). Signs on different
branches of one depth are independent here, but `ActionLaw` imposes no such independence.

Density bounds (`realize_bounds`, `realize_density`): if `z ∈ [0,2]` (the row player's
`x_v ∈ [0,1]^n`, the column player's `J y_v ∈ [0,2]^n`) every table has probability in
`[(3/8)^{k_H}, (5/8)^{k_H}]`, `k_H = 2^H − 1`; hence the manuscript's density `2^{k_H}·law` lies
in `[2^{-k_H}, (5/4)^{k_H}]`, inside `[2^{-k_H-1}, 2^{k_H}]` with a factor `2` of slack at the
lower end and strictly below the upper end for `H ≥ 1` (for `H = 0` the density is `1 = 2^0`).
`ActionLaw.reach_lower`: `a_v ≥ 4^{-k}` at depth `k` for every action law (`|z| ≤ 4`).
-/

open Real Finset
open scoped Classical
noncomputable section
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse

variable {n H : ℕ}

/-- The nodes at depth `k`: a sign for every opposing prefix of length `k`. -/
abbrev Layer (k : Fin H) := (Fin k → Bool) → Bool

/-- The own signs the table gives along the opposing prefix `node` of length `k`. -/
def ownAlong (θ : Table H) (k : Fin H) (node : Fin k → Bool) : Fin k → Bool :=
  fun j => θ (Fin.castLE k.isLt.le j) (fun l => node (Fin.castLE j.isLt.le l))

lemma ownAlong_pre {θ : Table H} {mine theirs : Signs H} {k : Fin H}
    (h : Agrees θ mine theirs k.val) : ownAlong θ k (pre theirs k) = pre mine k := by
  funext j
  have := h (Fin.castLE k.isLt.le j) (by simp)
  exact this

lemma ownAlong_update {θ : Table H} {k j : Fin H} (hkj : k.val ≤ j.val) (ℓ : Layer j)
    (node : Fin k → Bool) : ownAlong (Function.update θ j ℓ) k node = ownAlong θ k node := by
  funext i
  simp only [ownAlong]
  rw [Function.update_of_ne]
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

lemma agrees_update {θ : Table H} {mine theirs : Signs H} {m : ℕ} {j : Fin H} (hj : m ≤ j.val)
    (ℓ : Layer j) : Agrees (Function.update θ j ℓ) mine theirs m ↔ Agrees θ mine theirs m := by
  unfold Agrees
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  rw [Function.update_of_ne (by intro h; rw [h] at hi; omega)]

/-- The factor of depth `k`. -/
def fac (z : HField n H) (ι : Addr n H) (θ : Table H) (k : Fin H) : ℝ :=
  ∏ node : Fin k → Bool,
    signProb (prob (z k (pre ι k) (ownAlong θ k node) node (ι k))) (θ k node)

/-- The realized table law. -/
def realLaw (z : HField n H) (ι : Addr n H) (θ : Table H) : ℝ := ∏ k : Fin H, fac z ι θ k

/-- The product of the factors of depth `< m`. -/
def part (z : HField n H) (ι : Addr n H) (m : ℕ) (θ : Table H) : ℝ :=
  ∏ k : Fin H, if k.val < m then fac z ι θ k else 1

/-- `X` does not see the layers of depth `≥ m`. -/
def Blind (m : ℕ) (X : Table H → ℝ) : Prop :=
  ∀ j : Fin H, m ≤ j.val → ∀ (θ : Table H) (ℓ : Layer j), X (Function.update θ j ℓ) = X θ

lemma Blind.mono {m m' : ℕ} {X : Table H → ℝ} (h : Blind m X) (hm : m ≤ m') : Blind m' X :=
  fun j hj => h j (by omega)

lemma Blind.mul {m : ℕ} {X Y : Table H → ℝ} (hX : Blind m X) (hY : Blind m Y) :
    Blind m (fun θ => X θ * Y θ) := fun j hj θ ℓ => by simp only [hX j hj, hY j hj]

lemma fac_update {z : HField n H} {ι : Addr n H} {θ : Table H} {k j : Fin H} (hkj : k.val < j.val)
    (ℓ : Layer j) : fac z ι (Function.update θ j ℓ) k = fac z ι θ k := by
  unfold fac
  refine Fintype.prod_congr _ _ fun node => ?_
  rw [ownAlong_update hkj.le, Function.update_of_ne (by intro h; rw [h] at hkj; omega)]

lemma part_blind (z : HField n H) (ι : Addr n H) (m : ℕ) : Blind m (part z ι m) := by
  intro j hj θ ℓ
  unfold part
  refine Fintype.prod_congr _ _ fun k => ?_
  split_ifs with hk
  · exact fac_update (by omega) ℓ
  · rfl

lemma part_zero (z : HField n H) (ι : Addr n H) (θ : Table H) : part z ι 0 θ = 1 := by
  simp [part]

lemma part_full (z : HField n H) (ι : Addr n H) (θ : Table H) :
    part z ι H θ = realLaw z ι θ :=
  Fintype.prod_congr _ _ fun k => by simp [k.isLt]

/-- Split off the factor at `m` from a product over `Fin H` with a threshold. -/
lemma prod_threshold (f : Fin H → ℝ) (m : Fin H) (P : ℕ → Prop) [DecidablePred P]
    {P' : ℕ → Prop} [DecidablePred P']
    (hP : ∀ k : Fin H, P k.val ↔ (P' k.val ∨ k = m)) (hm : ¬ P' m.val) :
    (∏ k : Fin H, if P k.val then f k else 1) =
      (∏ k : Fin H, if P' k.val then f k else 1) * f m := by
  have hpt (k : Fin H) : (if P k.val then f k else 1) =
      (if P' k.val then f k else 1) * (if k = m then f k else 1) := by
    by_cases h1 : P' k.val
    · have : k ≠ m := fun h => hm (h ▸ h1)
      simp [h1, this, (hP k).mpr (Or.inl h1)]
    · by_cases h2 : k = m
      · subst h2; simp [h1, (hP k).mpr (Or.inr rfl)]
      · have : ¬ P k.val := fun h => ((hP k).mp h).elim h1 h2
        simp [h1, h2, this]
  rw [Fintype.prod_congr _ _ hpt, prod_mul_distrib, Fintype.prod_ite_eq']

lemma part_succ (z : HField n H) (ι : Addr n H) (m : Fin H) (θ : Table H) :
    part z ι (m.val + 1) θ = part z ι m.val θ * fac z ι θ m :=
  prod_threshold (fun k => fac z ι θ k) m (fun t => t < m.val + 1)
    (P' := fun t => t < m.val) (fun k => by rw [Fin.ext_iff]; omega) (lt_irrefl _)

/-- Averaging over one layer. -/
lemma sum_layer (m : Fin H) (g : Table H → ℝ) :
    ∑ ℓ : Layer m, ∑ θ : Table H, g (Function.update θ m ℓ) =
      Fintype.card (Layer m) * ∑ θ, g θ := by
  let e : Equiv.Perm (Table H × Layer m) :=
    Function.Involutive.toPerm (fun p => (Function.update p.1 m p.2, p.1 m)) (by
      intro p
      refine Prod.ext ?_ ?_ <;> simp)
  calc ∑ ℓ : Layer m, ∑ θ : Table H, g (Function.update θ m ℓ)
      = ∑ p : Table H × Layer m, g (e p).1 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
    _ = ∑ p : Table H × Layer m, g p.1 := Equiv.sum_comp e (fun p => g p.1)
    _ = Fintype.card (Layer m) * ∑ θ, g θ := by
        rw [Fintype.sum_prod_type, mul_sum]
        simp [mul_comm]

lemma card_layer_pos (m : Fin H) : (0 : ℝ) < Fintype.card (Layer m) :=
  Nat.cast_pos.mpr Fintype.card_pos

/-- Summing out a layer that `F` does not see. -/
lemma sum_mul_layer (m : Fin H) (F q : Table H → ℝ)
    (hF : ∀ (θ : Table H) (ℓ : Layer m), F (Function.update θ m ℓ) = F θ) :
    ∑ θ, F θ * q θ =
      (∑ θ, F θ * ∑ ℓ : Layer m, q (Function.update θ m ℓ)) / Fintype.card (Layer m) := by
  rw [eq_div_iff (card_layer_pos m).ne', mul_comm, ← sum_layer m (fun θ => F θ * q θ)]
  simp only [hF, mul_sum]
  exact Finset.sum_comm

/-- The plus probability at a node of depth `k`, read from the lower layers. -/
def nodeProb (z : HField n H) (ι : Addr n H) (θ : Table H) (k : Fin H) (node : Fin k → Bool) :
    ℝ := prob (z k (pre ι k) (ownAlong θ k node) node (ι k))

lemma fac_update_self (z : HField n H) (ι : Addr n H) (θ : Table H) (k : Fin H) (ℓ : Layer k) :
    fac z ι (Function.update θ k ℓ) k =
      ∏ node : Fin k → Bool, signProb (nodeProb z ι θ k node) (ℓ node) := by
  unfold fac nodeProb
  refine Fintype.prod_congr _ _ fun node => ?_
  rw [ownAlong_update le_rfl, Function.update_self]

/-- The signs of one layer sum to one. -/
lemma fac_sum (z : HField n H) (ι : Addr n H) (θ : Table H) (k : Fin H) :
    ∑ ℓ : Layer k, fac z ι (Function.update θ k ℓ) k = 1 := by
  simp only [fac_update_self]
  rw [← Fintype.prod_sum]
  simp [signProb]

/-- A plus at one node of the layer has its prescribed probability. -/
lemma fac_sum_plus (z : HField n H) (ι : Addr n H) (θ : Table H) (k : Fin H)
    (node₀ : Fin k → Bool) :
    ∑ ℓ : Layer k, fac z ι (Function.update θ k ℓ) k *
      (if (Function.update θ k ℓ) k node₀ = true then 1 else 0) = nodeProb z ι θ k node₀ := by
  have h (ℓ : Layer k) : fac z ι (Function.update θ k ℓ) k *
      (if (Function.update θ k ℓ) k node₀ = true then 1 else 0) =
      ∏ node : Fin k → Bool, (signProb (nodeProb z ι θ k node) (ℓ node) *
        if node = node₀ then (if ℓ node = true then 1 else 0) else 1) := by
    rw [fac_update_self, Function.update_self, prod_mul_distrib, Fintype.prod_ite_eq']
  simp only [h]
  rw [← Fintype.prod_sum (fun (node : Fin k → Bool) (σ : Bool) =>
    signProb (nodeProb z ι θ k node) σ *
      if node = node₀ then (if σ = true then (1:ℝ) else 0) else 1)]
  have h2 (node : Fin k → Bool) : (∑ σ : Bool, signProb (nodeProb z ι θ k node) σ *
      if node = node₀ then (if σ = true then 1 else 0) else 1) =
      if node = node₀ then nodeProb z ι θ k node₀ else 1 := by
    by_cases hn : node = node₀
    · subst hn; simp [signProb]
    · simp [hn, signProb]
  simp only [h2, Fintype.prod_ite_eq']

/-- The number of choices on the layers of depth `≥ m`. -/
def depthCard (H m : ℕ) : ℝ :=
  ∏ k : Fin H, if m ≤ k.val then (Fintype.card (Layer k) : ℝ) else 1

lemma depthCard_succ (m : Fin H) :
    depthCard H m.val = Fintype.card (Layer m) * depthCard H (m.val + 1) := by
  rw [mul_comm]
  exact prod_threshold (fun k => (Fintype.card (Layer k) : ℝ)) m (fun t => m.val ≤ t)
    (P' := fun t => m.val + 1 ≤ t) (fun k => by rw [Fin.ext_iff]; omega) (by omega)

lemma depthCard_full : depthCard H H = 1 :=
  Fintype.prod_eq_one _ fun k => by simp [show ¬ H ≤ k.val from by omega]

lemma depthCard_zero : depthCard H 0 = Fintype.card (Table H) := by
  simp [depthCard, Fintype.card_pi]

lemma depthCard_pos (m : ℕ) : 0 < depthCard H m :=
  Finset.prod_pos fun k _ => by split_ifs; exacts [card_layer_pos k, one_pos]

/-- Peeling layers: against a quantity that does not see the layers of depth `≥ m`, the full
law sums like the factors of depth `< m`, divided by the number of deeper choices. -/
theorem sum_part (z : HField n H) (ι : Addr n H) :
    ∀ t m, m + t = H → ∀ X : Table H → ℝ, Blind m X →
      ∑ θ, realLaw z ι θ * X θ = (∑ θ, part z ι m θ * X θ) / depthCard H m := by
  intro t
  induction t with
  | zero =>
    intro m hm X _
    subst hm
    simp [depthCard_full, part_full]
  | succ t ih =>
    intro m hm X hX
    have hmH : m < H := by omega
    set mm : Fin H := ⟨m, hmH⟩
    rw [ih (m + 1) (by omega) X (hX.mono (by omega))]
    have e1 : ∑ θ, part z ι (m + 1) θ * X θ = ∑ θ, (part z ι m θ * X θ) * fac z ι θ mm := by
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [show m + 1 = mm.val + 1 from rfl, part_succ]
      ring
    rw [e1, sum_mul_layer mm (fun θ => part z ι m θ * X θ) (fun θ => fac z ι θ mm)
      (fun θ ℓ => (Blind.mul (part_blind z ι m) hX) mm le_rfl θ ℓ)]
    simp only [fac_sum, mul_one]
    rw [depthCard_succ mm, div_div]

/-- Normalization of the realized law. -/
theorem realLaw_sum (z : HField n H) (ι : Addr n H) : ∑ θ, realLaw z ι θ = 1 := by
  have := sum_part z ι H 0 (by omega) (fun _ => 1) (fun _ _ _ _ => rfl)
  simp only [mul_one, part_zero, sum_const, card_univ, nsmul_eq_mul, depthCard_zero] at this
  rw [this, div_self (Nat.cast_pos.mpr Fintype.card_pos).ne']

lemma realLaw_pos (z : HField n H) (hz : ∀ k ι s o i, |z k ι s o i| ≤ 4) (ι : Addr n H)
    (θ : Table H) : 0 < realLaw z ι θ :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => signProb_pos (prob_in (hz _ _ _ _ _)) _

lemma indicator_blind_agrees (mine theirs : Signs H) (m : ℕ) :
    Blind m (fun θ : Table H => if Agrees θ mine theirs m then (1 : ℝ) else 0) := by
  intro j hj θ ℓ
  simp only [agrees_update hj]

lemma reach_eq_sum (law : Table H → ℝ) (mine theirs : Signs H) (m : ℕ) :
    reach law mine theirs m = ∑ θ, law θ * if Agrees θ mine theirs m then 1 else 0 := by
  unfold reach
  refine Finset.sum_congr rfl fun θ _ => ?_
  split_ifs <;> simp

/-- The reach of a prefix of depth `m` under the realized law. -/
lemma realLaw_reach (z : HField n H) (ι : Addr n H) (mine theirs : Signs H) {m : ℕ} (hm : m ≤ H) :
    reach (realLaw z ι) mine theirs m =
      (∑ θ, part z ι m θ * if Agrees θ mine theirs m then 1 else 0) / depthCard H m := by
  rw [reach_eq_sum]
  exact sum_part z ι (H - m) m (by omega) _ (indicator_blind_agrees mine theirs m)

/-- The plus constraint of the realized law. -/
theorem realLaw_plus (z : HField n H) (ι : Addr n H) (mine theirs : Signs H) (k : Fin H) :
    (∑ θ, if Agrees θ mine theirs k.val ∧ θ k (pre theirs k) = true then realLaw z ι θ else 0) =
      reach (realLaw z ι) mine theirs k.val * prob (z.at ι mine theirs k) := by
  set A : Table H → ℝ := fun θ => if Agrees θ mine theirs k.val then 1 else 0
  set node₀ := pre theirs k
  have hY : Blind (k.val + 1)
      (fun θ : Table H => A θ * if θ k node₀ = true then 1 else 0) := by
    intro j hj θ ℓ
    simp only [A, agrees_update (show k.val ≤ j.val by omega),
      Function.update_of_ne (show k ≠ j by intro h; rw [h] at hj; omega)]
  have e0 : (∑ θ, if Agrees θ mine theirs k.val ∧ θ k node₀ = true then realLaw z ι θ else 0) =
      ∑ θ, realLaw z ι θ * (A θ * if θ k node₀ = true then 1 else 0) := by
    refine Finset.sum_congr rfl fun θ _ => ?_
    simp only [A]
    split_ifs <;> simp_all
  rw [e0, sum_part z ι (H - (k.val + 1)) (k.val + 1) (by omega) _ hY, realLaw_reach z ι mine theirs
    k.isLt.le]
  have e1 : ∑ θ, part z ι (k.val + 1) θ * (A θ * if θ k node₀ = true then 1 else 0) =
      ∑ θ, (part z ι k.val θ * A θ) * (fac z ι θ k * if θ k node₀ = true then 1 else 0) := by
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [part_succ]
    ring
  rw [e1, sum_mul_layer k (fun θ => part z ι k.val θ * A θ) _
    (fun θ ℓ => (Blind.mul (part_blind z ι k.val) (indicator_blind_agrees mine theirs k.val))
      k le_rfl θ ℓ)]
  simp only [fac_sum_plus]
  have e2 : ∑ θ, part z ι k.val θ * A θ * nodeProb z ι θ k node₀ =
      (∑ θ, part z ι k.val θ * A θ) * prob (z.at ι mine theirs k) := by
    rw [sum_mul]
    refine Finset.sum_congr rfl fun θ _ => ?_
    by_cases h : Agrees θ mine theirs k.val
    · simp only [nodeProb, HField.at, node₀, ownAlong_pre h]
    · simp [A, h]
  rw [e2, depthCard_succ k]
  have := card_layer_pos k
  have := depthCard_pos (H := H) (k.val + 1)
  field_simp
  simp only [A]
  ring

/-- `app:exchange`: every sign field is realized by an action law, generated root-down. -/
def realize (z : HField n H) (hz : ∀ k ι s o i, |z k ι s o i| ≤ 4) : ActionLaw n H where
  law := realLaw z
  pos := realLaw_pos z hz
  sum_one := realLaw_sum z
  z := z
  bound := hz
  plus := realLaw_plus z

@[simp] lemma realize_z (z : HField n H) (hz : ∀ k ι s o i, |z k ι s o i| ≤ 4) :
    (realize z hz).z = z := rfl

/-- The number of internal nodes: `∏_k c^{2^k} = c^{k_H}`. -/
lemma prod_nodes (c : ℝ) : ∏ k : Fin H, ∏ _node : Fin k → Bool, c = c ^ (2 ^ H - 1) := by
  simp only [prod_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun k => 2 ^ k) H,
    Nat.geomSum_eq le_rfl]
  simp

lemma signProb_mem {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 2) (σ : Bool) :
    3/8 ≤ signProb (prob u) σ ∧ signProb (prob u) σ ≤ 5/8 := by
  obtain ⟨h0, h2⟩ := hu
  cases σ <;> simp only [signProb, prob, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith

/-- With `z ∈ [0,2]`, every table has probability in `[(3/8)^{k_H}, (5/8)^{k_H}]`. -/
theorem realize_bounds (z : HField n H) (hz : ∀ k ι s o i, |z k ι s o i| ≤ 4)
    (h02 : ∀ k ι s o i, 0 ≤ z k ι s o i ∧ z k ι s o i ≤ 2) (ι : Addr n H) (θ : Table H) :
    (3/8 : ℝ) ^ (2 ^ H - 1) ≤ (realize z hz).law ι θ ∧
      (realize z hz).law ι θ ≤ (5/8 : ℝ) ^ (2 ^ H - 1) := by
  change _ ≤ realLaw z ι θ ∧ realLaw z ι θ ≤ _
  rw [← prod_nodes, ← prod_nodes]
  constructor
  · exact Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => by norm_num)
      fun k _ => Finset.prod_le_prod₀ (fun _ _ => by norm_num)
        fun _ _ => (signProb_mem (h02 _ _ _ _ _) _).1
  · exact Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ =>
        (signProb_pos (prob_in (hz _ _ _ _ _)) _).le)
      fun k _ => Finset.prod_le_prod₀ (fun _ _ => (signProb_pos (prob_in (hz _ _ _ _ _)) _).le)
        fun _ _ => (signProb_mem (h02 _ _ _ _ _) _).2

/-- The manuscript's density `2^{k_H}·law` of a realized law with `z ∈ [0,2]` lies in
`[2^{-k_H}, (5/4)^{k_H}]`: twice the required lower bound `2^{-k_H-1}`, and at most the
required upper bound `2^{k_H}`, strictly for `H ≥ 1`. -/
theorem realize_density (z : HField n H) (hz : ∀ k ι s o i, |z k ι s o i| ≤ 4)
    (h02 : ∀ k ι s o i, 0 ≤ z k ι s o i ∧ z k ι s o i ≤ 2) (ι : Addr n H) (θ : Table H) :
    2 * (2 : ℝ)⁻¹ ^ (2 ^ H - 1 + 1) ≤ 2 ^ (2 ^ H - 1) * (realize z hz).law ι θ ∧
      2 ^ (2 ^ H - 1) * (realize z hz).law ι θ ≤ (5/4 : ℝ) ^ (2 ^ H - 1) ∧
      (1 ≤ H → 2 ^ (2 ^ H - 1) * (realize z hz).law ι θ < (2 : ℝ) ^ (2 ^ H - 1)) := by
  obtain ⟨hl, hu⟩ := realize_bounds z hz h02 ι θ
  set K := 2 ^ H - 1
  have h2 : (0 : ℝ) < 2 ^ K := by positivity
  have hup : 2 ^ K * (realize z hz).law ι θ ≤ (5/4 : ℝ) ^ K := by
    calc 2 ^ K * (realize z hz).law ι θ ≤ 2 ^ K * (5/8) ^ K :=
          mul_le_mul_of_nonneg_left hu h2.le
      _ = (5/4) ^ K := by rw [← mul_pow]; norm_num
  refine ⟨?_, hup, fun hH => ?_⟩
  · calc 2 * (2 : ℝ)⁻¹ ^ (K + 1) = (1/2) ^ K := by rw [pow_succ]; field_simp
      _ ≤ (3/4) ^ K := pow_le_pow_left₀ (by norm_num) (by norm_num) K
      _ = 2 ^ K * (3/8) ^ K := by rw [← mul_pow]; norm_num
      _ ≤ 2 ^ K * (realize z hz).law ι θ := mul_le_mul_of_nonneg_left hl h2.le
  · have hK : K ≠ 0 := by
      have : 2 ≤ 2 ^ H := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ H := Nat.pow_le_pow_right (by norm_num) hH
      omega
    exact lt_of_le_of_lt hup (pow_lt_pow_left₀ (by norm_num) (by norm_num) hK)

/-- `a_v ≥ 4^{-k}` at depth `k` for every action law (`|z| ≤ 4` gives `p ∈ [1/4, 3/4]`). -/
theorem ActionLaw.reach_lower (a : ActionLaw n H) (ι : Addr n H) (mine theirs : Signs H) :
    ∀ m ≤ H, (1/4 : ℝ) ^ m ≤ reach (a.law ι) mine theirs m := by
  intro m
  induction m with
  | zero => intro _; rw [a.reach_zero]; simp
  | succ m ih =>
    intro hm
    have e := a.reach_succ ι mine theirs ⟨m, hm⟩
    simp only at e
    rw [e, pow_succ]
    have hb := abs_le.mp (a.bound ⟨m, hm⟩ (pre ι ⟨m, hm⟩) (pre mine ⟨m, hm⟩) (pre theirs ⟨m, hm⟩)
      (ι ⟨m, hm⟩))
    have hs : 1/4 ≤ signProb (prob (a.z.at ι mine theirs ⟨m, hm⟩)) (mine ⟨m, hm⟩) := by
      simp only [HField.at]
      cases mine ⟨m, hm⟩ <;> simp only [signProb, prob, Bool.false_eq_true, ↓reduceIte] <;>
        linarith [hb.1, hb.2]
    exact mul_le_mul (ih (by omega)) hs (by norm_num) (le_trans (by positivity) (ih (by omega)))

end Lemmata.SparseEquilibria.Exchange
