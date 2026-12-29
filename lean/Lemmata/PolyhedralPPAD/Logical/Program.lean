module

public import Lemmata.PolyhedralPPAD.Basic.Normalized
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Clip programs

Manuscript: Section 8, "The logical comparison problem", `eq:clipdir` and the proof of
`lem:logical`.

All slots are arrays `Fin m → ℝ`; a scalar is represented by an array, and averages are
broadcast. An *affine map* on `N` slots takes, at each index `i`, a rational combination of
the entries `u s i`, of the averages `avg (u s)`, of scalar inputs and of a constant array.
A *program* has `nIn` input slots and `nF` free slots; free slot `j` is meant to equal
`clip (L_j u)`, where `L_j` is an affine map on the inputs and the earlier free slots.
No constraint enforces the clip: it is enforced by the direction `L_j − U_j` (`eq:clipdir`).

* `clip_gain` — for `U ∈ [-1,1]`, `(clip L − U)(L − U) ≥ (clip L − U)²`, so a comparison
  of a free slot with the clip of its input bounds its distance to that clip.
* `Aff.lip` — affine maps are Lipschitz in `ℓ₂` with constant `∑ (|pt s| + |av s|)`.
* `stability` — if every free slot is within `δ` of the clip of its actual input, then free
  slot `j` is within `δ (1 + C)^j` of the exact value.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Logical

/-- Clip to `[-1, 1]`. -/
noncomputable def clip (s : ℝ) : ℝ := max (-1) (min 1 s)

lemma clip_mem (s : ℝ) : -1 ≤ clip s ∧ clip s ≤ 1 := by
  unfold clip; constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

lemma clip_of_mem {s : ℝ} (h1 : -1 ≤ s) (h2 : s ≤ 1) : clip s = s := by
  unfold clip; rw [min_eq_right h2, max_eq_right h1]

lemma clip_lip (s t : ℝ) : |clip s - clip t| ≤ |s - t| := by
  unfold clip
  have h1 := abs_max_sub_max_le_abs (min 1 s) (min 1 t) (-1 : ℝ)
  have h2 := abs_min_sub_min_le_max (1 : ℝ) s 1 t
  simp only [sub_self, abs_zero] at h2
  rw [max_eq_right (abs_nonneg _)] at h2
  rw [max_comm (-1 : ℝ), max_comm (-1 : ℝ)]
  exact h1.trans h2

/-- `(clip L − U)(L − U) ≥ (clip L − U)²` for `U ∈ [-1,1]`. -/
lemma clip_gain {L U : ℝ} (h1 : -1 ≤ U) (h2 : U ≤ 1) :
    (clip L - U) ^ 2 ≤ (clip L - U) * (L - U) := by
  have hc := clip_mem L
  unfold clip at hc ⊢
  rcases le_total L (-1) with hL | hL
  · rw [min_eq_right (by linarith), max_eq_left hL]; nlinarith
  · rcases le_total L 1 with hL' | hL'
    · rw [min_eq_right hL', max_eq_right hL]; nlinarith
    · rw [min_eq_left hL', max_eq_right (by norm_num)]; nlinarith

variable {m : ℕ}

/-- Average of an array. -/
noncomputable def avg (u : Fin m → ℝ) : ℝ := (∑ i, u i) / m

lemma avg_sub (u v : Fin m → ℝ) : avg u - avg v = avg (u - v) := by
  unfold avg; rw [← sub_div, ← sum_sub_distrib]; rfl

/-- The broadcast average has `ℓ₂` norm at most that of the array. -/
lemma l2_const_avg (u : Fin m → ℝ) : l2 (fun _ : Fin m => avg u) ≤ l2 u := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; unfold l2 dot; simp
  rw [l2_le_iff (l2_nonneg _), l2_sq]
  unfold dot avg
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hcs : (∑ i, u i) ^ 2 ≤ m * ∑ i, u i * u i := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin m))) (f := u)
    simpa [sq] using this
  rw [show (m : ℝ) * ((∑ i, u i) / m * ((∑ i, u i) / m)) = (∑ i, u i) ^ 2 / m by
    field_simp]
  rw [div_le_iff₀ hm']
  linarith [hcs]

/-- An affine map on `N` slots, with `nSc` scalar inputs. -/
structure Aff (m N nSc : ℕ) where
  pt : Fin N → ℚ
  av : Fin N → ℚ
  sc : Fin nSc → ℚ
  cst : Fin m → ℚ

namespace Aff

variable {N nSc : ℕ}

noncomputable def eval (A : Aff m N nSc) (u : Fin N → Fin m → ℝ) (σ : Fin nSc → ℝ) :
    Fin m → ℝ :=
  fun i => ∑ s, (A.pt s : ℝ) * u s i + ∑ s, (A.av s : ℝ) * avg (u s) +
    ∑ k, (A.sc k : ℝ) * σ k + (A.cst i : ℝ)

/-- Lipschitz constant. -/
noncomputable def lipC (A : Aff m N nSc) : ℝ := ∑ s, (|(A.pt s : ℝ)| + |(A.av s : ℝ)|)

lemma lipC_nonneg (A : Aff m N nSc) : 0 ≤ A.lipC :=
  sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)

lemma eval_sub (A : Aff m N nSc) (u v : Fin N → Fin m → ℝ) (σ : Fin nSc → ℝ) :
    A.eval u σ - A.eval v σ = ∑ s, ((A.pt s : ℝ) • (u s - v s) +
      (A.av s : ℝ) • (fun _ => avg (u s - v s))) := by
  funext i
  simp only [eval, Pi.sub_apply, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ← avg_sub, mul_sub, sum_add_distrib, sum_sub_distrib]
  ring

lemma l2_sum {ι : Type} (s : Finset ι) (f : ι → Fin m → ℝ) :
    l2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l2, dot]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (l2_add_le _ _).trans (add_le_add le_rfl ih)

/-- Affine maps are Lipschitz in `ℓ₂`. -/
lemma lip (A : Aff m N nSc) (u v : Fin N → Fin m → ℝ) (σ : Fin nSc → ℝ) :
    l2 (A.eval u σ - A.eval v σ) ≤ ∑ s, (|(A.pt s : ℝ)| + |(A.av s : ℝ)|) * l2 (u s - v s) := by
  rw [eval_sub]
  refine (l2_sum _ _).trans (sum_le_sum fun s _ => ?_)
  refine (l2_add_le _ _).trans ?_
  rw [l2_smul, l2_smul, add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (l2_const_avg _) (abs_nonneg _))

end Aff

/-- A clip program with `nIn` input slots, `nSc` scalar inputs and `nOut` outputs. -/
structure Prog (m nIn nSc nOut : ℕ) where
  nF : ℕ
  inp : (j : Fin nF) → Aff m (nIn + j) nSc
  out : Fin nOut → Aff m (nIn + nF) nSc

namespace Prog

variable {nIn nSc nOut : ℕ} (P : Prog m nIn nSc nOut)

/-- All slots: the inputs followed by the free slots. -/
def slots (u : Fin nIn → Fin m → ℝ) (U : Fin P.nF → Fin m → ℝ) : Fin (nIn + P.nF) → Fin m → ℝ :=
  Fin.append u U

/-- The slots visible to free slot `j`. -/
def pre (j : Fin P.nF) (w : Fin (nIn + P.nF) → Fin m → ℝ) : Fin (nIn + j) → Fin m → ℝ :=
  fun s => w (Fin.castLE (by omega) s)

/-- The actual input of free slot `j`. -/
noncomputable def L (u : Fin nIn → Fin m → ℝ) (σ : Fin nSc → ℝ) (U : Fin P.nF → Fin m → ℝ)
    (j : Fin P.nF) : Fin m → ℝ :=
  (P.inp j).eval (P.pre j (P.slots u U)) σ

/-- The actual outputs. -/
noncomputable def output (u : Fin nIn → Fin m → ℝ) (σ : Fin nSc → ℝ) (U : Fin P.nF → Fin m → ℝ)
    (k : Fin nOut) : Fin m → ℝ :=
  (P.out k).eval (P.slots u U) σ

/-- `U` is the exact evaluation: every free slot is the clip of its input. -/
def IsExact (u : Fin nIn → Fin m → ℝ) (σ : Fin nSc → ℝ) (U : Fin P.nF → Fin m → ℝ) : Prop :=
  ∀ j i, U j i = clip (P.L u σ U j i)

/-- Exact values, by recursion over the free slots. -/
noncomputable def exactAux (u : Fin nIn → Fin m → ℝ) (σ : Fin nSc → ℝ) : ℕ → Fin m → ℝ
  | j =>
    if h : j < P.nF then
      fun i => clip ((P.inp ⟨j, h⟩).eval (fun s : Fin (nIn + j) =>
        if hs : s.val < nIn then u ⟨s.val, hs⟩ else exactAux u σ (s.val - nIn)) σ i)
    else 0
termination_by j => j
decreasing_by
  have := s.isLt
  omega

noncomputable def exact (u : Fin nIn → Fin m → ℝ) (σ : Fin nSc → ℝ) : Fin P.nF → Fin m → ℝ :=
  fun j => P.exactAux u σ j.val

lemma pre_slots (u : Fin nIn → Fin m → ℝ) (U : Fin P.nF → Fin m → ℝ) (j : Fin P.nF)
    (s : Fin (nIn + j)) :
    P.pre j (P.slots u U) s =
      if hs : s.val < nIn then u ⟨s.val, hs⟩ else
        U ⟨s.val - nIn, by have := s.isLt; have := j.isLt; omega⟩ := by
  unfold pre slots
  split_ifs with hs
  · have : Fin.castLE (show nIn + j.val ≤ nIn + P.nF by have := j.isLt; omega) s = Fin.castAdd P.nF ⟨s.val, hs⟩ := Fin.ext rfl
    rw [this, Fin.append_left]
  · have : Fin.castLE (show nIn + j.val ≤ nIn + P.nF by have := j.isLt; omega) s =
        Fin.natAdd nIn ⟨s.val - nIn, by have := s.isLt; have := j.isLt; omega⟩ :=
      Fin.ext (by rw [Fin.coe_castLE, Fin.coe_natAdd]; dsimp only; omega)
    rw [this, Fin.append_right]

theorem exact_isExact (u : Fin nIn → Fin m → ℝ) (σ : Fin nSc → ℝ) :
    P.IsExact u σ (P.exact u σ) := by
  intro j i
  unfold exact L
  rw [exactAux.eq_def, dif_pos j.2]
  congr 2
  funext s
  rw [pre_slots]

/-! ### Stability -/

/-- Lipschitz bound shared by all free-slot inputs. -/
noncomputable def C : ℝ := ∑ j, (P.inp j).lipC

lemma C_nonneg : 0 ≤ P.C := sum_nonneg fun j _ => (P.inp j).lipC_nonneg

lemma lipC_le (j : Fin P.nF) : (P.inp j).lipC ≤ P.C :=
  single_le_sum (f := fun j => (P.inp j).lipC) (fun j _ => (P.inp j).lipC_nonneg) (mem_univ j)

/-- The input of slot `j` moves by at most `C · ∑_{j' < j} ‖U j' − V j'‖`. -/
lemma L_lip (u : Fin nIn → Fin m → ℝ) (σ : Fin nSc → ℝ) (U V : Fin P.nF → Fin m → ℝ)
    (j : Fin P.nF) :
    l2 (P.L u σ U j - P.L u σ V j) ≤
      P.C * ∑ j' ∈ univ.filter (fun j' : Fin P.nF => j'.val < j.val), l2 (U j' - V j') := by
  unfold L
  refine ((P.inp j).lip _ _ σ).trans ?_
  -- each visible slot is an input (difference zero) or an earlier free slot
  have hterm : ∀ s : Fin (nIn + j), l2 (P.pre j (P.slots u U) s - P.pre j (P.slots u V) s) ≤
      ∑ j' ∈ univ.filter (fun j' : Fin P.nF => j'.val < j.val), l2 (U j' - V j') := by
    intro s
    rw [pre_slots, pre_slots]
    split_ifs with hs
    · simp only [sub_self]
      have : l2 (0 : Fin m → ℝ) = 0 := by simp [l2, dot]
      rw [this]; exact sum_nonneg fun _ _ => l2_nonneg _
    · refine single_le_sum (f := fun j' => l2 (U j' - V j')) (fun _ _ => l2_nonneg _) ?_
      simp only [mem_filter, mem_univ, true_and]
      have := s.isLt; omega
  calc ∑ s, (|((P.inp j).pt s : ℝ)| + |((P.inp j).av s : ℝ)|) *
        l2 (P.pre j (P.slots u U) s - P.pre j (P.slots u V) s)
      ≤ ∑ s, (|((P.inp j).pt s : ℝ)| + |((P.inp j).av s : ℝ)|) *
        ∑ j' ∈ univ.filter (fun j' : Fin P.nF => j'.val < j.val), l2 (U j' - V j') :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hterm s)
          (add_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = (P.inp j).lipC * _ := by rw [← sum_mul]; rfl
    _ ≤ P.C * _ := mul_le_mul_of_nonneg_right (P.lipC_le j)
        (sum_nonneg fun _ _ => l2_nonneg _)

lemma l2_clip_sub (a b : Fin m → ℝ) :
    l2 ((fun i => clip (a i)) - fun i => clip (b i)) ≤ l2 (a - b) := by
  rw [l2_le_iff (l2_nonneg _), l2_sq]
  unfold dot
  refine sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply]
  have := clip_lip (a i) (b i)
  nlinarith [abs_nonneg (clip (a i) - clip (b i)), abs_nonneg (a i - b i),
    sq_abs (clip (a i) - clip (b i)), sq_abs (a i - b i)]

/-- **Stability** (`lem:logical`, the induction over the clips). -/
theorem stability (u : Fin nIn → Fin m → ℝ) (σ : Fin nSc → ℝ) (U V : Fin P.nF → Fin m → ℝ)
    (hV : P.IsExact u σ V) {δ : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ j, l2 (U j - fun i => clip (P.L u σ U j i)) ≤ δ) (j : Fin P.nF) :
    l2 (U j - V j) ≤ δ * (1 + P.C) ^ j.val := by
  suffices H : ∀ k (j : Fin P.nF), j.val = k → l2 (U j - V j) ≤ δ * (1 + P.C) ^ j.val from
    H _ j rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro j hj
  subst hj
  have hVj : V j = fun i => clip (P.L u σ V j i) := funext (hV j)
  have step : l2 (U j - V j) ≤ δ + P.C * ∑ j' ∈ univ.filter (fun j' : Fin P.nF => j'.val < j.val),
      l2 (U j' - V j') := by
    calc l2 (U j - V j) = l2 ((U j - fun i => clip (P.L u σ U j i)) +
          ((fun i => clip (P.L u σ U j i)) - V j)) := by congr 1; abel
      _ ≤ δ + l2 ((fun i => clip (P.L u σ U j i)) - V j) := (l2_add_le _ _).trans
          (add_le_add (hU j) le_rfl)
      _ ≤ δ + l2 (P.L u σ U j - P.L u σ V j) := by
          rw [hVj]; exact add_le_add le_rfl (l2_clip_sub _ _)
      _ ≤ _ := add_le_add le_rfl (P.L_lip u σ U V j)
  have hsum : ∑ j' ∈ univ.filter (fun j' : Fin P.nF => j'.val < j.val), l2 (U j' - V j') ≤
      ∑ j' ∈ univ.filter (fun j' : Fin P.nF => j'.val < j.val), δ * (1 + P.C) ^ j'.val :=
    sum_le_sum fun j' hj' => ih j'.val (by simpa using hj') j' rfl
  have hgeom : ∑ j' ∈ univ.filter (fun j' : Fin P.nF => j'.val < j.val), (1 + P.C) ^ j'.val ≤
      ∑ t ∈ range j.val, (1 + P.C) ^ t := by
    refine (sum_map (univ.filter (fun j' : Fin P.nF => j'.val < j.val)) ⟨Fin.val, Fin.val_injective⟩
      (fun t => (1 + P.C) ^ t)).symm.trans_le ?_
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => pow_nonneg (by linarith [P.C_nonneg]) _
    intro t ht
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk] at ht
    obtain ⟨j', hj', rfl⟩ := ht
    exact mem_range.2 hj'
  have hC := P.C_nonneg
  have key : P.C * ∑ t ∈ range j.val, (1 + P.C) ^ t = (1 + P.C) ^ j.val - 1 := by
    have := geom_sum_mul (1 + P.C) j.val
    rw [show 1 + P.C - 1 = P.C by ring] at this
    rw [mul_comm]; exact this
  calc l2 (U j - V j) ≤ δ + P.C * ∑ j' ∈ univ.filter (fun j' : Fin P.nF => j'.val < j.val),
        δ * (1 + P.C) ^ j'.val := step.trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hsum hC))
    _ = δ + δ * (P.C * ∑ j' ∈ univ.filter (fun j' : Fin P.nF => j'.val < j.val),
        (1 + P.C) ^ j'.val) := by rw [← mul_sum]; ring
    _ ≤ δ + δ * (P.C * ∑ t ∈ range j.val, (1 + P.C) ^ t) := by
        gcongr
    _ = δ * (1 + P.C) ^ j.val := by rw [key]; ring

/-- Distance of a free slot from the clip of its input, from a comparison gain
(`lem:logical`): if `U ∈ [-1,1]^m` and `⟨clip L − U, L − U⟩ ≤ ε` (unnormalized), then
`‖U − clip L‖₂² ≤ ε`. -/
lemma dist_of_gain {L U : Fin m → ℝ} (hU : ∀ i, -1 ≤ U i ∧ U i ≤ 1) {ε : ℝ}
    (h : dot ((fun i => clip (L i)) - U) (L - U) ≤ ε) :
    l2 (U - fun i => clip (L i)) ^ 2 ≤ ε := by
  rw [l2_sq]
  refine le_trans ?_ h
  unfold dot
  refine sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply]
  have := clip_gain (L := L i) (hU i).1 (hU i).2
  nlinarith [this]

end Prog

end Lemmata.PolyhedralPPAD.Logical
