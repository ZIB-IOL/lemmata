module

public import Lemmata.PolyhedralPPAD.Lookup.Enc
public import Lemmata.PolyhedralPPAD.Lookup.Guar

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The lookup polytope and modal decoding (`lem:lookup`, first part)

Manuscript: Section 5.3, the lookup polytope, and `lem:lookup` part 1, with every scalar
constraint exact (`ω = 0`, so no repair step).

A `Pt` carries, for every branch `β = (s, ρ₊, ρ₋)` (a stage and the values of the addressed
bits of the two rules), a weight `w β`, site tables `T β i` on `F` and predicate tables
`P β π` on the patterns of the validity predicates of stage `s`. `Pt.OK` lists the
constraints; the aggregate site laws must lie in the tensor local-law polytope `QT`
(the line tables). `Pt.out` gives the outputs `c̄, c̄₊, c̄₋, φ₊, φ₋`.

`decode`: if `1 − ‖c̄‖²_m ≤ 2σ` with `σ ≤ 1/1000`, the site modes spell the code word of a
valid label `v` (`modeLabel`), and all outputs are within `1/4` of the deterministic lift of
`v` (`CloseLift`).
-/

open Finset Function

namespace Lemmata.PolyhedralPPAD.Lookup

open Coding LG
open Lemmata.PolyhedralPPAD (ndot dot)

/-- A branch: a stage and the values of the addressed bits of the two rules. -/
abbrev Branch (Γ : LocalGraph) : Type := Fin Γ.L × (Fin 3 → Bool) × (Fin 3 → Bool)

namespace Enc

variable {Γ : LocalGraph} (𝔈 : Enc Γ)

/-- The successor exists in branch `β`. -/
def exS (β : Branch Γ) : Bool := (Γ.rs β.1).ex β.2.1
/-- The predecessor exists in branch `β`. -/
def exP (β : Branch Γ) : Bool := (Γ.rp β.1).ex β.2.2

/-- The encoded edit of a step forward in branch `β` (zero if there is no successor). -/
noncomputable def ES (β : Branch Γ) : Sites 𝔈.F 𝔈.κ → 𝔈.F :=
  if exS β then 𝔈.wd (editS β.1 β.2.1) else 0
/-- The encoded edit of a step back in branch `β`. -/
noncomputable def EP (β : Branch Γ) : Sites 𝔈.F 𝔈.κ → 𝔈.F :=
  if exP β then 𝔈.wd (editP β.1 β.2.2) else 0

/-- The site of a label bit. -/
def site (b : Bits Γ) : Sites 𝔈.F 𝔈.κ := emb 𝔈.lam 𝔈.κ (𝔈.info b)

/-- A point of the lookup polytope. -/
structure Pt where
  w : Branch Γ → ℝ
  T : Branch Γ → Sites 𝔈.F 𝔈.κ → 𝔈.F → ℝ
  P : (β : Branch Γ) → Fin (Γ.preds β.1).length → (Fin 3 → Bool) → ℝ

variable {𝔈}

/-- Aggregate site laws. -/
def Pt.agg (x : 𝔈.Pt) : Fam (Sites 𝔈.F 𝔈.κ) 𝔈.F := fun i a => ∑ β, x.T β i a

/-- The constraints of the lookup polytope (exact). -/
structure Pt.OK (x : 𝔈.Pt) : Prop where
  w_nn : ∀ β, 0 ≤ x.w β
  w_sum : ∑ β, x.w β = 1
  T_nn : ∀ β i a, 0 ≤ x.T β i a
  T_sum : ∀ β i, ∑ a, x.T β i a = x.w β
  agg_QT : x.agg ∈ QT 𝔈.F 𝔈.κ 𝔈.κ
  info01 : ∀ β b a, a ≠ 0 → a ≠ 1 → x.T β (𝔈.site b) a = 0
  pad : ∀ β z, (∀ b, 𝔈.info b ≠ z) → ∀ a, a ≠ 0 → x.T β (emb 𝔈.lam 𝔈.κ z) a = 0
  stage : ∀ β j a, x.T β (𝔈.site (Sum.inl j)) a =
    if a = 𝔈.bitF (Enc.stageBit β.1 j) then x.w β else 0
  addrS : ∀ β k a, x.T β (𝔈.site (Sum.inr ((Γ.rs β.1).a k))) a =
    if a = 𝔈.bitF (β.2.1 k) then x.w β else 0
  addrP : ∀ β k a, x.T β (𝔈.site (Sum.inr ((Γ.rp β.1).a k))) a =
    if a = 𝔈.bitF (β.2.2 k) then x.w β else 0
  P_nn : ∀ β π pat, 0 ≤ x.P β π pat
  P_supp : ∀ β π pat, ((Γ.preds β.1).get π).ok pat = false → x.P β π pat = 0
  P_marg : ∀ β π k b, (∑ pat, if pat k = b then x.P β π pat else 0) =
    x.T β (𝔈.site (Sum.inr (((Γ.preds β.1).get π).p k))) (𝔈.bitF b)

/-- The outputs of a point. -/
noncomputable def Pt.out (x : 𝔈.Pt) : Field.LkOut 𝔈.m where
  cb i := ∑ β, ∑ a, x.T β (𝔈.eK i).1 a * 𝔈.χ a (𝔈.eK i).2
  cp i := ∑ β, ∑ a, x.T β (𝔈.eK i).1 a * 𝔈.χ (a + 𝔈.ES β (𝔈.eK i).1) (𝔈.eK i).2
  cm i := ∑ β, ∑ a, x.T β (𝔈.eK i).1 a * 𝔈.χ (a + 𝔈.EP β (𝔈.eK i).1) (𝔈.eK i).2
  fp := ∑ β, x.w β * (if exS β then 1 else 0)
  fm := ∑ β, x.w β * (if exP β then 1 else 0)

/-! ### Generic estimates -/

lemma close_avg {K : Type} [Fintype K] [DecidableEq K] (μ : K → ℝ) (hμ : ∀ k, 0 ≤ μ k)
    (h1 : ∑ k, μ k = 1) (g : K → ℝ) (hg : ∀ k, |g k| ≤ 1) (k0 : K) :
    |∑ k, μ k * g k - g k0| ≤ 2 * (1 - μ k0) := by
  have e : ∑ k, μ k * g k - g k0 = ∑ k, μ k * (g k - g k0) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ k, |μ k * (g k - g k0)| ≤ if k = k0 then 0 else 2 * μ k := fun k => by
    split_ifs with h
    · subst h; simp
    · rw [abs_mul, abs_of_nonneg (hμ k)]
      have : |g k - g k0| ≤ 2 := (abs_sub _ _).trans (by linarith [hg k, hg k0])
      nlinarith [hμ k]
  refine (sum_le_sum fun k _ => hb k).trans (le_of_eq ?_)
  rw [sum_ite, sum_const_zero, zero_add, ← mul_sum, filter_ne' univ k0,
    sum_erase_eq_sub (mem_univ k0), h1]

lemma bitF_one : 𝔈.bitF true = 1 := rfl
lemma bitF_zero : 𝔈.bitF false = 0 := rfl

lemma bitF_eq_iff (a b : Bool) : 𝔈.bitF a = 𝔈.bitF b ↔ a = b :=
  ⟨𝔈.bitF_inj, fun h => h ▸ rfl⟩

lemma bitF_not (a : Bool) : 𝔈.bitF (!a) ≠ 𝔈.bitF a := by
  rw [Ne, bitF_eq_iff]; cases a <;> simp

lemma abs_chi (a : 𝔈.F) (v : 𝔈.V) : |𝔈.χ a v| ≤ 1 := by
  rcases 𝔈.sign a v with h | h <;> rw [h] <;> norm_num

/-! ### The aggregate law -/

section Agg

variable {x : 𝔈.Pt} (hx : x.OK)
include hx

lemma agg_prob (i : Sites 𝔈.F 𝔈.κ) : IsProb (x.agg i) := by
  refine ⟨fun a => sum_nonneg fun β _ => hx.T_nn β i a, ?_⟩
  unfold Pt.agg
  rw [sum_comm]; simp only [hx.T_sum]; exact hx.w_sum

lemma agg_nonmode {i : Sites 𝔈.F 𝔈.κ} {a b : 𝔈.F} (hab : a ≠ b) :
    x.agg i a + x.agg i b ≤ 1 := by
  have h := sum_le_sum_of_subset_of_nonneg (f := x.agg i) (subset_univ {a, b})
    (fun c _ _ => (agg_prob hx i).1 c)
  rw [sum_pair hab, (agg_prob hx i).2] at h
  exact h

/-- `c̄` is the expected sign array of the aggregate law. -/
lemma cb_eq (i : Fin 𝔈.m) : x.out.cb i = Wbar 𝔈.χ x.agg (𝔈.eK i) := by
  show ∑ β, ∑ a, x.T β (𝔈.eK i).1 a * 𝔈.χ a (𝔈.eK i).2 =
    ∑ a, (∑ β, x.T β (𝔈.eK i).1 a) * 𝔈.χ a (𝔈.eK i).2
  rw [sum_comm]; simp only [sum_mul]

/-- `1 − ‖c̄‖²_m = ū(p)`. -/
lemma one_sub_cb (hI : 0 < Fintype.card (Sites 𝔈.F 𝔈.κ)) :
    1 - ndot x.out.cb x.out.cb =
      avg (fun _ => (1 : ℝ) / Fintype.card (Sites 𝔈.F 𝔈.κ)) fun i => unc (x.agg i) := by
  have : x.out.cb = fun i => Wbar 𝔈.χ x.agg (𝔈.eK i) := funext (cb_eq hx)
  rw [this, 𝔈.ndot_sgn, walsh_norm 𝔈.χ 𝔈.orth 𝔈.hV hI]

end Agg

/-! ### Modal decoding -/

section Decode

variable {x : 𝔈.Pt} (hx : x.OK) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1 / 1000)
  (h2 : 1 - ndot x.out.cb x.out.cb ≤ 2 * σ)
include hx hσ0 hσ h2

lemma card_sites_pos : 0 < Fintype.card (Sites 𝔈.F 𝔈.κ) := by
  have : Nonempty (Sites 𝔈.F 𝔈.κ) := instNonemptySites _ _
  exact Fintype.card_pos

omit hx hσ0 hσ h2 in
lemma Delta1_ge : (7 : ℝ) / 8 ≤ 1 - ((𝔈.κ : ℝ) - 1) / Fintype.card 𝔈.F := by
  have hq := 𝔈.hq
  have hk : (1 : ℝ) ≤ 𝔈.κ := by exact_mod_cast 𝔈.hκ
  have hqp : (0 : ℝ) < Fintype.card 𝔈.F := by nlinarith
  rw [show (7 : ℝ) / 8 = 1 - 1 / 8 by norm_num]
  have : ((𝔈.κ : ℝ) - 1) / Fintype.card 𝔈.F ≤ 1 / 8 := by
    rw [div_le_iff₀ hqp]; nlinarith
  linarith

/-- Every site has uncertainty at most `3σ`. -/
lemma unc_le (i : Sites 𝔈.F 𝔈.κ) : unc (x.agg i) ≤ 3 * σ := by
  have hQ := QT_unc 𝔈.hκ 𝔈.hκq 𝔈.κ hx.agg_QT i
  have hu : unif 𝔈.F 𝔈.κ = fun _ => 1 / (Fintype.card (Sites 𝔈.F 𝔈.κ) : ℝ) :=
    funext (unif_eq _)
  rw [hu, ← one_sub_cb hx (card_sites_pos hx hσ0 hσ h2)] at hQ
  have hD := 𝔈.Delta_ge
  have hu0 := unc_nonneg' (agg_prob hx i)
  nlinarith

/-- A selection of site modes. -/
noncomputable def mode (x : 𝔈.Pt) (i : Sites 𝔈.F 𝔈.κ) : 𝔈.F :=
  Classical.choose (Finite.exists_max (x.agg i))

omit hx hσ0 hσ h2 in
lemma mode_max (x : 𝔈.Pt) (i : Sites 𝔈.F 𝔈.κ) (a : 𝔈.F) : x.agg i a ≤ x.agg i (mode x i) :=
  Classical.choose_spec (Finite.exists_max (x.agg i)) a

lemma mode_ge (i : Sites 𝔈.F 𝔈.κ) : 1 - 3 * σ ≤ x.agg i (mode x i) :=
  le_trans (by linarith [unc_le hx hσ0 hσ h2 i]) (Coding.mode_ge (agg_prob hx i) (mode_max x i))

lemma nonmode_le (i : Sites 𝔈.F 𝔈.κ) {a : 𝔈.F} (ha : a ≠ mode x i) : x.agg i a ≤ 3 * σ := by
  have := agg_nonmode hx (i := i) ha
  linarith [mode_ge hx hσ0 hσ h2 i]

lemma mode_TC : mode x ∈ TC 𝔈.κ 𝔈.κ :=
  mode_mem_TC (by linarith [Delta1_ge (𝔈 := 𝔈)]) 𝔈.κ hx.agg_QT (unc_le hx hσ0 hσ h2)
    (mode_max x)

/-- The modal bits. -/
noncomputable def mbits (x : 𝔈.Pt) : Bits Γ → Bool := fun b => decide (mode x (𝔈.site b) = 1)

lemma agg_pos_of_mode (i : Sites 𝔈.F 𝔈.κ) : 0 < x.agg i (mode x i) := by
  linarith [mode_ge hx hσ0 hσ h2 i]

lemma mode_site (b : Bits Γ) : mode x (𝔈.site b) = 𝔈.bitF (mbits x b) := by
  unfold mbits
  by_contra hne
  by_cases h1 : mode x (𝔈.site b) = 1
  · simp [h1, bitF] at hne
  · have h0 : mode x (𝔈.site b) ≠ 0 := fun h => by simp [h, bitF] at hne
    have := agg_pos_of_mode hx hσ0 hσ h2 (𝔈.site b)
    unfold Pt.agg at this
    rw [sum_eq_zero fun β _ => hx.info01 β b _ h0 h1] at this
    exact lt_irrefl _ this

lemma mode_pad (z : Sites (Fin 𝔈.κ) 𝔈.κ) (hz : ∀ b, 𝔈.info b ≠ z) :
    mode x (emb 𝔈.lam 𝔈.κ z) = 0 := by
  by_contra h0
  have := agg_pos_of_mode hx hσ0 hσ h2 (emb 𝔈.lam 𝔈.κ z)
  unfold Pt.agg at this
  rw [sum_eq_zero fun β _ => hx.pad β z hz _ h0] at this
  exact lt_irrefl _ this

/-- The modes spell the code word of the modal bits. -/
lemma mode_eq_wd : mode x = 𝔈.wd (mbits x) := by
  refine TC_uniq 𝔈.lam_inj 𝔈.κ (mode_TC hx hσ0 hσ h2) (𝔈.wd_mem _) fun z => ?_
  rw [𝔈.wd_emb]
  by_cases hz : ∃ b, 𝔈.info b = z
  · obtain ⟨b, rfl⟩ := hz
    rw [𝔈.arr_at]; exact mode_site hx hσ0 hσ h2 b
  · push Not at hz
    rw [𝔈.arr_pad _ _ hz]; exact mode_pad hx hσ0 hσ h2 z hz

/-! #### The stage -/

/-- Probability that the stage is at least `j + 1`. -/
def stA (x : 𝔈.Pt) (j : Fin (Γ.L - 1)) : ℝ :=
  ∑ β, x.w β * (if Enc.stageBit β.1 j then 1 else 0)

omit hσ0 hσ h2 in
lemma agg_stage (j : Fin (Γ.L - 1)) (b : Bool) :
    x.agg (𝔈.site (Sum.inl j)) (𝔈.bitF b) =
      ∑ β, x.w β * (if Enc.stageBit β.1 j = b then 1 else 0) := by
  unfold Pt.agg
  refine sum_congr rfl fun β _ => ?_
  rw [hx.stage]
  by_cases h : Enc.stageBit β.1 j = b
  · rw [if_pos (by rw [h]), if_pos h, mul_one]
  · rw [if_neg (fun h' => h (𝔈.bitF_inj h').symm), if_neg h, mul_zero]

lemma stA_true {j : Fin (Γ.L - 1)} (h : mbits x (Sum.inl j) = true) : 1 - 3 * σ ≤ stA x j := by
  have := mode_ge hx hσ0 hσ h2 (𝔈.site (Sum.inl j))
  rw [mode_site hx hσ0 hσ h2, h, agg_stage hx] at this
  unfold stA; simpa using this

lemma stA_false {j : Fin (Γ.L - 1)} (h : mbits x (Sum.inl j) = false) : stA x j ≤ 3 * σ := by
  have hm := mode_ge hx hσ0 hσ h2 (𝔈.site (Sum.inl j))
  rw [mode_site hx hσ0 hσ h2, h, agg_stage hx] at hm
  have hsum : ∑ β, x.w β * (if Enc.stageBit β.1 j = false then 1 else 0) + stA x j = 1 := by
    unfold stA; rw [← sum_add_distrib]
    refine (sum_congr rfl fun β _ => ?_).trans hx.w_sum
    cases h : Enc.stageBit β.1 j <;> simp [h]
  linarith

omit hσ0 hσ h2 in
lemma stA_anti {j j' : Fin (Γ.L - 1)} (hjj : j.val ≤ j'.val) : stA x j' ≤ stA x j := by
  unfold stA
  refine sum_le_sum fun β _ => mul_le_mul_of_nonneg_left ?_ (hx.w_nn β)
  unfold Enc.stageBit
  by_cases h : j'.val + 1 ≤ β.1.val
  · rw [if_pos (by simpa using h), if_pos (by simp; omega)]
  · rw [if_neg (by simpa using h)]; split_ifs <;> norm_num

lemma mbits_anti {j j' : Fin (Γ.L - 1)} (hjj : j.val ≤ j'.val)
    (h : mbits x (Sum.inl j') = true) : mbits x (Sum.inl j) = true := by
  by_contra hf
  rw [Bool.not_eq_true] at hf
  have a1 := stA_true hx hσ0 hσ h2 h
  have a2 := stA_false hx hσ0 hσ h2 hf
  have := stA_anti hx (x := x) hjj
  linarith

/-- The modal stage: the number of modal stage bits equal to one. -/
noncomputable def mstage (x : 𝔈.Pt) : ℕ := (univ.filter fun j => mbits x (Sum.inl j)).card

omit hx hσ0 hσ h2 in
lemma mstage_le (x : 𝔈.Pt) : mstage x ≤ Γ.L - 1 := by
  unfold mstage
  exact (card_filter_le _ _).trans (by simp)

lemma mbits_iff (j : Fin (Γ.L - 1)) : mbits x (Sum.inl j) = true ↔ j.val < mstage x := by
  constructor
  · intro h
    unfold mstage
    have hsub : Iic j ⊆ univ.filter fun j => mbits x (Sum.inl j) := fun j' hj' => by
      simp only [mem_filter, mem_univ, true_and]
      exact mbits_anti hx hσ0 hσ h2 (by simpa using hj') h
    have := card_le_card hsub
    rw [Fin.card_Iic] at this; omega
  · intro h
    by_contra hf
    rw [Bool.not_eq_true] at hf
    unfold mstage at h
    have hsub : (univ.filter fun j => mbits x (Sum.inl j)) ⊆ Iio j := fun j' hj' => by
      simp only [mem_filter, mem_univ, true_and] at hj'
      simp only [mem_Iio]
      by_contra hlt; push Not at hlt
      have := mbits_anti hx hσ0 hσ h2 hlt hj'
      rw [this] at hf; exact Bool.noConfusion hf
    have := card_le_card hsub
    rw [Fin.card_Iio] at this; omega

/-- The modal stage as a stage. -/
noncomputable def sstar (x : 𝔈.Pt) : Fin Γ.L :=
  ⟨mstage x, by have := mstage_le x; have := Γ.hL; omega⟩

lemma mbits_stage (j : Fin (Γ.L - 1)) : mbits x (Sum.inl j) = Enc.stageBit (sstar x) j := by
  have h := mbits_iff hx hσ0 hσ h2 j
  have e : Enc.stageBit (sstar x) j = decide (j.val < mstage x) := decide_eq_decide.2 Iff.rfl
  rw [e]
  cases hb : mbits x (Sum.inl j)
  · rw [hb] at h
    have : ¬ j.val < mstage x := fun h' => Bool.noConfusion (h.2 h')
    exact (decide_eq_false this).symm
  · rw [hb] at h
    exact (decide_eq_true (h.1 rfl)).symm

/-- The weight of the modal stage is at least `1 − 6σ`. -/
lemma stage_weight : 1 - 6 * σ ≤ ∑ β, x.w β * (if β.1 = sstar x then 1 else 0) := by
  have hsv : (sstar x).val = mstage x := rfl
  have hM := mstage_le x
  have hL := Γ.hL
  have hge : 1 - 3 * σ ≤ ∑ β, x.w β * (if mstage x ≤ β.1.val then 1 else 0) := by
    by_cases h0 : mstage x = 0
    · have : ∑ β, x.w β * (if mstage x ≤ β.1.val then 1 else 0) = ∑ β, x.w β :=
        sum_congr rfl fun β _ => by simp [h0]
      rw [this, hx.w_sum]; linarith
    · have hj : mstage x - 1 < Γ.L - 1 := by omega
      have h1 : mbits x (Sum.inl ⟨mstage x - 1, hj⟩) = true :=
        (mbits_iff hx hσ0 hσ h2 _).2 (by simp only; omega)
      have := stA_true hx hσ0 hσ h2 h1
      unfold stA Enc.stageBit at this
      refine this.trans (le_of_eq (sum_congr rfl fun β _ => ?_))
      by_cases h : mstage x ≤ β.1.val
      · rw [if_pos h, if_pos (by simp only [decide_eq_true_eq]; omega)]
      · rw [if_neg h, if_neg (by simp only [decide_eq_true_eq]; omega)]
  have hle : ∑ β, x.w β * (if mstage x + 1 ≤ β.1.val then 1 else 0) ≤ 3 * σ := by
    by_cases hN : mstage x = Γ.L - 1
    · have : ∑ β, x.w β * (if mstage x + 1 ≤ β.1.val then 1 else 0) = 0 :=
        sum_eq_zero fun β _ => by rw [if_neg (by have := β.1.isLt; omega), mul_zero]
      linarith
    · have hj : mstage x < Γ.L - 1 := by omega
      have h1 : mbits x (Sum.inl ⟨mstage x, hj⟩) = false := by
        cases h : mbits x (Sum.inl ⟨mstage x, hj⟩)
        · rfl
        · have := (mbits_iff hx hσ0 hσ h2 _).1 h; simp at this
      have := stA_false hx hσ0 hσ h2 h1
      unfold stA Enc.stageBit at this
      refine le_trans (le_of_eq (sum_congr rfl fun β _ => ?_)) this
      by_cases h : mstage x + 1 ≤ β.1.val
      · rw [if_pos h, if_pos (by simp only [decide_eq_true_eq]; omega)]
      · rw [if_neg h, if_neg (by simp only [decide_eq_true_eq]; omega)]
  have e : ∑ β, x.w β * (if β.1 = sstar x then 1 else 0) =
      ∑ β, x.w β * (if mstage x ≤ β.1.val then 1 else 0) -
        ∑ β, x.w β * (if mstage x + 1 ≤ β.1.val then 1 else 0) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun β _ => ?_
    rw [← mul_sub]; congr 1
    by_cases h : β.1 = sstar x
    · rw [if_pos h, h, hsv, if_pos le_rfl, if_neg (by omega)]; norm_num
    · rw [if_neg h]
      have : β.1.val ≠ mstage x := fun h' => h (Fin.ext (h'.trans hsv.symm))
      by_cases h' : mstage x ≤ β.1.val
      · rw [if_pos h', if_pos (by omega)]; norm_num
      · rw [if_neg h', if_neg (by omega)]; norm_num
  rw [e]; linarith

/-! #### The modal branch -/

/-- The modal branch. -/
noncomputable def bstar (x : 𝔈.Pt) : Branch Γ :=
  (sstar x, fun k => mbits x (Sum.inr ((Γ.rs (sstar x)).a k)),
    fun k => mbits x (Sum.inr ((Γ.rp (sstar x)).a k)))

lemma addr_dev (b : Bits Γ) (wsel : Branch Γ → Prop) [DecidablePred wsel]
    (hT : ∀ β, β.1 = sstar x → x.T β (𝔈.site b) (𝔈.bitF (!mbits x b)) =
      if wsel β then x.w β else 0) :
    ∑ β, x.w β * (if β.1 = sstar x ∧ wsel β then 1 else 0) ≤ 3 * σ := by
  have hle : ∑ β, x.w β * (if β.1 = sstar x ∧ wsel β then 1 else 0) ≤
      x.agg (𝔈.site b) (𝔈.bitF (!mbits x b)) := by
    unfold Pt.agg
    refine sum_le_sum fun β _ => ?_
    by_cases hs : β.1 = sstar x
    · rw [hT β hs]; by_cases hw : wsel β <;> simp [hs, hw]
    · simp only [hs, false_and, if_false, mul_zero]; exact hx.T_nn _ _ _
  refine hle.trans (nonmode_le hx hσ0 hσ h2 _ ?_)
  rw [mode_site hx hσ0 hσ h2]; exact 𝔈.bitF_not _

omit hx hσ0 hσ h2 in
lemma ind_le (b0 β : Branch Γ) :
    (if β.1 = b0.1 then (1 : ℝ) else 0) - (if β = b0 then 1 else 0) ≤
      ∑ k : Fin 3, (if β.1 = b0.1 ∧ β.2.1 k ≠ b0.2.1 k then (1 : ℝ) else 0) +
      ∑ k : Fin 3, (if β.1 = b0.1 ∧ β.2.2 k ≠ b0.2.2 k then (1 : ℝ) else 0) := by
  have n1 : 0 ≤ ∑ k : Fin 3, (if β.1 = b0.1 ∧ β.2.1 k ≠ b0.2.1 k then (1 : ℝ) else 0) :=
    sum_nonneg fun k _ => by split_ifs <;> norm_num
  have n2 : 0 ≤ ∑ k : Fin 3, (if β.1 = b0.1 ∧ β.2.2 k ≠ b0.2.2 k then (1 : ℝ) else 0) :=
    sum_nonneg fun k _ => by split_ifs <;> norm_num
  by_cases hb : β = b0
  · rw [if_pos hb, if_pos (by rw [hb])]; linarith
  by_cases hs : β.1 = b0.1
  · rw [if_pos hs, if_neg hb]
    obtain ⟨s', r1, r2⟩ := β
    have : r1 ≠ b0.2.1 ∨ r2 ≠ b0.2.2 := by
      by_contra hc; push Not at hc
      exact hb (Prod.ext hs (Prod.ext hc.1 hc.2))
    rcases this with h | h
    · obtain ⟨k, hk⟩ : ∃ k, r1 k ≠ b0.2.1 k := by
        by_contra hc; push Not at hc; exact h (funext hc)
      have := single_le_sum (f := fun k : Fin 3 =>
        if (s', r1, r2).1 = b0.1 ∧ (s', r1, r2).2.1 k ≠ b0.2.1 k then (1 : ℝ) else 0)
        (fun k _ => by split_ifs <;> norm_num) (mem_univ k)
      rw [if_pos ⟨hs, hk⟩] at this
      linarith
    · obtain ⟨k, hk⟩ : ∃ k, r2 k ≠ b0.2.2 k := by
        by_contra hc; push Not at hc; exact h (funext hc)
      have := single_le_sum (f := fun k : Fin 3 =>
        if (s', r1, r2).1 = b0.1 ∧ (s', r1, r2).2.2 k ≠ b0.2.2 k then (1 : ℝ) else 0)
        (fun k _ => by split_ifs <;> norm_num) (mem_univ k)
      rw [if_pos ⟨hs, hk⟩] at this
      linarith
  · rw [if_neg hs]; split_ifs <;> linarith

/-- The modal branch has weight at least `1 − 24σ`. -/
lemma bstar_weight : 1 - 24 * σ ≤ x.w (bstar x) := by
  set b0 := bstar x with hb0
  have hS : ∀ k : Fin 3, ∑ β, x.w β *
      (if β.1 = b0.1 ∧ β.2.1 k ≠ b0.2.1 k then 1 else 0) ≤ 3 * σ := fun k => by
    refine addr_dev hx hσ0 hσ h2 (Sum.inr ((Γ.rs (sstar x)).a k))
      (fun β => β.2.1 k ≠ b0.2.1 k) fun β hβ => ?_
    have := hx.addrS β k (𝔈.bitF (!mbits x (Sum.inr ((Γ.rs (sstar x)).a k))))
    rw [hβ] at this
    rw [this]
    have e : b0.2.1 k = mbits x (Sum.inr ((Γ.rs (sstar x)).a k)) := rfl
    rw [e]
    cases β.2.1 k <;> cases mbits x (Sum.inr ((Γ.rs (sstar x)).a k)) <;> simp [bitF]
  have hP : ∀ k : Fin 3, ∑ β, x.w β *
      (if β.1 = b0.1 ∧ β.2.2 k ≠ b0.2.2 k then 1 else 0) ≤ 3 * σ := fun k => by
    refine addr_dev hx hσ0 hσ h2 (Sum.inr ((Γ.rp (sstar x)).a k))
      (fun β => β.2.2 k ≠ b0.2.2 k) fun β hβ => ?_
    have := hx.addrP β k (𝔈.bitF (!mbits x (Sum.inr ((Γ.rp (sstar x)).a k))))
    rw [hβ] at this
    rw [this]
    have e : b0.2.2 k = mbits x (Sum.inr ((Γ.rp (sstar x)).a k)) := rfl
    rw [e]
    cases β.2.2 k <;> cases mbits x (Sum.inr ((Γ.rp (sstar x)).a k)) <;> simp [bitF]
  have hW := stage_weight hx hσ0 hσ h2
  have hpt : ∀ β, x.w β * (if β.1 = b0.1 then 1 else 0) - x.w β * (if β = b0 then 1 else 0) ≤
      ∑ k : Fin 3, x.w β * (if β.1 = b0.1 ∧ β.2.1 k ≠ b0.2.1 k then 1 else 0) +
      ∑ k : Fin 3, x.w β * (if β.1 = b0.1 ∧ β.2.2 k ≠ b0.2.2 k then 1 else 0) := by
    intro β
    rw [← mul_sub, ← mul_sum, ← mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left (ind_le b0 β) (hx.w_nn β)
  have hsum := sum_le_sum fun β (_ : β ∈ univ) => hpt β
  rw [sum_sub_distrib, sum_add_distrib, sum_comm (f := fun β k => x.w β *
      (if β.1 = b0.1 ∧ β.2.1 k ≠ b0.2.1 k then 1 else 0)),
    sum_comm (f := fun β k => x.w β * (if β.1 = b0.1 ∧ β.2.2 k ≠ b0.2.2 k then 1 else 0))] at hsum
  have e0 : ∑ β, x.w β * (if β = b0 then 1 else 0) = x.w b0 := by
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
  rw [e0] at hsum
  have t1 := sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin 3))) => hS k
  have t2 := sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin 3))) => hP k
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at t1 t2
  have : (∑ β, x.w β * if β.1 = b0.1 then 1 else 0) =
      ∑ β, x.w β * if β.1 = sstar x then 1 else 0 := rfl
  linarith

/-! #### Validity of the modal label -/

/-- The modal label. -/
noncomputable def mlabel (x : 𝔈.Pt) : Γ.Label := (sstar x, fun p => mbits x (Sum.inr p))

lemma bitsOf_mlabel : Enc.bitsOf (mlabel x) = mbits x := by
  funext b
  rcases b with j | p
  · exact (mbits_stage hx hσ0 hσ h2 j).symm
  · rfl

lemma mlabel_valid : Γ.Valid (mlabel x) := by
  intro q hq
  obtain ⟨π, hπ⟩ := List.mem_iff_get.1 hq
  set b0 := bstar x
  have hs : b0.1 = sstar x := rfl
  -- the predicate table of the modal branch
  let π' : Fin (Γ.preds b0.1).length := π
  have hq' : (Γ.preds b0.1).get π' = q := hπ
  set pat0 : Fin 3 → Bool := (mlabel x).2 ∘ q.p
  by_contra hok
  have hok' : q.ok pat0 = false := by simpa using hok
  have hzero : x.P b0 π' pat0 = 0 := hx.P_supp b0 π' pat0 (by rw [hq']; exact hok')
  -- total mass of the predicate table
  have htot : ∑ pat, x.P b0 π' pat = x.w b0 := by
    have m1 := hx.P_marg b0 π' 0 true
    have m0 := hx.P_marg b0 π' 0 false
    have hsplit : ∑ pat, x.P b0 π' pat = (∑ pat, if pat 0 = true then x.P b0 π' pat else 0) +
        ∑ pat, if pat 0 = false then x.P b0 π' pat else 0 := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun pat _ => by cases pat 0 <;> simp
    rw [hsplit, m1, m0]
    set i := 𝔈.site (Sum.inr (((Γ.preds b0.1).get π').p 0))
    rw [← hx.T_sum b0 i]
    have : ∑ a, x.T b0 i a = x.T b0 i (𝔈.bitF true) + x.T b0 i (𝔈.bitF false) := by
      rw [← sum_subset (subset_univ {𝔈.bitF true, 𝔈.bitF false})]
      · rw [sum_pair (show 𝔈.bitF true ≠ 𝔈.bitF false from 𝔈.bitF_not false)]
      · intro a _ ha
        simp only [mem_insert, mem_singleton, not_or] at ha
        exact hx.info01 b0 _ a ha.2 ha.1
    rw [this]
  -- deviation at each argument
  have hdev : ∀ k : Fin 3, (∑ pat, if pat k ≠ pat0 k then x.P b0 π' pat else 0) ≤ 3 * σ := by
    intro k
    have e : (∑ pat, if pat k ≠ pat0 k then x.P b0 π' pat else 0) =
        ∑ pat, if pat k = !pat0 k then x.P b0 π' pat else 0 :=
      sum_congr rfl fun pat _ => by cases pat k <;> cases pat0 k <;> simp
    rw [e, hx.P_marg b0 π' k (!pat0 k), hq']
    have hpk : pat0 k = mbits x (Sum.inr (q.p k)) := rfl
    rw [hpk]
    refine le_trans ?_ (nonmode_le hx hσ0 hσ h2 (𝔈.site (Sum.inr (q.p k)))
      (a := 𝔈.bitF (!mbits x (Sum.inr (q.p k)))) ?_)
    · exact single_le_sum (f := fun β => x.T β (𝔈.site (Sum.inr (q.p k)))
        (𝔈.bitF (!mbits x (Sum.inr (q.p k))))) (fun β _ => hx.T_nn _ _ _) (mem_univ b0)
    · rw [mode_site hx hσ0 hσ h2]; exact 𝔈.bitF_not _
  have hpt : ∀ pat, x.P b0 π' pat ≤ (if pat = pat0 then x.P b0 π' pat else 0) +
      ∑ k : Fin 3, (if pat k ≠ pat0 k then x.P b0 π' pat else 0) := by
    intro pat
    have hnn := hx.P_nn b0 π' pat
    by_cases h : pat = pat0
    · rw [if_pos h]
      have : 0 ≤ ∑ k : Fin 3, (if pat k ≠ pat0 k then x.P b0 π' pat else 0) :=
        sum_nonneg fun k _ => by split_ifs <;> simp [hnn]
      linarith
    · rw [if_neg h, zero_add]
      obtain ⟨k, hk⟩ : ∃ k, pat k ≠ pat0 k := by
        by_contra hc; push Not at hc; exact h (funext hc)
      exact le_trans (by rw [if_pos hk]) (single_le_sum (f := fun k : Fin 3 =>
        if pat k ≠ pat0 k then x.P b0 π' pat else 0)
        (fun k _ => by split_ifs <;> simp [hnn]) (mem_univ k))
  have hsum := sum_le_sum fun pat (_ : pat ∈ univ) => hpt pat
  rw [sum_add_distrib, sum_comm, htot, sum_ite_eq' univ pat0, if_pos (mem_univ _), hzero,
    zero_add] at hsum
  have := sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin 3))) => hdev k
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at this
  have hw := bstar_weight hx hσ0 hσ h2
  linarith

/-! #### Closeness of the outputs -/

/-- The modal table entry of the modal branch is at least `1 − 27σ`. -/
lemma T_bstar (i : Sites 𝔈.F 𝔈.κ) : 1 - 27 * σ ≤ x.T (bstar x) i (mode x i) := by
  have hw := bstar_weight hx hσ0 hσ h2
  have hsum := hx.T_sum (bstar x) i
  have hrest : ∑ a ∈ univ.erase (mode x i), x.T (bstar x) i a ≤ 3 * σ := by
    have h1 : ∑ a ∈ univ.erase (mode x i), x.T (bstar x) i a ≤
        ∑ a ∈ univ.erase (mode x i), x.agg i a :=
      sum_le_sum fun a _ => single_le_sum (f := fun β => x.T β i a)
        (fun β _ => hx.T_nn β i a) (mem_univ _)
    have h2' : ∑ a ∈ univ.erase (mode x i), x.agg i a = 1 - x.agg i (mode x i) := by
      rw [sum_erase_eq_sub (mem_univ _), (agg_prob hx i).2]
    linarith [mode_ge hx hσ0 hσ h2 i]
  rw [← add_sum_erase _ _ (mem_univ (mode x i))] at hsum
  linarith

omit hσ0 hσ h2 in
lemma pair_sum (i : Sites 𝔈.F 𝔈.κ) : ∑ q : Branch Γ × 𝔈.F, x.T q.1 i q.2 = 1 := by
  rw [Fintype.sum_prod_type]; simp only [hx.T_sum]; exact hx.w_sum

lemma out_close (i : Fin 𝔈.m) (E : Branch Γ → Sites 𝔈.F 𝔈.κ → 𝔈.F) :
    |∑ β, ∑ a, x.T β (𝔈.eK i).1 a * 𝔈.χ (a + E β (𝔈.eK i).1) (𝔈.eK i).2 -
      𝔈.χ (mode x (𝔈.eK i).1 + E (bstar x) (𝔈.eK i).1) (𝔈.eK i).2| ≤ 1 / 4 := by
  set j := (𝔈.eK i).1
  have h := close_avg (K := Branch Γ × 𝔈.F) (fun q => x.T q.1 j q.2)
    (fun q => hx.T_nn _ _ _) (pair_sum hx j) (fun q => 𝔈.χ (q.2 + E q.1 j) (𝔈.eK i).2)
    (fun q => 𝔈.abs_chi _ _) (bstar x, mode x j)
  rw [← Fintype.sum_prod_type']
  have := T_bstar hx hσ0 hσ h2 j
  exact h.trans (by nlinarith)

/-! #### The deterministic lift of the modal label -/

omit hx hσ0 hσ h2 in
lemma exS_bstar : exS (bstar x) = (Γ.rs (mlabel x).1).ex ((mlabel x).2 ∘ (Γ.rs (mlabel x).1).a) :=
  rfl

omit hx hσ0 hσ h2 in
lemma exP_bstar : exP (bstar x) = (Γ.rp (mlabel x).1).ex ((mlabel x).2 ∘ (Γ.rp (mlabel x).1).a) :=
  rfl

omit hx hσ0 hσ h2 in
lemma mlabel_succ_bits (x : 𝔈.Pt) (hm : 𝔈.wd (Enc.bitsOf (mlabel x)) = mode x)
    {vs : Γ.Label} (H : Γ.Recip vs) (hv : Γ.Valid (mlabel x)) :
    Field.nbr (𝔈.toCode H) ((LocalGraph.toGraph H).succ ⟨mlabel x, hv⟩) ⟨mlabel x, hv⟩ =
      fun i => 𝔈.χ ((mode x + 𝔈.ES (bstar x)) (𝔈.eK i).1) (𝔈.eK i).2 := by
  have hsome := Enc.succ_isSome (mlabel x)
  cases hs : Γ.succ (mlabel x) with
  | none =>
    have hG : (LocalGraph.toGraph H).succ ⟨mlabel x, hv⟩ = none := by
      simp [LocalGraph.toGraph, hs]
    have hE : exS (bstar x) = false := by rw [exS_bstar, ← hsome, hs]; rfl
    rw [hG]
    funext i
    simp only [Field.nbr, toCode, sgn, Wword, ES, hE, Bool.false_eq_true, if_false, add_zero, hm]
  | some w =>
    have hw := (H.succ_valid _ w hv hs).1
    have hG : (LocalGraph.toGraph H).succ ⟨mlabel x, hv⟩ = some ⟨w, hw⟩ := by
      simp [LocalGraph.toGraph, hs]
    have hE : exS (bstar x) = true := by rw [exS_bstar, ← hsome, hs]; rfl
    rw [hG]
    funext i
    simp only [Field.nbr, toCode, sgn, Wword, ES, hE, if_true]
    rw [Enc.succ_bits hs, 𝔈.wd_xor, hm]
    rfl

omit hx hσ0 hσ h2 in
lemma mlabel_pred_bits (x : 𝔈.Pt) (hm : 𝔈.wd (Enc.bitsOf (mlabel x)) = mode x)
    {vs : Γ.Label} (H : Γ.Recip vs) (hv : Γ.Valid (mlabel x)) :
    Field.nbr (𝔈.toCode H) ((LocalGraph.toGraph H).pred ⟨mlabel x, hv⟩) ⟨mlabel x, hv⟩ =
      fun i => 𝔈.χ ((mode x + 𝔈.EP (bstar x)) (𝔈.eK i).1) (𝔈.eK i).2 := by
  have hsome := Enc.pred_isSome (mlabel x)
  cases hs : Γ.pred (mlabel x) with
  | none =>
    have hG : (LocalGraph.toGraph H).pred ⟨mlabel x, hv⟩ = none := by
      simp [LocalGraph.toGraph, hs]
    have hE : exP (bstar x) = false := by rw [exP_bstar, ← hsome, hs]; rfl
    rw [hG]
    funext i
    simp only [Field.nbr, toCode, sgn, Wword, EP, hE, Bool.false_eq_true, if_false, add_zero, hm]
  | some w =>
    have hw := (H.pred_valid _ w hv hs).1
    have hG : (LocalGraph.toGraph H).pred ⟨mlabel x, hv⟩ = some ⟨w, hw⟩ := by
      simp [LocalGraph.toGraph, hs]
    have hE : exP (bstar x) = true := by rw [exP_bstar, ← hsome, hs]; rfl
    rw [hG]
    funext i
    simp only [Field.nbr, toCode, sgn, Wword, EP, hE, if_true]
    rw [Enc.pred_bits hs, 𝔈.wd_xor, hm]
    rfl

lemma flag_close (f : Branch Γ → Bool) :
    |∑ β, x.w β * (if f β then 1 else 0) - (if f (bstar x) then 1 else 0)| ≤ 1 / 4 := by
  have h := close_avg x.w hx.w_nn hx.w_sum (fun β => if f β then (1 : ℝ) else 0)
    (fun β => by split_ifs <;> norm_num) (bstar x)
  have := bstar_weight hx hσ0 hσ h2
  exact h.trans (by nlinarith)

/-- `lem:lookup`, part 1: a point with `1 − ‖c̄‖²_m ≤ 2σ` decodes to a valid label `v` whose
deterministic lift is within `1/4` of all outputs. -/
theorem decode_close {vs : Γ.Label} (H : Γ.Recip vs) :
    ∃ hv : Γ.Valid (mlabel x),
      Field.CloseLift (𝔈.toCode H) x.out (⟨mlabel x, hv⟩ : (LocalGraph.toGraph H).Lb) := by
  have hv := mlabel_valid hx hσ0 hσ h2
  have hm : 𝔈.wd (Enc.bitsOf (mlabel x)) = mode x := by
    rw [bitsOf_mlabel hx hσ0 hσ h2, ← mode_eq_wd hx hσ0 hσ h2]
  refine ⟨hv, ⟨fun i => ?_, fun i => ?_, fun i => ?_, ?_, ?_⟩⟩
  · have := out_close hx hσ0 hσ h2 i (fun _ _ => 0)
    simp only [add_zero] at this
    show |x.out.cb i - Wword 𝔈.χ (𝔈.wd (Enc.bitsOf (mlabel x))) (𝔈.eK i)| ≤ 1 / 4
    rw [hm]; exact this
  · rw [mlabel_succ_bits x hm H hv]
    exact out_close hx hσ0 hσ h2 i 𝔈.ES
  · rw [mlabel_pred_bits x hm H hv]
    exact out_close hx hσ0 hσ h2 i 𝔈.EP
  · have e : Field.flag ((LocalGraph.toGraph H).succ ⟨mlabel x, hv⟩) =
        if exS (bstar x) then 1 else 0 := by
      rw [exS_bstar, ← Enc.succ_isSome]
      cases hs : Γ.succ (mlabel x) <;> simp [Field.flag, LocalGraph.toGraph, hs]
    rw [e]; exact flag_close hx hσ0 hσ h2 exS
  · have e : Field.flag ((LocalGraph.toGraph H).pred ⟨mlabel x, hv⟩) =
        if exP (bstar x) then 1 else 0 := by
      rw [exP_bstar, ← Enc.pred_isSome]
      cases hs : Γ.pred (mlabel x) <;> simp [Field.flag, LocalGraph.toGraph, hs]
    rw [e]; exact flag_close hx hσ0 hσ h2 exP

/-! ### `lem:lookup` -/

omit hσ0 hσ h2 in
lemma abs_cb (i : Fin 𝔈.m) : |x.out.cb i| ≤ 1 := by
  rw [cb_eq hx]
  unfold Wbar
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hp := agg_prob hx (𝔈.eK i).1
  calc ∑ a, |x.agg (𝔈.eK i).1 a * 𝔈.χ a (𝔈.eK i).2| ≤ ∑ a, x.agg (𝔈.eK i).1 a :=
        sum_le_sum fun a _ => by
          rw [abs_mul, abs_of_nonneg (hp.1 a)]
          exact mul_le_of_le_one_right (hp.1 a) (𝔈.abs_chi _ _)
    _ = 1 := hp.2

end Decode

/-- `lem:lookup` (exact constraints): every point of the lookup polytope satisfies both
guarantees with the decoder `dec`, for every `0 < σ ≤ 1/1000`. -/
theorem lem_lookup {x : 𝔈.Pt} (hx : x.OK) {σ : ℝ} (hσ0 : 0 < σ) (hσ : σ ≤ 1 / 1000)
    {vs : Γ.Label} (H : Γ.Recip vs) :
    Field.LookupGuar (𝔈.toCode H) σ x.out (Field.dec (𝔈.toCode H) x.out) :=
  Field.guar_of hσ0 hσ x.out (abs_cb hx) fun h2 =>
    let ⟨hv, hc⟩ := decode_close hx hσ0.le hσ h2 H
    ⟨_, hc⟩

end Enc

end Lemmata.PolyhedralPPAD.Lookup
