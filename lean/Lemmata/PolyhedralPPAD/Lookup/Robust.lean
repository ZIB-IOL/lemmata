module

public import Lemmata.PolyhedralPPAD.Lookup.Rows
public import Lemmata.PolyhedralPPAD.Coding.Approx

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Reliable lookup with approximate constraints (`lem:lookup`, the tolerance `ω`)

Manuscript: `lem:lookup`, "the following holds for every assignment satisfying all individual
mass bounds in `[0,1]` and all visible bounds in `[-1,1]` exactly, and all other scalar
linear constraints of the lookup polytope up to an additive error `ω`", and its proof.

`Pt.OKr x L ε` lists the constraints of the lookup polytope, with line tables `L`, up to an
error `ε`. Nonnegativity is exact. Where the proof sums an error over branches or entries,
the summed error is bounded by `ε`; `Rows`-level errors `ω` give `ε = D·ω` for a polynomial
`D` (`LookupR.lean`).

The proof follows the manuscript. Instead of repairing the tables, it normalizes the
aggregate site laws (`ph`) and the aggregate line laws (`lh`); they are within `2ε` and `6ε`
of the raw ones. `lem:walsh` and `line_unc`/`line_chain` (`lem:noise` along the axes) give
`u_i ≤ 3σ`; `line_round` shows that the site modes spell a tensor-code word; the rest of the
exact proof (`Decode.lean`) goes through with additive errors, with `τ = 3σ + 6ε` in place
of `3σ`. The modal label and branch are those of `Decode.lean` (`mode`, `mlabel`, `bstar`).

`lem_lookup_robust`: if `(200κ + 200) ε ≤ σ ≤ 1/1000`, every output `o` with `|o.cb i| ≤ 1`
that is within `ε` of the outputs of `x` satisfies both guarantees with the decoder `dec`.
-/

open Finset Function

namespace Lemmata.PolyhedralPPAD.Lookup

open Coding LG
open Lemmata.PolyhedralPPAD (ndot dot)

namespace Enc

variable {Γ : LocalGraph} {𝔈 : Enc Γ}

/-- Line tables. -/
abbrev LTab (𝔈 : Enc Γ) : Type := Branch Γ → Line 𝔈.F 𝔈.κ → 𝔈.RSW → ℝ

/-- The constraints of the lookup polytope up to an additive error `ε`. -/
structure Pt.OKr (x : 𝔈.Pt) (L : 𝔈.LTab) (ε : ℝ) : Prop where
  w_nn : ∀ β, 0 ≤ x.w β
  w_sum : |∑ β, x.w β - 1| ≤ ε
  T_nn : ∀ β i a, 0 ≤ x.T β i a
  T_sum : ∀ β i, |∑ a, x.T β i a - x.w β| ≤ ε
  T_sumB : ∀ i, ∑ β, |∑ a, x.T β i a - x.w β| ≤ ε
  L_nn : ∀ β ℓ f, 0 ≤ L β ℓ f
  L_marg : ∀ ℓ t, ∑ a, |imageProb (fun f => ∑ β, L β ℓ f) (fun f => f.1 t) a -
    x.agg (onLine ℓ t) a| ≤ ε
  info01 : ∀ b, ∑ a, (if a = 0 ∨ a = 1 then 0 else x.agg (𝔈.site b) a) ≤ ε
  pad : ∀ z, (∀ b, 𝔈.info b ≠ z) → ∀ a, a ≠ 0 → x.agg (emb 𝔈.lam 𝔈.κ z) a ≤ ε
  stage : ∀ j a, ∑ β, |x.T β (𝔈.site (Sum.inl j)) a -
    if a = 𝔈.bitF (Enc.stageBit β.1 j) then x.w β else 0| ≤ ε
  addrS : ∀ k a, ∑ β, |x.T β (𝔈.site (Sum.inr ((Γ.rs β.1).a k))) a -
    if a = 𝔈.bitF (β.2.1 k) then x.w β else 0| ≤ ε
  addrP : ∀ k a, ∑ β, |x.T β (𝔈.site (Sum.inr ((Γ.rp β.1).a k))) a -
    if a = 𝔈.bitF (β.2.2 k) then x.w β else 0| ≤ ε
  P_nn : ∀ β π pat, 0 ≤ x.P β π pat
  P_supp : ∀ β π pat, ((Γ.preds β.1).get π).ok pat = false → x.P β π pat ≤ ε
  P_marg : ∀ β π k b, |(∑ pat, if pat k = b then x.P β π pat else 0) -
    x.T β (𝔈.site (Sum.inr (((Γ.preds β.1).get π).p k))) (𝔈.bitF b)| ≤ ε

/-! ### Generic estimates -/

lemma l1_normalize {S : Type} [Fintype S] (v : S → ℝ) (hv : ∀ a, 0 ≤ v a)
    (hs : 0 < ∑ a, v a) : ∑ a, |v a / (∑ a, v a) - v a| = |1 - ∑ a, v a| := by
  set s := ∑ a, v a
  have e : ∀ a, |v a / s - v a| = v a * |1 / s - 1| := fun a => by
    rw [show v a / s - v a = v a * (1 / s - 1) by ring, abs_mul, abs_of_nonneg (hv a)]
  rw [sum_congr rfl fun a _ => e a, ← sum_mul]
  rw [show s * |1 / s - 1| = |s * (1 / s - 1)| by rw [abs_mul, abs_of_pos hs]]
  congr 1; field_simp

lemma unc_close2 {S : Type} [Fintype S] {q q' : S → ℝ} (h0 : ∀ a, 0 ≤ q a)
    (h0' : ∀ a, 0 ≤ q' a) (h1 : ∀ a, q a ≤ 2) (h1' : ∀ a, q' a ≤ 2) :
    |unc q - unc q'| ≤ 4 * ∑ a, |q a - q' a| := by
  unfold unc
  have e : (1 - ∑ a, q a ^ 2) - (1 - ∑ a, q' a ^ 2) = ∑ a, (q' a - q a) * (q' a + q a) := by
    rw [sub_sub_sub_cancel_left, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by ring
  rw [e, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [abs_mul, abs_sub_comm]
  have : |q' a + q a| ≤ 4 := by rw [abs_le]; constructor <;> linarith [h0 a, h0' a, h1 a, h1' a]
  nlinarith [abs_nonneg (q a - q' a)]

lemma abs_le_l1 {S : Type} [Fintype S] (f : S → ℝ) (a : S) : |f a| ≤ ∑ a, |f a| :=
  single_le_sum (f := fun a => |f a|) (fun _ _ => abs_nonneg _) (mem_univ a)

lemma close_avgW {K : Type} [Fintype K] [DecidableEq K] (μ : K → ℝ) (hμ : ∀ k, 0 ≤ μ k)
    (g : K → ℝ) (hg : ∀ k, |g k| ≤ 1) (k0 : K) :
    |∑ k, μ k * g k - g k0| ≤ 2 * (∑ k, μ k - μ k0) + |∑ k, μ k - 1| := by
  have e : ∑ k, μ k * g k - g k0 = ∑ k, μ k * (g k - g k0) + (∑ k, μ k - 1) * g k0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    have hb : ∀ k, |μ k * (g k - g k0)| ≤ if k = k0 then 0 else 2 * μ k := fun k => by
      split_ifs with h
      · subst h; simp
      · rw [abs_mul, abs_of_nonneg (hμ k)]
        have : |g k - g k0| ≤ 2 := (abs_sub _ _).trans (by linarith [hg k, hg k0])
        nlinarith [hμ k]
    refine (sum_le_sum fun k _ => hb k).trans (le_of_eq ?_)
    rw [sum_ite, sum_const_zero, zero_add, ← mul_sum, filter_ne' univ k0,
      sum_erase_eq_sub (mem_univ k0)]
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hg k0)

lemma sum_imageProb {W A : Type} [Fintype W] [Fintype A] [DecidableEq A] (p : W → ℝ)
    (f : W → A) : ∑ a, imageProb p f a = ∑ w, p w := by
  unfold imageProb; rw [sum_comm]; simp

lemma imageProb_div {W A : Type} [Fintype W] [DecidableEq A] (p : W → ℝ) (f : W → A) (c : ℝ)
    (a : A) : imageProb (fun w => p w / c) f a = imageProb p f a / c := by
  unfold imageProb; rw [sum_div]
  exact sum_congr rfl fun w _ => by split_ifs <;> simp

/-! ### Normalized aggregate laws -/

section Norm

variable {x : 𝔈.Pt} {L : 𝔈.LTab} {ε : ℝ} (hx : x.OKr L ε)
include hx

/-- Total mass of an aggregate site law. -/
def sa (x : 𝔈.Pt) (i : Sites 𝔈.F 𝔈.κ) : ℝ := ∑ a, x.agg i a

/-- The normalized aggregate site law. -/
noncomputable def ph (x : 𝔈.Pt) (i : Sites 𝔈.F 𝔈.κ) (a : 𝔈.F) : ℝ := x.agg i a / sa x i

lemma agg_nn (i : Sites 𝔈.F 𝔈.κ) (a : 𝔈.F) : 0 ≤ x.agg i a :=
  sum_nonneg fun β _ => hx.T_nn β i a

lemma sa_close (i : Sites 𝔈.F 𝔈.κ) : |sa x i - 1| ≤ 2 * ε := by
  have e : sa x i - 1 = ∑ β, (∑ a, x.T β i a - x.w β) + (∑ β, x.w β - 1) := by
    unfold sa Pt.agg; rw [sum_comm, sum_sub_distrib]; ring
  rw [e]
  calc _ ≤ |∑ β, (∑ a, x.T β i a - x.w β)| + |∑ β, x.w β - 1| := abs_add_le _ _
    _ ≤ ε + ε := add_le_add ((abs_sum_le_sum_abs _ _).trans (hx.T_sumB i)) hx.w_sum
    _ = 2 * ε := by ring

variable (hε4 : ε ≤ 1 / 8)
include hε4

lemma sa_pos (i : Sites 𝔈.F 𝔈.κ) : 0 < sa x i := by
  have := (abs_le.1 (sa_close hx i)).1; linarith

lemma ph_prob (i : Sites 𝔈.F 𝔈.κ) : IsProb (ph x i) := by
  have hs := sa_pos hx hε4 i
  refine ⟨fun a => div_nonneg (agg_nn hx i a) hs.le, ?_⟩
  unfold ph; rw [← sum_div]; exact div_self hs.ne'

lemma ph_l1 (i : Sites 𝔈.F 𝔈.κ) : ∑ a, |x.agg i a - ph x i a| ≤ 2 * ε := by
  have h := l1_normalize (x.agg i) (agg_nn hx i) (sa_pos hx hε4 i)
  have e : ∀ a, |x.agg i a - ph x i a| = |x.agg i a / sa x i - x.agg i a| := fun a => by
    rw [abs_sub_comm]; rfl
  rw [sum_congr rfl fun a _ => e a]
  unfold sa at *
  rw [h, abs_sub_comm]; exact sa_close hx i

lemma agg_le_two (i : Sites 𝔈.F 𝔈.κ) (a : 𝔈.F) : x.agg i a ≤ 2 := by
  have h1 := single_le_sum (f := x.agg i) (fun a _ => agg_nn hx i a) (mem_univ a)
  have := (abs_le.1 (sa_close hx i)).2
  unfold sa at this; linarith

lemma ph_close (i : Sites 𝔈.F 𝔈.κ) (a : 𝔈.F) : |x.agg i a - ph x i a| ≤ 2 * ε :=
  (abs_le_l1 (fun a => x.agg i a - ph x i a) a).trans (ph_l1 hx hε4 i)

/-- The aggregate line law. -/
def llaw (L : 𝔈.LTab) (ℓ : Line 𝔈.F 𝔈.κ) (f : 𝔈.RSW) : ℝ := ∑ β, L β ℓ f

/-- The normalized aggregate line law. -/
noncomputable def lh (L : 𝔈.LTab) (ℓ : Line 𝔈.F 𝔈.κ) (f : 𝔈.RSW) : ℝ :=
  llaw L ℓ f / ∑ g, llaw L ℓ g

omit hε4 in
lemma llaw_nn (ℓ : Line 𝔈.F 𝔈.κ) (f : 𝔈.RSW) : 0 ≤ llaw L ℓ f :=
  sum_nonneg fun β _ => hx.L_nn β ℓ f

omit hε4 in
lemma llaw_tot (ℓ : Line 𝔈.F 𝔈.κ) (t : 𝔈.F) : |∑ g, llaw L ℓ g - 1| ≤ 3 * ε := by
  have h1 : |∑ g, llaw L ℓ g - sa x (onLine ℓ t)| ≤ ε := by
    rw [← sum_imageProb (llaw L ℓ) (fun f => f.1 t)]
    unfold sa; rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (hx.L_marg ℓ t)
  have h2 := sa_close hx (onLine ℓ t)
  rw [abs_le] at *; constructor <;> linarith

lemma llaw_pos (ℓ : Line 𝔈.F 𝔈.κ) : 0 < ∑ g, llaw L ℓ g := by
  have := (abs_le.1 (llaw_tot hx ℓ 0)).1; linarith

lemma lh_prob (ℓ : Line 𝔈.F 𝔈.κ) : IsProb (lh L ℓ) := by
  have hs := llaw_pos hx hε4 ℓ
  refine ⟨fun f => div_nonneg (llaw_nn hx ℓ f) hs.le, ?_⟩
  unfold lh; rw [← sum_div]; exact div_self hs.ne'

lemma lh_marg (ℓ : Line 𝔈.F 𝔈.κ) (t : 𝔈.F) :
    ∑ a, |imageProb (lh L ℓ) (fun f => f.1 t) a - ph x (onLine ℓ t) a| ≤ 6 * ε := by
  set v := fun a => imageProb (llaw L ℓ) (fun f : 𝔈.RSW => f.1 t) a
  have hv : ∀ a, 0 ≤ v a := fun a => image_nn (llaw_nn hx ℓ) _ a
  have hsv : ∑ a, v a = ∑ g, llaw L ℓ g := sum_imageProb _ _
  have e1 : ∀ a, imageProb (lh L ℓ) (fun f => f.1 t) a = v a / ∑ a, v a := fun a => by
    rw [hsv]; exact imageProb_div _ _ _ a
  have h1 := l1_normalize v hv (by rw [hsv]; exact llaw_pos hx hε4 ℓ)
  rw [hsv] at h1
  have h2 := hx.L_marg ℓ t
  have h3 := ph_l1 hx hε4 (onLine ℓ t)
  have h4 := llaw_tot hx ℓ t
  have hpt : ∀ a, |imageProb (lh L ℓ) (fun f => f.1 t) a - ph x (onLine ℓ t) a| ≤
      |v a / ∑ g, llaw L ℓ g - v a| + |v a - x.agg (onLine ℓ t) a| +
        |x.agg (onLine ℓ t) a - ph x (onLine ℓ t) a| := fun a => by
    rw [e1, hsv]
    calc _ = |(v a / ∑ g, llaw L ℓ g - v a) + (v a - x.agg (onLine ℓ t) a) +
          (x.agg (onLine ℓ t) a - ph x (onLine ℓ t) a)| := by ring_nf
      _ ≤ _ := (abs_add_three _ _ _)
  refine (sum_le_sum fun a _ => hpt a).trans ?_
  rw [sum_add_distrib, sum_add_distrib, h1]
  rw [abs_sub_comm] at h4
  have h2' : ∑ a, |v a - x.agg (onLine ℓ t) a| ≤ ε := h2
  linarith

end Norm

/-! ### Uncertainty and the modal word -/

lemma cb_fun (x : 𝔈.Pt) : x.out.cb = fun i => Wbar 𝔈.χ x.agg (𝔈.eK i) := by
  funext i
  show ∑ β, ∑ a, x.T β (𝔈.eK i).1 a * 𝔈.χ a (𝔈.eK i).2 =
    ∑ a, (∑ β, x.T β (𝔈.eK i).1 a) * 𝔈.χ a (𝔈.eK i).2
  rw [sum_comm]; simp only [sum_mul]

lemma D1_eq : D1 𝔈.F 𝔈.κ = 1 - ((𝔈.κ : ℝ) - 1) / Fintype.card 𝔈.F := rfl

lemma D1_ge : (7 : ℝ) / 8 ≤ D1 𝔈.F 𝔈.κ := Delta1_ge (𝔈 := 𝔈)

lemma D1_le : D1 𝔈.F 𝔈.κ ≤ 1 := by
  rw [D1_eq]
  have hk : (1 : ℝ) ≤ 𝔈.κ := by exact_mod_cast 𝔈.hκ
  have : 0 ≤ ((𝔈.κ : ℝ) - 1) / Fintype.card 𝔈.F := div_nonneg (by linarith) (Nat.cast_nonneg _)
  linarith

section Unc

variable {x : 𝔈.Pt} {L : 𝔈.LTab} {ε σ : ℝ} (hx : x.OKr L ε) (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1 / 1000)
  (hε0 : 0 ≤ ε) (hε : (200 * 𝔈.κ + 200) * ε ≤ σ)
  (h2 : 1 - ndot x.out.cb x.out.cb ≤ 2 * σ + 3 * ε)
include hx hσ0 hσ hε0 hε h2

omit hx h2 in
lemma eps_small : 200 * ε ≤ σ := by
  have : (0 : ℝ) ≤ 200 * 𝔈.κ * ε := by positivity
  linarith

omit hx h2 in
lemma eps_le : ε ≤ 1 / 8 := by
  have := eps_small hσ0 hσ hε0 hε; linarith

omit hσ0 hσ hε0 hε in
lemma ubar_agg (hI : 0 < Fintype.card (Sites 𝔈.F 𝔈.κ)) :
    avg (fun _ => (1 : ℝ) / Fintype.card (Sites 𝔈.F 𝔈.κ)) (fun i => unc (x.agg i)) ≤
      2 * σ + 3 * ε := by
  have hw := walsh_norm 𝔈.χ 𝔈.orth 𝔈.hV hI x.agg
  have e : ndot x.out.cb x.out.cb = mdot (Wbar 𝔈.χ x.agg) (Wbar 𝔈.χ x.agg) := by
    rw [cb_fun]; exact 𝔈.ndot_sgn _ _
  rw [← hw, ← e]; exact h2

lemma ubar_ph : avg (fun _ => (1 : ℝ) / Fintype.card (Sites 𝔈.F 𝔈.κ))
    (fun i => unc (ph x i)) ≤ 2 * σ + 11 * ε := by
  have h4 := eps_le hσ0 hσ hε0 hε
  have hI : 0 < Fintype.card (Sites 𝔈.F 𝔈.κ) := by
    have : Nonempty (Sites 𝔈.F 𝔈.κ) := instNonemptySites _ _
    exact Fintype.card_pos
  have hIr : (0 : ℝ) < Fintype.card (Sites 𝔈.F 𝔈.κ) := by exact_mod_cast hI
  have ha := ubar_agg hx h2 hI
  have hpt : ∀ i, unc (ph x i) ≤ unc (x.agg i) + 8 * ε := fun i => by
    have h := unc_close2 (ph_prob hx h4 i).1 (agg_nn hx i)
      (fun a => ((ph_prob hx h4 i).le_one a).trans (by norm_num)) (agg_le_two hx h4 i)
    have hl : ∑ a, |ph x i a - x.agg i a| ≤ 2 * ε := by
      have := ph_l1 hx h4 i
      simpa only [abs_sub_comm] using this
    have := (abs_le.1 h).2
    linarith
  unfold avg at *
  calc ∑ i, 1 / (Fintype.card (Sites 𝔈.F 𝔈.κ) : ℝ) * unc (ph x i)
      ≤ ∑ i, 1 / (Fintype.card (Sites 𝔈.F 𝔈.κ) : ℝ) * (unc (x.agg i) + 8 * ε) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) (by positivity)
    _ = ∑ i, 1 / (Fintype.card (Sites 𝔈.F 𝔈.κ) : ℝ) * unc (x.agg i) + 8 * ε := by
        simp only [mul_add, sum_add_distrib]; congr 1
        rw [← sum_mul, sum_const, card_univ, nsmul_eq_mul]; field_simp
    _ ≤ _ := by linarith

lemma ph_le_mode (i : Sites 𝔈.F 𝔈.κ) (a : 𝔈.F) : ph x i a ≤ ph x i (mode x i) :=
  div_le_div_of_nonneg_right (mode_max x i a) (sa_pos hx (eps_le hσ0 hσ hε0 hε) i).le

/-- Every normalized site law has uncertainty at most `3σ`. -/
lemma unc_ph_le (i : Sites 𝔈.F 𝔈.κ) : unc (ph x i) ≤ 3 * σ := by
  have h4 := eps_le hσ0 hσ hε0 hε
  have h200 := eps_small hσ0 hσ hε0 hε
  have hD := D1_ge (𝔈 := 𝔈)
  have hD1 := D1_le (𝔈 := 𝔈)
  have hDk : (7 : ℝ) / 8 ≤ D1 𝔈.F 𝔈.κ ^ 𝔈.κ := 𝔈.Delta_ge
  have hDpos : 0 < D1 𝔈.F 𝔈.κ := by linarith
  set a := 1 / D1 𝔈.F 𝔈.κ with ha_def
  have ha1 : 1 ≤ a := by rw [ha_def, le_div_iff₀ hDpos]; linarith
  have ha8 : a ≤ 8 / 7 := by rw [ha_def, div_le_iff₀ hDpos]; linarith
  have hline : ∀ (ℓ : Line 𝔈.F 𝔈.κ) (t : 𝔈.F), unc (ph x (onLine ℓ t)) ≤
      a * avg (fun _ => (1 : ℝ) / Fintype.card 𝔈.F) (fun t' => unc (ph x (onLine ℓ t'))) +
        2 * (1 + a) * (6 * ε) := fun ℓ t =>
    line_unc (fun f : 𝔈.RSW => f.1) (fun f => f.2) 𝔈.hκ hDpos (lh_prob hx h4 ℓ)
      (fun t => ph_prob hx h4 (onLine ℓ t)) (lh_marg hx h4 ℓ) t
  have hc := line_chain (by linarith : (0 : ℝ) ≤ a) 𝔈.κ (fun i => unc (ph x i)) hline i
  have hu : unif 𝔈.F 𝔈.κ = fun _ => 1 / (Fintype.card (Sites 𝔈.F 𝔈.κ) : ℝ) :=
    funext (unif_eq _)
  rw [hu] at hc
  have hub := ubar_ph hx hσ0 hσ hε0 hε h2
  have hak : a ^ 𝔈.κ ≤ 8 / 7 := by
    rw [ha_def, one_div_pow, div_le_iff₀ (by positivity)]; linarith
  have hak0 : 0 ≤ a ^ 𝔈.κ := by positivity
  have hS : ∑ j ∈ range 𝔈.κ, a ^ j ≤ 𝔈.κ * (8 / 7) := by
    have : ∑ j ∈ range 𝔈.κ, a ^ j ≤ (range 𝔈.κ).card • (8 / 7 : ℝ) :=
      sum_le_card_nsmul _ _ _ fun j hj =>
        (pow_le_pow_right₀ ha1 (mem_range.1 hj).le).trans hak
    simpa [card_range, nsmul_eq_mul] using this
  have he0 : 0 ≤ 2 * (1 + a) * (6 * ε) := by positivity
  have t1 : a ^ 𝔈.κ * avg (fun _ => (1 : ℝ) / Fintype.card (Sites 𝔈.F 𝔈.κ))
      (fun i => unc (ph x i)) ≤ 8 / 7 * (2 * σ + 11 * ε) :=
    (mul_le_mul_of_nonneg_left hub hak0).trans
      (mul_le_mul_of_nonneg_right hak (by linarith))
  have t2 : 2 * (1 + a) * (6 * ε) * ∑ j ∈ range 𝔈.κ, a ^ j ≤
      2 * (1 + 8 / 7) * (6 * ε) * (𝔈.κ * (8 / 7)) :=
    (mul_le_mul_of_nonneg_left hS he0).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
  have hk : (0 : ℝ) ≤ 𝔈.κ * ε := by positivity
  nlinarith

lemma mode_TC_r : mode x ∈ TC 𝔈.κ 𝔈.κ := by
  have h4 := eps_le hσ0 hσ hε0 hε
  have h200 := eps_small hσ0 hσ hε0 hε
  have hD := D1_ge (𝔈 := 𝔈)
  have hDpos : 0 < D1 𝔈.F 𝔈.κ := by linarith
  have hsmall : (3 * σ + 2 * (6 * ε)) / D1 𝔈.F 𝔈.κ + 6 * ε + 3 * σ < 1 := by
    have : (3 * σ + 2 * (6 * ε)) / D1 𝔈.F 𝔈.κ ≤ (3 * σ + 2 * (6 * ε)) * (8 / 7) := by
      rw [div_le_iff₀ hDpos]; nlinarith
    linarith
  exact TC_of_lines 𝔈.κ (mode x) fun ℓ =>
    line_round (fun f : 𝔈.RSW => f.1) (fun f => f.2) Subtype.val_injective hDpos
      (lh_prob hx h4 ℓ) (fun t => ph_prob hx h4 (onLine ℓ t)) (lh_marg hx h4 ℓ)
      (fun t => unc_ph_le hx hσ0 hσ hε0 hε h2 (onLine ℓ t)) hsmall
      (fun t a => ph_le_mode hx hσ0 hσ hε0 hε h2 (onLine ℓ t) a)

lemma mode_ge_r (i : Sites 𝔈.F 𝔈.κ) : 1 - 3 * σ - 2 * ε ≤ x.agg i (mode x i) := by
  have h4 := eps_le hσ0 hσ hε0 hε
  have h1 := Coding.mode_ge (ph_prob hx h4 i) (ph_le_mode hx hσ0 hσ hε0 hε h2 i)
  have h3 := unc_ph_le hx hσ0 hσ hε0 hε h2 i
  have h5 := (abs_le.1 (ph_close hx h4 i (mode x i))).1
  linarith

lemma nonmode_le_r (i : Sites 𝔈.F 𝔈.κ) {a : 𝔈.F} (ha : a ≠ mode x i) :
    x.agg i a ≤ 3 * σ + 2 * ε := by
  have h4 := eps_le hσ0 hσ hε0 hε
  have h1 := Coding.mode_ge (ph_prob hx h4 i) (ph_le_mode hx hσ0 hσ hε0 hε h2 i)
  have h3 := unc_ph_le hx hσ0 hσ hε0 hε h2 i
  have h5 := (abs_le.1 (ph_close hx h4 i a)).2
  have h6 := (ph_prob hx h4 i).pair_le ha
  linarith

end Unc

/-! ### The modal label -/

section Label

variable {x : 𝔈.Pt} {L : 𝔈.LTab} {ε σ : ℝ} (hx : x.OKr L ε) (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1 / 1000)
  (hε0 : 0 ≤ ε) (hε : (200 * 𝔈.κ + 200) * ε ≤ σ)
  (h2 : 1 - ndot x.out.cb x.out.cb ≤ 2 * σ + 3 * ε)
include hx hσ0 hσ hε0 hε h2

lemma mode_site_r (b : Bits Γ) : mode x (𝔈.site b) = 𝔈.bitF (mbits x b) := by
  unfold mbits
  have h200 := eps_small hσ0 hσ hε0 hε
  by_contra hne
  by_cases h1 : mode x (𝔈.site b) = 1
  · simp [h1, bitF] at hne
  · have h0 : mode x (𝔈.site b) ≠ 0 := fun h => by simp [h, bitF] at hne
    have hm := mode_ge_r hx hσ0 hσ hε0 hε h2 (𝔈.site b)
    have hs := (single_le_sum (f := fun a => if a = 0 ∨ a = 1 then (0 : ℝ) else
      x.agg (𝔈.site b) a) (fun a _ => by split_ifs; exacts [le_rfl, agg_nn hx _ _])
      (mem_univ (mode x (𝔈.site b)))).trans (hx.info01 b)
    rw [if_neg (by tauto)] at hs
    linarith

lemma mode_pad_r (z : Sites (Fin 𝔈.κ) 𝔈.κ) (hz : ∀ b, 𝔈.info b ≠ z) :
    mode x (emb 𝔈.lam 𝔈.κ z) = 0 := by
  have h200 := eps_small hσ0 hσ hε0 hε
  by_contra h0
  have := hx.pad z hz _ h0
  have := mode_ge_r hx hσ0 hσ hε0 hε h2 (emb 𝔈.lam 𝔈.κ z)
  linarith

lemma mode_eq_wd_r : mode x = 𝔈.wd (mbits x) := by
  refine TC_uniq 𝔈.lam_inj 𝔈.κ (mode_TC_r hx hσ0 hσ hε0 hε h2) (𝔈.wd_mem _) fun z => ?_
  rw [𝔈.wd_emb]
  by_cases hz : ∃ b, 𝔈.info b = z
  · obtain ⟨b, rfl⟩ := hz
    rw [𝔈.arr_at]; exact mode_site_r hx hσ0 hσ hε0 hε h2 b
  · push Not at hz
    rw [𝔈.arr_pad _ _ hz]; exact mode_pad_r hx hσ0 hσ hε0 hε h2 z hz

omit hσ0 hσ hε0 hε h2 in
lemma agg_stage_r (j : Fin (Γ.L - 1)) (b : Bool) :
    |x.agg (𝔈.site (Sum.inl j)) (𝔈.bitF b) -
      ∑ β, x.w β * (if Enc.stageBit β.1 j = b then 1 else 0)| ≤ ε := by
  unfold Pt.agg
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (le_of_eq (sum_congr rfl fun β _ => ?_))
    (hx.stage j (𝔈.bitF b)))
  congr 2
  by_cases h : Enc.stageBit β.1 j = b
  · rw [if_pos h, if_pos (by rw [h]), mul_one]
  · rw [if_neg h, if_neg (fun h' => h (𝔈.bitF_inj h').symm), mul_zero]

lemma stA_true_r {j : Fin (Γ.L - 1)} (h : mbits x (Sum.inl j) = true) :
    1 - (3 * σ + 6 * ε) ≤ stA x j := by
  have hm := mode_ge_r hx hσ0 hσ hε0 hε h2 (𝔈.site (Sum.inl j))
  rw [mode_site_r hx hσ0 hσ hε0 hε h2, h] at hm
  have ha := (abs_le.1 (agg_stage_r hx j true)).2
  have e : stA x j = ∑ β, x.w β * (if Enc.stageBit β.1 j = true then 1 else 0) := rfl
  rw [e]; linarith

lemma stA_false_r {j : Fin (Γ.L - 1)} (h : mbits x (Sum.inl j) = false) :
    stA x j ≤ 3 * σ + 6 * ε := by
  have hm := mode_ge_r hx hσ0 hσ hε0 hε h2 (𝔈.site (Sum.inl j))
  rw [mode_site_r hx hσ0 hσ hε0 hε h2, h] at hm
  have ha := (abs_le.1 (agg_stage_r hx j false)).2
  have hsum : ∑ β, x.w β * (if Enc.stageBit β.1 j = false then 1 else 0) + stA x j =
      ∑ β, x.w β := by
    unfold stA; rw [← sum_add_distrib]
    exact sum_congr rfl fun β _ => by cases h : Enc.stageBit β.1 j <;> simp [h]
  have hw := (abs_le.1 hx.w_sum).2
  linarith

omit hσ0 hσ hε0 hε h2 in
lemma stA_anti_r {j j' : Fin (Γ.L - 1)} (hjj : j.val ≤ j'.val) : stA x j' ≤ stA x j := by
  unfold stA
  refine sum_le_sum fun β _ => mul_le_mul_of_nonneg_left ?_ (hx.w_nn β)
  unfold Enc.stageBit
  by_cases h : j'.val + 1 ≤ β.1.val
  · rw [if_pos (by simpa using h), if_pos (by simp; omega)]
  · rw [if_neg (by simpa using h)]; split_ifs <;> norm_num

lemma mbits_anti_r {j j' : Fin (Γ.L - 1)} (hjj : j.val ≤ j'.val)
    (h : mbits x (Sum.inl j') = true) : mbits x (Sum.inl j) = true := by
  have h200 := eps_small hσ0 hσ hε0 hε
  by_contra hf
  rw [Bool.not_eq_true] at hf
  have a1 := stA_true_r hx hσ0 hσ hε0 hε h2 h
  have a2 := stA_false_r hx hσ0 hσ hε0 hε h2 hf
  have := stA_anti_r hx (x := x) hjj
  linarith

lemma mbits_iff_r (j : Fin (Γ.L - 1)) : mbits x (Sum.inl j) = true ↔ j.val < mstage x := by
  constructor
  · intro h
    unfold mstage
    have hsub : Iic j ⊆ univ.filter fun j => mbits x (Sum.inl j) := fun j' hj' => by
      simp only [mem_filter, mem_univ, true_and]
      exact mbits_anti_r hx hσ0 hσ hε0 hε h2 (by simpa using hj') h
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
      have := mbits_anti_r hx hσ0 hσ hε0 hε h2 hlt hj'
      rw [this] at hf; exact Bool.noConfusion hf
    have := card_le_card hsub
    rw [Fin.card_Iio] at this; omega

lemma mbits_stage_r (j : Fin (Γ.L - 1)) : mbits x (Sum.inl j) = Enc.stageBit (sstar x) j := by
  have h := mbits_iff_r hx hσ0 hσ hε0 hε h2 j
  have e : Enc.stageBit (sstar x) j = decide (j.val < mstage x) := decide_eq_decide.2 Iff.rfl
  rw [e]
  cases hb : mbits x (Sum.inl j)
  · rw [hb] at h
    have : ¬ j.val < mstage x := fun h' => Bool.noConfusion (h.2 h')
    exact (decide_eq_false this).symm
  · rw [hb] at h
    exact (decide_eq_true (h.1 rfl)).symm

lemma stage_weight_r :
    1 - 2 * (3 * σ + 6 * ε) ≤ ∑ β, x.w β * (if β.1 = sstar x then 1 else 0) := by
  have hsv : (sstar x).val = mstage x := rfl
  have hM := mstage_le x
  have hL := Γ.hL
  have hge : 1 - (3 * σ + 6 * ε) ≤
      ∑ β, x.w β * (if mstage x ≤ β.1.val then 1 else 0) := by
    by_cases h0 : mstage x = 0
    · have : ∑ β, x.w β * (if mstage x ≤ β.1.val then 1 else 0) = ∑ β, x.w β :=
        sum_congr rfl fun β _ => by simp [h0]
      rw [this]; have := (abs_le.1 hx.w_sum).1; linarith
    · have hj : mstage x - 1 < Γ.L - 1 := by omega
      have h1 : mbits x (Sum.inl ⟨mstage x - 1, hj⟩) = true :=
        (mbits_iff_r hx hσ0 hσ hε0 hε h2 _).2 (by simp only; omega)
      have := stA_true_r hx hσ0 hσ hε0 hε h2 h1
      unfold stA Enc.stageBit at this
      refine this.trans (le_of_eq (sum_congr rfl fun β _ => ?_))
      by_cases h : mstage x ≤ β.1.val
      · rw [if_pos h, if_pos (by simp only [decide_eq_true_eq]; omega)]
      · rw [if_neg h, if_neg (by simp only [decide_eq_true_eq]; omega)]
  have hle : ∑ β, x.w β * (if mstage x + 1 ≤ β.1.val then 1 else 0) ≤ 3 * σ + 6 * ε := by
    by_cases hN : mstage x = Γ.L - 1
    · have : ∑ β, x.w β * (if mstage x + 1 ≤ β.1.val then 1 else 0) = 0 :=
        sum_eq_zero fun β _ => by rw [if_neg (by have := β.1.isLt; omega), mul_zero]
      rw [this]; positivity
    · have hj : mstage x < Γ.L - 1 := by omega
      have h1 : mbits x (Sum.inl ⟨mstage x, hj⟩) = false := by
        cases h : mbits x (Sum.inl ⟨mstage x, hj⟩)
        · rfl
        · have := (mbits_iff_r hx hσ0 hσ hε0 hε h2 _).1 h; simp at this
      have := stA_false_r hx hσ0 hσ hε0 hε h2 h1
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

lemma addr_dev_r (b : Bits Γ) (wsel : Branch Γ → Prop) [DecidablePred wsel]
    (hT : ∑ β, (if β.1 = sstar x then |x.T β (𝔈.site b) (𝔈.bitF (!mbits x b)) -
      (if wsel β then x.w β else 0)| else 0) ≤ ε) :
    ∑ β, x.w β * (if β.1 = sstar x ∧ wsel β then 1 else 0) ≤ 3 * σ + 6 * ε := by
  have hle : ∑ β, x.w β * (if β.1 = sstar x ∧ wsel β then 1 else 0) ≤
      x.agg (𝔈.site b) (𝔈.bitF (!mbits x b)) + ε := by
    unfold Pt.agg
    refine le_trans ?_ (add_le_add_right hT _)
    rw [← sum_add_distrib]
    refine sum_le_sum fun β _ => ?_
    have hT0 := hx.T_nn β (𝔈.site b) (𝔈.bitF (!mbits x b))
    by_cases hs : β.1 = sstar x
    · rw [if_pos hs]
      by_cases hw : wsel β
      · rw [if_pos ⟨hs, hw⟩, if_pos hw, mul_one]
        have := neg_abs_le (x.T β (𝔈.site b) (𝔈.bitF (!mbits x b)) - x.w β); linarith
      · rw [if_neg (fun h => hw h.2), if_neg hw, mul_zero]
        exact add_nonneg hT0 (abs_nonneg _)
    · rw [if_neg (fun h => hs h.1), if_neg hs, mul_zero, add_zero]; exact hT0
  have := nonmode_le_r hx hσ0 hσ hε0 hε h2 (𝔈.site b) (a := 𝔈.bitF (!mbits x b))
    (by rw [mode_site_r hx hσ0 hσ hε0 hε h2]; exact 𝔈.bitF_not _)
  linarith

lemma bstar_weight_r : 1 - 8 * (3 * σ + 6 * ε) ≤ x.w (bstar x) := by
  set b0 := bstar x with hb0
  have hS : ∀ k : Fin 3, ∑ β, x.w β *
      (if β.1 = b0.1 ∧ β.2.1 k ≠ b0.2.1 k then 1 else 0) ≤ 3 * σ + 6 * ε := fun k => by
    refine addr_dev_r hx hσ0 hσ hε0 hε h2 (Sum.inr ((Γ.rs (sstar x)).a k))
      (fun β => β.2.1 k ≠ b0.2.1 k) (le_trans (sum_le_sum fun β _ => ?_)
        (hx.addrS k (𝔈.bitF (!mbits x (Sum.inr ((Γ.rs (sstar x)).a k))))))
    by_cases hβ : β.1 = sstar x
    · rw [if_pos hβ, hβ]
      refine le_of_eq (congrArg abs (congrArg _ ?_))
      have e : b0.2.1 k = mbits x (Sum.inr ((Γ.rs (sstar x)).a k)) := rfl
      rw [e]
      cases β.2.1 k <;> cases mbits x (Sum.inr ((Γ.rs (sstar x)).a k)) <;> simp [bitF]
    · rw [if_neg hβ]; exact abs_nonneg _
  have hP : ∀ k : Fin 3, ∑ β, x.w β *
      (if β.1 = b0.1 ∧ β.2.2 k ≠ b0.2.2 k then 1 else 0) ≤ 3 * σ + 6 * ε := fun k => by
    refine addr_dev_r hx hσ0 hσ hε0 hε h2 (Sum.inr ((Γ.rp (sstar x)).a k))
      (fun β => β.2.2 k ≠ b0.2.2 k) (le_trans (sum_le_sum fun β _ => ?_)
        (hx.addrP k (𝔈.bitF (!mbits x (Sum.inr ((Γ.rp (sstar x)).a k))))))
    by_cases hβ : β.1 = sstar x
    · rw [if_pos hβ, hβ]
      refine le_of_eq (congrArg abs (congrArg _ ?_))
      have e : b0.2.2 k = mbits x (Sum.inr ((Γ.rp (sstar x)).a k)) := rfl
      rw [e]
      cases β.2.2 k <;> cases mbits x (Sum.inr ((Γ.rp (sstar x)).a k)) <;> simp [bitF]
    · rw [if_neg hβ]; exact abs_nonneg _
  have hW := stage_weight_r hx hσ0 hσ hε0 hε h2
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

end Label

/-! ### Validity and closeness -/

/-- Two outputs are within `ε` of each other in every entry. -/
def OutClose {m : ℕ} (o o' : Field.LkOut m) (ε : ℝ) : Prop :=
  (∀ i, |o.cb i - o'.cb i| ≤ ε) ∧ (∀ i, |o.cp i - o'.cp i| ≤ ε) ∧
    (∀ i, |o.cm i - o'.cm i| ≤ ε) ∧ |o.fp - o'.fp| ≤ ε ∧ |o.fm - o'.fm| ≤ ε

lemma tri8 {ε a b c : ℝ} (h1 : |a - b| ≤ ε) (h2' : |b - c| ≤ 1 / 8) (hε8 : ε ≤ 1 / 8) :
    |a - c| ≤ 1 / 4 := by
  have := abs_sub_le a b c; linarith


section Close

variable {x : 𝔈.Pt} {L : 𝔈.LTab} {ε σ : ℝ} (hx : x.OKr L ε) (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1 / 1000)
  (hε0 : 0 ≤ ε) (hε : (200 * 𝔈.κ + 200) * ε ≤ σ)
  (h2 : 1 - ndot x.out.cb x.out.cb ≤ 2 * σ + 3 * ε)
include hx hσ0 hσ hε0 hε h2

omit hσ0 hσ hε0 hε h2 in
/-- The mass of a table at a bit site off the two bit symbols is controlled by `info01`. -/
lemma T_bits (β : Branch Γ) (b : Bits Γ) :
    ∑ a, x.T β (𝔈.site b) a ≤ x.T β (𝔈.site b) (𝔈.bitF true) +
      x.T β (𝔈.site b) (𝔈.bitF false) + ε := by
  have h01 : (𝔈.bitF true) ≠ 𝔈.bitF false := 𝔈.bitF_not false
  have hpt : ∀ a, x.T β (𝔈.site b) a ≤
      (if a = 𝔈.bitF true then x.T β (𝔈.site b) a else 0) +
      (if a = 𝔈.bitF false then x.T β (𝔈.site b) a else 0) +
      (if a = 0 ∨ a = 1 then 0 else x.agg (𝔈.site b) a) := fun a => by
    by_cases ha1 : a = 𝔈.bitF true
    · have h' : a = 0 ∨ a = 1 := Or.inr ha1
      rw [if_pos ha1, if_neg (by rw [ha1]; exact h01), if_pos h']; simp
    · by_cases ha0 : a = 𝔈.bitF false
      · have h' : a = 0 ∨ a = 1 := Or.inl ha0
        rw [if_neg ha1, if_pos ha0, if_pos h']; simp
      · rw [if_neg ha1, if_neg ha0, if_neg (by rintro (h | h) <;> [exact ha0 h; exact ha1 h])]
        simp only [zero_add]
        exact single_le_sum (f := fun β => x.T β (𝔈.site b) a)
          (fun β _ => hx.T_nn β _ a) (mem_univ β)
  refine (sum_le_sum fun a _ => hpt a).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', if_pos (mem_univ _),
    if_pos (mem_univ _)]
  linarith [hx.info01 b]

lemma mlabel_valid_r : Γ.Valid (mlabel x) := by
  have h200 := eps_small hσ0 hσ hε0 hε
  intro q hq
  obtain ⟨π, hπ⟩ := List.mem_iff_get.1 hq
  set b0 := bstar x
  let π' : Fin (Γ.preds b0.1).length := π
  have hq' : (Γ.preds b0.1).get π' = q := hπ
  set pat0 : Fin 3 → Bool := (mlabel x).2 ∘ q.p
  by_contra hok
  have hok' : q.ok pat0 = false := by simpa using hok
  have hzero : x.P b0 π' pat0 ≤ ε := hx.P_supp b0 π' pat0 (by rw [hq']; exact hok')
  -- total mass of the predicate table
  have htot : x.w b0 - 4 * ε ≤ ∑ pat, x.P b0 π' pat := by
    have m1 := (abs_le.1 (hx.P_marg b0 π' 0 true)).1
    have m0 := (abs_le.1 (hx.P_marg b0 π' 0 false)).1
    have hsplit : ∑ pat, x.P b0 π' pat = (∑ pat, if pat 0 = true then x.P b0 π' pat else 0) +
        ∑ pat, if pat 0 = false then x.P b0 π' pat else 0 := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun pat _ => by cases pat 0 <;> simp
    have hT := T_bits hx b0 (Sum.inr (((Γ.preds b0.1).get π').p 0))
    have hs := (abs_le.1 (hx.T_sum b0 (𝔈.site (Sum.inr (((Γ.preds b0.1).get π').p 0))))).1
    rw [hsplit]; linarith
  -- deviation at each argument
  have hdev : ∀ k : Fin 3, (∑ pat, if pat k ≠ pat0 k then x.P b0 π' pat else 0) ≤
      3 * σ + 3 * ε := by
    intro k
    have e : (∑ pat, if pat k ≠ pat0 k then x.P b0 π' pat else 0) =
        ∑ pat, if pat k = !pat0 k then x.P b0 π' pat else 0 :=
      sum_congr rfl fun pat _ => by cases pat k <;> cases pat0 k <;> simp
    have hm := (abs_le.1 (hx.P_marg b0 π' k (!pat0 k))).2
    rw [hq'] at hm
    have hpk : pat0 k = mbits x (Sum.inr (q.p k)) := rfl
    rw [hpk] at hm e
    have h1 := single_le_sum (f := fun β => x.T β (𝔈.site (Sum.inr (q.p k)))
        (𝔈.bitF (!mbits x (Sum.inr (q.p k))))) (fun β _ => hx.T_nn _ _ _) (mem_univ b0)
    have h3 := nonmode_le_r hx hσ0 hσ hε0 hε h2 (𝔈.site (Sum.inr (q.p k)))
      (a := 𝔈.bitF (!mbits x (Sum.inr (q.p k))))
      (by rw [mode_site_r hx hσ0 hσ hε0 hε h2]; exact 𝔈.bitF_not _)
    have h1' : x.T b0 (𝔈.site (Sum.inr (q.p k))) (𝔈.bitF (!mbits x (Sum.inr (q.p k)))) ≤
        x.agg (𝔈.site (Sum.inr (q.p k))) (𝔈.bitF (!mbits x (Sum.inr (q.p k)))) := h1
    rw [hpk, e]; linarith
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
  rw [sum_add_distrib, sum_comm, sum_ite_eq' univ pat0, if_pos (mem_univ _)] at hsum
  have := sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin 3))) => hdev k
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at this
  have hw := bstar_weight_r hx hσ0 hσ hε0 hε h2
  linarith

lemma T_bstar_r (i : Sites 𝔈.F 𝔈.κ) :
    1 - 9 * (3 * σ + 6 * ε) ≤ x.T (bstar x) i (mode x i) := by
  have hw := bstar_weight_r hx hσ0 hσ hε0 hε h2
  have hsum := (abs_le.1 (hx.T_sum (bstar x) i)).1
  have hrest : ∑ a ∈ univ.erase (mode x i), x.T (bstar x) i a ≤ 3 * σ + 4 * ε := by
    have h1 : ∑ a ∈ univ.erase (mode x i), x.T (bstar x) i a ≤
        ∑ a ∈ univ.erase (mode x i), x.agg i a :=
      sum_le_sum fun a _ => single_le_sum (f := fun β => x.T β i a)
        (fun β _ => hx.T_nn β i a) (mem_univ _)
    have h2' : ∑ a ∈ univ.erase (mode x i), x.agg i a = sa x i - x.agg i (mode x i) := by
      rw [sum_erase_eq_sub (mem_univ _)]; rfl
    have h3 := (abs_le.1 (sa_close hx i)).2
    linarith [mode_ge_r hx hσ0 hσ hε0 hε h2 i]
  rw [← add_sum_erase _ _ (mem_univ (mode x i))] at hsum
  linarith

omit hσ0 hσ hε0 hε h2 in
lemma pair_sum_r (i : Sites 𝔈.F 𝔈.κ) : ∑ q : Branch Γ × 𝔈.F, x.T q.1 i q.2 = sa x i := by
  rw [Fintype.sum_prod_type]; unfold sa Pt.agg; rw [sum_comm]

lemma out_close_r (i : Fin 𝔈.m) (E : Branch Γ → Sites 𝔈.F 𝔈.κ → 𝔈.F) :
    |∑ β, ∑ a, x.T β (𝔈.eK i).1 a * 𝔈.χ (a + E β (𝔈.eK i).1) (𝔈.eK i).2 -
      𝔈.χ (mode x (𝔈.eK i).1 + E (bstar x) (𝔈.eK i).1) (𝔈.eK i).2| ≤ 1 / 8 := by
  set j := (𝔈.eK i).1
  have h200 := eps_small hσ0 hσ hε0 hε
  have h := close_avgW (K := Branch Γ × 𝔈.F) (fun q => x.T q.1 j q.2)
    (fun q => hx.T_nn _ _ _) (fun q => 𝔈.χ (q.2 + E q.1 j) (𝔈.eK i).2)
    (fun q => 𝔈.abs_chi _ _) (bstar x, mode x j)
  rw [pair_sum_r hx] at h
  rw [← Fintype.sum_prod_type']
  have h1 := T_bstar_r hx hσ0 hσ hε0 hε h2 j
  have h3 := sa_close hx j
  have h4 := (abs_le.1 h3).2
  refine h.trans ?_
  simp only at h1 ⊢
  linarith

lemma flag_close_r (f : Branch Γ → Bool) :
    |∑ β, x.w β * (if f β then 1 else 0) - (if f (bstar x) then 1 else 0)| ≤ 1 / 8 := by
  have h200 := eps_small hσ0 hσ hε0 hε
  have h := close_avgW x.w hx.w_nn (fun β => if f β then (1 : ℝ) else 0)
    (fun β => by split_ifs <;> norm_num) (bstar x)
  have := bstar_weight_r hx hσ0 hσ hε0 hε h2
  have h3 := (abs_le.1 hx.w_sum).2
  refine h.trans ?_
  have := hx.w_sum
  linarith

/-- `lem:lookup`, part 1, with approximate constraints. -/
theorem decode_close_r {vs : Γ.Label} (H : Γ.Recip vs) {o : Field.LkOut 𝔈.m}
    (ho : OutClose o x.out ε) :
    ∃ hv : Γ.Valid (mlabel x),
      Field.CloseLift (𝔈.toCode H) o (⟨mlabel x, hv⟩ : (LocalGraph.toGraph H).Lb) := by
  have h8 := eps_le hσ0 hσ hε0 hε
  have hv := mlabel_valid_r hx hσ0 hσ hε0 hε h2
  have hm : 𝔈.wd (Enc.bitsOf (mlabel x)) = mode x := by
    have : Enc.bitsOf (mlabel x) = mbits x := by
      funext b
      rcases b with j | p
      · exact (mbits_stage_r hx hσ0 hσ hε0 hε h2 j).symm
      · rfl
    rw [this, ← mode_eq_wd_r hx hσ0 hσ hε0 hε h2]
  obtain ⟨hcb, hcp, hcm, hfp, hfm⟩ := ho
  refine ⟨hv, ⟨fun i => ?_, fun i => ?_, fun i => ?_, ?_, ?_⟩⟩
  · have := out_close_r hx hσ0 hσ hε0 hε h2 i (fun _ _ => 0)
    simp only [add_zero] at this
    refine tri8 (hcb i) ?_ h8
    show |x.out.cb i - Wword 𝔈.χ (𝔈.wd (Enc.bitsOf (mlabel x))) (𝔈.eK i)| ≤ 1 / 8
    rw [hm]; exact this
  · rw [mlabel_succ_bits x hm H hv]
    exact tri8 (hcp i) (out_close_r hx hσ0 hσ hε0 hε h2 i 𝔈.ES) h8
  · rw [mlabel_pred_bits x hm H hv]
    exact tri8 (hcm i) (out_close_r hx hσ0 hσ hε0 hε h2 i 𝔈.EP) h8
  · have e : Field.flag ((LocalGraph.toGraph H).succ ⟨mlabel x, hv⟩) =
        if exS (bstar x) then 1 else 0 := by
      rw [exS_bstar, ← Enc.succ_isSome]
      cases hs : Γ.succ (mlabel x) <;> simp [Field.flag, LocalGraph.toGraph, hs]
    rw [e]; exact tri8 hfp (flag_close_r hx hσ0 hσ hε0 hε h2 exS) h8
  · have e : Field.flag ((LocalGraph.toGraph H).pred ⟨mlabel x, hv⟩) =
        if exP (bstar x) then 1 else 0 := by
      rw [exP_bstar, ← Enc.pred_isSome]
      cases hs : Γ.pred (mlabel x) <;> simp [Field.flag, LocalGraph.toGraph, hs]
    rw [e]; exact tri8 hfm (flag_close_r hx hσ0 hσ hε0 hε h2 exP) h8

end Close

/-! ### `lem:lookup` with the tolerance -/

lemma ndot_close {m : ℕ} {u v : Fin m → ℝ} {ε : ℝ} (hε0 : 0 ≤ ε) (hu : ∀ i, |u i| ≤ 1) (hv : ∀ i, |v i| ≤ 2)
    (huv : ∀ i, |u i - v i| ≤ ε) : ndot u u - ndot v v ≤ 3 * ε := by
  unfold ndot dot
  rw [← sub_div, ← sum_sub_distrib]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simpa using hε0
  · have hmr : (0 : ℝ) < Fintype.card (Fin m) := by simp [hm]
    rw [div_le_iff₀ hmr]
    have : ∑ i, (u i * u i - v i * v i) ≤ ∑ _i : Fin m, 3 * ε := sum_le_sum fun i _ => by
      have e : u i * u i - v i * v i = (u i - v i) * (u i + v i) := by ring
      rw [e]
      have h1 : |u i + v i| ≤ 3 := (abs_add_le _ _).trans (by linarith [hu i, hv i])
      calc (u i - v i) * (u i + v i) ≤ |(u i - v i) * (u i + v i)| := le_abs_self _
        _ = |u i - v i| * |u i + v i| := abs_mul _ _
        _ ≤ ε * 3 := mul_le_mul (huv i) h1 (abs_nonneg _) ((abs_nonneg _).trans (huv i))
        _ = 3 * ε := by ring
    rw [sum_const, card_univ, nsmul_eq_mul] at this
    linarith

lemma abs_out_cb {x : 𝔈.Pt} {L : 𝔈.LTab} {ε : ℝ} (hx : x.OKr L ε) (hε4 : ε ≤ 1 / 8)
    (i : Fin 𝔈.m) : |x.out.cb i| ≤ 2 := by
  rw [cb_fun]
  unfold Wbar
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a, |x.agg (𝔈.eK i).1 a * 𝔈.χ a (𝔈.eK i).2| ≤ ∑ a, x.agg (𝔈.eK i).1 a :=
        sum_le_sum fun a _ => by
          rw [abs_mul, abs_of_nonneg (agg_nn hx _ a)]
          exact mul_le_of_le_one_right (agg_nn hx _ a) (𝔈.abs_chi _ _)
    _ ≤ 2 := by have := (abs_le.1 (sa_close hx (𝔈.eK i).1)).2; unfold sa at this; linarith

/-- **`lem:lookup` with tolerance.** If the constraints hold up to `ε` with
`(200κ + 200) ε ≤ σ ≤ 1/1000`, every output `o` with `|o.cb| ≤ 1` within `ε` of the outputs of
the point satisfies both guarantees with the decoder `dec`. -/
theorem lem_lookup_robust {x : 𝔈.Pt} {L : 𝔈.LTab} {ε σ : ℝ} (hx : x.OKr L ε) (hσ0 : 0 < σ)
    (hσ : σ ≤ 1 / 1000) (hε0 : 0 ≤ ε) (hε : (200 * 𝔈.κ + 200) * ε ≤ σ)
    {o : Field.LkOut 𝔈.m} (hb : ∀ i, |o.cb i| ≤ 1) (ho : OutClose o x.out ε)
    {vs : Γ.Label} (H : Γ.Recip vs) :
    Field.LookupGuar (𝔈.toCode H) σ o (Field.dec (𝔈.toCode H) o) := by
  refine Field.guar_of hσ0 hσ o hb fun h2o => ?_
  have h8 := eps_le hσ0.le hσ hε0 hε
  have h2 : 1 - ndot x.out.cb x.out.cb ≤ 2 * σ + 3 * ε := by
    have := ndot_close hε0 hb (abs_out_cb hx h8) ho.1; linarith
  obtain ⟨hv, hc⟩ := decode_close_r hx hσ0.le hσ hε0 hε h2 H ho
  exact ⟨_, hc⟩

end Enc

end Lemmata.PolyhedralPPAD.Lookup
