module

public import Lemmata.SparseEquilibria.RatProj
public import Lemmata.SparseEquilibria.FinCCE
public import Lemmata.SparseEquilibria.LiftSize

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The rational game of `thm:finite`

The two lifts have rational rows, and the visible and slack letters preserve rational
coordinates. Homogenizing the equality slice therefore gives a rational projector on
strings. The remaining payoff parameters use only rational arithmetic and finite minima.

We number strings by `Fin N` and transport the CCE and rank hypotheses back to strings.
The decoder uses just the column marginal in the new numbering.
-/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD Lemmata.PolyhedralPPAD.Exact
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax

variable {A : FullInstance} {H lam : ℕ}

lemma ratS_abs {x : ℝ} (hx : x ∈ ratS) : |x| ∈ ratS := by
  rcases le_total 0 x with h | h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_nonpos h]; exact neg_mem hx

lemma ratS_min {x y : ℝ} (hx : x ∈ ratS) (hy : y ∈ ratS) : min x y ∈ ratS := by
  rcases le_total x y with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

/-! ### Both systems of lifted rows -/

lemma fullR_α_rat (A : FullInstance) (j : Fin (fullRows A).length) (i : Fin A.n) :
    (fullR A).α j i ∈ ratS := by
  change ((fullRows A).get j).α i ∈ ratS
  rcases (fullRows_entries A _ (List.get_mem _ j)).1 i with h | h | h <;> rw [h] <;> simp

lemma fullR_β_rat (A : FullInstance) (j : Fin (fullRows A).length) :
    (fullR A).β j ∈ ratS := by
  change ((fullRows A).get j).β ∈ ratS
  rcases (fullRows_entries A _ (List.get_mem _ j)).2 with h | h | h | h <;> rw [h]
  · exact zero_mem _
  · exact one_mem _
  · exact add_mem (one_mem _) (ratCast_mem_ratS _)
  · exact sub_mem (ratCast_mem_ratS _) (one_mem _)

lemma fullLift_rat {M : (Fin A.n → ℝ) →ₗ[ℝ] (Fin A.n → ℝ)}
    (hM : ∀ i j, LinearMap.toMatrix' M i j = 0 ∨ LinearMap.toMatrix' M i j = 1) :
    ∀ r ∈ liftRows (fullR A) M (devLines H), r.IsRat := by
  have hm : ∀ i j, ∃ q : ℚ, (q : ℝ) = LinearMap.toMatrix' M i j := by
    intro i j
    apply mem_ratS.mp
    rcases hM i j with h | h <;> rw [h] <;> simp
  intro r hr
  obtain ⟨hb, ht⟩ := liftRows_coef (devLines H) (fullR A) M r hr
  refine ⟨fun t h => mem_ratS.mpr ?_, mem_ratS.mpr (fixedCoef_rat _ _ hb)⟩
  rcases ht t h with hf | hi
  · exact fixedCoef_rat _ _ hf
  · exact inputCoef_rat (fullR A) M (fun j i => mem_ratS.mp (fullR_α_rat A j i))
      (fun j => mem_ratS.mp (fullR_β_rat A j)) hm _ hi

lemma SRow.IsRat.mapV {V W : Type*} {r : SRow V} (hr : r.IsRat) (f : V → W) :
    (r.mapV f).IsRat := by
  refine ⟨fun t ht => ?_, hr.2⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
  exact hr.1 a ha

/-- All coefficients and right sides of the product system are rational. -/
theorem finRows_rat (A : FullInstance) (H : ℕ) : ∀ r ∈ finRows A H, r.IsRat := by
  intro r hr
  unfold finRows at hr
  obtain ⟨⟨r₁, hr₁, rfl⟩ | ⟨r₂, hr₂, rfl⟩, -⟩ := mem_prodRows.mp hr
  · exact (fullLift_rat (A := A) (H := H) (toMatrix_id_entries A) r₁ hr₁).mapV Sum.inl
  · exact (fullLift_rat (A := A) (H := H) (toMatrix_jmap_entries A.M) r₂ hr₂).mapV Sum.inr

/-! ### Rationality of the affine letter map -/

lemma Lines.cap_rat {f : ℝ → ℝ} {l r ε : ℝ} (F : Lines f l r ε) (hl : l ∈ ratS)
    (hr : r ∈ ratS) : F.cap ∈ ratS := by
  have hlo := mem_ratS.mpr (F.lo_rat (mem_ratS.mp hl) (mem_ratS.mp hr))
  exact add_mem (add_mem (ratS_abs hlo) (mul_mem (ratS_abs (ratCast_mem_ratS _))
    (add_mem (ratS_abs hl) (ratS_abs hr)))) (ratS_abs (ratCast_mem_ratS _))

lemma dLow_rat (H : ℕ) : dLow H ∈ ratS := mem_ratS.mpr (rat_pow_half _)

lemma finK_rat (A : FullInstance) (H : ℕ) : finK A H ∈ ratS := by
  have hζ := ratS.div_mem (ratCast_mem_ratS A.ζ) (ofNat_mem ratS 4)
  have h4 := ofNat_mem ratS 4
  have h12 := ofNat_mem ratS 12
  exact add_mem (add_mem (add_mem (add_mem (ofNat_mem ratS 7) (ratS.div_mem (ofNat_mem ratS 7) hζ))
    (add_mem ((devLines H).plus.cap_rat (neg_mem h4) h4)
      ((devLines H).minus.cap_rat (neg_mem h4) h4)))
    ((devLines H).quad.cap_rat (neg_mem h12) h12))
    ((devLines H).rest.cap_rat (dLow_rat H) (add_mem (natCast_mem_ratS _) (one_mem _)))

lemma rowWeight_rat {V : Type*} {rs : List (SRow V)} (hrs : ∀ r ∈ rs, r.IsRat)
    {K : ℝ} (hK : K ∈ ratS) : rowWeight rs K ∈ ratS := by
  apply list_sum_mem
  intro x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  refine add_mem (ratS_abs (hrs r hr).2) (mul_mem hK (list_sum_mem ?_))
  intro y hy
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
  exact ratS_abs ((hrs r hr).1 t ht)

lemma finγ_rat (A : FullInstance) (H : ℕ) : finγ A H ∈ ratS :=
  ratS.div_mem (one_mem _) (mul_mem (ofNat_mem ratS 4)
    (add_mem (ratS_abs (rowWeight_rat (finRows_rat A H) (finK_rat A H))) (one_mem _)))

lemma capB_rat (H : ℕ) : capB H ∈ ratS := natCast_mem_ratS _

lemma mBar_rat (A : FullInstance) (H : ℕ) : mBar A H ∈ ratS :=
  mul_mem (natCast_mem_ratS _) (natCast_mem_ratS _)

lemma finScale_rat (A : FullInstance) (H : ℕ) : finScale A H ∈ ratS :=
  ratS.div_mem (one_mem _) (mul_mem (mul_mem (ofNat_mem ratS 16) (capB_rat H)) (mBar_rat A H))

lemma ULin_rat {n m : ℕ} {x : LVar n H m → ℝ} (hx : IsRatV x) (ι : Addr n H) (φ : Table H) :
    ULin ι φ x ∈ ratS := by
  rw [ULin_apply]
  unfold Lift.U
  refine add_mem (sum_mem fun k _ => sum_mem fun s _ => ?_) (sum_mem fun _ _ => hx _)
  split_ifs
  · have hc : cS ∈ ratS := ratS.div_mem (one_mem _) (ofNat_mem ratS 256)
    exact sub_mem (add_mem (hx _) (hx _)) (mul_mem (mul_mem (ofNat_mem ratS 2) hc) (hx _))
  · exact zero_mem _

lemma finVis_rat {z : FVar A H ⊕ FVar A H → ℝ} (hz : IsRatV z) (a : FinVis A H) :
    finVisL A H a z + finVisC A H a ∈ ratS := by
  rcases a with ⟨b, _ | _, ι, φ⟩
  · rw [finVis_law]
    exact mul_mem (mul_mem (finScale_rat A H) (natCast_mem_ratS _)) (hz _)
  · rw [finVis_U]
    have hx : IsRatV (z ∘ finSide b) := fun i => hz _
    exact mul_mem (finScale_rat A H) (sub_mem (capB_rat H) (ULin_rat hx ι φ))

/-- The visible letters, scaled slacks and residual mass are all rational. -/
theorem finLetter_rat (A : FullInstance) (H : ℕ) (z : FVar A H ⊕ FVar A H → ℝ)
    (hz : IsRatV z) : IsRatV ((finLetter A H).p z) := by
  have hs : ∀ j : Ineq (finRows A H), finγ A H * slackOf (finRows A H) j z ∈ ratS := by
    intro j
    have hr := finRows_rat A H _ (List.get_mem _ j.1)
    rw [slackOf, tval_eq_dot]
    exact mul_mem (finγ_rat A H) (sub_mem hr.2 ((coefV_rat hr.1).dot hz))
  rintro (a | j | u)
  · exact finVis_rat (A := A) hz a
  · rw [finLetter, mkLetter_slack]; exact hs j
  · rw [finLetter, mkLetter_last]
    exact sub_mem (sub_mem (one_mem _) (sum_mem fun a _ => finVis_rat (A := A) hz a))
      (sum_mem fun j _ => hs j)

/-- The strict point witnesses nonemptiness of the affine slice. -/
theorem finSlice_rat (hn : 0 < A.n) : RatPres (finLetter A H).sliceE :=
  ratPres_sliceE _ (finRows_rat A H) (finLetter_rat A H) (satAll_eqSet (finStrict_mem hn))

theorem finLegal_rat (hn : 0 < A.n) : RatPres (finLegal A H lam) :=
  ratPres_tensPow (finSlice_rat hn) lam

/-- The forcing projector on strings has rational entries. -/
theorem finΨ_rat (hn : 0 < A.n) (i j : FStr A H lam) : finΨ A H lam i j ∈ ratS :=
  projΨ_rat (finLegal_rat hn) i j

/-! ### The strictness parameters, forcing scale and payoffs -/

lemma fullR_mass_rat (A : FullInstance) : (fullR A).mass ∈ ratS :=
  add_mem (sum_mem fun j _ => sum_mem fun i _ => ratS_abs (fullR_α_rat A j i))
    (sum_mem fun j _ => ratS_abs (fullR_β_rat A j))

lemma fullR_eps_rat (A : FullInstance) : (fullR A).eps ∈ ratS :=
  ratS.div_mem (one_mem _) (mul_mem (ofNat_mem ratS 2) (add_mem (fullR_mass_rat A) (one_mem _)))

lemma finδ_rat (A : FullInstance) (H : ℕ) : finδ A H ∈ ratS :=
  mul_mem (pow_mem (ratS.div_mem (one_mem _) (ofNat_mem ratS 4)) H)
    (ratS_min (ratS_min (ratS.div_mem (ratCast_mem_ratS A.ζ) (ofNat_mem ratS 4))
      (fullR_eps_rat A)) (dLow_rat H))

lemma βStar_rat (A : FullInstance) (H : ℕ) : βStar A H ∈ ratS :=
  ratS_min (ratS_min (mul_mem (finScale_rat A H) (ratS_min (finδ_rat A H) (one_mem _)))
    (mul_mem (finγ_rat A H) (finδ_rat A H))) (ratS.div_mem (ofNat_mem ratS 3) (ofNat_mem ratS 8))

lemma finDbar_rat (A : FullInstance) (H : ℕ) : finDbar A H ∈ ratS :=
  mul_mem (mBar_rat A H) (pow_mem (mul_mem (ofNat_mem ratS 16) (capB_rat H)) 2)

lemma finE0_rat : finE0 ∈ ratS := ratS.div_mem (one_mem _) (ofNat_mem ratS 16)

lemma finNu_rat (A : FullInstance) (H : ℕ) : finNu A H ∈ ratS :=
  ratS.div_mem (one_mem _) (mul_mem (ofNat_mem ratS 100) (finDbar_rat A H))

lemma finEps_rat (A : FullInstance) (H lam : ℕ) : finEps A H lam ∈ ratS :=
  ratS.div_mem (mul_mem (finNu_rat A H) (pow_mem (pow_mem (βStar_rat A H) lam) 2))
    (mul_mem (ofNat_mem ratS 8) (add_mem (finDbar_rat A H) finE0_rat))

lemma finH_rat (A : FullInstance) (H lam : ℕ) : finH A H lam ∈ ratS :=
  ratS.div_mem (mul_mem (mul_mem (ofNat_mem ratS 2) (finEps_rat A H lam))
    (add_mem (finDbar_rat A H) finE0_rat)) (pow_mem (βStar_rat A H) lam)

lemma emp_rat {Λ : Type*} (s : Str Λ lam) : IsRatV (emp s) :=
  fun _ => ratS.div_mem (natCast_mem_ratS _) (natCast_mem_ratS _)

lemma pairD1_rat {v w : FinAlph A H → ℝ} (hv : IsRatV v) (hw : IsRatV w) :
    pairD1 v w ∈ ratS :=
  sum_mem fun _ _ => sum_mem fun _ _ => mul_mem (hv _) (hw _)

lemma pairD2_rat {v w : FinAlph A H → ℝ} (hv : IsRatV v) (hw : IsRatV w) :
    pairD2 v w ∈ ratS :=
  sum_mem fun _ _ => sum_mem fun _ _ => mul_mem (hv _) (hw _)

lemma finG1_rat (i j : FStr A H lam) : finG1 i j ∈ ratS :=
  mul_mem (finDbar_rat A H) (pairD1_rat (emp_rat i) (emp_rat j))

lemma finG2_rat (i j : FStr A H lam) : finG2 i j ∈ ratS :=
  mul_mem (finDbar_rat A H) (pairD2_rat (emp_rat i) (emp_rat j))

lemma finGA_rat (hn : 0 < A.n) (i j : FStr A H lam) : finGA A H lam i j ∈ ratS :=
  sub_mem (finΨ_rat hn i j) (mul_mem (finEps_rat A H lam) (finG1_rat i j))

lemma finGB_rat (hn : 0 < A.n) (i j : FStr A H lam) : finGB A H lam i j ∈ ratS :=
  sub_mem (neg_mem (finΨ_rat hn i j)) (mul_mem (finEps_rat A H lam) (finG2_rat i j))

/-- The rescaled row payoff is rational. -/
theorem finA01_rat (hn : 0 < A.n) (i j : FStr A H lam) : finA01 A H lam i j ∈ ratS :=
  ratS.div_mem (add_mem (finGA_rat hn i j) (ofNat_mem ratS 2)) (ofNat_mem ratS 4)

/-- The rescaled column payoff is rational. -/
theorem finB01_rat (hn : 0 < A.n) (i j : FStr A H lam) : finB01 A H lam i j ∈ ratS :=
  ratS.div_mem (add_mem (finGB_rat hn i j) (ofNat_mem ratS 2)) (ofNat_mem ratS 4)

/-! ### Numbering the actions and counting them -/

variable (A H lam) in
/-- The number of actions of each player. -/
def finN : ℕ := Fintype.card (FStr A H lam)

lemma finN_pos (A : FullInstance) (H lam : ℕ) : 0 < finN A H lam := by
  have : Nonempty (FStr A H lam) := ⟨fun _ => .inr (.inr ())⟩
  exact Fintype.card_pos

lemma finN_eq (A : FullInstance) (H lam : ℕ) :
    finN A H lam = Fintype.card (FinAlph A H) ^ lam := by
  simp only [finN, FStr, Str, Fintype.card_fun, Fintype.card_fin]

lemma finRows_length (A : FullInstance) (H : ℕ) :
    (finRows A H).length ≤ 46 * sizeG (devLines H) A.n H (fullRows A).length := by
  have h₁ := liftRows_length (devLines H) (fullR A) LinearMap.id
  have h₂ := liftRows_length (devLines H) (fullR A) (jmap A.M)
  unfold finRows prodRows
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_append, List.length_map, List.length_map]
  omega

/-- Four visible blocks, at most one slack per row, and one residual letter. -/
theorem card_finAlph (A : FullInstance) (H : ℕ) :
    Fintype.card (FinAlph A H) ≤ 50 * sizeG (devLines H) A.n H (fullRows A).length + 1 := by
  have hvis : Fintype.card (Addr A.n H) * Fintype.card (Table H) ≤
      sizeG (devLines H) A.n H (fullRows A).length :=
    card_addr_mul_le (devLines H) (T_le (devLines H))
  have hs : Fintype.card (Ineq (finRows A H)) ≤ (finRows A H).length := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_fin]
  have hr := finRows_length A H
  simp only [FinAlph, Alph, FinVis, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_unit]
  omega

/-- An explicit polynomial bound on the action count for fixed `H` and `λ`. -/
theorem finN_le (A : FullInstance) (H lam : ℕ) :
    finN A H lam ≤ (50 * sizeG (devLines H) A.n H (2 * A.n + 2 * A.sets.length) + 1) ^ lam := by
  rw [finN_eq, ← fullR_m A]
  exact Nat.pow_le_pow_left (card_finAlph A H) lam

variable (A H lam) in
def finIndex : FStr A H lam ≃ Fin (finN A H lam) := Fintype.equivFin _

/-! ### Rational tables and the error in the rescaled units -/

section Tables
variable {ι : Type*} {n : ℕ} (e : ι ≃ Fin n) {P : ι → ι → ℝ} (hP : ∀ i j, P i j ∈ ratS)

/-- Number a rational-valued real payoff table and select its entries in `ℚ`. -/
def ratPay : SparseVI.Pay n :=
  Matrix.of fun i j => (mem_ratS.mp (hP (e.symm i) (e.symm j))).choose

lemma ratPay_cast (i j : Fin n) :
    (ratPay e hP i j : ℝ) = P (e.symm i) (e.symm j) :=
  (mem_ratS.mp (hP _ _)).choose_spec

lemma ratPay_mem (h : ∀ i j, 0 ≤ P i j ∧ P i j ≤ 1) (i j : Fin n) :
    ratPay e hP i j ∈ Set.Icc (0 : ℚ) 1 := by
  have h' := h (e.symm i) (e.symm j)
  rw [← ratPay_cast e hP] at h'
  rw [Set.mem_Icc]
  exact_mod_cast h'

end Tables

variable (H lam) in
/-- The rational row table on numbered strings. -/
def finQA (hn : 0 < A.n) : SparseVI.Pay (finN A H lam) :=
  ratPay (finIndex A H lam) (finA01_rat hn)

variable (H lam) in
/-- The rational column table on numbered strings. -/
def finQB (hn : 0 < A.n) : SparseVI.Pay (finN A H lam) :=
  ratPay (finIndex A H lam) (finB01_rat hn)

theorem fin_admissible (hn : 0 < A.n) (hl : 0 < lam) :
    SparseVI.admissible (finQA H lam hn) (finQB H lam hn) :=
  ⟨finN_pos A H lam, ratPay_mem _ _ (finA01_mem hn hl), ratPay_mem _ _ (finB01_mem hn hl)⟩

variable (H lam) in
/-- The game's dense row-major encoding in the membership format. -/
def finGame (hn : 0 < A.n) : SparseVI.Game :=
  (finN A H lam, PaperMembership.tableQ (finQA H lam hn), PaperMembership.tableQ (finQB H lam hn))

theorem finGame_ok (hn : 0 < A.n) (hl : 0 < lam) :
    SparseVI.GameOK (finGame H lam hn) (finQA H lam hn) (finQB H lam hn) :=
  ⟨rfl, PaperMembership.tableQ_ok _, PaperMembership.tableQ_ok _, fin_admissible hn hl⟩

variable (A H lam) in
/-- The per-player tolerance `ε e₀ / 4`, in rational units. -/
def finTol : ℚ :=
  (mem_ratS.mp (ratS.div_mem (mul_mem (finEps_rat A H lam) finE0_rat) (ofNat_mem ratS 4))).choose

lemma finTol_cast (A : FullInstance) (H lam : ℕ) :
    (finTol A H lam : ℝ) = finEps A H lam * finE0 / 4 :=
  (mem_ratS.mp (ratS.div_mem (mul_mem (finEps_rat A H lam) finE0_rat) (ofNat_mem ratS 4))).choose_spec

lemma finTol_pos (hn : 0 < A.n) : 0 < finTol A H lam := by
  rw [← Rat.cast_pos (K := ℝ), finTol_cast]
  have := finEps_pos (H := H) (lam := lam) hn
  unfold finE0
  positivity

/-! ### Transport of CCE, rank and the decoder -/

section Reindex
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {P Q μ : ι → ι → ℝ} {ε δ : ℝ}

lemma RegLE.mono (h : RegLE P Q μ ε) (hεδ : ε ≤ δ) : RegLE P Q μ δ :=
  ⟨h.1, fun i => (h.2.1 i).trans hεδ, fun j => (h.2.2 j).trans hεδ⟩

lemma colM_reindex (e : κ ≃ ι) (μ : ι → ι → ℝ) :
    colM (fun i j => μ (e i) (e j)) = colM μ ∘ e := by
  funext j
  exact e.sum_comp (fun i => μ i (e j))

lemma rowM_reindex (e : κ ≃ ι) (μ : ι → ι → ℝ) :
    rowM (fun i j => μ (e i) (e j)) = rowM μ ∘ e := by
  funext i
  exact e.sum_comp (μ (e i))

lemma sum2_reindex (e : κ ≃ ι) (f : ι → ι → ℝ) :
    ∑ i, ∑ j, f (e i) (e j) = ∑ i, ∑ j, f i j :=
  (sum_congr rfl fun i _ => e.sum_comp (f (e i))).trans (e.sum_comp fun i => ∑ j, f i j)

theorem RegLE.reindex (h : RegLE P Q μ ε) (e : κ ≃ ι) :
    RegLE (fun i j => P (e i) (e j)) (fun i j => Q (e i) (e j))
      (fun i j => μ (e i) (e j)) ε := by
  have hp (M : ι → ι → ℝ) :
      pay (fun i j => M (e i) (e j)) (fun i j => μ (e i) (e j)) = pay M μ :=
    sum2_reindex e (fun i j => μ i j * M i j)
  refine ⟨⟨fun i j => h.1.1 _ _, (sum2_reindex e μ).trans h.1.2⟩, fun i => ?_, fun j => ?_⟩
  · rw [hp, colM_reindex]
    simp only [Function.comp_apply]
    rw [e.sum_comp (fun j => P (e i) j * colM μ j)]
    exact h.2.1 _
  · rw [hp, rowM_reindex]
    simp only [Function.comp_apply]
    rw [e.sum_comp (fun i => rowM μ i * Q i (e j))]
    exact h.2.2 _

theorem regLE_reindex_iff (e : κ ≃ ι) :
    RegLE (fun i j => P (e i) (e j)) (fun i j => Q (e i) (e j))
      (fun i j => μ (e i) (e j)) ε ↔ RegLE P Q μ ε := by
  refine ⟨fun h => ?_, fun h => h.reindex e⟩
  simpa only [Equiv.apply_symm_apply] using h.reindex e.symm

end Reindex

/-- Pull a joint table on the numbered actions back to strings. -/
def finLaw (w : SparseVI.Law (finN A H lam)) (i j : FStr A H lam) : ℝ :=
  w (finIndex A H lam i) (finIndex A H lam j)

lemma finLaw_rank (w : SparseVI.Law (finN A H lam)) : (tab (finLaw w)).rank = w.rank :=
  Matrix.rank_reindex (finIndex A H lam).symm (finIndex A H lam).symm w

lemma finLaw_colM (w : SparseVI.Law (finN A H lam)) :
    colM (finLaw w) = SparseVI.colMarg w ∘ finIndex A H lam :=
  colM_reindex (finIndex A H lam) w

/-- No change in the per-player error under numbering and rational casts. -/
theorem fin_cce_iff (hn : 0 < A.n) (w : SparseVI.Law (finN A H lam)) (ε : ℝ) :
    SparseVI.CCE (finQA H lam hn) (finQB H lam hn) w ε ↔
      RegLE (finA01 A H lam) (finB01 A H lam) (finLaw w) ε := by
  rw [cce_iff_regLE, ← regLE_reindex_iff (finIndex A H lam)]
  simp only [finQA, finQB, ratPay_cast, Equiv.symm_apply_apply]
  rfl

/-- A history's candidate, as a function of the numbered column marginal alone. -/
def finCandidate (hn : 0 < A.n) (q : SparseVI.Actions (finN A H lam))
    (ι : Addr A.n H) (k : Fin H) (s o : Signs H) : Fin A.n → ℝ :=
  jinv A.M (readField (finColMean (finRep hn (q ∘ finIndex A H lam))) ι k o s)

/-- **`thm:finite` for the admissible rational game on `Fin N`.** Every CCE of rank at most
`T` and individual error at most `finTol` yields a candidate in the input polytope with
gap at most `2ρ/3`. Only its column marginal enters the candidate list. -/
theorem fin_cce_rat (hn : 0 < A.n) (hl : 0 < lam) {w : SparseVI.Law (finN A H lam)} {ε : ℝ}
    (hw : SparseVI.CCE (finQA H lam hn) (finQB H lam hn) w ε) (hε : ε ≤ (finTol A H lam : ℝ))
    {T : ℕ} (hT0 : 0 < T) (hT : w.rank ≤ T)
    (hlam : 4 * (16 * capB H) ^ 4 * (T : ℝ) ^ 2 ≤ lam) {L ρ : ℝ} (hρ : 0 < ρ) (hL : log T ≤ L)
    (hH : 9 * (6 * ((2 * L + 1 + 2 * eta0) / cS) + 18 * 128 * L) < H * ρ ^ 2) :
    ∃ ι k s o, finCandidate hn (SparseVI.colMarg w) ι k s o ∈ A.polytope ∧
      GapLE A.polytope A.M (finCandidate hn (SparseVI.colMarg w) ι k s o) (2 * ρ / 3) := by
  rw [finTol_cast] at hε
  have hμ := ((fin_cce_iff hn w ε).mp hw).mono hε
  have h := fin_cce hn hl hμ hT0 ((finLaw_rank w).le.trans hT) hlam hρ hL hH
  rw [finLaw_colM] at h
  exact h

end Lemmata.SparseEquilibria.Exchange
