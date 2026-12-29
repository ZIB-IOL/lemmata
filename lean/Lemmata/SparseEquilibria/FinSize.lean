module

public import Lemmata.SparseEquilibria.FinRat
public import Lemmata.PolyhedralPPAD.Complexity.CanonF

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Size and accuracy of the rational game for the class (2) reduction

For any positive-dimensional full instance, the visible length and both reciprocal
margins are polynomial in dimension, row count and reciprocal source slack.
For the compiled family, the number of actions and the reciprocal
of the per-player error are polynomially bounded in `Size.sz E`. Constants from the
score lines are uniform in `E`. We also compare `Size.sz E` with the actual game
encoding length to obtain one exponent for `SparseVI.target`.

These bounds concern action count and accuracy. Bounding the bit lengths of the
projector entries and computing the tables are separate obligations.
-/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax
open Asm Size

/-! ### Size of the class (2) input and its lifts -/

/-- Each transcript bit has a distinct lookup coordinate in the compiled polytope. -/
theorem sz_le_instF (E : EndOfLine) : sz E ≤ (instF E).n := by
  have hy : Function.Injective (yO E) := by
    intro i j h
    exact (Prod.mk.inj (Sum.inl.inj (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj
      (Sum.inr.inj (Sum.inr.inj h)))))).1)).2
  calc sz E ≤ Fintype.card (Lookup.Bits (LG.graph E)) := by
        rw [card_bitsE]
        unfold sz LG.cc
        omega
    _ ≤ _ := Fintype.card_le_of_injective _ (site_inj E)
    _ ≤ (encE E).m := Lookup.card_sites_le_m (encE E)
    _ ≤ (instF E).n := by
      simpa only [Fintype.card_fin] using
        Fintype.card_le_of_injective _ ((idxF_inj E).comp hy)

lemma instF_pos (E : EndOfLine) : 0 < (instF E).n :=
  (one_le_sz E).trans (sz_le_instF E)

lemma instF_ζ_le (E : EndOfLine) : ((instF E).ζ : ℝ) ≤ 1 := by
  change (zetaE E : ℝ) ≤ 1
  exact_mod_cast (zetaE_ok E).2

lemma poly_fullRows : PolyN fun E => (fullRows (instF E)).length := by
  simp only [fullR_m]
  exact ((PolyN.const 2).mul poly_nF).add ((PolyN.const 2).mul poly_setsF)

lemma poly_sizeG (H : ℕ) :
    PolyN fun E => sizeG (devLines H) (instF E).n H (fullRows (instF E)).length := by
  unfold sizeG
  exact (PolyN.const _).mul (((poly_nF.add poly_fullRows).add (PolyN.const 1)).pow _)

lemma poly_rowCap (H : ℕ) :
    PolyN fun E => rowCap (instF E).n H (fullRows (instF E)).length := by
  unfold rowCap
  exact ((PolyN.const _).add ((poly_nF.add poly_fullRows).add (PolyN.const 1))).add (PolyN.const 4)

lemma poly_finRows (H : ℕ) : PolyN fun E => (finRows (instF E) H).length :=
  PolyN.mono ((PolyN.const 46).mul (poly_sizeG H)) fun E => finRows_length (instF E) H

/-- Polynomial action count, with both exponents fixed before the input. -/
theorem poly_finN (H lam : ℕ) : PolyN fun E => finN (instF E) H lam := by
  refine PolyN.mono ((((PolyN.const 50).mul (poly_sizeG H)).add (PolyN.const 1)).pow lam) ?_
  intro E
  simpa only [fullR_m] using finN_le (instF E) H lam

/-! ### Coefficient and weight bounds for the slack letters -/

variable {A : FullInstance} {H : ℕ}

lemma fullCoef_abs (hn : 0 < A.n) (hζ : (A.ζ : ℝ) ≤ 1) : ∀ c ∈ fullCoef A, |c| ≤ 2 := by
  have hζ0 : (0 : ℝ) < A.ζ := by exact_mod_cast A.ζ_pos
  have hn1 : (1 : ℝ) ≤ A.n := by exact_mod_cast hn
  intro c hc
  simp only [fullCoef, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · rw [abs_of_nonneg (by positivity)]
    exact (one_div_le_one_div_of_le zero_lt_one hn1).trans (by norm_num)
  · rw [abs_neg, abs_of_nonneg (by positivity)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

/-- Transfer a coefficient predicate from both coefficient sets to every product row. -/
lemma finRows_forall {P : ℝ → Prop} (hf : ∀ x ∈ fixedCoef (devLines H), P x)
    (hi : ∀ x ∈ fullCoef A, P x) :
    ∀ r ∈ finRows A H, r.terms.length ≤ rowCap A.n H (fullRows A).length ∧
      P r.rhs ∧ ∀ t ∈ r.terms, P t.2 := by
  have aux {M : (Fin A.n → ℝ) →ₗ[ℝ] (Fin A.n → ℝ)}
      (hM : ∀ i j, LinearMap.toMatrix' M i j = 0 ∨ LinearMap.toMatrix' M i j = 1)
      (f : FVar A H → FVar A H ⊕ FVar A H) (r) (hr : r ∈ liftRows (fullR A) M (devLines H)) :
      (r.mapV f).terms.length ≤ rowCap A.n H (fullRows A).length ∧
        P (r.mapV f).rhs ∧ ∀ t ∈ (r.mapV f).terms, P t.2 := by
    obtain ⟨hb, ht⟩ := full_coef A hM r hr
    refine ⟨?_, hf _ hb, fun t h => ?_⟩
    · simpa only [SRow.mapV, List.length_map] using row_length_le (devLines H) (fullR A) M r hr
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      rcases ht a ha with h | h
      · exact hf _ h
      · exact hi _ h
  intro r hr
  unfold finRows at hr
  obtain ⟨⟨r₁, hr₁, rfl⟩ | ⟨r₂, hr₂, rfl⟩, -⟩ := mem_prodRows.mp hr
  · exact aux (toMatrix_id_entries A) Sum.inl r₁ hr₁
  · exact aux (toMatrix_jmap_entries A.M) Sum.inr r₂ hr₂

/-- All lifted rows have bounded length and uniformly bounded entries at fixed `H`. -/
lemma finRows_bounds (hn : 0 < A.n) (hζ : (A.ζ : ℝ) ≤ 1) {C : ℝ} (hc : 2 ≤ C)
    (hf : ∀ x ∈ fixedCoef (devLines H), |x| ≤ C) :
    ∀ r ∈ finRows A H, r.terms.length ≤ rowCap A.n H (fullRows A).length ∧
      |r.rhs| ≤ C ∧ ∀ t ∈ r.terms, |t.2| ≤ C :=
  finRows_forall (P := fun x => |x| ≤ C) hf (fun x hx => (fullCoef_abs hn hζ x hx).trans hc)

lemma rowWeight_bound {V : Type*} {rs : List (SRow V)} {K C : ℝ} {S : ℕ}
    (hk : 0 ≤ K) (hc : 0 ≤ C)
    (hr : ∀ r ∈ rs, r.terms.length ≤ S ∧ |r.rhs| ≤ C ∧ ∀ t ∈ r.terms, |t.2| ≤ C) :
    |rowWeight rs K| ≤ rs.length * (C + K * (S * C)) := by
  unfold rowWeight
  rw [abs_of_nonneg]
  · rw [← nsmul_eq_mul, ← List.length_map (f := fun r : SRow V =>
      |r.rhs| + K * (r.terms.map fun t => |t.2|).sum)]
    apply List.sum_le_length_nsmul
    intro y hy
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hy
    obtain ⟨hlen, hb, ht⟩ := hr r hr'
    refine add_le_add hb (mul_le_mul_of_nonneg_left ?_ hk)
    have h := List.sum_le_length_nsmul (r.terms.map fun t => |t.2|) C (by
      intro c h
      obtain ⟨t, ht', rfl⟩ := List.mem_map.mp h
      exact ht t ht')
    rw [List.length_map, nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hc)
  · apply List.sum_nonneg
    intro y hy
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hy
    refine add_nonneg (abs_nonneg _) (mul_nonneg hk (List.sum_nonneg ?_))
    intro c h
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
    exact abs_nonneg _

/-! ### Polynomial bounds on the reciprocals of the positive parameters -/

lemma poly_zeta4_inv : PolyB fun E => (((instF E).ζ : ℝ) / 4)⁻¹ := by
  have hc : (0 : ℝ) < c0 := by exact_mod_cast c0_pos
  refine PolyB.mono (PolyB.smul poly_Dz (4 / c0) (by positivity) (fun _ => Nat.cast_nonneg _)) ?_
  intro E
  change ((zetaE E : ℝ) / 4)⁻¹ ≤ 4 / c0 * (Dz E : ℝ)
  rw [zetaE_eq]
  push_cast
  rw [inv_div, div_div_eq_mul_div, div_mul_eq_mul_div]

lemma finK_nonneg (A : FullInstance) (H : ℕ) : 0 ≤ finK A H := by
  unfold finK coordCap
  have := zeta4_pos A
  have := (devLines H).plus.cap_nonneg
  have := (devLines H).minus.cap_nonneg
  have := (devLines H).quad.cap_nonneg
  have := (devLines H).rest.cap_nonneg
  positivity

/-- Accuracy depends on the reciprocal of the source slack. It need not
be polynomial for unrestricted binary rationals. -/
abbrev PositiveFull := { A : FullInstance // 0 < A.n }

def fullSize (F : PositiveFull) :=
  F.val.n + F.val.sets.length + ⌈((F.val.ζ : ℝ) / 4)⁻¹⌉₊

def FullBound (f : PositiveFull → ℝ) : Prop :=
  ∃ P : Polynomial ℕ, ∀ F, f F ≤ (P.eval (fullSize F) : ℕ)

namespace FullBound
open Polynomial
variable {f g : PositiveFull → ℝ}

lemma const (c : ℝ) : FullBound fun _ => c :=
  ⟨C ⌈c⌉₊, fun _ => by simpa using Nat.le_ceil c⟩

lemma mono (hg : FullBound g) (h : ∀ F, f F ≤ g F) : FullBound f := by
  obtain ⟨P,hP⟩ := hg
  exact ⟨P,fun F => (h F).trans (hP F)⟩

lemma add (hf : FullBound f) (hg : FullBound g) : FullBound fun F => f F + g F := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  exact ⟨P + Q, fun F => by simpa only [eval_add,Nat.cast_add] using add_le_add (hP F) (hQ F)⟩

lemma mul (hf : FullBound f) (hg : FullBound g) (_ : ∀ F, 0 ≤ f F)
    (hg0 : ∀ F, 0 ≤ g F) : FullBound fun F => f F * g F := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  refine ⟨P * Q, fun F => ?_⟩
  rw [eval_mul,Nat.cast_mul]
  exact mul_le_mul (hP F) (hQ F) (hg0 F) (Nat.cast_nonneg _)

lemma smul (hf : FullBound f) (c : ℝ) (hc : 0 ≤ c) (hf0 : ∀ F, 0 ≤ f F) :
    FullBound fun F => c * f F :=
  (const c).mul hf (fun _ => hc) hf0

lemma pow (hf : FullBound f) (hf0 : ∀ F, 0 ≤ f F) (k : ℕ) :
    FullBound fun F => f F ^ k := by
  obtain ⟨P,hP⟩ := hf
  refine ⟨P ^ k,fun F => ?_⟩
  rw [eval_pow,Nat.cast_pow]
  exact pow_le_pow_left₀ (hf0 F) (hP F) k

lemma dim : FullBound fun F => F.val.n := by
  refine ⟨X, fun F => ?_⟩
  rw [eval_X,Nat.cast_le]
  unfold fullSize
  omega

lemma slack : FullBound fun F => ((F.val.ζ : ℝ) / 4)⁻¹ := by
  refine ⟨X,fun F => (Nat.le_ceil _).trans ?_⟩
  rw [eval_X,Nat.cast_le]
  exact Nat.le_add_left _ _

lemma rows : FullBound fun F => (fullRows F.val).length := by
  refine ⟨C 2 * X,fun F => ?_⟩
  rw [eval_mul,eval_C,eval_X,Nat.cast_le,fullR_m]
  unfold fullSize
  omega

lemma count (H : ℕ) : FullBound fun F => (finRows F.val H).length := by
  let k := (H + 1) * 4 ^ H * (Fintype.card (Table H) + 1) * (devLines H).NL
  refine ⟨C (46 * k) * (C 3 * X + 1) ^ (H + 1),fun F => ?_⟩
  simp only [eval_mul,eval_C,eval_pow,eval_add,eval_X,eval_one,Nat.cast_le]
  apply (finRows_length F.val H).trans
  unfold sizeG
  rw [← mul_assoc]
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
  rw [fullR_m]
  unfold fullSize
  omega

lemma rowSize (H : ℕ) : FullBound fun F => rowCap F.val.n H (fullRows F.val).length := by
  refine ⟨C (2 * Fintype.card (Table H) + 5) + C 3 * X, fun F => ?_⟩
  simp only [eval_add,eval_C,eval_mul,eval_X,Nat.cast_le,rowCap,fullR_m]
  unfold fullSize
  omega

lemma zeta_le (F : PositiveFull) : (F.val.ζ : ℝ) ≤ 2 := by
  have h := F.val.strict_box ⟨0,F.property⟩
  exact_mod_cast (show F.val.ζ ≤ 2 by linarith [h.1,h.2])

end FullBound

lemma FullBound.coef (F : PositiveFull) : ∀ c ∈ fullCoef F.val, |c| ≤ 3 := by
  have hn := F.property
  have hζ := FullBound.zeta_le F
  have hζ0 : (0 : ℝ) < F.val.ζ := by exact_mod_cast F.val.ζ_pos
  have hn1 : (1 : ℝ) ≤ F.val.n := by exact_mod_cast hn
  intro c hc
  simp only [fullCoef, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · rw [abs_of_nonneg (by positivity)]
    exact (one_div_le_one_div_of_le zero_lt_one hn1).trans (by norm_num)
  · rw [abs_neg, abs_of_nonneg (by positivity)]; linarith
  · exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma poly_finK (H : ℕ) : FullBound fun E => finK E.val H := by
  have h := FullBound.slack.smul 7 (by norm_num) (fun E => inv_nonneg.mpr (zeta4_pos E.val).le)
  simp only [finK, coordCap, div_eq_mul_inv] at h ⊢
  exact ((((FullBound.const 7).add h).add (FullBound.const _)).add (FullBound.const _)).add (FullBound.const _)

/-- The line coefficients form a finite set independent of the full instance. -/
theorem poly_rowWeight (H : ℕ) :
    FullBound fun E => |rowWeight (finRows E.val H) (finK E.val H)| := by
  obtain ⟨B, hb⟩ := ((fixedCoef_finite (devLines H)).image (fun x => |x|)).bddAbove
  let C := max 3 B
  have hc : 3 ≤ C := le_max_left _ _
  have hc0 : 0 ≤ C := le_trans (by norm_num) hc
  have hf : ∀ x ∈ fixedCoef (devLines H), |x| ≤ C := fun x hx =>
    (hb (Set.mem_image_of_mem _ hx)).trans (le_max_right _ _)
  have hs := FullBound.mul (FullBound.rowSize H) (FullBound.const C) (fun _ => Nat.cast_nonneg _) (fun _ => hc0)
  have hk := (poly_finK H).mul hs (fun E => finK_nonneg E.val H)
    (fun _ => mul_nonneg (Nat.cast_nonneg _) hc0)
  have h := FullBound.mul (FullBound.count H) ((FullBound.const C).add hk) (fun _ => Nat.cast_nonneg _)
    (fun _ => add_nonneg hc0 (mul_nonneg (finK_nonneg _ _) (mul_nonneg (Nat.cast_nonneg _) hc0)))
  exact h.mono fun E => rowWeight_bound (finK_nonneg _ _) hc0
    (finRows_forall (P := fun x => |x| ≤ C) hf (fun x hx =>
      (FullBound.coef E x hx).trans hc))

lemma poly_finγ_inv (H : ℕ) : FullBound fun E => (finγ E.val H)⁻¹ := by
  simp only [finγ, slackγ, one_div, inv_inv]
  exact ((poly_rowWeight H).add (FullBound.const 1)).smul 4 (by norm_num)
    (fun _ => add_nonneg (abs_nonneg _) zero_le_one)

lemma poly_fullR_eps_inv : FullBound fun E => (fullR E.val).eps⁻¹ := by
  have hm : FullBound fun E => (fullR E.val).mass := by
    refine FullBound.mono (FullBound.mul FullBound.rows (FullBound.const 6) (fun _ => Nat.cast_nonneg _)
      (fun _ => by norm_num)) fun E => ?_
    exact (fullR_mass_le _).trans (mul_le_mul_of_nonneg_left (by linarith [FullBound.zeta_le E])
      (Nat.cast_nonneg _))
  simp only [Rows.eps, one_div, inv_inv]
  exact (hm.add (FullBound.const 1)).smul 2 (by norm_num)
    (fun _ => add_nonneg (Rows.mass_nonneg _) zero_le_one)

lemma poly_min_inv {f g : PositiveFull → ℝ} (hf : FullBound fun E => (f E)⁻¹)
    (hg : FullBound fun E => (g E)⁻¹) (hf0 : ∀ E, 0 < f E) (hg0 : ∀ E, 0 < g E) :
    FullBound fun E => (min (f E) (g E))⁻¹ := by
  refine (hf.add hg).mono fun E => ?_
  rcases le_total (f E) (g E) with h | h
  · rw [min_eq_left h]; exact le_add_of_nonneg_right (inv_nonneg.mpr (hg0 E).le)
  · rw [min_eq_right h]; exact le_add_of_nonneg_left (inv_nonneg.mpr (hf0 E).le)

lemma poly_finδ_inv (H : ℕ) : FullBound fun E => (finδ E.val H)⁻¹ := by
  have hz := poly_min_inv FullBound.slack poly_fullR_eps_inv
    (fun _ => zeta4_pos _) (fun _ => Rows.eps_pos _)
  have hm := poly_min_inv hz (g := fun _ => dLow H) (FullBound.const _)
    (fun _ => lt_min (zeta4_pos _) (Rows.eps_pos _)) (fun _ => dLow_pos)
  simp only [finδ, strictSlack, mul_inv]
  exact hm.smul _ (by positivity)
    (fun _ => inv_nonneg.mpr (lt_min (lt_min (zeta4_pos _) (Rows.eps_pos _)) dLow_pos).le)

lemma poly_mBar (H : ℕ) : FullBound fun E => mBar E.val H := by
  simp only [mBar, card_addr]
  exact ((FullBound.pow FullBound.dim (fun _ => Nat.cast_nonneg _) H).mul (FullBound.const _)
    (fun _ => by positivity) (fun _ => Nat.cast_nonneg _))

lemma poly_finScale_inv (H : ℕ) : FullBound fun E => (finScale E.val H)⁻¹ := by
  simp only [finScale, one_div, inv_inv]
  have := capB_ge_two (H := H)
  exact (poly_mBar H).smul _ (by positivity) (fun E => (mBar_pos E.property).le)

lemma poly_finDbar (H : ℕ) : FullBound fun E => finDbar E.val H :=
  (poly_mBar H).mul (FullBound.const _) (fun E => (mBar_pos E.property).le) (fun _ => sq_nonneg _)

lemma poly_finNu_inv (H : ℕ) : FullBound fun E => (finNu E.val H)⁻¹ := by
  simp only [finNu, one_div, inv_inv]
  exact (poly_finDbar H).smul _ (by norm_num) (fun E => (finDbar_pos E.property).le)

theorem poly_βStar_inv (H : ℕ) : FullBound fun E => (βStar E.val H)⁻¹ := by
  have hd := poly_finδ_inv H
  have h1 := poly_min_inv hd (g := fun _ => 1) (FullBound.const _)
    (fun _ => finδ_pos) (fun _ => zero_lt_one)
  unfold βStar
  refine poly_min_inv (poly_min_inv ?_ ?_ (fun E => mul_pos (finScale_pos E.property)
    (lt_min finδ_pos zero_lt_one)) (fun _ => mul_pos (slackγ_pos _ _) finδ_pos))
    (FullBound.const _) (fun E => lt_min (mul_pos (finScale_pos E.property)
      (lt_min finδ_pos zero_lt_one)) (mul_pos (slackγ_pos _ _) finδ_pos)) (fun _ => by norm_num)
  · simp only [mul_inv]
    exact (poly_finScale_inv H).mul h1 (fun E => inv_nonneg.mpr (finScale_pos E.property).le)
      (fun _ => inv_nonneg.mpr (lt_min finδ_pos zero_lt_one).le)
  · simp only [mul_inv]
    exact (poly_finγ_inv H).mul hd (fun _ => inv_nonneg.mpr (slackγ_pos _ _).le)
      (fun _ => inv_nonneg.mpr finδ_pos.le)

/-- Inverse-polynomial individual error in the rescaled game. -/
theorem full_finTol_inv (H lam : ℕ) : FullBound fun E => (finTol E.val H lam : ℝ)⁻¹ := by
  have hb := ((poly_βStar_inv H).pow
    (fun E => inv_nonneg.mpr (βStar_pos E.property).le) lam).pow (fun E =>
      pow_nonneg (inv_nonneg.mpr (βStar_pos E.property).le) _) 2
  have hc : 0 < finE0 := by unfold finE0; norm_num
  have hn := (poly_finNu_inv H).mul hb (fun E => inv_nonneg.mpr (finNu_pos E.property).le)
    (fun _ => sq_nonneg _)
  have hd := ((poly_finDbar H).add (FullBound.const finE0)).smul 8 (by norm_num)
    (fun E => add_nonneg (finDbar_pos E.property).le hc.le)
  have he : FullBound fun E => (finEps E.val H lam)⁻¹ := by
    simp only [finEps, forceε, inv_div]
    simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
    exact hd.mul hn (fun E => mul_nonneg (by norm_num)
      (add_nonneg (finDbar_pos E.property).le hc.le))
      (fun E => mul_nonneg (inv_nonneg.mpr (finNu_pos E.property).le) (sq_nonneg _))
  simp only [finTol_cast, inv_div]
  simp only [div_eq_mul_inv, mul_inv]
  exact (he.mul (FullBound.const _) (fun E => inv_nonneg.mpr (finEps_pos E.property).le)
    (fun _ => inv_nonneg.mpr hc.le)).smul 4 (by norm_num) (fun E =>
      mul_nonneg (inv_nonneg.mpr (finEps_pos E.property).le) (inv_nonneg.mpr hc.le))

/-- Specializing the uniform parameter bounds to the compiled family. -/
lemma FullBound.compiled {f : PositiveFull → ℝ} (hf : FullBound f) :
    PolyB fun E => f ⟨instF E,instF_pos E⟩ := by
  let s := fun E => fullSize ⟨instF E,instF_pos E⟩
  have hs : PolyB fun E => (s E : ℝ) := by
    refine (PolyB.add (poly_nF.add poly_setsF)
      (poly_zeta4_inv.add (PolyB.const 1))).mono fun E => ?_
    unfold s fullSize
    rw [Nat.cast_add]
    exact add_le_add le_rfl (Nat.ceil_lt_add_one (inv_nonneg.mpr (zeta4_pos _).le)).le
  obtain ⟨P,hP⟩ := hf
  suffices he : PolyB (fun E => ((P.eval (s E) : ℕ) : ℝ)) from
    he.mono (fun E => hP _)
  clear hP
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add,Nat.cast_add]
    exact hp.add hq
  | monomial n a =>
    simp only [Polynomial.eval_monomial,Nat.cast_mul,Nat.cast_pow]
    exact (PolyB.const _).mul (hs.pow (fun _ => Nat.cast_nonneg _) n)
      (fun _ => Nat.cast_nonneg _) (fun _ => by positivity)

theorem poly_finTol_inv (H lam : ℕ) : PolyB fun E => (finTol (instF E) H lam : ℝ)⁻¹ :=
  (full_finTol_inv H lam).compiled

/-! ### One accuracy exponent for the actual game encoding -/

open Superstring.BitCode

variable {lam : ℕ}

lemma n_le_finN (A : FullInstance) (hH : 0 < H) (hl : 0 < lam) : A.n ≤ finN A H lam := by
  let f : Fin A.n → FStr A H lam := fun i _ =>
    .inl (false, false, fun _ => i, fun _ _ => false)
  have hf : Function.Injective f := by
    intro i j h
    have ha := Sum.inl.inj (congrFun h ⟨0, hl⟩)
    exact congrFun (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj ha).2).2).1 ⟨0, hH⟩
  simpa only [Fintype.card_fin, finN] using Fintype.card_le_of_injective f hf

lemma finN_lt_game_size (H lam : ℕ) (hn : 0 < A.n) :
    finN A H lam < bitSize (finGame H lam hn) := by
  have ht := length_le_bitSize (PaperMembership.tableQ (finQA H lam hn))
  rw [PaperMembership.tableQ, List.length_ofFn] at ht
  have hm := Nat.le_mul_of_pos_right (finN A H lam) (finN_pos A H lam)
  simp only [finGame, bitSize_prod, PaperMembership.tableQ]
  omega

/-- At fixed positive `H, λ`, a single exponent works for all input instances.
The power is taken in the length of the encoded game, as in the membership theorem. -/
theorem fin_target_le (hH : 0 < H) (hl : 0 < lam) :
    ∃ c : ℕ, 0 < c ∧ ∀ E, SparseVI.target c (finGame H lam (instF_pos E)) ≤
      (finTol (instF E) H lam : ℝ) := by
  obtain ⟨C, -, d, hd⟩ := poly_finTol_inv H lam
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  have hk' : C ≤ (2 : ℝ) ^ (k + 1) := hk.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  refine ⟨k + 1 + d, by omega, fun E => ?_⟩
  let n := bitSize (finGame H lam (instF_pos E))
  have hs : sz E < n :=
    ((sz_le_instF E).trans (n_le_finN _ hH hl)).trans_lt (finN_lt_game_size _ _ _)
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n from (one_le_sz E).trans_lt hs)
  have ht : (0 : ℝ) < finTol (instF E) H lam := by exact_mod_cast finTol_pos (instF_pos E)
  change 1 / (n : ℝ) ^ (k + 1 + d) ≤ _
  rw [one_div_le (by positivity) ht, one_div, pow_add]
  exact (hd E).trans (mul_le_mul (hk'.trans (pow_le_pow_left₀ (by norm_num) h2 _))
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hs.le) _) (by positivity) (by positivity))

end Lemmata.SparseEquilibria.Exchange
