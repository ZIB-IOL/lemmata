module

public import Lemmata.SparseEquilibria.Forcing
public import Lemmata.SparseEquilibria.Letters
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Rational projectors (`thm:finite`, "One alphabet", last sentence)

"With a rational basis matrix `Q` of `E`, the orthogonal projector `P_E = Q(QᵀQ)⁻¹Qᵀ` has
polynomial bit length."

We prove rationality of the projector without a basis or a Gram inverse, by adding one rational
spanning vector at a time (`P' x = P x + (⟨w,x⟩/⟨w,w⟩) w`, `w = v − Pv`), and we show that every
subspace we need is spanned by rational vectors.

Generic (a finite `ι`):

* `ratS` (the rationals as a subfield of `ℝ`), `IsRatV` (rational vectors), `RatPres K` (`P_K` maps
  rational vectors to rational vectors);
* `projP_eq_of` (uniqueness: `y ∈ K`, `x − y ⊥ K` ⇒ `P_K x = y`), `projP_orth`;
* **`ratPres_sup`** (one more rational vector), **`ratPres_span`** (the span of a finite set of
  rational vectors), **`projΨ_rat`** (entries of `Ψ = I − P_K` are rational);
* **`ratPres_iff_span`**: `RatPres K` iff `K` is spanned by the finitely many rational vectors
  `P_K e_j`;
* `dotKer s` (common kernel of finitely many dot products), **`ratPres_dotKer`**
  (`P = I − P_{span s}`);
* **`ratPres_tensPow`** (`E` ⇒ `E^{⊗λ}`: expand `∏_i Σ_l` through the rational spanning vectors);
* `SRow.IsRat`, `coefV` (`tval` as a dot product), **`ratPres_sliceE`** (`E = span p(eqSet)` for
  rational rows, a letter map preserving rational points and a nonempty `eqSet`: homogenize
  `(z, t)`, take the rational spanning vectors of the homogeneous kernel and map them).
-/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD Lemmata.PolyhedralPPAD.Exact
namespace Lemmata.SparseEquilibria.Exchange

variable {ι : Type*}

/-- A rational vector. -/
def IsRatV (v : ι → ℝ) : Prop := ∀ i, v i ∈ ratS

lemma IsRatV.add {v w : ι → ℝ} (hv : IsRatV v) (hw : IsRatV w) : IsRatV (v + w) :=
  fun i => add_mem (hv i) (hw i)

lemma IsRatV.sub {v w : ι → ℝ} (hv : IsRatV v) (hw : IsRatV w) : IsRatV (v - w) :=
  fun i => sub_mem (hv i) (hw i)

lemma IsRatV.smul {v : ι → ℝ} (hv : IsRatV v) {c : ℝ} (hc : c ∈ ratS) : IsRatV (c • v) :=
  fun i => mul_mem hc (hv i)

lemma IsRatV.dot [Fintype ι] {v w : ι → ℝ} (hv : IsRatV v) (hw : IsRatV w) : v ⬝ᵥ w ∈ ratS :=
  sum_mem fun i _ => mul_mem (hv i) (hw i)

lemma isRatV_single (j : ι) : IsRatV (Pi.single (M := fun _ : ι => ℝ) j 1) := by
  intro i
  by_cases h : i = j
  · subst h; simp [one_mem]
  · simp [h, zero_mem]

lemma isRatV_zero : IsRatV (0 : ι → ℝ) := fun _ => zero_mem ratS

variable [Fintype ι]

/-- `P_K` maps rational vectors to rational vectors. -/
def RatPres (K : Submodule ℝ (ι → ℝ)) : Prop := ∀ x, IsRatV x → IsRatV (projP K x)

lemma ratPres_bot : RatPres (⊥ : Submodule ℝ (ι → ℝ)) := by
  intro x _
  rw [projP_eq_of (y := 0) (zero_mem _) (fun k hk => by
    rw [(Submodule.mem_bot ℝ).1 hk, dotProduct_zero])]
  exact isRatV_zero

/-- **One more rational vector**: `P' x = P x + (⟨w,x⟩/⟨w,w⟩) w`, `w = v − Pv`. -/
theorem ratPres_sup {K : Submodule ℝ (ι → ℝ)} (hK : RatPres K) {v : ι → ℝ} (hv : IsRatV v) :
    RatPres (K ⊔ Submodule.span ℝ {v}) := by
  intro x hx
  set w := v - projP K v with hw
  set c := (w ⬝ᵥ x) / (w ⬝ᵥ w) with hc
  have hwK : ∀ a ∈ K, w ⬝ᵥ a = 0 := fun a ha => projP_orth v ha
  have hPxw : projP K x ⬝ᵥ w = 0 := by rw [dotProduct_comm]; exact hwK _ (projP_mem K x)
  have key : (x - (projP K x + c • w)) ⬝ᵥ w = 0 := by
    rw [sub_dotProduct, add_dotProduct, hPxw, smul_dotProduct, smul_eq_mul, zero_add,
      dotProduct_comm x w]
    by_cases h0 : w ⬝ᵥ w = 0
    · have : w = 0 := dotProduct_self_eq_zero.1 h0
      rw [this]; simp
    · rw [hc]; field_simp; ring
  have keyK : ∀ a ∈ K, (x - (projP K x + c • w)) ⬝ᵥ a = 0 := by
    intro a ha
    rw [show x - (projP K x + c • w) = (x - projP K x) - c • w by abel, sub_dotProduct,
      projP_orth x ha, smul_dotProduct, hwK a ha]
    simp
  have hmem : projP K x + c • w ∈ K ⊔ Submodule.span ℝ {v} := by
    refine add_mem (Submodule.mem_sup_left (projP_mem K x)) (Submodule.smul_mem _ _ ?_)
    exact sub_mem (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
      (Submodule.mem_sup_left (projP_mem K v))
  rw [projP_eq_of hmem (fun k hk => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hk
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hb
    rw [dotProduct_add, keyK a ha, dotProduct_smul,
      show v = projP K v + w by rw [hw]; abel, dotProduct_add, keyK _ (projP_mem K v), key]
    simp)]
  have hwr : IsRatV w := hv.sub (hK v hv)
  exact (hK x hx).add (hwr.smul (div_mem (hwr.dot hx) (hwr.dot hwr)))

/-- **The span of finitely many rational vectors.** -/
theorem ratPres_span (s : Finset (ι → ℝ)) (hs : ∀ v ∈ s, IsRatV v) :
    RatPres (Submodule.span ℝ (s : Set (ι → ℝ))) := by
  induction s using Finset.induction_on with
  | empty => simpa using (ratPres_bot (ι := ι))
  | insert v s _ ih =>
    rw [Finset.coe_insert, Submodule.span_insert, sup_comm]
    exact ratPres_sup (ih fun u hu => hs u (mem_insert_of_mem hu)) (hs v (mem_insert_self v s))

/-- **The entries of `Ψ = I − P_K` are rational.** -/
theorem projΨ_rat {K : Submodule ℝ (ι → ℝ)} (hK : RatPres K) (i j : ι) : projΨ K i j ∈ ratS := by
  unfold projΨ
  refine sub_mem ?_ (hK _ (isRatV_single j) i)
  split_ifs
  · exact one_mem _
  · exact zero_mem _

/-- The rational spanning vectors `P_K e_j`. -/
def ratGens (K : Submodule ℝ (ι → ℝ)) : Finset (ι → ℝ) :=
  univ.image fun j => projP K (Pi.single (M := fun _ : ι => ℝ) j 1)

lemma projP_expand (K : Submodule ℝ (ι → ℝ)) (x : ι → ℝ) :
    projP K x = ∑ j, x j • projP K (Pi.single (M := fun _ : ι => ℝ) j 1) := by
  rw [LinearMap.pi_apply_eq_sum_univ (projP K) x]
  simp only [single_eq_ite]

/-- **`RatPres K` iff `K` is spanned by the rational vectors `P_K e_j`.** -/
theorem ratPres_iff_span {K : Submodule ℝ (ι → ℝ)} :
    RatPres K ↔ (∀ v ∈ ratGens K, IsRatV v) ∧ K = Submodule.span ℝ (ratGens K : Set _) := by
  constructor
  · intro hK
    refine ⟨fun v hv => ?_, le_antisymm (fun x hx => ?_) (Submodule.span_le.2 fun v hv => ?_)⟩
    · obtain ⟨j, _, rfl⟩ := mem_image.1 hv; exact hK _ (isRatV_single j)
    · rw [← (projP_eq_self_iff K x).2 hx, projP_expand]
      exact sum_mem fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span (mem_coe.2 (mem_image_of_mem _ (mem_univ j))))
    · obtain ⟨j, _, rfl⟩ := mem_image.1 (mem_coe.1 hv); exact projP_mem K _
  · rintro ⟨h1, h2⟩; rw [h2]; exact ratPres_span _ h1

/-! ### Kernels of rational dot products -/

/-- The common kernel `{x | ⟨f, x⟩ = 0 ∀ f ∈ s}`. -/
def dotKer (s : Finset (ι → ℝ)) : Submodule ℝ (ι → ℝ) where
  carrier := {x | ∀ f ∈ s, f ⬝ᵥ x = 0}
  add_mem' hx hy f hf := by rw [dotProduct_add, hx f hf, hy f hf, add_zero]
  zero_mem' f _ := dotProduct_zero f
  smul_mem' c x hx f hf := by rw [dotProduct_smul, hx f hf, smul_zero]

lemma dotKer_orth {s : Finset (ι → ℝ)} {k : ι → ℝ} (hk : k ∈ dotKer s) {y : ι → ℝ}
    (hy : y ∈ Submodule.span ℝ (s : Set (ι → ℝ))) : y ⬝ᵥ k = 0 := by
  induction hy using Submodule.span_induction with
  | mem f hf => exact hk f hf
  | zero => exact zero_dotProduct k
  | add a b _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
  | smul c a _ ha => rw [smul_dotProduct, ha, smul_zero]

/-- **The common kernel of rational dot products**: `P = I − P_{span s}`. -/
theorem ratPres_dotKer (s : Finset (ι → ℝ)) (hs : ∀ v ∈ s, IsRatV v) : RatPres (dotKer s) := by
  intro x hx
  have hP := ratPres_span s hs
  have hy : x - projP (Submodule.span ℝ (s : Set (ι → ℝ))) x ∈ dotKer s := fun f hf => by
    rw [dotProduct_comm]; exact projP_orth x (Submodule.subset_span (mem_coe.2 hf))
  rw [projP_eq_of hy (fun k hk => by
    rw [sub_sub_cancel]; exact dotKer_orth hk (projP_mem _ x))]
  exact hx.sub (hP x hx)

/-! ### Tensor powers -/

section Tens
variable {Λ : Type*} [Fintype Λ]

omit [Fintype Λ] in
lemma pureT_rat {lam : ℕ} {v : Fin lam → Λ → ℝ} (hv : ∀ i, IsRatV (v i)) : IsRatV (pureT v) :=
  fun s => prod_mem fun i _ => hv i (s i)

/-- **`E` rational ⇒ `E^{⊗λ}` rational.** -/
theorem ratPres_tensPow {E : Submodule ℝ (Λ → ℝ)} (hE : RatPres E) (lam : ℕ) :
    RatPres (tensPow E lam) := by
  set u : Λ → Λ → ℝ := fun l => projP E (Pi.single (M := fun _ : Λ => ℝ) l 1) with hu
  set s : Finset (Str Λ lam → ℝ) := univ.image fun f : Fin lam → Λ => pureT fun i => u (f i)
  have hs : ∀ w ∈ s, IsRatV w := by
    intro w hw
    obtain ⟨f, _, rfl⟩ := mem_image.1 hw
    exact pureT_rat fun i => hE _ (isRatV_single _)
  suffices h : tensPow E lam = Submodule.span ℝ (s : Set _) by rw [h]; exact ratPres_span s hs
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 fun w hw => ?_)
  · rintro _ ⟨v, hv, rfl⟩
    have hexp : ∀ i, v i = ∑ l, v i l • u l := fun i => by
      rw [hu]; simp only
      rw [← projP_expand, (projP_eq_self_iff E (v i)).2 (hv i)]
    have : pureT v = ∑ f : Fin lam → Λ, (∏ i, v i (f i)) • pureT fun i => u (f i) := by
      funext t
      simp only [pureT, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      conv_lhs => arg 2; ext i; rw [hexp i]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.prod_univ_sum]
      refine sum_congr rfl fun f _ => ?_
      rw [← prod_mul_distrib]
    rw [SetLike.mem_coe, this]
    exact sum_mem fun f _ => Submodule.smul_mem _ _
      (Submodule.subset_span (mem_coe.2 (mem_image_of_mem _ (mem_univ f))))
  · obtain ⟨f, _, rfl⟩ := mem_image.1 (mem_coe.1 hw)
    exact Submodule.subset_span ⟨_, fun i => projP_mem E _, rfl⟩

end Tens

/-! ### The slice `E = span p(eqSet)` -/

section Slice
variable {V : Type*} [Fintype V]

/-- A row with rational coefficients and right-hand side. -/
def SRow.IsRat (r : SRow V) : Prop := (∀ t ∈ r.terms, t.2 ∈ ratS) ∧ r.rhs ∈ ratS

/-- The coefficient vector of a list of terms. -/
def coefV (l : List (V × ℝ)) (v : V) : ℝ := (l.map fun t => if t.1 = v then t.2 else 0).sum

lemma tval_eq_dot (l : List (V × ℝ)) (x : V → ℝ) : tval l x = coefV l ⬝ᵥ x := by
  induction l with
  | nil => simp [coefV, dotProduct]
  | cons t l ih =>
    rw [tval_cons, ih]
    have : coefV (t :: l) = (fun v => if t.1 = v then t.2 else 0) + coefV l := by
      funext v; simp [coefV]
    rw [this, add_dotProduct]
    congr 1
    simp [dotProduct, ite_mul]

omit [Fintype V] in
lemma coefV_rat {l : List (V × ℝ)} (h : ∀ t ∈ l, t.2 ∈ ratS) : IsRatV (coefV l) := by
  intro v
  unfold coefV
  refine list_sum_mem fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  split_ifs
  · exact h t ht
  · exact zero_mem _

/-- The homogenized row `(z, t) ↦ tval z − rhs · t` on `Option V` (`none` is `t`). -/
def homV (r : SRow V) : Option V → ℝ := fun o => o.elim (-r.rhs) (coefV r.terms)

lemma homV_dot (r : SRow V) (y : Option V → ℝ) :
    homV r ⬝ᵥ y = tval r.terms (fun v => y (some v)) - r.rhs * y none := by
  rw [tval_eq_dot]
  simp only [dotProduct, Fintype.sum_option, homV, Option.elim]
  ring

omit [Fintype V] in
lemma homV_rat {r : SRow V} (hr : r.IsRat) : IsRatV (homV r) := by
  rintro (_ | v)
  · exact neg_mem hr.2
  · exact coefV_rat hr.1 v

/-- The homogenized equality rows. -/
def homRows (rs : List (SRow V)) : Finset (Option V → ℝ) :=
  ((rs.filter fun r => r.eq).map homV).toFinset

lemma mem_homRows {rs : List (SRow V)} {f : Option V → ℝ} :
    f ∈ homRows rs ↔ ∃ r ∈ rs, r.eq = true ∧ homV r = f := by
  simp [homRows, List.mem_filter, and_assoc]

variable {Λ : Type*} [Fintype Λ] {rs : List (SRow V)}

/-- The homogenized letter map `(z, t) ↦ p_lin z + t p(0)`. -/
def homP (P : LetterMap rs Λ) : (Option V → ℝ) →ₗ[ℝ] (Λ → ℝ) :=
  P.p.linear ∘ₗ LinearMap.funLeft ℝ ℝ some + (LinearMap.proj none).smulRight (P.p 0)

omit [Fintype V] in
lemma homP_apply (P : LetterMap rs Λ) (y : Option V → ℝ) :
    homP P y = P.p.linear (fun v => y (some v)) + y none • P.p 0 := rfl

/-- The slice is the linear image of the homogenized equality kernel. -/
theorem sliceE_eq_map (P : LetterMap rs Λ) {z₀ : V → ℝ} (hz₀ : z₀ ∈ eqSet rs) :
    P.sliceE = Submodule.map (homP P) (dotKer (homRows rs)) := by
  have hlin : ∀ z, P.p.linear z = P.p z - P.p 0 := fun z => by
    rw [AffineMap.decomp' P.p]; rfl
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨fun o => o.elim 1 z, fun f hf => ?_, ?_⟩
    · obtain ⟨r, hr, he, rfl⟩ := mem_homRows.1 hf
      rw [homV_dot]
      simp only [Option.elim]
      rw [hz r hr he]; ring
    · simp only [homP_apply, Option.elim, one_smul]
      rw [hlin]; abel
  · rintro _ ⟨y, hy, rfl⟩
    set z : V → ℝ := fun v => y (some v)
    set t := y none
    have hz' : z₀ + (z - t • z₀) ∈ eqSet rs := fun r hr he => by
      have h1 := hy (homV r) (mem_homRows.2 ⟨r, hr, he, rfl⟩)
      rw [homV_dot] at h1
      rw [tval_add, tval_sub, tval_smul, hz₀ r hr he]
      change tval r.terms z - r.rhs * t = 0 at h1
      linarith
    have : homP P y = (P.p (z₀ + (z - t • z₀)) - P.p z₀) + t • P.p z₀ := by
      have hdec : ∀ w, P.p w = P.p.linear w + P.p 0 := fun w => by rw [hlin]; abel
      rw [homP_apply, hdec (z₀ + _), hdec z₀, map_add, map_sub, map_smul]
      change P.p.linear z + t • P.p 0 = _
      module
    rw [this]
    have hm : ∀ w ∈ (eqSet rs : Set (V → ℝ)), P.p w ∈ P.sliceE := fun w hw =>
      Submodule.subset_span ⟨w, hw, rfl⟩
    exact add_mem (sub_mem (hm _ hz') (hm _ hz₀)) (Submodule.smul_mem _ _ (hm _ hz₀))

/-- **The slice is spanned by rational vectors**: rational rows, a letter map preserving rational
points and a point of `eqSet`. -/
theorem ratPres_sliceE (P : LetterMap rs Λ) (hrs : ∀ r ∈ rs, r.IsRat)
    (hp : ∀ z, IsRatV z → IsRatV (P.p z)) {z₀ : V → ℝ} (hz₀ : z₀ ∈ eqSet rs) :
    RatPres P.sliceE := by
  set K := dotKer (homRows rs) with hK
  have hKr : RatPres K := ratPres_dotKer _ fun f hf => by
    obtain ⟨r, hr, _, rfl⟩ := mem_homRows.1 hf; exact homV_rat (hrs r hr)
  obtain ⟨hg, hKg⟩ := ratPres_iff_span.1 hKr
  have hlin : ∀ z, P.p.linear z = P.p z - P.p 0 := fun z => by
    rw [AffineMap.decomp' P.p]; rfl
  have hhr : ∀ y, IsRatV y → IsRatV (homP P y) := fun y hy => by
    rw [homP_apply, hlin]
    exact ((hp _ fun v => hy (some v)).sub (hp 0 isRatV_zero)).add
      ((hp 0 isRatV_zero).smul (hy none))
  suffices h : P.sliceE = Submodule.span ℝ ((ratGens K).image (homP P) : Set (Λ → ℝ)) by
    rw [h]
    exact ratPres_span _ fun w hw => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hw; exact hhr y (hg y hy)
  rw [coe_image, ← Submodule.map_span, ← hKg]
  exact sliceE_eq_map P hz₀

end Slice

end Lemmata.SparseEquilibria.Exchange
