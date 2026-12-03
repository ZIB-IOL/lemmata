module

public import Lemmata.ExtendedFormulations.Main

@[expose] public section

/-!
# Seeds of submatrices

A nonnegative factorization of a submatrix extends by zero rows and zero columns to a
factorization of the matrix that agrees with the submatrix on its rows and columns and vanishes
elsewhere. The seed distribution of the extension is the image of the seed distribution of the
submatrix, so the two seeds have the same information.
-/

namespace Lemmata.CommonInfoUDISJ

open Real Lemmata.ExtendedFormulations

section Injective

variable {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- Conditional mutual information does not change under an injective relabelling of the first
variable. -/
theorem condMutualInfo_comp_injective {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α) {F : α → δ}
    (hF : Function.Injective F) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfo P (F ∘ X) Y Z = condMutualInfo P X Y Z := by
  have h1 : Function.Injective fun t : α × γ => (F t.1, t.2) := fun t₁ t₂ h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (hF h.1) h.2
  have h2 : Function.Injective fun t : α × β × γ => (F t.1, t.2) := fun t₁ t₂ h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (hF h.1) h.2
  have e1 := entropy_law_comp_of_injective hP (fun ω => (X ω, Z ω)) h1
  have e2 := entropy_law_comp_of_injective hP (fun ω => (X ω, Y ω, Z ω)) h2
  unfold condMutualInfo
  exact congrArg₂ (fun x y => x + entropy (law P fun ω => (Y ω, Z ω)) - y -
    entropy (law P Z)) e1 e2

end Injective

/-- A sum over a finite set as a sum over all elements. -/
theorem sum_mem_eq_sum_ite {β : Type*} [Fintype β] [DecidableEq β] (s : Finset β) (g : β → ℝ) :
    ∑ b ∈ s, g b = ∑ b, if b ∈ s then g b else 0 := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- A sum over the complement of a finite set as a sum over all elements. -/
theorem sum_compl_eq_sum_ite {β : Type*} [Fintype β] [DecidableEq β] (s : Finset β)
    (g : β → ℝ) : ∑ b ∈ sᶜ, g b = ∑ b, if b ∈ s then 0 else g b := by
  rw [← Finset.sum_add_sum_compl s fun b => if b ∈ s then 0 else g b]
  have h1 : ∑ b ∈ s, (if b ∈ s then 0 else g b) = 0 :=
    Finset.sum_eq_zero fun b hb => ite_eq_left hb
  have h2 : ∑ b ∈ sᶜ, (if b ∈ s then 0 else g b) = ∑ b ∈ sᶜ, g b :=
    Finset.sum_congr rfl fun b hb => ite_eq_right (Finset.mem_compl.mp hb)
  rw [h1, h2, zero_add]

variable {Λ I J I' J' K : Type*}

/-- The extension of a matrix by zero rows, along a map of the rows. -/
noncomputable def extendRows (f : I' → I) (T : Matrix I' K ℝ) : Matrix I K ℝ :=
  fun a k => Function.extend f (fun a' => T a' k) 0 a

/-- The extension of a matrix by zero columns, along a map of the columns. -/
noncomputable def extendCols (g : J' → J) (U : Matrix K J' ℝ) : Matrix K J ℝ :=
  fun k => Function.extend g (U k) 0

theorem extendRows_apply {f : I' → I} (hf : Function.Injective f) (T : Matrix I' K ℝ) (a : I')
    (k : K) : extendRows f T (f a) k = T a k :=
  hf.extend_apply _ _ a

theorem extendRows_of_notMem {f : I' → I} (T : Matrix I' K ℝ) {a : I} (ha : ¬∃ a', f a' = a)
    (k : K) : extendRows f T a k = 0 := by
  rw [extendRows, Function.extend_apply' _ _ _ ha]
  rfl

theorem extendCols_apply {g : J' → J} (hg : Function.Injective g) (U : Matrix K J' ℝ) (k : K)
    (b : J') : extendCols g U k (g b) = U k b :=
  hg.extend_apply _ _ b

theorem extendCols_of_notMem {g : J' → J} (U : Matrix K J' ℝ) (k : K) {b : J}
    (hb : ¬∃ b', g b' = b) : extendCols g U k b = 0 := by
  rw [extendCols, Function.extend_apply' _ _ _ hb]
  rfl

theorem extendRows_nonneg {f : I' → I} {T : Matrix I' K ℝ} (hT : ∀ a k, 0 ≤ T a k) (a : I)
    (k : K) : 0 ≤ extendRows f T a k := by
  classical
  by_cases ha : ∃ a', f a' = a
  · rw [extendRows, Function.extend_def, dite_eq_left ha]
    exact hT _ _
  · rw [extendRows_of_notMem T ha]

theorem extendCols_nonneg {g : J' → J} {U : Matrix K J' ℝ} (hU : ∀ k b, 0 ≤ U k b) (k : K)
    (b : J) : 0 ≤ extendCols g U k b := by
  classical
  by_cases hb : ∃ b', g b' = b
  · rw [extendCols, Function.extend_def, dite_eq_left hb]
    exact hU _ _
  · rw [extendCols_of_notMem U k hb]

variable [Fintype Λ] [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] [Fintype K]

/-- The total weight of the extension of a seed of a submatrix. -/
theorem sum_seedWeight_extend (ω : Λ → Matrix I J ℝ) {f : I' → I} {g : J' → J}
    (hf : Function.Injective f) (hg : Function.Injective g) (T : Matrix I' K ℝ)
    (U : Matrix K J' ℝ) :
    ∑ y, seedWeight ω (extendRows f T) (extendCols g U) y =
      ∑ x, seedWeight (fun z => (ω z).submatrix f g) T U x := by
  classical
  have hφ : Function.Injective fun x : Λ × I' × J' × K => (x.1, f x.2.1, g x.2.2.1, x.2.2.2) := by
    rintro ⟨z₁, a₁, b₁, k₁⟩ ⟨z₂, a₂, b₂, k₂⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    rw [h1, hf h2, hg h3, h4]
  refine (Fintype.sum_of_injective _ hφ _ _ ?_ ?_).symm
  · rintro ⟨z, a, b, k⟩ hy
    by_cases ha : ∃ a', f a' = a
    · by_cases hb : ∃ b', g b' = b
      · obtain ⟨a', rfl⟩ := ha
        obtain ⟨b', rfl⟩ := hb
        exact absurd ⟨(z, a', b', k), rfl⟩ hy
      · simp only [seedWeight, extendCols_of_notMem U k hb, mul_zero]
    · simp only [seedWeight, extendRows_of_notMem T ha, zero_mul, mul_zero]
  · rintro ⟨z, a, b, k⟩
    simp only [seedWeight, extendRows_apply hf, extendCols_apply hg, Matrix.submatrix_apply]

/-- **Seeds of submatrices.** A seed of the submatrix with the rows `f` and the columns `g`,
extended by zero, has the same information given a condition as the seed has given the
restriction of the condition. -/
theorem seedInfo_extend (ω : Λ → Matrix I J ℝ) (hω : ∀ z a b, 0 ≤ ω z a b) {f : I' → I}
    {g : J' → J} (hf : Function.Injective f) (hg : Function.Injective g) (T : Matrix I' K ℝ)
    (U : Matrix K J' ℝ) (hT : ∀ a k, 0 ≤ T a k) (hU : ∀ k b, 0 ≤ U k b) :
    seedInfo ω (extendRows f T) (extendCols g U) =
      seedInfo (fun z => (ω z).submatrix f g) T U := by
  classical
  obtain ⟨φ, hφdef⟩ : ∃ φ : Λ × I' × J' × K → Λ × I × J × K,
      φ = fun x => (x.1, f x.2.1, g x.2.2.1, x.2.2.2) := ⟨_, rfl⟩
  have hφ : Function.Injective φ := by
    rw [hφdef]
    rintro ⟨z₁, a₁, b₁, k₁⟩ ⟨z₂, a₂, b₂, k₂⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    rw [h1, hf h2, hg h3, h4]
  -- the weights
  have hw : ∀ x, seedWeight ω (extendRows f T) (extendCols g U) (φ x) =
      seedWeight (fun z => (ω z).submatrix f g) T U x := by
    rintro ⟨z, a, b, k⟩
    rw [hφdef]
    simp only [seedWeight, extendRows_apply hf, extendCols_apply hg, Matrix.submatrix_apply]
  have hw0 : ∀ y, y ∉ Set.range φ → seedWeight ω (extendRows f T) (extendCols g U) y = 0 := by
    rintro ⟨z, a, b, k⟩ hy
    by_cases ha : ∃ a', f a' = a
    · by_cases hb : ∃ b', g b' = b
      · obtain ⟨a', rfl⟩ := ha
        obtain ⟨b', rfl⟩ := hb
        exact absurd ⟨(z, a', b', k), by rw [hφdef]⟩ hy
      · simp only [seedWeight, extendCols_of_notMem U k hb, mul_zero]
    · simp only [seedWeight, extendRows_of_notMem T ha, zero_mul, mul_zero]
  have hsum : ∑ x, seedWeight (fun z => (ω z).submatrix f g) T U x =
      ∑ y, seedWeight ω (extendRows f T) (extendCols g U) y :=
    Fintype.sum_of_injective φ hφ _ _ hw0 fun x => (hw x).symm
  -- the seed distribution of the extension is the image of the seed distribution
  have hlaw : seedLaw ω (extendRows f T) (extendCols g U) =
      law (seedLaw (fun z => (ω z).submatrix f g) T U) φ := by
    funext y
    by_cases hy : y ∈ Set.range φ
    · obtain ⟨x, rfl⟩ := hy
      rw [law_of_injective _ hφ, seedLaw, seedLaw, hw, hsum]
    · rw [seedLaw, hw0 y hy, zero_div]
      symm
      simp only [law, Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]
      exact Finset.sum_eq_zero fun x _ => ite_eq_right fun h => hy ⟨x, h⟩
  have hP : ∀ x, 0 ≤ seedLaw (fun z => (ω z).submatrix f g) T U x :=
    seedLaw_nonneg (fun z a b => hω z (f a) (g b)) hT hU
  unfold seedInfo
  rw [hlaw, condMutualInfo_law_comp]
  subst hφdef
  exact condMutualInfo_comp_injective hP (fun x => (x.2.1, x.2.2.1)) (F := Prod.map f g)
    (hf.prodMap hg) _ _

end Lemmata.CommonInfoUDISJ
