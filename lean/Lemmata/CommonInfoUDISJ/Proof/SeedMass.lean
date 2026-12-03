module

public import Lemmata.ExtendedFormulations.Main

@[expose] public section

/-!
# The information of a seed without normalization

The information of a seed, multiplied by the total weight of the seed distribution, is a
combination of four sums of the function `-x log x` of the weights. In this form the information
of a seed that is glued from the seeds of several matrices can be compared with the informations
of the parts: the sums over the seed split, and what remains is the information that the row and
the column have about the part.
-/

namespace Lemmata.CommonInfoUDISJ

open Real Lemmata.ExtendedFormulations

variable {Λ I J K : Type*} [Fintype Λ] [Fintype I] [Fintype J] [Fintype K]

/-- The **information of a seed without normalization**: the information of the seed times the
total weight of the seed distribution, as a combination of sums of `-x log x`. -/
noncomputable def seedMass (ω : Λ → Matrix I J ℝ) (T : Matrix I K ℝ) (U : Matrix K J ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ z, negMulLog (ω z a b * ∑ k, T a k * U k b) -
    ∑ z, negMulLog (∑ a, ∑ b, ω z a b * ∑ k, T a k * U k b) -
    ∑ a, ∑ b, ∑ k, ∑ z, negMulLog (ω z a b * (T a k * U k b)) +
    ∑ k, ∑ z, negMulLog (∑ a, ∑ b, ω z a b * (T a k * U k b))

variable {ω : Λ → Matrix I J ℝ} {T : Matrix I K ℝ} {U : Matrix K J ℝ}

/-- The information of a seed times the total weight. -/
theorem mul_seedInfo (hω : ∀ z a b, 0 ≤ ω z a b) (hT : ∀ a k, 0 ≤ T a k)
    (hU : ∀ k b, 0 ≤ U k b) :
    (∑ y, seedWeight ω T U y) * seedInfo ω T U = seedMass ω T U := by
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ y, seedWeight ω T U y := ⟨_, rfl⟩
  have hsw0 : ∀ y, 0 ≤ seedWeight ω T U y := seedWeight_nonneg hω hT hU
  have hWsum : W = ∑ a, ∑ b, ∑ k, ∑ z, ω z a b * (T a k * U k b) := by
    rw [hW]
    simp only [seedWeight, Fintype.sum_prod_type]
    calc ∑ z, ∑ a, ∑ b, ∑ k, ω z a b * (T a k * U k b) =
          ∑ a, ∑ z, ∑ b, ∑ k, ω z a b * (T a k * U k b) := Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ z, ∑ k, ω z a b * (T a k * U k b) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ k, ∑ z, ω z a b * (T a k * U k b) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
  have hmul : ∀ z a b, ω z a b * ∑ k, T a k * U k b = ∑ k, ω z a b * (T a k * U k b) :=
    fun z a b => Finset.mul_sum _ _ _
  rw [← hW]
  rcases (Finset.sum_nonneg fun y _ => hsw0 y : 0 ≤ ∑ y, seedWeight ω T U y).eq_or_lt with h0 | hpos
  · -- all weights vanish
    have hz : ∀ y, seedWeight ω T U y = 0 := fun y =>
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hsw0 y).mp h0.symm y (Finset.mem_univ y)
    have hterm : ∀ z a b k, ω z a b * (T a k * U k b) = 0 := fun z a b k => hz (z, a, b, k)
    rw [hW, ← h0, zero_mul, seedMass]
    simp only [hmul, hterm, Finset.sum_const_zero, negMulLog_zero, sub_self, add_zero]
  · rw [← hW] at hpos
    obtain ⟨P, hP⟩ : ∃ P, P = seedLaw ω T U := ⟨_, rfl⟩
    have hinj : Function.Injective fun x : Λ × I × J × K =>
        ((x.2.1, x.2.2.1), x.2.2.2, x.1) := by
      rintro ⟨z₁, a₁, b₁, k₁⟩ ⟨z₂, a₂, b₂, k₂⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      rw [h1, h2, h3, h4]
    -- the four laws
    have hL3 : ∀ a b k z, law P (fun x : Λ × I × J × K => ((x.2.1, x.2.2.1), x.2.2.2, x.1))
        ((a, b), k, z) = ω z a b * (T a k * U k b) / W := by
      intro a b k z
      have h := law_of_injective P hinj (z, a, b, k)
      simp only at h
      rw [h, hP, seedLaw, ← hW]
      rfl
    have hXZ : ∀ a b z, law P (fun x : Λ × I × J × K => ((x.2.1, x.2.2.1), x.1)) ((a, b), z) =
        ω z a b * (∑ k, T a k * U k b) / W := by
      intro a b z
      rw [← sum_law_triple_mid P (fun x : Λ × I × J × K => (x.2.1, x.2.2.1))
        (fun x => x.2.2.2) (fun x => x.1) (a, b) z, hmul, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => hL3 a b k z
    have hKZ : ∀ k z, law P (fun x : Λ × I × J × K => (x.2.2.2, x.1)) (k, z) =
        (∑ a, ∑ b, ω z a b * (T a k * U k b)) / W := by
      intro k z
      rw [← sum_law_pair_fst P (fun x : Λ × I × J × K => (x.2.1, x.2.2.1))
        (fun x => (x.2.2.2, x.1)) (k, z), Fintype.sum_prod_type, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun b _ => hL3 a b k z
    have hZ : ∀ z, law P (fun x : Λ × I × J × K => x.1) z =
        (∑ a, ∑ b, ω z a b * ∑ k, T a k * U k b) / W := by
      intro z
      rw [← sum_law_pair_fst P (fun x : Λ × I × J × K => (x.2.1, x.2.2.1)) (fun x => x.1) z,
        Fintype.sum_prod_type, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun b _ => hXZ a b z
    -- the four entropies
    have e3 : entropy (law P fun x : Λ × I × J × K => ((x.2.1, x.2.2.1), x.2.2.2, x.1)) =
        (∑ a, ∑ b, ∑ k, ∑ z, negMulLog (ω z a b * (T a k * U k b))) / W + log W := by
      have hfun : law P (fun x : Λ × I × J × K => ((x.2.1, x.2.2.1), x.2.2.2, x.1)) =
          fun t : (I × J) × K × Λ => ω t.2.2 t.1.1 t.1.2 * (T t.1.1 t.2.1 * U t.2.1 t.1.2) / W :=
        funext fun ⟨⟨a, b⟩, k, z⟩ => hL3 a b k z
      rw [hfun, entropy_div (fun t : (I × J) × K × Λ =>
        ω t.2.2 t.1.1 t.1.2 * (T t.1.1 t.2.1 * U t.2.1 t.1.2))
        (fun t => mul_nonneg (hω _ _ _) (mul_nonneg (hT _ _) (hU _ _))) hpos (by
          rw [hWsum]
          simp only [Fintype.sum_prod_type])]
      simp only [Fintype.sum_prod_type]
    have e1 : entropy (law P fun x : Λ × I × J × K => ((x.2.1, x.2.2.1), x.1)) =
        (∑ a, ∑ b, ∑ z, negMulLog (ω z a b * ∑ k, T a k * U k b)) / W + log W := by
      have hfun : law P (fun x : Λ × I × J × K => ((x.2.1, x.2.2.1), x.1)) =
          fun t : (I × J) × Λ => ω t.2 t.1.1 t.1.2 * (∑ k, T t.1.1 k * U k t.1.2) / W :=
        funext fun ⟨⟨a, b⟩, z⟩ => hXZ a b z
      rw [hfun, entropy_div (fun t : (I × J) × Λ =>
        ω t.2 t.1.1 t.1.2 * (∑ k, T t.1.1 k * U k t.1.2))
        (fun t => mul_nonneg (hω _ _ _) (Finset.sum_nonneg fun k _ =>
          mul_nonneg (hT _ _) (hU _ _))) hpos (by
          rw [hWsum]
          simp only [Fintype.sum_prod_type, hmul]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm)]
      simp only [Fintype.sum_prod_type]
    have e4 : entropy (law P fun x : Λ × I × J × K => (x.2.2.2, x.1)) =
        (∑ k, ∑ z, negMulLog (∑ a, ∑ b, ω z a b * (T a k * U k b))) / W + log W := by
      have hfun : law P (fun x : Λ × I × J × K => (x.2.2.2, x.1)) =
          fun t : K × Λ => (∑ a, ∑ b, ω t.2 a b * (T a t.1 * U t.1 b)) / W :=
        funext fun ⟨k, z⟩ => hKZ k z
      rw [hfun, entropy_div (fun t : K × Λ => ∑ a, ∑ b, ω t.2 a b * (T a t.1 * U t.1 b))
        (fun t => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
          mul_nonneg (hω _ _ _) (mul_nonneg (hT _ _) (hU _ _))) hpos (by
          rw [hWsum]
          simp only [Fintype.sum_prod_type]
          calc ∑ k, ∑ z, ∑ a, ∑ b, ω z a b * (T a k * U k b) =
                ∑ k, ∑ a, ∑ z, ∑ b, ω z a b * (T a k * U k b) :=
                Finset.sum_congr rfl fun k _ => Finset.sum_comm
            _ = ∑ a, ∑ k, ∑ z, ∑ b, ω z a b * (T a k * U k b) := Finset.sum_comm
            _ = ∑ a, ∑ k, ∑ b, ∑ z, ω z a b * (T a k * U k b) :=
                Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
            _ = ∑ a, ∑ b, ∑ k, ∑ z, ω z a b * (T a k * U k b) :=
                Finset.sum_congr rfl fun a _ => Finset.sum_comm)]
      simp only [Fintype.sum_prod_type]
    have e2 : entropy (law P fun x : Λ × I × J × K => x.1) =
        (∑ z, negMulLog (∑ a, ∑ b, ω z a b * ∑ k, T a k * U k b)) / W + log W := by
      have hfun : law P (fun x : Λ × I × J × K => x.1) =
          fun z : Λ => (∑ a, ∑ b, ω z a b * ∑ k, T a k * U k b) / W := funext hZ
      rw [hfun, entropy_div (fun z : Λ => ∑ a, ∑ b, ω z a b * ∑ k, T a k * U k b)
        (fun z => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
          mul_nonneg (hω _ _ _) (Finset.sum_nonneg fun k _ => mul_nonneg (hT _ _) (hU _ _)))
        hpos (by
          rw [hWsum]
          simp only [hmul]
          calc ∑ z, ∑ a, ∑ b, ∑ k, ω z a b * (T a k * U k b) =
                ∑ a, ∑ z, ∑ b, ∑ k, ω z a b * (T a k * U k b) := Finset.sum_comm
            _ = ∑ a, ∑ b, ∑ z, ∑ k, ω z a b * (T a k * U k b) :=
                Finset.sum_congr rfl fun a _ => Finset.sum_comm
            _ = ∑ a, ∑ b, ∑ k, ∑ z, ω z a b * (T a k * U k b) :=
                Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm)]
    have hinfo : seedInfo ω T U =
        entropy (law P fun x : Λ × I × J × K => ((x.2.1, x.2.2.1), x.1)) +
          entropy (law P fun x : Λ × I × J × K => (x.2.2.2, x.1)) -
          entropy (law P fun x : Λ × I × J × K => ((x.2.1, x.2.2.1), x.2.2.2, x.1)) -
          entropy (law P fun x : Λ × I × J × K => x.1) := by
      rw [hP]
      rfl
    rw [hinfo, e1, e2, e3, e4, seedMass]
    field_simp
    ring

/-! ### Restriction to a part of the seed -/

/-- The information without normalization of a seed that vanishes outside the image of an
injective map is the one of its restriction. -/
theorem seedMass_comp_injective {K' : Type*} [Fintype K'] (ω : Λ → Matrix I J ℝ)
    (T : Matrix I K ℝ) (U : Matrix K J ℝ) {e : K' → K} (he : Function.Injective e)
    (hU : ∀ k, k ∉ Set.range e → ∀ b, U k b = 0) :
    seedMass ω T U = seedMass ω (fun a k => T a (e k)) fun k b => U (e k) b := by
  have hsum : ∀ (F : K → ℝ), (∀ k, k ∉ Set.range e → F k = 0) → ∑ k, F k = ∑ k', F (e k') :=
    fun F hF => (Fintype.sum_of_injective e he _ _ hF fun _ => rfl).symm
  have h1 : ∀ a b, ∑ k, T a k * U k b = ∑ k', T a (e k') * U (e k') b := fun a b =>
    hsum _ fun k hk => by rw [hU k hk b, mul_zero]
  have h3 : ∀ a b, ∑ k, ∑ z, negMulLog (ω z a b * (T a k * U k b)) =
      ∑ k', ∑ z, negMulLog (ω z a b * (T a (e k') * U (e k') b)) := fun a b =>
    hsum _ fun k hk => Finset.sum_eq_zero fun z _ => by
      rw [hU k hk b, mul_zero, mul_zero, negMulLog_zero]
  have h4 : ∑ k, ∑ z, negMulLog (∑ a, ∑ b, ω z a b * (T a k * U k b)) =
      ∑ k', ∑ z, negMulLog (∑ a, ∑ b, ω z a b * (T a (e k') * U (e k') b)) :=
    hsum _ fun k hk => Finset.sum_eq_zero fun z _ => by
      have h0 : ∑ a, ∑ b, ω z a b * (T a k * U k b) = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
          rw [hU k hk b, mul_zero, mul_zero]
      rw [h0, negMulLog_zero]
  unfold seedMass
  simp only [h1, h3, h4]

/-! ### Seeds glued from parts -/

section Mask

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The second factor of a factorization, restricted to the terms with the label `i`. -/
def maskU (ℓ : K → ι) (i : ι) (U : Matrix K J ℝ) : Matrix K J ℝ :=
  fun k b => if ℓ k = i then U k b else 0

omit [Fintype J] [Fintype K] [Fintype ι] in
theorem maskU_nonneg {ℓ : K → ι} {U : Matrix K J ℝ} (hU : ∀ k b, 0 ≤ U k b) (i : ι) (k : K)
    (b : J) : 0 ≤ maskU ℓ i U k b := by
  unfold maskU
  split_ifs
  · exact hU k b
  · exact le_rfl

/-- The sum of `-x log x` over the entries, weighted by a condition. -/
noncomputable def entryMass (ω : Λ → Matrix I J ℝ) (N : Matrix I J ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ z, negMulLog (ω z a b * N a b)

/-- The sum of `-x log x` over the total weights of the values of a condition. -/
noncomputable def condMass (ω : Λ → Matrix I J ℝ) (N : Matrix I J ℝ) : ℝ :=
  ∑ z, negMulLog (∑ a, ∑ b, ω z a b * N a b)

omit [DecidableEq ι] in
/-- The entropy mass of a nonnegative vector is at most its sum times the logarithm of the
number of its entries. -/
theorem entropyMass_le (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    entropyMass x ≤ (∑ i, x i) * log (Fintype.card ι) := by
  rcases (Finset.sum_nonneg fun i _ => hx i : 0 ≤ ∑ i, x i).eq_or_lt with h0 | hpos
  · have hz : ∀ i, x i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hx i).mp h0.symm i (Finset.mem_univ i)
    have e : x = fun _ => 0 := funext hz
    rw [e, entropyMass_zero]
    simp
  · rw [entropyMass_eq x hx hpos]
    exact mul_le_mul_of_nonneg_left
      (entropy_le_log_card (isDistribution_normalize x hx hpos)) hpos.le

/-- **Seeds glued from parts.** Let the terms of a factorization carry labels. The information
without normalization of the seed is at most the sum of those of the parts with one label, plus
the difference of the entry masses of the matrix and of its parts, plus the total weight times
the logarithm of the number of labels. -/
theorem seedMass_le_sum_mask (hω : ∀ z a b, 0 ≤ ω z a b) (hT : ∀ a k, 0 ≤ T a k)
    (hU : ∀ k b, 0 ≤ U k b) (ℓ : K → ι) :
    seedMass ω T U ≤ ∑ i, seedMass ω T (maskU ℓ i U) +
      (entryMass ω (fun a b => ∑ k, T a k * U k b) -
        ∑ i, entryMass ω fun a b => ∑ k, T a k * maskU ℓ i U k b) +
      (∑ z, ∑ a, ∑ b, ω z a b * ∑ k, T a k * U k b) * log (Fintype.card ι) := by
  -- the terms of the seed split by their label
  have hpt : ∀ (c : ℝ) (k : K) (b : J) (a : I),
      ∑ i, negMulLog (c * (T a k * maskU ℓ i U k b)) = negMulLog (c * (T a k * U k b)) := by
    intro c k b a
    rw [Finset.sum_eq_single (ℓ k)]
    · rw [maskU, ite_eq_left rfl]
    · intro i _ hi
      rw [maskU, ite_eq_right (Ne.symm hi), mul_zero, mul_zero, negMulLog_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h3 : ∑ i, ∑ a, ∑ b, ∑ k, ∑ z, negMulLog (ω z a b * (T a k * maskU ℓ i U k b)) =
      ∑ a, ∑ b, ∑ k, ∑ z, negMulLog (ω z a b * (T a k * U k b)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => hpt (ω z a b) k b a
  have hpt4 : ∀ (k : K) (z : Λ),
      ∑ i, negMulLog (∑ a, ∑ b, ω z a b * (T a k * maskU ℓ i U k b)) =
        negMulLog (∑ a, ∑ b, ω z a b * (T a k * U k b)) := by
    intro k z
    rw [Finset.sum_eq_single (ℓ k)]
    · simp only [maskU, ↓reduceIte]
    · intro i _ hi
      have h0 : ∑ a, ∑ b, ω z a b * (T a k * maskU ℓ i U k b) = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
          rw [maskU, ite_eq_right (Ne.symm hi), mul_zero, mul_zero]
      rw [h0, negMulLog_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h4 : ∑ i, ∑ k, ∑ z, negMulLog (∑ a, ∑ b, ω z a b * (T a k * maskU ℓ i U k b)) =
      ∑ k, ∑ z, negMulLog (∑ a, ∑ b, ω z a b * (T a k * U k b)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => hpt4 k z
  -- the weights of the values of the condition
  have hM : ∀ a b, ∑ i, ∑ k, T a k * maskU ℓ i U k b = ∑ k, T a k * U k b := by
    intro a b
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_eq_single (ℓ k)]
    · rw [maskU, ite_eq_left rfl]
    · intro i _ hi
      rw [maskU, ite_eq_right (Ne.symm hi)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hm : ∀ z, ∑ i, ∑ a, ∑ b, ω z a b * ∑ k, T a k * maskU ℓ i U k b =
      ∑ a, ∑ b, ω z a b * ∑ k, T a k * U k b := by
    intro z
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, hM]
  have hcond : ∑ i, condMass ω (fun a b => ∑ k, T a k * maskU ℓ i U k b) -
      condMass ω (fun a b => ∑ k, T a k * U k b) ≤
        (∑ z, ∑ a, ∑ b, ω z a b * ∑ k, T a k * U k b) * log (Fintype.card ι) := by
    unfold condMass
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun z _ => ?_
    have h := entropyMass_le (fun i => ∑ a, ∑ b, ω z a b * ∑ k, T a k * maskU ℓ i U k b)
      fun i => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (hω z a b) (Finset.sum_nonneg fun k _ =>
          mul_nonneg (hT a k) (maskU_nonneg hU i k b))
    rw [entropyMass, hm z] at h
    exact h
  have hsplit : ∑ i, seedMass ω T (maskU ℓ i U) =
      ∑ i, entryMass ω (fun a b => ∑ k, T a k * maskU ℓ i U k b) -
        ∑ i, condMass ω (fun a b => ∑ k, T a k * maskU ℓ i U k b) -
        ∑ a, ∑ b, ∑ k, ∑ z, negMulLog (ω z a b * (T a k * U k b)) +
        ∑ k, ∑ z, negMulLog (∑ a, ∑ b, ω z a b * (T a k * U k b)) := by
    rw [← h3, ← h4, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    rfl
  have hself : seedMass ω T U = entryMass ω (fun a b => ∑ k, T a k * U k b) -
      condMass ω (fun a b => ∑ k, T a k * U k b) -
      ∑ a, ∑ b, ∑ k, ∑ z, negMulLog (ω z a b * (T a k * U k b)) +
      ∑ k, ∑ z, negMulLog (∑ a, ∑ b, ω z a b * (T a k * U k b)) := rfl
  rw [hsplit, hself]
  linarith

end Mask

end Lemmata.CommonInfoUDISJ
