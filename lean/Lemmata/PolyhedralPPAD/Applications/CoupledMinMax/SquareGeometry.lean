module

public import Lemmata.PolyhedralPPAD.Applications.CoupledMinMax.EncMain

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
Supplemental square variant of thm:minmax. The degree condition of core:matching
forces the unpadded dimension to be two modulo three. The live theorem uses
the ceiling of the square root. For the square variant we retain the
original coordinates as a prefix and extend the matching by zero.
-/

open Finset
noncomputable section
namespace Lemmata.PolyhedralPPAD.MinMax
open Superstring.BitCode Superstring.BitCode.Poly Complexity Asm OutF OutE PDBin PDDec
variable {n r : ℕ}

/-- Count incidences in a single part, with exactly one missing incidence. -/
theorem part_count (A : MatchingInstance) (c : Fin 3) :
    A.H.ne + 1 = 3 * (univ.filter fun v => A.H.part v = c).card := by
  let V := univ.filter fun v => A.H.part v = c
  have he : ∑ v ∈ V, A.H.deg v = A.H.ne := by
    calc
      _ = ∑ v ∈ V, ∑ e : Fin A.H.ne, if v ∈ A.H.edge e then 1 else 0 := by
        simp [Hypergraph3.deg]
      _ = ∑ e : Fin A.H.ne, 1 := by
        rw [sum_comm]
        refine sum_congr rfl fun e _ => ?_
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
        have hv : V.filter (fun v => v ∈ A.H.edge e) =
            (A.H.edge e).filter (fun v => A.H.part v = c) := by
          ext v; simp [V,and_comm]
        simp [hv,A.tripartite e c]
      _ = _ := by simp
  have h₂ : (∑ v ∈ V, if A.H.deg v = 2 then 1 else 0) = 1 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    simpa [V,filter_filter] using A.degrees.2 c
  change A.H.ne + 1 = 3 * V.card
  rw [← he, ← h₂, ← sum_add_distrib]
  calc
    _ = ∑ _v ∈ V, 3 := sum_congr rfl fun v _ => by
      rcases A.degrees.1 v with h|h <;> simp [h]
    _ = _ := by simp [Nat.mul_comm]

/-- In particular, literal class (1) on the whole square coordinate set is impossible. -/
theorem matching_not_square (A : MatchingInstance) (k : ℕ) : A.H.ne ≠ k^2 := by
  have he := part_count A 0
  intro hk
  have h : k^2 % 3 = 2 := by omega
  rw [Nat.pow_mod] at h
  have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases this with e|e|e <;> rw [e] at h <;> contradiction

def extra (n : ℕ) := qU n * qU n - n

lemma square_dim (n : ℕ) : n + extra n = qU n ^ 2 := by
  have h : n ≤ qU n ^ 2 := by
    rw [qU_eq]
    exact_mod_cast (ceil_sqrt_sq (n := n))
  rw [extra, ← pow_two, Nat.add_sub_of_le h]

lemma square_le (hn : 0 < n) : n + extra n ≤ 4*n := by
  rw [square_dim,qU_eq]
  exact_mod_cast (ceil_sqrt_bounds hn).2

lemma sqrt_dim (n : ℕ) : Real.sqrt (n + extra n : ℕ) = qU n := by
  rw [square_dim,Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg _)]

lemma ceil_dim (n : ℕ) : ⌈Real.sqrt (n + extra n : ℕ)⌉₊ = ⌈Real.sqrt n⌉₊ := by
  rw [sqrt_dim,Nat.ceil_natCast,qU_eq]

theorem poly_extra : Poly extra := by
  have hq : Poly qU := by
    unfold qU
    exact Poly.length.comp (filterFn (ltFn (Poly.mul.comp (snd.pair snd)) fst) Poly.range)
  exact Poly.sub.comp ((Poly.mul.comp (hq.pair hq)).pair Poly.id)

def front (x : Fin (n+r) → ℝ) : Fin n → ℝ := fun i => x (Fin.castAdd r i)
def back (x : Fin (n+r) → ℝ) : Fin r → ℝ := fun j => x (Fin.natAdd n j)

def zeroBlock (M : Matching (Fin n)) (r : ℕ) : Matching (Fin (n+r)) where
  src := Fin.append (fun i => (M.src i).map (Fin.castAdd r)) (fun _ => none)
  inj := by
    intro i j k
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · refine Fin.addCases (fun b => ?_) (fun b => ?_) j
      · simp only [Fin.append_left]
        cases ha : M.src a <;> cases hb : M.src b <;> simp
        intro h₁ h₂
        have e := Fin.castAdd_injective _ _ (h₁.trans h₂.symm)
        subst_vars
        exact M.inj _ _ _ ha hb
      simp
    simp
  sq_zero := by
    intro i j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · rw [Fin.append_left]
      cases ha : M.src a with
      | none => simp
      | some b =>
        simp only [Option.map_some,Option.some.injEq]
        rintro rfl
        simp [M.sq_zero _ _ ha]
    simp

lemma zeroBlock_apply (M : Matching (Fin n)) (x : Fin (n+r) → ℝ) :
    (zeroBlock M r).apply x = Fin.append (M.apply (front x)) (fun _ => 0) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Matching.apply,zeroBlock,Fin.append_left]
    cases M.src j <;> rfl
  simp [Matching.apply,zeroBlock]

lemma zeroBlock_pay (γ : ℝ) (M : Matching (Fin n)) (x y : Fin (n+r) → ℝ) :
    payoff γ (zeroBlock M r) x y = payoff γ M (front x) (front y) := by
  simp [payoff,zeroBlock_apply,dot,Fin.sum_univ_add,front]

lemma split_cube (x : Fin (n+r) → ℝ) :
    x ∈ cube _ ↔ front (n := n) x ∈ cube _ ∧ back (n := n) x ∈ cube _ := by
  constructor
  · intro h; exact ⟨fun _ => h _,fun _ => h _⟩
  rintro ⟨h,h'⟩ i
  exact Fin.addCases h h' i

lemma split_dist (x y : Fin (n+r) → ℝ) :
    l2 (x-y)^2 = l2 (front (n := n) x - front y)^2 + l2 (back (n := n) x - back y)^2 := by
  simp only [l2_sq,dot,Pi.sub_apply,front,back]
  rw [Fin.sum_univ_add]

lemma front_dist (x y : Fin (n+r) → ℝ) :
    l2 (front (n := n) x - front y) ≤ l2 (x-y) := by
  rw [← sq_le_sq₀ (l2_nonneg _) (l2_nonneg _),split_dist (n := n)]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma vary_dist (x : Fin (n+r) → ℝ) (z : Fin n → ℝ) :
    l2 (Fin.append z (back x) - x) = l2 (z - front x) := by
  apply (sq_eq_sq₀ (l2_nonneg _) (l2_nonneg _)).mp
  rw [split_dist (n := n)]
  simp [front,back,l2_sq,dot]

end Lemmata.PolyhedralPPAD.MinMax
