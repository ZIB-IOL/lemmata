module

public import Lemmata.MaximumRatioAugmentation.Model

@[expose] public section

/-! Port of the historical generic Padding module. Zero padding preserves the concrete exact-ratio oracle and its uniqueness. -/
namespace Lemmata.MaximumRatioAugmentation
open Finset

def padVertex {m : ℕ} (k : ℕ) (x : Vertex m) : Vertex (m+k) :=
  Fin.addCases x (fun _ => false)

def padCost {m : ℕ} (k : ℕ) (c : Fin m → ℤ) : Fin (m+k) → ℤ :=
  Fin.addCases c (fun _ => 0)

lemma padVertex_injective {m : ℕ} (k : ℕ) : Function.Injective (padVertex (m:=m) k) := by
  intro x y h
  funext i
  have hh := congrFun h (Fin.castAdd k i)
  simpa [padVertex] using hh

@[simp] lemma pad_objective {m : ℕ} (k : ℕ) (c : Fin m → ℤ) (x : Vertex m) :
    objective (padCost k c) (padVertex k x) = objective c x := by
  simp [objective, padCost, padVertex, Fin.sum_univ_add]

@[simp] lemma pad_hamming {m : ℕ} (k : ℕ) (x y : Vertex m) :
    hamming (padVertex k x) (padVertex k y) = hamming x y := by
  simp [hamming, padVertex, Fin.sum_univ_add]

@[simp] lemma pad_gain {m : ℕ} (k : ℕ) (c : Fin m → ℤ) (x y : Vertex m) :
    gain (padCost k c) (padVertex k x) (padVertex k y) = gain c x y := by
  simp [gain]

lemma UniqueRatioMax.eq_of_ratioMax {m : ℕ} {S : Finset (Vertex m)} {c : Fin m → ℤ}
    {y x z : Vertex m} (h : UniqueRatioMax S c y x) (hz : RatioMax S c y z) : z=x := by
  by_contra hzx
  have hzy : z ≠ y := by
    intro he
    have hp := hz.2.1
    simp [he, gain] at hp
  have hs := h.2.2 z hz.1 hzy hzx
  have hw := hz.2.2 x h.1
  linarith

theorem pad_uniqueRatioMax {m : ℕ} (k : ℕ) (S : Finset (Vertex m)) (c : Fin m → ℤ)
    (y x : Vertex m) (h : UniqueRatioMax S c y x) :
    UniqueRatioMax (S.image (padVertex k)) (padCost k c) (padVertex k y) (padVertex k x) := by
  classical
  refine ⟨mem_image.mpr ⟨x, h.1, rfl⟩, ?_, ?_⟩
  · simpa using h.2.1
  · intro z hz hzy hzx
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    simpa using h.2.2 w hw (fun he => hzy (congrArg (padVertex k) he))
      (fun he => hzx (congrArg (padVertex k) he))

/-- Explicit properties of a complete forced run, including feasibility of
all listed points, absence of repetitions, and terminal optimality. -/
def ForcedRatioRun {m : ℕ} (S : Finset (Vertex m)) (c : Fin m → ℤ)
    (x : ℕ → Vertex m) (T : ℕ) : Prop :=
  (∀ i ≤ T, x i ∈ S) ∧
  Set.InjOn x (Set.Iic T) ∧
  (∀ i < T, UniqueRatioMax S c (x i) (x (i+1))) ∧
  (∀ z ∈ S, objective c z ≤ objective c (x T))

/-- Any exact-ratio run from the same start follows every available forced step. -/
lemma ForcedRatioRun.agrees_prefix {m : ℕ} {S : Finset (Vertex m)} {c : Fin m → ℤ}
    {x : ℕ → Vertex m} {T : ℕ} (h : ForcedRatioRun S c x T)
    (y : ℕ → Vertex m) (U : ℕ) (hy0 : y 0=x 0)
    (hsteps : ∀ i < U, RatioMax S c (y i) (y (i+1))) (hUT : U ≤ T) :
    ∀ i ≤ U, y i=x i := by
  intro i
  induction i with
  | zero => intro _; exact hy0
  | succ i ih =>
    intro hi
    have hiU : i < U := by omega
    have hs := hsteps i hiU
    rw [ih (by omega)] at hs
    exact (h.2.2.1 i (by omega)).eq_of_ratioMax hs

/-- A complete exact-ratio run cannot stop earlier, regardless of its tie rule. -/
theorem ForcedRatioRun.length_le_of_terminal_run {m : ℕ} {S : Finset (Vertex m)}
    {c : Fin m → ℤ} {x : ℕ → Vertex m} {T : ℕ} (h : ForcedRatioRun S c x T)
    (y : ℕ → Vertex m) (U : ℕ) (hy0 : y 0=x 0)
    (hsteps : ∀ i < U, RatioMax S c (y i) (y (i+1)))
    (hterminal : ∀ z ∈ S, objective c z ≤ objective c (y U)) : T ≤ U := by
  by_contra hnot
  have hUT : U < T := by omega
  have he := h.agrees_prefix y U hy0 hsteps (le_of_lt hUT) U le_rfl
  have hg := (h.2.2.1 U hUT).2.1
  have ho := hterminal (x (U+1)) (h.1 (U+1) (by omega))
  rw [he] at ho
  unfold gain at hg
  linarith

lemma ForcedRatioRun.pad {m : ℕ} {S : Finset (Vertex m)} {c : Fin m → ℤ}
    {x : ℕ → Vertex m} {T : ℕ} (h : ForcedRatioRun S c x T) (k : ℕ) :
    ForcedRatioRun (S.image (padVertex k)) (padCost k c) (fun i => padVertex k (x i)) T := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    exact mem_image.mpr ⟨x i, h.1 i hi, rfl⟩
  · intro i hi j hj hij
    exact h.2.1 hi hj (padVertex_injective k hij)
  · intro i hi
    exact pad_uniqueRatioMax k S c (x i) (x (i+1)) (h.2.2.1 i hi)
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    simpa using h.2.2.2 w hw

end Lemmata.MaximumRatioAugmentation
