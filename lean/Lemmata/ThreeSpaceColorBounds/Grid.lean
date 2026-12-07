module

public import Lemmata.ThreeSpaceColorBounds.Slab

/-! # Eight colors for the cubic-grid projections with denominators up to 70 -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Grid
open Lemmata.ThreeSpaceColoring
open scoped Classical
abbrev Point := Fin 3 → ℤ

def sqDist (x y : Point) : ℤ :=
  (x 0-y 0)^2 + (x 1-y 1)^2 + (x 2-y 2)^2

private def bit (n : ℤ) : Fin 2 := ⟨(n%2).toNat, by omega⟩
private theorem bit_eq {n m : ℤ} (h : bit n = bit m) : n%2=m%2 := by
  have H := congrArg Fin.val h
  change (n%2).toNat = (m%2).toNat at H
  omega

private theorem sq_four (n : ℤ) : n^2%4 = n%2 := by
  obtain ⟨k,rfl|rfl⟩ := Int.even_or_odd' n
  · rw [show (2*k)^2=4*k^2 by ring]; omega
  · rw [show (2*k+1)^2=4*(k^2+k)+1 by ring]; omega

private theorem sq_eight (n : ℤ) : n^2%8=0 ∨ n^2%8=1 ∨ n^2%8=4 := by
  have repr : n=4*(n/4)+n%4 := by omega
  generalize he : n/4=k at repr
  have : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
  rcases this with H|H|H|H <;> rw [H] at repr <;> rw [repr] <;> ring_nf <;> omega

private theorem bits_of_four (x y : Point) (h : sqDist x y%4=0) :
    ∀ j, (x j-y j)%2=0 := by
  dsimp [sqDist] at h
  have a := sq_four (x 0-y 0)
  have b := sq_four (x 1-y 1)
  have c := sq_four (x 2-y 2)
  intro j
  fin_cases j <;> dsimp <;> omega

private def halve (x : Point) : Point := fun j => x j / 2

private theorem halve_dist (x y : Point) (h : sqDist x y%4=0) :
    4*sqDist (halve x) (halve y) = sqDist x y := by
  have H (j) : x j-y j=2*(halve x j-halve y j) := by
    have := bits_of_four x y h j
    dsimp [halve]
    omega
  dsimp only [sqDist]
  rw [H 0,H 1,H 2]
  ring

private def parity (x : Point) := bit (x 0 + x 1 + x 2)
private def lastBits (x : Point) := (bit (x 1), bit (x 2))

private theorem odd_dist {x y : Point} (h : sqDist x y%2=1) : parity x ≠ parity y := by
  intro he
  have H := bit_eq he
  dsimp [sqDist] at h
  have a := sq_four (x 0-y 0)
  have b := sq_four (x 1-y 1)
  have c := sq_four (x 2-y 2)
  omega

private theorem two_bits {x y : Point} (h : 2 ≤ sqDist x y%4) : lastBits x ≠ lastBits y := by
  intro he
  have H₁ := bit_eq (congrArg Prod.fst he)
  have H₂ := bit_eq (congrArg Prod.snd he)
  dsimp [sqDist] at h
  have a := sq_four (x 0-y 0)
  have b := sq_four (x 1-y 1)
  have c := sq_four (x 2-y 2)
  omega

private theorem not_seven (x y : Point) : sqDist x y%8 ≠ 7 := by
  dsimp [sqDist]
  rcases sq_eight (x 0-y 0) with h|h|h <;>
    rcases sq_eight (x 1-y 1) with g|g|g <;>
    rcases sq_eight (x 2-y 2) with k|k|k <;> omega

/-- A positive, integral squared distance on the integer lattice needs at most
four colors. Repeated division by four accounts for the higher binary digits. -/
theorem one_length (N : ℕ) : ∃ c : Point → Fin 2 × Fin 2, ∀ x y,
    0 < sqDist x y → sqDist x y=N → c x ≠ c y := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hz : N=0
    · exact ⟨fun _ => (0,0), fun _ _ hp he => by omega⟩
    by_cases hf : N%4=0
    · obtain ⟨c,hc⟩ := ih (N/4) (by omega)
      refine ⟨c ∘ halve,fun x y hp he => hc _ _ ?_ ?_⟩ <;>
        have H := halve_dist x y (by omega) <;> omega
    by_cases ho : N%2=1
    · exact ⟨fun x => (parity x,0),fun _ _ _ he hh => odd_dist (by omega) (congrArg Prod.fst hh)⟩
    · exact ⟨lastBits,fun _ _ _ he => two_bits (by omega)⟩

/-- A positive integral distance, before squaring, admits a two-coloring of its
integer lattice graph in three dimensions. -/
theorem square_length (m : ℕ) (hm : 0 < m) : ∃ c : Point → Fin 2, ∀ x y,
    sqDist x y = (m:ℤ)^2 → c x ≠ c y := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases he : m%2=0
    · let q := m/2
      have hq : 0 < q := by dsimp [q]; omega
      obtain ⟨c,hc⟩ := ih q (by dsimp [q]; omega) hq
      have eq : (m:ℤ)^2 = 4*(q:ℤ)^2 := by
        have : (m:ℤ) = 2*(q:ℤ) := by dsimp [q]; omega
        rw [this]; ring
      refine ⟨c ∘ halve,fun x y hxy => hc _ _ ?_⟩
      have H := halve_dist x y (by rw [hxy,eq]; omega)
      omega
    · refine ⟨parity,fun x y hxy => odd_dist ?_⟩
      have H := sq_four (m:ℤ)
      omega

/-- Three consecutive squared grid lengths ending at a square admit a common
eight-coloring. Positive squared distances also cover the small denominators. -/
theorem three_lengths (m : ℕ) (hm : 0 < m) : ∃ c : Point → Fin 8, ∀ x y,
    0 < sqDist x y → (m:ℤ)^2-2 ≤ sqDist x y → sqDist x y ≤ (m:ℤ)^2 → c x ≠ c y := by
  classical
  obtain ⟨d,hd⟩ := square_length m hm
  let e : (Fin 2 × (Fin 2 × Fin 2)) ≃ Fin 8 := Fintype.equivOfCardEq (by decide)
  by_cases he : m%2=0
  · refine ⟨fun x => e (d x,lastBits x),fun x y _ hlo hhi hh => ?_⟩
    have H := e.injective hh
    by_cases h : sqDist x y=(m:ℤ)^2
    · exact hd _ _ h (congrArg Prod.fst H)
    · apply two_bits (x := x) (y := y) _ (congrArg Prod.snd H)
      have := sq_four (m:ℤ)
      omega
  · let N := m^2-1
    obtain ⟨c,hc⟩ := one_length N
    refine ⟨fun x => e (d x,c x),fun x y hp hlo hhi hh => ?_⟩
    have H := e.injective hh
    by_cases h : sqDist x y=(m:ℤ)^2
    · exact hd _ _ h (congrArg Prod.fst H)
    · have hsq : (m:ℤ)^2%8=1 := by
        have hf := sq_four (m:ℤ)
        rcases sq_eight (m:ℤ) with h|h|h <;> omega
      have HN : (N:ℤ) = (m:ℤ)^2-1 := by
        have hn : 1 ≤ m^2 := Nat.one_le_pow _ _ hm
        dsimp [N]
        simp [Nat.cast_sub hn]
      exact hc _ _ hp (by have := not_seven x y; omega) (congrArg Prod.snd H)

/-- The slab certificate cannot be realized by a drawing whose first three
coordinates are on a cubic grid of denominator at most 70. This gives an actual
eight-coloring, including for infinitely many vertices and edges. -/
theorem eight_of_slab_grid {V E : Type*} (p : V → NineSpace) (src dst : E → V)
    (hs : ∀ v, inSlab (p v)) (hedge : ∀ e, dist (p (src e)) (p (dst e)) = 1)
    (m : ℕ) (hm : 0 < m) (hm' : m ≤ 70) (g : V → Point)
    (hgrid : ∀ v j, (p v) (.inl j) = (g v j : ℝ)/m) :
    ∃ c : V → Fin 8, ∀ e, c (src e) ≠ c (dst e) := by
  obtain ⟨c,hc⟩ := three_lengths m hm
  refine ⟨c ∘ g, fun e => ?_⟩
  let x := src e
  let y := dst e
  let d := dist (project (p x)) (project (p y))
  have mm : 0 < (m:ℝ) := by exact_mod_cast hm
  have id : (sqDist (g x) (g y) : ℝ) = (m:ℝ)^2*d^2 := by
    dsimp [d]
    rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
    simp [project, sqDist, hgrid, Real.dist_eq, sq_abs]
    field_simp
  obtain ⟨lo,hi⟩ := projected_bounds (hs x) (hs y) (hedge e)
  change 9994/10000 ≤ d^2 at lo
  change d ≤ 1 at hi
  have hd : 0 ≤ d := dist_nonneg
  have upper : (sqDist (g x) (g y) : ℝ) ≤ (m:ℝ)^2 := by
    rw [id]; nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ hd hi (n:=2)) (sq_nonneg (m:ℝ))]
  have m70 : (m:ℝ)^2 ≤ 70^2 := pow_le_pow_left₀ mm.le (by exact_mod_cast hm') _
  have low : (m:ℝ)^2-3 < (sqDist (g x) (g y) : ℝ) := by
    rw [id]; nlinarith [mul_le_mul_of_nonneg_left lo (sq_nonneg (m:ℝ))]
  have pos : 0 < (sqDist (g x) (g y) : ℝ) := by rw [id]; exact mul_pos (sq_pos_of_pos mm) (by linarith)
  change c (g x) ≠ c (g y)
  apply hc
  · exact_mod_cast pos
  · have hh : (m:ℤ)^2-3 < sqDist (g x) (g y) := by exact_mod_cast low
    omega
  · exact_mod_cast upper

end Lemmata.ThreeSpaceColorBounds.Grid
