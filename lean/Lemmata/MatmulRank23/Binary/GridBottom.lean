module

public import Lemmata.MatmulRank23.Binary.CellTypes

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A B : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : B → I → F₂} {u : ShortIndex → A}

def band (g : Grid I) (k : Kind) := univ.filter (fun j => kind (cell g j) = k)

variable (h : Square g b n q u) {w : I → F₂} (hw : w ∈ rows n)

include h hw

theorem Square.band_bottom {k : Kind} (hk : k ≠ .unit) (hz : ∀ j ∉ band g k, w j = 0) :
    w ∈ baseCode g b n := by
  refine ⟨hw,LinearMap.mem_ker.mpr ?_⟩
  funext i j
  change (g 0 i * b 0 j) ⬝ᵥ w = 0
  have he (r s i j) : (g r i * b s j) ⬝ᵥ w = (g r i * w) ⬝ᵥ b s j := by simp [dotProduct,mul_right_comm]
  have hv (l) (hl : l ∈ band g k) :
      (k = .first → g 1 i l = 0) ∧ (k = .second → g 0 i l = 0) ∧
        (k = .both → g 0 i l = g 1 i l) := by
    have hh := (mem_filter.mp hl).2
    unfold kind at hh
    split_ifs at hh with h1 h0 h2 <;> subst k <;> simp
    · exact congrFun h1 i
    · exact congrFun h0 i
    · exact congrFun h2 i
  cases k with
  | unit => contradiction
  | first =>
    have hvv := h.read hw 1 1 i j
    rw [ite_eq_left rfl] at hvv
    rw [← hvv,he]
    have hh : g 1 i * w = 0 := by
      funext l
      by_cases hl : l ∈ band g .first
      · simp [(hv l hl).1 rfl]
      · simp [hz l hl]
    rw [hh,zero_dotProduct]
  | second =>
    rw [he]
    have hh : g 0 i * w = 0 := by
      funext l
      by_cases hl : l ∈ band g .second
      · simp [(hv l hl).2.1 rfl]
      · simp [hz l hl]
    rw [hh,zero_dotProduct]
  | both =>
    have hh : g 0 i * w = g 1 i * w := by
      funext l
      by_cases hl : l ∈ band g .both
      · simp [(hv l hl).2.2 rfl]
      · simp [hz l hl]
    rw [he,hh,← he,h.read hw 1 0,ite_eq_right (by decide)]

theorem Square.cell_bottom {x : Cell} (hz : ∀ j ∉ patch g x, w j = 0) :
    w ∈ baseCode g b n := by
  have he (r i j) : (g r i * b 0 j) ⬝ᵥ w = x r i * (b 0 j ⬝ᵥ w) := by
    rw [dotProduct,dotProduct,Finset.mul_sum]
    apply sum_congr rfl
    intro l _
    by_cases hl : l ∈ patch g x
    · have hh : g r i l = x r i := congrFun (congrFun (mem_filter.mp hl).2 r) i
      simp [hh,mul_assoc]
    · simp [hz l hl]
  by_cases hx : x 1 = 0
  · apply h.band_bottom hw (k := .first) (by decide)
    intro l hl
    apply hz
    intro hl'
    exact hl (mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp hl').2]; simp [kind,hx]⟩)
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hx
  refine ⟨hw,LinearMap.mem_ker.mpr ?_⟩
  funext i j
  change (g 0 i * b 0 j) ⬝ᵥ w = 0
  have hh := he 1 r j
  rw [h.read hw 1 0,ite_eq_right (by decide)] at hh
  rw [he,(mul_eq_zero.mp hh.symm).resolve_left hr,mul_zero]

end Lemmata.MatmulRank23.Binary.Code
