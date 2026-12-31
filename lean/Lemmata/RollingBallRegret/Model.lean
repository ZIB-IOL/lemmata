module

public import Lemmata.RollingBallRegret.Statement
public import Mathlib.Tactic

/-! Linearization and changes of origin preserve the observable protocol. -/

@[expose] public section
namespace Lemmata.RollingBallRegret

open Finset
open scoped RealInnerProductSpace

variable {n m : ℕ} {a : Space n} {D L r : ℝ} {T : ℕ}

def Strategy.LinearBound (A : Strategy (Space n) m) (a : Space n) (D L r : ℝ)
    (T : ℕ) (bound : ℝ) : Prop :=
  ∀ (C : Body a D r) (O : Oracle C) (ω : ℕ → Round (Space n) m), A.Consistent O ω T →
    (∀ t < T, ‖(ω t).2‖ ≤ L) → ∀ u ∈ C.carrier,
      ∑ t ∈ range T, ⟪(ω t).2, A.position a ω t - u⟫ ≤ bound

theorem Strategy.guarantees_of_linear {A : Strategy (Space n) m} {b : ℝ}
    (hb : A.LinearBound a D L r T b) : A.Guarantees a D L r T b := by
  intro C O ω hω f _ hL hgrad u hu
  exact (sum_le_sum (fun t ht => hgrad t (mem_range.mp ht) u hu)).trans (hb C O ω hω hL u hu)

/-- The uniform comparator statement bounds the exact supremum in the paper. -/
theorem Strategy.regret_le {A : Strategy (Space n) m} {bound : ℝ} (h : A.Guarantees a D L r T bound)
    (C : Body a D r) (O : Oracle C) (ω : ℕ → Round (Space n) m) (hc : A.Consistent O ω T)
    (f : ℕ → Space n → ℝ) (hf : ∀ t < T, ConvexOn ℝ C.carrier (f t))
    (hg : ∀ t < T, ‖(ω t).2‖ ≤ L)
    (hsub : ∀ t < T, ∀ u ∈ C.carrier, f t (A.position a ω t)-f t u ≤ ⟪(ω t).2,A.position a ω t-u⟫) :
    (⨆ u : C.carrier, ∑ t ∈ range T, (f t (A.position a ω t)-f t u.val)) ≤ bound := by
  let : Nonempty C.carrier := ⟨⟨a,C.anchor_mem⟩⟩
  exact ciSup_le fun u => h C O ω hc f hf hg hsub u.val u.property

/-- Anchor-only play is sufficient for the two initialization rounds. -/
def Strategy.anchor (a : Space n) (m : ℕ) : Strategy (Space n) m where
  query _ _ _ := 0
  play _ _ := a
  measurable_query _ _ := measurable_const
  measurable_play _ := measurable_const

@[simp] theorem Strategy.position_anchor (ω : ℕ → Round (Space n) m) (t : ℕ) :
    (Strategy.anchor a m).position a ω t = a := by simp [Strategy.position, Strategy.anchor]

theorem Strategy.anchor_certified : (Strategy.anchor a m).Certified a D r :=
  fun C _ ω t _ => (position_anchor ω t).symm ▸ C.anchor_mem

theorem anchor_bound (hL : 0 ≤ L) : (Strategy.anchor a m).LinearBound a D L r T (T * (L*D)) := by
  intro C _ ω _ hg u hu
  calc
    _ ≤ ∑ _t ∈ range T, L * D := by
      apply sum_le_sum; intro t ht; rw [Strategy.position_anchor]
      exact (real_inner_le_norm ..).trans (mul_le_mul (hg t (mem_range.mp ht))
        (C.diameter _ C.anchor_mem _ hu) (norm_nonneg _) hL)
    _ = _ := by simp

/-- Subtract d from every location, taking the old anchor a to b. -/
noncomputable def Body.recenter (C : Body a D r) {d b : Space n} (h : d + b = a) :
    Body b D r where
  carrier := (fun x => d + x) ⁻¹' C.carrier
  compact := by
    have he : (fun x => d + x) ⁻¹' C.carrier = (fun x => x - d) '' C.carrier := by
      ext x
      constructor
      · intro hx; exact ⟨d + x, hx, by abel_nf⟩
      · rintro ⟨y, hy, rfl⟩; simpa [add_comm d, Set.mem_preimage] using hy
    rw [he]; exact C.compact.image (continuous_id.sub continuous_const)
  convex := by
    intro x hx y hy s t hs ht hst
    have h := C.convex hx hy hs ht hst
    change s • (d+x) + t • (d+y) ∈ C.carrier at h
    change d + (s • x + t • y) ∈ C.carrier
    rwa [smul_add, smul_add, add_add_add_comm, ← add_smul, hst, one_smul] at h
  anchor_mem := by
    change d + b ∈ C.carrier
    rw [h]
    exact C.anchor_mem
  diameter x hx y hy := by simpa using C.diameter (d+x) hx (d+y) hy
  rolling := by
    intro z hz v hv hmax b hb
    change d + (z - r • v + b) ∈ C.carrier
    rw [show d + (z - r • v + b) = d + z - r • v + b by abel]
    apply C.rolling (d+z) hz v hv _ b hb
    intro x hx
    have hmem : d + (x-d) ∈ C.carrier := by simpa [add_comm d] using hx
    have h := hmax (x-d) hmem
    simp only [inner_sub_right, inner_add_right] at h ⊢
    linarith

noncomputable def Oracle.recenter {C : Body a D r} (O : Oracle C)
    {d b : Space n} (h : d + b = a) : Oracle (C.recenter h) where
  answer q := O.answer q - d
  feasible q := by
    change d + (O.answer q - d) ∈ C.carrier
    simpa [add_comm d] using O.feasible q
  minimizes q u hu := by
    have h := O.minimizes q (d+u) hu
    simp only [inner_sub_right, inner_add_right] at h ⊢
    linarith
  at_zero := by rw [O.at_zero, ← h, add_sub_cancel_left]

noncomputable def Body.atOrigin (C : Body a D r) : Body (0 : Space n) D r :=
  C.recenter (add_zero a)

noncomputable def Oracle.atOrigin {C : Body a D r} (O : Oracle C) : Oracle C.atOrigin :=
  O.recenter (add_zero a)

def relativeRound (a : Space n) (row : Round (Space n) m) : Round (Space n) m :=
  (fun j => row.1 j - a, row.2)

@[fun_prop] theorem measurable_relativeRound : Measurable (@relativeRound n m a) := by
  unfold relativeRound; fun_prop

noncomputable def Strategy.translate (A : Strategy (Space n) m) (a : Space n) :
    Strategy (Space n) m where
  query t j x := A.query t j (fun s => relativeRound a (x.1 s), fun i => x.2 i - a)
  play t x := a + A.play t (fun s => relativeRound a (x.1 s), fun j => x.2 j - a)
  measurable_query t j := (A.measurable_query t j).comp (by fun_prop)
  measurable_play t := measurable_const.add ((A.measurable_play t).comp (by fun_prop))

theorem Strategy.consistent_recenter {A : Strategy (Space n) m} {C : Body a D r} {O : Oracle C}
    {d b : Space n} (hd : d + b = a)
    {ω : ℕ → Round (Space n) m} {k : ℕ} (h : (A.translate d).Consistent O ω k) :
    A.Consistent (O.recenter hd) (relativeRound d ∘ ω) k := by
  intro t ht j
  by_cases hz : t = 0
  · have eq : a - d = b := by rw [← hd, add_sub_cancel_left]
    simpa [Function.comp_apply, relativeRound, hz, eq] using congrArg (· - d) (h t ht j)
  · simpa [Function.comp_apply, relativeRound, hz, translate, Oracle.recenter] using
      congrArg (· - d) (h t ht j)

theorem Strategy.consistent_origin {A : Strategy (Space n) m} {C : Body a D r} {O : Oracle C}
    {ω : ℕ → Round (Space n) m} {k : ℕ} (h : (A.translate a).Consistent O ω k) :
    A.Consistent O.atOrigin (relativeRound a ∘ ω) k := by
  exact consistent_recenter (add_zero a) h

theorem Strategy.position_translate (A : Strategy (Space n) m) (a : Space n)
    (ω : ℕ → Round (Space n) m) (t : ℕ) :
    (A.translate a).position a ω t = a + A.position 0 (relativeRound a ∘ ω) t := by
  by_cases ht : t = 0 <;> simp [position, translate, ht, relativeRound, Function.comp_apply]

theorem Strategy.translate_certified {A : Strategy (Space n) m}
    (h : A.Certified 0 D r) : (A.translate a).Certified a D r := by
  intro C O ω t hω
  rw [position_translate]
  exact h C.atOrigin O.atOrigin _ t (consistent_origin hω)

theorem Strategy.translate_bound {A : Strategy (Space n) m} {b : ℝ}
    (h : A.LinearBound 0 D L r T b) : (A.translate a).LinearBound a D L r T b := by
  intro C O ω hω hg u hu
  have hum : u-a ∈ C.atOrigin.carrier := by
    change a + (u - a) ∈ C.carrier
    simpa [add_comm a] using hu
  have he := h C.atOrigin O.atOrigin _ (consistent_origin hω) hg (u-a) hum
  refine le_trans (le_of_eq (sum_congr rfl fun t _ => ?_)) he
  rw [position_translate]
  change ⟪(ω t).2, _⟫ = ⟪(ω t).2, _⟫
  congr 1; abel

end Lemmata.RollingBallRegret
