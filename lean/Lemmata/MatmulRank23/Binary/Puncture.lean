module

public import Lemmata.MatmulRank23.Binary.Multiplier

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {k I A : Type} [Field k]

def restrict (k : Type) [Field k] (s : Finset I) : (I → k) →ₗ[k] (s → k) where
  toFun x j := x j.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev puncture (C : Code k I) (s : Finset I) : Code k s := C.map (restrict k s)

noncomputable abbrev width (C : Code k I) (s : Finset I) := finrank k (puncture C s)

theorem puncture_rows (m : A → I → k) (s : Finset I) :
    puncture (rows m) s = rows (fun i j => m i j.val) := by
  rw [puncture, rows, Submodule.map_span, ← Set.range_comp]
  rfl

theorem mem_puncture {C : Code k I} {s : Finset I} {x : s → k} :
    x ∈ puncture C s ↔ ∃ y ∈ C, ∀ j : s, y j.val = x j := by
  rw [puncture, Submodule.mem_map]
  simp only [funext_iff, restrict, LinearMap.coe_mk, AddHom.coe_mk]

theorem width_le_card (C : Code k I) (s : Finset I) : width C s ≤ s.card := by
  simpa [finrank_pi] using (puncture C s).finrank_le

variable [Fintype I]

theorem width_le (C : Code k I) (s : Finset I) : width C s ≤ finrank k C :=
  Submodule.finrank_map_le _ _

theorem width_exact {C : Code k I} {s : Finset I}
    (h : ∀ x ∈ C, (∀ j ∈ s, x j = 0) → x = 0) : width C s = finrank k C := by
  have he : C ⊓ LinearMap.ker (restrict k s) = ⊥ := by
    rw [← disjoint_iff, Submodule.disjoint_def]
    intro x hx hz
    exact h x hx (fun j hj => congrFun (show restrict k s x = 0 from hz) ⟨j,hj⟩)
  have := map_dim C (restrict k s)
  rwa [he, finrank_bot, Nat.add_zero] at this

@[simp] theorem width_univ (C : Code k I) : width C univ = finrank k C :=
  width_exact fun _ _ h => funext fun j => h j (mem_univ _)

theorem width_mono (C : Code k I) {s t : Finset I} (h : s ⊆ t) : width C s ≤ width C t := by
  have he : C ⊓ LinearMap.ker (restrict k t) ≤ C ⊓ LinearMap.ker (restrict k s) := by
    refine inf_le_inf_left _ ?_
    intro x hx
    apply LinearMap.mem_ker.mpr
    exact funext fun j => congrFun (show restrict k t x = 0 from hx) ⟨j,h j.property⟩
  have := Submodule.finrank_mono he
  have := map_dim C (restrict k s)
  have := map_dim C (restrict k t)
  unfold width puncture
  omega

theorem width_union [DecidableEq I] (C : Code k I) (s t : Finset I) :
    width C (s ∪ t) ≤ width C s + width C t := by
  let U := C ⊓ LinearMap.ker (restrict k s)
  have he : U ⊓ LinearMap.ker (restrict k t) = C ⊓ LinearMap.ker (restrict k (s ∪ t)) := by
    have hz (v : Finset I) (x : I → k) :
        x ∈ LinearMap.ker (restrict k v) ↔ ∀ i ∈ v, x i = 0 := by
      rw [LinearMap.mem_ker]
      exact ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h i i.property⟩
    ext x
    simp only [U,Submodule.mem_inf,hz,mem_union,or_imp,forall_and,and_assoc]
  have hl := map_dim U (restrict k t)
  rw [he] at hl
  have hm := Submodule.finrank_mono
    (Submodule.map_mono (f := restrict k t) (show U ≤ C from inf_le_left))
  have := map_dim C (restrict k s)
  have := map_dim C (restrict k (s ∪ t))
  unfold U at hl hm
  unfold width puncture
  omega

omit [Fintype I] in
theorem restricted_dot (x y : I → k) (s : Finset I) :
    restrict k s x ⬝ᵥ restrict k s y = ∑ i ∈ s, x i * y i := sum_coe_sort s (fun i => x i * y i)

end Lemmata.MatmulRank23.Binary.Code
