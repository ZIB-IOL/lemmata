module

public import Lemmata.MatmulRank23.Binary.Seven
public import Lemmata.MatmulRank23.Binary.Hyperplane

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Finset Module

variable {a : Labels} {s : Positions} {d : Bool} {x : Test}

def testing (a : Labels) (s : Positions) := (Code.restrict F₂ s).comp (encode a)

theorem testing_ker (a : Labels) (s : Positions) : LinearMap.ker (testing a s) = K a s := by
  ext x
  rw [LinearMap.mem_ker, mem_K]
  exact ⟨fun h j hj => congrFun h ⟨j,hj⟩,fun h => funext fun j => h j j.property⟩

theorem testing_dim (a : Labels) (s : Positions) (S : Space) :
    finrank F₂ (S.map (testing a s)) + dim (S ⊓ K a s) = dim S := by
  have := map_dim S (testing a s)
  rwa [testing_ker] at this

theorem testing_small (hx : rk x = 1) (hs : K a s ≤ block d x) (hr : (rowsOn a s).rank ≤ 4) :
    finrank F₂ ((block d x).map (testing a s)) ≤ 1 := by
  have hh := testing_dim a s (block d x)
  rw [inf_eq_right.mpr hs] at hh
  have := K_dim a s
  have := block_dim d x
  omega

theorem unique_word {I : Type} [Fintype I] {C : Code F₂ I} (hc : finrank F₂ C ≤ 1)
    {w z : I → F₂} (hw : w ∈ C) (hz : z ∈ C) (hn : w ≠ 0) (hn' : z ≠ 0) : w = z := by
  classical
  by_contra he
  let W : C := ⟨w,hw⟩
  let Z : C := ⟨z,hz⟩
  have h1 : W ≠ 0 := fun h => hn (congrArg Subtype.val h)
  have h2 : Z ≠ 0 := fun h => hn' (congrArg Subtype.val h)
  have h3 : W ≠ Z := fun h => he (congrArg Subtype.val h)
  have h4 : ({W,Z,0} : Finset C).card ≤ Fintype.card C := card_le_univ _
  rw [binary_size,card_insert_of_notMem (by simp [h3,h1]),
    card_insert_of_notMem (by simp [h2]),card_singleton] at h4
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hc
  omega

theorem constant_entry {I : Type} [Fintype I] {C : Code F₂ I} (hc : finrank F₂ C ≤ 1)
    {j l : I} (hj : ∃ w ∈ C, w j ≠ 0) (hl : ∃ w ∈ C, w l ≠ 0)
    {w : I → F₂} (hw : w ∈ C) : w j = w l := by
  by_cases hn : w = 0
  · rw [hn]; rfl
  obtain ⟨v,hv,hv'⟩ := hj
  obtain ⟨z,hz,hz'⟩ := hl
  have h1 := unique_word hc hv hw (fun h => hv' (congrFun h j)) hn
  have h2 := unique_word hc hz hw (fun h => hz' (congrFun h l)) hn
  subst v z
  exact ((bits _).resolve_left hv').trans ((bits _).resolve_left hz').symm

end Lemmata.MatmulRank23.Binary
