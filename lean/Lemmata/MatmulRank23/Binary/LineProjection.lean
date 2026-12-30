module

public import Lemmata.MatmulRank23.Binary.Groups

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] {q : Axis → I → F₂} {D R : Code F₂ I} {r : I → F₂}

def cutCode (D : Code F₂ I) (r : I → F₂) := D ⊓ LinearMap.ker (LinearMap.mulLeft F₂ (1-r))

def spread (D : Code F₂ I) (r : I → F₂) := D.map (LinearMap.mulLeft F₂ r)

omit [Fintype I] in
theorem mem_cutCode {w} : w ∈ cutCode D r ↔ w ∈ D ∧ r * w = w := by
  rw [cutCode,Submodule.mem_inf,LinearMap.mem_ker]
  change _ ∧ (1-r) * w = 0 ↔ _
  rw [sub_mul,one_mul,sub_eq_zero,eq_comm]

omit [Fintype I] in
theorem bit_idem (r : I → F₂) : r * r = r := by
  funext i
  rcases bits (r i) with h|h <;> simp [h]

omit [Fintype I] in
theorem spread_in (hr : r ∈ rows q) : spread D r ≤ cutCode (rows q * D) r := by
  rintro _ ⟨w,hw,rfl⟩
  exact mem_cutCode.mpr ⟨Submodule.mul_mem_mul hr hw,by
    change r * (r * w) = r * w
    rw [← mul_assoc,bit_idem]⟩

omit [Fintype I] in
theorem cutCode_product (q : Axis → I → F₂) (D : Code F₂ I) (r : I → F₂) :
    rows q * cutCode D r ≤ cutCode (rows q * D) r := by
  apply mul_rows_le
  intro i w hw
  exact mem_cutCode.mpr ⟨Submodule.mul_mem_mul (row_mem _ i) hw.1,
    by rw [mul_left_comm,(mem_cutCode.mp hw).2]⟩

theorem spread_dim (D : Code F₂ I) (r : I → F₂) :
    finrank F₂ (spread D r) + finrank F₂ (cutCode D (1-r)) = finrank F₂ D := by
  unfold cutCode spread
  rw [sub_sub_cancel]
  exact map_dim D _

theorem spread_growth (hq : Covers q) (D : Code F₂ I) (r : I → F₂) :
    finrank F₂ (spread D r) ≤ finrank F₂ (spread (rows q * D) r) := by
  refine (hq.product _).trans (Submodule.finrank_mono (mul_rows_le ?_))
  rintro i _ ⟨w,hw,rfl⟩
  exact ⟨_,Submodule.mul_mem_mul (row_mem _ i) hw,mul_left_comm _ _ _⟩

theorem cutCode_gap {w} (hw : w ∈ R) (hne : r * w ∉ R) :
    finrank F₂ (cutCode R r) + finrank F₂ (cutCode R (1-r)) < finrank F₂ R := by
  have hh : cutCode R r < spread R r := by
    refine lt_of_le_not_ge (fun x hx => ⟨_,hx.1,(mem_cutCode.mp hx).2⟩) ?_
    exact fun h => hne (h (show r*w ∈ spread R r from ⟨w,hw,rfl⟩)).1
  have := Submodule.finrank_lt_finrank_of_lt hh
  have := spread_dim R r
  omega

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] {q : Axis → I → F₂} {D R : Code F₂ I} {r : I → F₂}

theorem projection_gap (hq : Covers q) (hr : r ∈ rows q) (hR : R = rows q * D)
    (hd : finrank F₂ R ≤ finrank F₂ D + 1)
    {w} (hw : w ∈ R) (hne : r * w ∉ R) :
    cutCode R r = spread D r ∧ Stable q (cutCode D (1-r)) ∧
    finrank F₂ (cutCode R r) ≤ finrank F₂ (cutCode D r) + 1 ∧
    finrank F₂ D ≤ finrank F₂ (cutCode D r) + finrank F₂ (cutCode D (1-r)) + 1 := by
  subst R
  have h1 := cutCode_gap hw hne
  have h2 := Submodule.finrank_mono (spread_in (D := D) hr)
  have h3 := hq.product (cutCode D (1-r))
  have h4 := Submodule.finrank_mono (cutCode_product q D (1-r))
  have h5 := spread_dim D r
  have h6 := spread_dim D (1-r)
  have h7 := spread_dim (rows q * D) (1-r)
  rw [sub_sub_cancel] at h6 h7
  have h8 := spread_growth hq D (1-r)
  refine ⟨(Submodule.eq_of_le_of_finrank_le (spread_in hr) (by omega)).symm,
    fun i _ hx => hq.split (by omega) i hx,by omega,by omega⟩

omit [Fintype I] in
theorem code_cross (h : ¬Stable q (rows q * D)) :
    ∃ i j w, w ∈ D ∧ q i * (q j * w) ∉ rows q * D := by
  by_contra! hh
  apply h
  intro i
  have he : rows q * D ≤ (rows q * D).comap (LinearMap.mulLeft F₂ (q i)) :=
    mul_rows_le (fun j w hw => hh i j w hw)
  exact fun _ hx => he hx

theorem hyperplane_unique (hd : finrank F₂ R ≤ finrank F₂ D + 1)
    (h : D ≤ R) {U : Code F₂ I} (hu : D ≤ U) {w} (hw : w ∈ R) (hne : w ∉ U) :
    R ⊓ U ≤ D := by
  have hl := Submodule.finrank_lt_finrank_of_lt
    (show R ⊓ U < R from lt_of_le_not_ge inf_le_left (fun hh => hne (hh hw).2))
  exact (Submodule.eq_of_le_of_finrank_le (le_inf h hu) (by omega)).ge

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] {q : Axis → I → F₂} {D R : Code F₂ I} {r : I → F₂}

omit [Fintype I] in
theorem double_mul {t : I → F₂} {w} (ht : t ∈ rows q) (hw : w ∈ cutCode D r) :
    t * w ∈ cutCode (rows q * D) r :=
  mem_cutCode.mpr ⟨Submodule.mul_mem_mul ht hw.1,by rw [mul_left_comm,(mem_cutCode.mp hw).2]⟩

theorem side_stable {t : I → F₂} {x} (ht : t ∈ rows q)
    (hx : x ∈ cutCode (rows q * D) r) (hne : t * x ∉ rows q * D)
    (hd : finrank F₂ (cutCode (rows q * D) r) ≤ finrank F₂ (cutCode D r) + 1)
    (hr : r ∈ rows q) : Stable q (cutCode D r) := by
  let R := rows q * D
  let A := cutCode D r
  let B := cutCode R r
  have ha : A ≤ B := fun w hw => spread_in hr ⟨w,hw.1,(mem_cutCode.mp hw).2⟩
  have key (s) (hs : s ∈ rows q) (hh : s * x ∉ R) (y) (hy : y ∈ B) (hz : s * y ∈ R) :
      y ∈ A :=
    hyperplane_unique hd ha (U := R.comap (LinearMap.mulLeft F₂ s))
      (fun _ hw => (double_mul hs hw).1) hx hh ⟨hy,hz⟩
  intro i w hw
  have he (s) (hs : s ∈ rows q) (hh : s * x ∉ R) : s * w ∈ A :=
    key s hs hh _ (double_mul hs hw) (by rw [← mul_assoc,bit_idem];exact (double_mul hs hw).1)
  have hi := row_mem q i
  by_cases hh : q i * x ∈ R
  · have hs : (q i + t) * x ∉ R := by
      rw [add_mul]
      exact fun he => hne (by simpa using R.sub_mem he hh)
    have h1 := he (q i + t) ((rows q).add_mem hi ht) hs
    rw [add_mul] at h1
    simpa using A.sub_mem h1 (he t ht hne)
  exact he _ hi hh

theorem crossing_cut (hq : Covers q) (hd : finrank F₂ (rows q * D) ≤ finrank F₂ D + 1)
    (hh : ¬Stable q (rows q * D)) :
    ∃ r : I → F₂, Stable q (cutCode D r) ∧ Stable q (cutCode D (1-r)) ∧
      finrank F₂ D ≤ finrank F₂ (cutCode D r) + finrank F₂ (cutCode D (1-r)) + 1 := by
  obtain ⟨i,j,w,hw,hne⟩ := code_cross hh
  have hi := row_mem q i
  have hj := row_mem q j
  obtain ⟨he,h0,hl,hr⟩ := projection_gap hq hi rfl hd (Submodule.mul_mem_mul hj hw) hne
  rw [mul_left_comm] at hne
  exact ⟨q i,side_stable hj (r := q i) (x := q i * w)
    (by rw [he];exact ⟨w,hw,rfl⟩) hne hl hi,h0,hr⟩

end Lemmata.MatmulRank23.Binary.Code
