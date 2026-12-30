module

public import Lemmata.MatmulRank23.Binary.RowMass

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

noncomputable section

def embedAxis (r : Fin 2) : (Axis → Ext) →ₗ[Ext] (Wide → Ext) where
  toFun y p := Sum.elim (fun t : ShortIndex => if t.1 = r then y t.2 else 0) (fun _ => 0) p
  map_add' _ _ := by ext (⟨t,j⟩|j) <;> simp [ite_add_ite]
  map_smul' _ _ := by ext (⟨t,j⟩|j) <;> simp [mul_ite]

def forgetAxis : (Wide → Ext) →ₗ[Ext] (Axis → Ext) where
  toFun y i := y (.inr i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pureAxes (V : Code Ext Wide) : Code Ext Axis :=
  V.comap (embedAxis 0) ⊓ V.comap (embedAxis 1)

theorem pure_cost (V : Code Ext Wide) :
    2 * finrank Ext (pureAxes V) + finrank Ext (V.map forgetAxis) ≤ finrank Ext V := by
  let D := pureAxes V
  have he (r : Fin 2) : finrank Ext (D.map (embedAxis r)) = finrank Ext D := by
    have hi : Function.Injective (embedAxis r) := by
      intro x y h
      funext j
      simpa [embedAxis] using congrFun h (.inl (r,j))
    have hh := map_dim D (embedAxis r)
    rwa [LinearMap.ker_eq_bot.mpr hi,inf_bot_eq,finrank_bot,Nat.add_zero] at hh
  have hd : D.map (embedAxis 0) ⊓ D.map (embedAxis 1) = ⊥ := by
    rw [← disjoint_iff,Submodule.disjoint_def]
    rintro _ ⟨x,_,rfl⟩ ⟨y,_,he⟩
    have hz : x = 0 := by
      funext j
      simpa [embedAxis] using (congrFun he (.inl (0,j))).symm
    rw [hz,map_zero]
  have hl : D.map (embedAxis 0) ⊔ D.map (embedAxis 1) ≤ V ⊓ LinearMap.ker forgetAxis := by
    apply sup_le
    · rintro _ ⟨x,hx,rfl⟩; exact ⟨hx.1,rfl⟩
    · rintro _ ⟨x,hx,rfl⟩; exact ⟨hx.2,rfl⟩
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (D.map (embedAxis 0)) (D.map (embedAxis 1))
  rw [hd,finrank_bot,he,he] at hh
  have := Submodule.finrank_mono hl
  have := map_dim V forgetAxis
  unfold D at *
  omega

variable {I : Type} [Fintype I]

def wideSpan (m : Wide → I → F₂) (s : Finset I) : Code Ext Wide :=
  rows (fun j : s => extend (atPos m j.val))

omit [Fintype I] in
theorem pure_width (b : PlaneRows F₂ I) (q : Axis → I → F₂) (s : Finset I) :
    2 * finrank Ext (pureAxes (wideSpan (inputs b q) s)) + width (rows q) s ≤
      width (rows (inputs b q)) s := by
  have hh := pure_cost (wideSpan (inputs b q) s)
  have he : (wideSpan (inputs b q) s).map forgetAxis =
      rows (extend ∘ (fun j : s => atPos q j.val)) := by
    rw [wideSpan,rows,Submodule.map_span,← Set.range_comp]
    rfl
  rw [he,extend_dim,span_at] at hh
  exact hh.trans_eq ((extend_dim (fun j : s => atPos (inputs b q) j.val)).trans (span_at _ _))

end

end Lemmata.MatmulRank23.Binary.Code
