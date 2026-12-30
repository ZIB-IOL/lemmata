module

public import Lemmata.MatmulRank23.Binary.BeamSum

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

abbrev Wide := ShortIndex ⊕ Axis
abbrev SplitIndex := Fin 2 × ShortIndex

def removePhysical : (Fin 2 × Wide → F₂) →ₗ[F₂] (Fin 2 × Axis → F₂) where
  toFun x p := x (p.1,.inr p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def physical : (SplitIndex → F₂) →ₗ[F₂] (Fin 2 × Wide → F₂) where
  toFun x p := Sum.elim (fun t => x (p.1,t)) (fun _ => 0) p.2
  map_add' _ _ := by ext ⟨r,t⟩; cases t <;> simp
  map_smul' _ _ := by ext ⟨r,t⟩; cases t <;> simp

variable {I A : Type} [Fintype I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂} {u : ShortIndex → A}

omit [Fintype I] in
theorem projected_beams (g : Grid I) (b : PlaneRows F₂ I) (q : Axis → I → F₂) (s : Finset I) :
    (beams g (inputs b q) s).map removePhysical = beams g q s := by
  rw [beams,rows,Submodule.map_span,← Set.range_comp]
  rfl

def transposeGrid (g : Grid I) : Grid I := fun i r => g r i

def component (g : Grid I) (b : PlaneRows F₂ I) (q : Axis → I → F₂) (n : A → I → F₂)
    (u : ShortIndex → A) (s : Finset I) (p : SplitIndex) :=
  ∑ j ∈ s, n (u (p.1,p.2.2)) j • beam (ray (cell (transposeGrid g) j) p.2.1) (atPos (inputs b q) j)

omit [Fintype I] in
theorem component_mem (s : Finset I) (p : SplitIndex) :
    component g b q n u s p ∈ beams (transposeGrid g) (inputs b q) s :=
  Submodule.sum_mem _ (fun _ hj => Submodule.smul_mem _ _ (beam_mem (transposeGrid g) (inputs b q) hj p.2.1))

theorem Square.component (h : Square g b n q u) (p : SplitIndex) :
    Code.component g b q n u univ p = physical (Pi.single p 1) := by
  obtain ⟨a,i,j⟩ := p
  funext t
  rcases t with ⟨r,⟨s,l⟩|l⟩
  · have hh : ∑ v, n (u (a,j)) v * (g i r v * b s l v) =
        if i = s then if (r,l) = (a,j) then 1 else 0 else 0 := by
      rw [← h.right r l (a,j),← h.balanced i s r l (u (a,j)),dotProduct]
      exact sum_congr rfl fun v _ => mul_comm _ _
    simp [Code.component,beam,atPos,inputs,flat,cell,transposeGrid,ray,physical,hh,Pi.single_apply,Prod.ext_iff,
      ite_and]; by_cases hs : i = s <;> by_cases hr : r = a <;> simp [hs,hr,eq_comm]
  · have hh : ∑ v, n (u (a,j)) v * (g i r v * q l v) = 0 := by
      simpa [dotProduct,mul_comm] using h.rel i r l (u (a,j))
    simp [Code.component,beam,atPos,inputs,cell,transposeGrid,ray,physical,hh]

end Lemmata.MatmulRank23.Binary.Code
