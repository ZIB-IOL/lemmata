module

public import Lemmata.MatmulRank23.Binary.SecondFive
public import Lemmata.MatmulRank23.Binary.PrivateAnchors

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

open TensorRank

def SharedFive : Prop :=
  ∃ d a b c u p T s l r, NinePair d a b c u p T s l r ∧
    ∃ y : Vec, let g := group (onSet (lost d b u) (movingSet d b u)) y
    g.card = 5 ∧ g.image Subtype.val ⊆ sᶜ ∧
      3 ≤ width (rows (lost (!d) c l)) (g.image Subtype.val)

theorem rank_iff_last :
    Tensor.rank (matmulTensor 3) ≤ 22 ↔
      HasTen ∨ (Globally (fun a => PhysicalBound a 9) ∧ (WideThirteen ∨ SharedFive)) := by
  rw [rank_iff_three_cases]
  apply or_congr_right
  constructor
  · rintro ⟨hb,hh⟩
    refine ⟨hb,or_iff_not_imp_left.mpr fun hn => ?_⟩
    obtain ⟨d,a,b,c,u,p,T,s,l,r,H,h1,h2,h3,h4,h5⟩ := hh.resolve_right hn
    have h : NinePair d a b c u p T s l r := ⟨H,h1,h2,h3,h4,h5,hb⟩
    exact ⟨_,_,_,_,_,_,_,_,_,_,h,h.five hn⟩
  rintro ⟨hb,hh|⟨d,a,b,c,u,p,T,s,l,r,h,_⟩⟩
  · exact ⟨hb,.inr hh⟩
  exact ⟨hb,.inl ⟨_,_,_,_,_,_,_,_,_,_,h.scheme,h.narrow,h.seven,h.same,h.size,h.sub⟩⟩

end Lemmata.MatmulRank23.Binary
