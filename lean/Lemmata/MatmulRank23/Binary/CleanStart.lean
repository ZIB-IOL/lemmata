module

public import Lemmata.MatmulRank23.Binary.FourTriangles

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space} {v W : Positions}


def HasPair : Prop :=
  ∃ d a b c u p T s r t x, CleanPair d a b c u p T s r t ∧
    x ∈ rulingSpace d u ∧ active b x = sᶜ

theorem Oriented.start_pair (h : Oriented d a b c) (hf : Globally (fun a => BlockFloor a 4 14))
    (hr : rk x = 1) (hw : weight b x = 8) (hs : (rowsOn a (active b x)).rank ≤ 5) : HasPair := by
  obtain ⟨u,v,hu,hv,he⟩ := dyad_factors d hr
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hu
  have hp := (bits _).resolve_left hp
  let T := K a (active b x)
  have hl : T ≤ block d x := by simpa using h.link.reverse x
  have hi : T ≤ block d (lineMap d u u) := by
    rw [he] at hl
    exact fun _ hy => (line_block hu).mpr ((line_block hv).mp (hl hy))
  have hd : 4 ≤ dim T := by have := K_dim a (active b x); unfold T;omega
  have ht := h.global hf d _ hr T hl hd
  have hh : active b x = silent a T := eq_of_subset_of_card_le (subset_silent _ _) (by
    unfold weight at hw;omega)
  have H : ExactBlock d a b c u p T (active b x)ᶜ 14 :=
    ⟨h,hp,hf,hi,hd,congrArg (fun v : Positions => vᶜ) hh,by rw [card_compl,Fintype.card_fin];unfold weight at hw;omega⟩
  obtain ⟨a',b',v',x',z',h',hf'⟩ := H.first_fixed
  obtain ⟨a'',b'',r,t,hh',hf''⟩ := h'.clean
  have hx : x ∈ rulingSpace d u := ⟨v,he.symm⟩
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,hh',hx,hf'' x (hf' x (compl_compl _).symm)⟩

end Lemmata.MatmulRank23.Binary
