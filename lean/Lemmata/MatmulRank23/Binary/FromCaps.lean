module

public import Lemmata.MatmulRank23.Binary.Threshold

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Finset TensorRank

variable {a b c : Labels} {d : Bool}

theorem ThreeCaps.threshold (h : ThreeCaps a) : Threshold a univ 5 :=
  ⟨fun d x hx s _ => h.1 d x hx s, fun d x hx s _ => h.2.1 d x hx s,
    fun _ d x hx s _ => h.2.2 d x hx s⟩

theorem Decomposes.caps_local (h : Decomposes 3 22 a b c) (hb : ThreeCaps b)
    (hc : ThreeCaps c) : LocalBounds a :=
  h.threshold_local (Or.inr rfl) (fun _ => subset_univ _) hb.threshold hc.threshold

theorem rank_of_three_caps
    (caps : ∀ a b c : Labels, Decomposes 3 22 a b c → ThreeCaps a) :
    23 ≤ Tensor.rank (matmulTensor 3) :=
  rank_of_local_bounds fun a b c h =>
    h.caps_local (caps b c a h.rotate) (caps c a b h.rotate.rotate)

end Lemmata.MatmulRank23.Binary
