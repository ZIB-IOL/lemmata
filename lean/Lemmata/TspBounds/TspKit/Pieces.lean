module

public import Lemmata.TspBounds.Common.Components

@[expose] public section

namespace Lemmata.TspBounds

noncomputable section
namespace TspKit
open Finset TspCount

def pieces {V E : Type} [Fintype V] [DecidableEq V] (G : Road V E) (q : E → ℕ) :=
  univ.image (G.part q)

end TspKit
