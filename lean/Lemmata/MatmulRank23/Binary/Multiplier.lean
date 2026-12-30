module

public import Lemmata.MatmulRank23.Binary.Transfer

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module LinearMap

variable {k I A B : Type} [Field k]

theorem prod_mono {M N D E : Code k I} (hm : M ≤ N) (hd : D ≤ E) : M * D ≤ N * E :=
  Submodule.mul_le.mpr fun _ hx _ hy => Submodule.mul_mem_mul (hm hx) (hd hy)

variable [Fintype I]

theorem mul_dim {M : Code k I} (D : Code k I) (h : ∃ m ∈ M, ∀ i, m i ≠ 0) :
    finrank k D ≤ finrank k (M * D) := by
  obtain ⟨m,hm,hn⟩ := h
  let f := (LinearMap.mulLeft k m).domRestrict D
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (funext fun i => mul_left_cancel₀ (hn i) (congrFun he i))
  have hl : LinearMap.range f ≤ M * D := by
    rintro _ ⟨x,rfl⟩
    exact Submodule.mul_mem_mul hm x.property
  exact (finrank_range_of_inj hf).ge.trans (Submodule.finrank_mono hl)

theorem readout_dim (m : A → I → k) (w : B → I → k) (Q W : Code k I)
    (hq : Q ≤ W) (hw : rows w ≤ W) :
    finrank k ((perp (rows m * Q)).map (readout m w)) + finrank k (rows m * Q) ≤
      finrank k (rows m * W) := by
  have h : perp (rows m * W) ≤ perp (rows m * Q) ⊓ LinearMap.ker (readout m w) :=
    le_inf (perp_anti (prod_mono le_rfl hq))
      ((perp_anti (prod_mono le_rfl hw)).trans (perp_le_ker_readout m w))
  have := Submodule.finrank_mono h
  have := map_dim (perp (rows m * Q)) (readout m w)
  have := perp_dim (rows m * Q)
  have := perp_dim (rows m * W)
  omega

/-- Two readouts on the first code. The derivative of the moving row paired
against the vanishing column gives the physical readout. -/
structure Tangent (m dm : A → I → k) (w v : B → I → k) (N Q W : Code k I) : Prop where
  extra : Q ≤ W
  cols : rows w ≤ W
  orth : N ≤ perp (rows m * W)
  derivative : ∀ x ∈ N, ∀ i j, (dm i * w j) ⬝ᵥ x = (m i * v j) ⬝ᵥ x
  fixed : ∀ x ∈ N, ∀ i, ∀ q ∈ Q, (dm i * q) ⬝ᵥ x = 0

namespace Tangent

variable {m dm : A → I → k} {w v : B → I → k} {N Q W : Code k I}
    (h : Tangent m dm w v N Q W)

include h

theorem bound :
    let M := rows m
    let E := M * (N / M)
    finrank k E + finrank k (M * Q) ≤
      finrank k (E ⊓ LinearMap.ker (readout m v) : Code k I) + finrank k (M * W) := by
  have := Submodule.finrank_mono (transfer h.derivative h.fixed)
  have := readout_dim m w Q W h.extra h.cols
  have := map_dim (rows m * (N / rows m)) (readout m v)
  dsimp only
  omega

theorem chain (hm : ∃ u ∈ rows m, ∀ i, u i ≠ 0) :
    let M := rows m
    let D := N / M
    let E := M * D
    let G := N ⊓ LinearMap.ker (readout m v)
    finrank k D ≤ finrank k E ∧
    finrank k E + finrank k (M * Q) ≤ finrank k G + finrank k (M * W) ∧
    finrank k (M * W) + finrank k N ≤ Fintype.card I := by
  refine ⟨mul_dim _ hm,h.bound.trans (Nat.add_le_add_right
    (Submodule.finrank_mono (inf_le_inf_right _ (mul_div_le _ _))) _),?_⟩
  have := Submodule.finrank_mono h.orth
  have := perp_dim (rows m * W)
  omega

end Tangent
end Lemmata.MatmulRank23.Binary.Code
