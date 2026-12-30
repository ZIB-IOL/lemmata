module

public import Lemmata.MatmulRank23.Binary.TwoSquares

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {k I A : Type} [Field k] [CharP k 2] [Infinite k] [Fintype I]
    {m dm : Fin 2 → I → k} {w v : Axis → I → k} {n : A → I → k}
    {Q : Code k I} {u : ShortIndex → A} {c : k}

theorem SquarePair.stable (h : SquarePair m w n Q u c) (hm : Covers m)
    (hd : finrank k (rows m * Q) = finrank k Q)
    (hj : rows w ⊔ Q = perp (rows n) / rows m) (t : Fin 2) : Preserves Q (m t) := by
  classical
  have he := product_in_div hm hd h.rel
  rw [← hj] at he
  obtain ⟨y,hy,hne⟩ := hm.everywhere
  suffices hh : Q ≤ Q.comap (LinearMap.mulLeft k (m t)) from fun _ hx => hh hx
  apply by_pieces
  intro i
  let L := m 1 i • m 0 + m 0 i • m 1
  let s := univ.filter (fun j => L j = 0)
  have hl : L ∈ rows m := Submodule.add_mem _ (Submodule.smul_mem _ _ (row_mem m _))
    (Submodule.smul_mem _ _ (row_mem m _))
  have hs : ∀ j, j ∈ s ↔ L j = 0 := by simp [s]
  have hp := ratio_cut hy hne hd s (fun j hj => ⟨L,hl,mt (hs _).mpr hj,fun _ hk => (hs _).mp hk⟩)
  refine ⟨s,(hs _).mpr ?_,hp.1,?_⟩
  · simp only [L,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [mul_comm,CharTwo.add_self_eq_zero]
  · intro x hx hz
    have hu : m 1 i ≠ 0 ∨ m 0 i ≠ 0 := by
      obtain ⟨r,hr⟩ := hm i
      fin_cases r
      · exact Or.inr hr
      · exact Or.inl hr
    apply h.single (he (Submodule.mul_mem_mul (row_mem m t) hx)) _ _ hu
    change L * (m t * x) = 0
    funext j
    by_cases hj : j ∈ s
    · simp [(hs _).mp hj]
    · simp [hz j hj]

def Rigid (m : Fin 2 → I → k) (v : Axis → I → k) (N W : Code k I) : Prop :=
  let M := rows m
  let D := N / M
  finrank k (M * D) = finrank k D ∧ N ⊓ LinearMap.ker (readout m v) ≤ M * D ∧
    M * W = perp N

theorem ShortSection.branches (h : ShortSection m dm w v n Q u)
    (hs : SquarePair m w n Q u c) (hm : Covers m)
    (he : finrank k (rows n) + 5 + finrank k Q = Fintype.card I) :
    (∀ i, Preserves Q (m i)) ∨ Rigid m v (rows n) (rows w ⊔ Q) := by
  have hg := map_dim (rows n) (readout m v)
  rw [h.readout_top,finrank_top,finrank_pi_fintype] at hg
  simp at hg
  rcases h.tangent.extreme hm h.second_dim (by omega) he with h'|h'
  · exact Or.inl (hs.stable hm h'.1 h'.2)
  · exact Or.inr h'

end Lemmata.MatmulRank23.Binary.Code
