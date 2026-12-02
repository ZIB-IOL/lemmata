module

public import Lemmata.AverageCaseSTAB.Proof.RandomGraph

@[expose] public section

/-!
# The probability of an induced copy

An injective map `f` from the vertices of `H` to the vertices of `G` is an induced copy of `H`
in `G` if `G` contains the image of `H` and is edge-disjoint from the image of the complement of
`H`. So the event is a cylinder, of probability `p ^ |E(H)| * (1 - p) ^ |E(Hᶜ)|`. For two maps
`f` and `f'` the joint event lies in the cylinder that drops the conditions of `f'` on the pairs
inside the image of `f`.
-/

namespace Lemmata.AverageCaseSTAB

open Finset

variable {V : Type*} {W : Type*}

/-- The map `f` is an induced copy of `H` in `G`. -/
def IsInducedAt (H : SimpleGraph W) (G : SimpleGraph V) (f : W ↪ V) : Prop :=
  ∀ x y, G.Adj (f x) (f y) ↔ H.Adj x y

/-- A graph has an induced copy of `H` if and only if some injective map is one. -/
theorem nonempty_embedding_iff (H : SimpleGraph W) (G : SimpleGraph V) :
    Nonempty (H ↪g G) ↔ ∃ f : W ↪ V, IsInducedAt H G f :=
  ⟨fun ⟨φ⟩ => ⟨φ.toEmbedding, fun _ _ => φ.map_rel_iff⟩,
    fun ⟨f, hf⟩ => ⟨⟨f, fun {x y} => hf x y⟩⟩⟩

/-- Two graphs are edge-disjoint if no pair is adjacent in both. -/
theorem disjoint_iff_adj {G₁ G₂ : SimpleGraph V} :
    Disjoint G₁ G₂ ↔ ∀ a b, G₁.Adj a b → ¬G₂.Adj a b := by
  rw [disjoint_iff_inf_le]
  constructor
  · intro h a b h1 h2
    exact h (show (G₁ ⊓ G₂).Adj a b from ⟨h1, h2⟩)
  · intro h a b hab
    exact (h a b hab.1 hab.2).elim

/-- The description of an induced copy by two graphs. -/
theorem isInducedAt_iff (H : SimpleGraph W) (G : SimpleGraph V) (f : W ↪ V) :
    IsInducedAt H G f ↔ H.map f ≤ G ∧ Disjoint (Hᶜ.map f) G := by
  constructor
  · intro h
    refine ⟨fun a b hab => ?_, disjoint_iff_adj.mpr fun a b hab hG => ?_⟩
    · obtain ⟨x, y, hxy, rfl, rfl⟩ := (SimpleGraph.map_adj f H a b).mp hab
      exact (h x y).mpr hxy
    · obtain ⟨x, y, hxy, rfl, rfl⟩ := (SimpleGraph.map_adj f Hᶜ a b).mp hab
      exact ((SimpleGraph.compl_adj H x y).mp hxy).2 ((h x y).mp hG)
  · rintro ⟨h1, h2⟩ x y
    constructor
    · intro hG
      by_contra hH
      have hne : x ≠ y := fun e => G.ne_of_adj hG (congrArg f e)
      exact disjoint_iff_adj.mp h2 (f x) (f y) ((SimpleGraph.map_adj f Hᶜ _ _).mpr
        ⟨x, y, (SimpleGraph.compl_adj H x y).mpr ⟨hne, hH⟩, rfl, rfl⟩) hG
    · intro hH
      exact h1 ((SimpleGraph.map_adj f H _ _).mpr ⟨x, y, hH, rfl, rfl⟩)

/-- The images of a graph and of its complement are edge-disjoint. -/
theorem disjoint_map_compl (H : SimpleGraph W) (f : W ↪ V) :
    Disjoint (H.map f) (Hᶜ.map f) := by
  refine disjoint_iff_adj.mpr fun a b h1 h2 => ?_
  obtain ⟨x, y, hxy, rfl, rfl⟩ := (SimpleGraph.map_adj f H a b).mp h1
  obtain ⟨x', y', hxy', hx, hy⟩ := (SimpleGraph.map_adj f Hᶜ _ _).mp h2
  rw [f.injective hx, f.injective hy] at hxy'
  exact ((SimpleGraph.compl_adj H x y).mp hxy').2 hxy

/-- The image of a graph under an injective map has the same number of edges. -/
theorem ncard_edgeSet_map (f : W ↪ V) (H : SimpleGraph W) :
    (H.map f).edgeSet.ncard = H.edgeSet.ncard := by
  rw [SimpleGraph.edgeSet_map]
  exact Set.ncard_image_of_injective _ f.sym2Map.injective

/-- The edges of the image of a graph `H'` under `f'` that lie in a graph whose edges are inside
the image of `f`: there are at most as many as edges of `H'` inside a set that contains the
preimage of the image of `f`. -/
theorem ncard_inf_le_induce [Finite V] (H' : SimpleGraph W) (f f' : W ↪ V) (K : Set W)
    (A : SimpleGraph V) (hA : ∀ a b, A.Adj a b → a ∈ Set.range f ∧ b ∈ Set.range f)
    (hK : ∀ x, f' x ∈ Set.range f → x ∈ K) :
    (H'.map f' ⊓ A).edgeSet.ncard ≤ (H'.induce K).edgeSet.ncard := by
  rw [← ncard_edgeSet_map ((Function.Embedding.subtype _).trans f') (H'.induce K)]
  refine Set.ncard_le_ncard (SimpleGraph.edgeSet_subset_edgeSet.mpr fun a b hab => ?_)
    (Set.toFinite _)
  obtain ⟨x, y, hxy, rfl, rfl⟩ := (SimpleGraph.map_adj f' H' a b).mp hab.1
  obtain ⟨hx, hy⟩ := hA _ _ hab.2
  exact (SimpleGraph.map_adj _ _ _ _).mpr ⟨⟨x, hK x hx⟩, ⟨y, hK y hy⟩, hxy, rfl, rfl⟩

/-- The edges of the images of `H` and of its complement under `f` lie inside the image. -/
theorem adj_map_sup_compl (H : SimpleGraph W) (f : W ↪ V) (a b : V)
    (h : (H.map f ⊔ Hᶜ.map f).Adj a b) : a ∈ Set.range f ∧ b ∈ Set.range f := by
  rcases h with h | h
  · obtain ⟨x, y, -, rfl, rfl⟩ := (SimpleGraph.map_adj f H a b).mp h
    exact ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
  · obtain ⟨x, y, -, rfl, rfl⟩ := (SimpleGraph.map_adj f Hᶜ a b).mp h
    exact ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩

variable [Fintype V] [DecidableEq V]

open Classical in
/-- **The probability of an induced copy at a given place.** -/
theorem sum_isInducedAt (p : ℝ) (H : SimpleGraph W) (f : W ↪ V) :
    ∑ G with IsInducedAt H G f, graphWeight p G =
      p ^ H.edgeSet.ncard * (1 - p) ^ Hᶜ.edgeSet.ncard := by
  have h := sum_cylinder p (disjoint_map_compl H f)
  rw [ncard_edgeSet_map, ncard_edgeSet_map] at h
  rw [← h]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext G
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact isInducedAt_iff H G f

open Classical in
/-- **The probability of two induced copies.** The joint probability, times the probability of
the pattern of `f'` on the pairs inside the image of `f`, is at most the square of the
probability of one copy. -/
theorem sum_isInducedAt_two_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (H : SimpleGraph W)
    (f f' : W ↪ V) :
    (∑ G with IsInducedAt H G f ∧ IsInducedAt H G f', graphWeight p G) *
        (p ^ (H.map f' ⊓ (H.map f ⊔ Hᶜ.map f)).edgeSet.ncard *
          (1 - p) ^ (Hᶜ.map f' ⊓ (H.map f ⊔ Hᶜ.map f)).edgeSet.ncard) ≤
      (p ^ H.edgeSet.ncard * (1 - p) ^ Hᶜ.edgeSet.ncard) ^ 2 := by
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hd : Disjoint (H.map f ⊔ H.map f' \ (H.map f ⊔ Hᶜ.map f))
      (Hᶜ.map f ⊔ Hᶜ.map f' \ (H.map f ⊔ Hᶜ.map f)) := by
    refine Disjoint.sup_left (Disjoint.sup_right (disjoint_map_compl H f) ?_)
      (Disjoint.sup_right ?_ ?_)
    · exact (disjoint_sdiff_self_right (x := H.map f ⊔ Hᶜ.map f)).mono_left le_sup_left
    · exact (disjoint_sdiff_self_left (x := H.map f ⊔ Hᶜ.map f)).mono_right le_sup_right
    · exact (disjoint_map_compl H f').mono sdiff_le sdiff_le
  have hsub : ∑ G with IsInducedAt H G f ∧ IsInducedAt H G f', graphWeight p G ≤
      ∑ G with (H.map f ⊔ H.map f' \ (H.map f ⊔ Hᶜ.map f)) ≤ G ∧
        Disjoint (Hᶜ.map f ⊔ Hᶜ.map f' \ (H.map f ⊔ Hᶜ.map f)) G, graphWeight p G := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun G hG => ?_)
      (fun G _ _ => graphWeight_nonneg hp0 hp1 G)
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hG
    obtain ⟨hP₁, hQ₁⟩ := (isInducedAt_iff H G f).mp h1
    obtain ⟨hP₂, hQ₂⟩ := (isInducedAt_iff H G f').mp h2
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, sup_le hP₁ (sdiff_le.trans hP₂),
      Disjoint.sup_left hQ₁ (hQ₂.mono_left sdiff_le)⟩
  rw [sum_cylinder p hd] at hsub
  have key : ∀ (K : SimpleGraph W) (B : SimpleGraph V), K.map f ≤ B →
      (K.map f ⊔ K.map f' \ B).edgeSet.ncard + (K.map f' ⊓ B).edgeSet.ncard =
        2 * K.edgeSet.ncard := by
    intro K B hB
    have h1 : Disjoint (K.map f) (K.map f' \ B) :=
      (disjoint_sdiff_self_right (x := B)).mono_left hB
    have h2 : (K.map f' ⊓ B).edgeSet.ncard + (K.map f' \ B).edgeSet.ncard =
        (K.map f').edgeSet.ncard := by
      rw [← ncard_edgeSet_sup disjoint_inf_sdiff, sup_inf_sdiff]
    rw [ncard_edgeSet_map] at h2
    rw [ncard_edgeSet_sup h1, ncard_edgeSet_map]
    omega
  have e1 := key H (H.map f ⊔ Hᶜ.map f) le_sup_left
  have e2 := key Hᶜ (H.map f ⊔ Hᶜ.map f) le_sup_right
  calc (∑ G with IsInducedAt H G f ∧ IsInducedAt H G f', graphWeight p G) *
        (p ^ (H.map f' ⊓ (H.map f ⊔ Hᶜ.map f)).edgeSet.ncard *
          (1 - p) ^ (Hᶜ.map f' ⊓ (H.map f ⊔ Hᶜ.map f)).edgeSet.ncard)
      ≤ (p ^ (H.map f ⊔ H.map f' \ (H.map f ⊔ Hᶜ.map f)).edgeSet.ncard *
          (1 - p) ^ (Hᶜ.map f ⊔ Hᶜ.map f' \ (H.map f ⊔ Hᶜ.map f)).edgeSet.ncard) *
        (p ^ (H.map f' ⊓ (H.map f ⊔ Hᶜ.map f)).edgeSet.ncard *
          (1 - p) ^ (Hᶜ.map f' ⊓ (H.map f ⊔ Hᶜ.map f)).edgeSet.ncard) :=
        mul_le_mul_of_nonneg_right hsub (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg hq0 _))
    _ = p ^ ((H.map f ⊔ H.map f' \ (H.map f ⊔ Hᶜ.map f)).edgeSet.ncard +
          (H.map f' ⊓ (H.map f ⊔ Hᶜ.map f)).edgeSet.ncard) *
        (1 - p) ^ ((Hᶜ.map f ⊔ Hᶜ.map f' \ (H.map f ⊔ Hᶜ.map f)).edgeSet.ncard +
          (Hᶜ.map f' ⊓ (H.map f ⊔ Hᶜ.map f)).edgeSet.ncard) := by
        rw [pow_add, pow_add]
        ring
    _ = (p ^ H.edgeSet.ncard * (1 - p) ^ Hᶜ.edgeSet.ncard) ^ 2 := by
        rw [e1, e2]
        ring

end Lemmata.AverageCaseSTAB
