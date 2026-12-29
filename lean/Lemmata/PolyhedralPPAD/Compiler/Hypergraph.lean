module

public import Lemmata.PolyhedralPPAD.Basic.Polytope

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Hypergraphs on finite types, and reindexing to `Hypergraph3`

The compiler builds its hypergraph on structured finite types (rows × classes, occurrences,
gadgets). This file defines the same notions as `Basic/Polytope.lean` for arbitrary finite
types and transports them to the `Fin`-indexed format of `MatchingInstance` along
`Fintype.equivFin`. It also transports matching matrices and gains.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Compiler

/-- A hypergraph with vertex type `V` and edge type `E`, with a three-colouring of vertices. -/
structure HG (V E : Type) where
  edge : E → Finset V
  part : V → Fin 3

namespace HG

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (H : HG V E)

def deg (v : V) : ℕ := (univ.filter fun e => v ∈ H.edge e).card

def Tripartite : Prop := ∀ e (c : Fin 3), ((H.edge e).filter fun v => H.part v = c).card = 1

def Linear : Prop := ∀ e e', e ≠ e' → (H.edge e ∩ H.edge e').card ≤ 1

def DegreeProfile : Prop :=
  (∀ v, H.deg v = 2 ∨ H.deg v = 3) ∧
  ∀ c : Fin 3, (univ.filter fun v => H.part v = c ∧ H.deg v = 2).card = 1

/-- Fractional perfect matching polytope. -/
def poly : Set (E → ℝ) :=
  {x | x ∈ cube E ∧ ∀ v, ∑ e ∈ univ.filter (fun e => v ∈ H.edge e), x e = 1}

def IsPM (m : E → Bool) : Prop :=
  ∀ v, (univ.filter fun e => m e = true ∧ v ∈ H.edge e).card = 1

/-- Reindexing to `Fin`. -/
noncomputable def toH3 : Hypergraph3 where
  nv := Fintype.card V
  ne := Fintype.card E
  edge e := (H.edge ((Fintype.equivFin E).symm e)).map (Fintype.equivFin V).toEmbedding
  part v := H.part ((Fintype.equivFin V).symm v)

/-- The vertex reindexing, typed at the vertex set of `toH3`. -/
noncomputable def eV : V ≃ Fin H.toH3.nv := Fintype.equivFin V

/-- The edge reindexing, typed at the edge set of `toH3`. -/
noncomputable def eE : E ≃ Fin H.toH3.ne := Fintype.equivFin E

variable {H}

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma card_eq_of_equiv {α β : Type} [DecidableEq β] (e : α ≃ β) (s : Finset α) (t : Finset β)
    (h : ∀ b, b ∈ t ↔ e.symm b ∈ s) : t.card = s.card := by
  rw [← card_map e.toEmbedding]
  congr 1
  ext b
  rw [h, mem_map_equiv]

lemma toH3_mem (v : Fin H.toH3.nv) (e : Fin H.toH3.ne) :
    v ∈ H.toH3.edge e ↔ H.eV.symm v ∈ H.edge (H.eE.symm e) := by
  show v ∈ (H.edge ((Fintype.equivFin E).symm e)).map (Fintype.equivFin V).toEmbedding ↔ _
  exact mem_map_equiv

lemma toH3_part (v : Fin H.toH3.nv) : H.toH3.part v = H.part (H.eV.symm v) := rfl

lemma toH3_tripartite (h : H.Tripartite) : H.toH3.Tripartite := by
  intro e c
  rw [← h (H.eE.symm e) c]
  apply card_eq_of_equiv H.eV
  intro v
  rw [mem_filter, mem_filter, toH3_mem, toH3_part]

lemma toH3_linear (h : H.Linear) : H.toH3.Linear := by
  intro e e' hne
  have hne' : H.eE.symm e ≠ H.eE.symm e' := fun h' => hne (H.eE.symm.injective h')
  refine le_of_eq_of_le ?_ (h _ _ hne')
  apply card_eq_of_equiv H.eV
  intro v
  rw [mem_inter, mem_inter, toH3_mem, toH3_mem]

lemma toH3_deg (v : Fin H.toH3.nv) : H.toH3.deg v = H.deg (H.eV.symm v) := by
  unfold Hypergraph3.deg deg
  apply card_eq_of_equiv H.eE
  intro e
  rw [mem_filter, mem_filter, toH3_mem]
  simp only [mem_univ, true_and]

lemma toH3_degreeProfile (h : H.DegreeProfile) : H.toH3.DegreeProfile := by
  refine ⟨fun v => by rw [toH3_deg]; exact h.1 _, fun c => ?_⟩
  rw [← h.2 c]
  apply card_eq_of_equiv H.eV
  intro v
  rw [mem_filter, mem_filter, toH3_deg, toH3_part]
  simp only [mem_univ, true_and]

/-- Transport of edge vectors. -/
noncomputable def pull (H : HG V E) (x : Fin H.toH3.ne → ℝ) : E → ℝ := fun e => x (H.eE e)

lemma sum_incident (x : Fin H.toH3.ne → ℝ) (v : Fin H.toH3.nv) :
    ∑ e ∈ univ.filter (fun e => v ∈ H.toH3.edge e), x e =
      ∑ e ∈ univ.filter (fun e => H.eV.symm v ∈ H.edge e), H.pull x e := by
  unfold pull
  rw [show (∑ e ∈ univ.filter (fun e => H.eV.symm v ∈ H.edge e), x (H.eE e)) =
    ∑ e ∈ (univ.filter (fun e => H.eV.symm v ∈ H.edge e)).map H.eE.toEmbedding, x e from
    (sum_map (univ.filter (fun e => H.eV.symm v ∈ H.edge e)) H.eE.toEmbedding x).symm]
  congr 1
  ext e
  rw [mem_filter, mem_map_equiv, mem_filter, toH3_mem]
  simp only [mem_univ, true_and]

lemma toH3_poly {x : Fin H.toH3.ne → ℝ} :
    x ∈ H.toH3.matchingPolytope ↔ H.pull x ∈ H.poly := by
  constructor
  · rintro ⟨hc, hv⟩
    refine ⟨fun e => hc _, fun v => ?_⟩
    have := hv (H.eV v)
    rw [sum_incident, Equiv.symm_apply_apply] at this
    exact this
  · rintro ⟨hc, hv⟩
    refine ⟨fun e => ?_, fun v => ?_⟩
    · have := hc (H.eE.symm e); simpa [pull] using this
    · show ∑ e ∈ univ.filter (fun e => v ∈ H.toH3.edge e), x e = 1
      rw [sum_incident]; exact hv _

lemma toH3_pm {m : E → Bool} (h : H.IsPM m) :
    H.toH3.IsPerfectMatching (fun e => m (H.eE.symm e)) := by
  intro v
  rw [← h (H.eV.symm v)]
  apply card_eq_of_equiv H.eE
  intro e
  rw [mem_filter, mem_filter, toH3_mem]
  simp

end HG

/-! ### Reindexing matchings -/

namespace Reindex

variable {E E' : Type} [Fintype E] [Fintype E']

/-- Transport a matching along an equivalence `e : E ≃ E'`. -/
def matching (e : E ≃ E') (M : Matching E) : Matching E' where
  src i := (M.src (e.symm i)).map e
  inj i i' j h h' := by
    simp only [Option.map_eq_some_iff] at h h'
    obtain ⟨a, ha, rfl⟩ := h
    obtain ⟨a', ha', hae⟩ := h'
    have : a' = a := e.injective hae
    subst this
    exact e.symm.injective (M.inj _ _ _ ha ha')
  sq_zero i j h := by
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    simp [M.sq_zero _ _ ha]

lemma matching_apply (e : E ≃ E') (M : Matching E) (x : E' → ℝ) (i : E') :
    (matching e M).apply x i = M.apply (fun a => x (e a)) (e.symm i) := by
  unfold Matching.apply matching
  rcases h : M.src (e.symm i) with _ | j <;> simp [h]

/-- Gains are invariant under reindexing. -/
lemma Gain_matching (e : E ≃ E') (M : Matching E) (x z : E' → ℝ) :
    Gain (matching e M) x z = Gain M (fun a => x (e a)) (fun a => z (e a)) := by
  unfold Gain dot
  rw [← e.sum_comp]
  refine sum_congr rfl fun a _ => ?_
  rw [matching_apply]
  simp

/-! ### Pushing a matching forward along an embedding -/

open Classical in
/-- The matching `f(i) ← f(j)` for `i ← j` in `M`, with zero rows off the image of `f`. -/
noncomputable def push {α β : Type} (f : α ↪ β) (M : Matching α) : Matching β where
  src b := if h : ∃ a, f a = b then (M.src h.choose).map f else none
  inj b b' j h h' := by
    split_ifs at h h' with h1 h2
    · simp only [Option.map_eq_some_iff] at h h'
      obtain ⟨a, ha, rfl⟩ := h
      obtain ⟨a', ha', hae⟩ := h'
      have := f.injective hae; subst this
      have := M.inj _ _ _ ha ha'
      rw [← h1.choose_spec, ← h2.choose_spec, this]
  sq_zero b j h := by
    split_ifs at h with h1
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    have hz := M.sq_zero _ _ ha
    have hex : ∃ a', f a' = f a := ⟨a, rfl⟩
    rw [dif_pos hex]
    have : hex.choose = a := f.injective hex.choose_spec
    rw [this, hz]; rfl

lemma push_apply_image {α β : Type} (f : α ↪ β) (M : Matching α) (x : β → ℝ) (a : α) :
    (push f M).apply x (f a) = M.apply (fun a => x (f a)) a := by
  have hex : ∃ a', f a' = f a := ⟨a, rfl⟩
  have hc : hex.choose = a := f.injective hex.choose_spec
  unfold Matching.apply push
  simp only [dif_pos hex, hc]
  rcases M.src a with _ | w <;> rfl

open Classical in
lemma push_apply_other {α β : Type} (f : α ↪ β) (M : Matching α) (x : β → ℝ) (b : β)
    (hb : ∀ a, f a ≠ b) : (push f M).apply x b = 0 := by
  have : (push f M).src b = none := by
    show (if h : ∃ a, f a = b then (M.src h.choose).map f else none) = none
    rw [dif_neg (fun ⟨a, ha⟩ => hb a ha)]
  unfold Matching.apply; rw [this]

lemma Gain_push {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (f : α ↪ β)
    (M : Matching α) (x z : β → ℝ) :
    Gain (push f M) x z = Gain M (fun a => x (f a)) (fun a => z (f a)) := by
  unfold Gain dot
  rw [← sum_subset (subset_univ (univ.map f))]
  · rw [sum_map]
    refine sum_congr rfl fun a _ => ?_
    rw [push_apply_image]; rfl
  · intro b _ hb
    rw [push_apply_other]
    · ring
    · intro a ha; exact hb (mem_map.2 ⟨a, mem_univ _, ha⟩)

end Reindex

end Lemmata.PolyhedralPPAD.Compiler
