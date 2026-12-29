module

public import Lemmata.PolyhedralPPAD.Applications.WeakNash.Ports
public import Lemmata.PolyhedralPPAD.Complexity.Perm

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! A linearly indexed disjoint union of m identical hypergraphs and one fixed component. -/

open Finset
open scoped Classical
noncomputable section
namespace Lemmata.PolyhedralPPAD.WeakNash
open Compiler

abbrev Blocks (m : ℕ) (A B : Type) := (Fin m × A) ⊕ B

namespace Blocks

variable {m : ℕ} {V E W D : Type} [Fintype V] [Fintype E] [Fintype W] [Fintype D]

def index (m : ℕ) (E D : Type) [Fintype E] [Fintype D] :
    Blocks m E D ≃ Fin (Fintype.card (Blocks m E D)) :=
  ((Equiv.sumCongr
    ((Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin E)).trans finProdFinEquiv)
    (Fintype.equivFin D)).trans finSumFinEquiv).trans (finCongr (by simp [Blocks]))

def left (i : Fin m) : E ↪ Blocks m E D where
  toFun e := .inl (i,e)
  inj' := by simp [Function.Injective]

def right : D ↪ Blocks m E D where
  toFun d := .inr d
  inj' := Sum.inr_injective

def block (m : ℕ) (E D : Type) [Fintype E] [Fintype D] :
    Fin m × E ↪ Fin (Fintype.card (Blocks m E D)) :=
  (⟨Sum.inl,Sum.inl_injective⟩ : Fin m × E ↪ Blocks m E D).trans (index m E D).toEmbedding

omit [Fintype E] [Fintype D] in
@[simp] lemma left_apply (i : Fin m) (e : E) :
    (left i : E ↪ Blocks m E D) e = .inl (i,e) := rfl
omit [Fintype E] [Fintype D] in
@[simp] lemma right_apply (d : D) : (right : D ↪ Blocks m E D) d = .inr d := rfl

variable (H : HG V E) (K : HG W D)

def unionG (m : ℕ) : HG (Blocks m V W) (Blocks m E D) where
  edge
    | .inl (i,e) => (H.edge e).map (left i)
    | .inr d => (K.edge d).map right
  part
    | .inl (_,v) => H.part v
    | .inr w => K.part w

variable [DecidableEq V] [DecidableEq W] [DecidableEq E] [DecidableEq D]

omit [Fintype V] [Fintype W] [Fintype E] [Fintype D] [DecidableEq V] [DecidableEq W] [DecidableEq E] [DecidableEq D] in
lemma trip (h : H.Tripartite) (k : K.Tripartite) : (unionG H K m).Tripartite := by
  rintro (⟨i,e⟩|d) c
  · rw [unionG,filter_map,card_map]
    exact h e c
  · rw [unionG,filter_map,card_map]
    exact k d c

omit [Fintype V] [Fintype W] [DecidableEq E] [DecidableEq D] [Fintype E] [Fintype D] in
lemma lin (h : H.Linear) (k : K.Linear) : (unionG H K m).Linear := by
  rintro (⟨i,e⟩|d) (⟨j,f⟩|a) hn
  · by_cases hij : i = j
    · subst j
      change ((H.edge e).map (left i) ∩ (H.edge f).map (left i : V ↪ Blocks m V W)).card ≤ 1
      rw [← map_inter,card_map]
      exact h e f (by rintro rfl; contradiction)
    · apply card_le_one.mpr
      intro v hv
      rcases v with ⟨l,x⟩|w <;> simp [unionG] at hv
      exact False.elim (hij (hv.1.2.trans hv.2.2.symm))
  · apply card_le_one.mpr
    rintro (⟨_,_⟩|_) hv <;> simp [unionG] at hv
  · apply card_le_one.mpr
    rintro (⟨_,_⟩|_) hv <;> simp [unionG] at hv
  · change ((K.edge d).map right ∩ (K.edge a).map (right : W ↪ Blocks m V W)).card ≤ 1
    rw [← map_inter,card_map]
    exact k d a (by rintro rfl; contradiction)

omit [Fintype V] [Fintype W] [DecidableEq E] [DecidableEq D] in
lemma incL (i : Fin m) (v : V) :
    (univ.filter fun e => Sum.inl (i,v) ∈ (unionG H K m).edge e) =
      (univ.filter fun e => v ∈ H.edge e).map (left i) := by
  ext (⟨j,e⟩|d) <;> rw [mem_filter]
  · by_cases hij : i = j
    · subst j; simp [unionG]
    · simp [unionG,hij,Ne.symm hij]
  · simp [unionG]

omit [Fintype V] [Fintype W] [DecidableEq E] [DecidableEq D] in
lemma incR (w : W) :
    (univ.filter fun e => Sum.inr w ∈ (unionG H K m).edge e) =
      (univ.filter fun e => w ∈ K.edge e).map right := by
  ext (⟨j,e⟩|d) <;> rw [mem_filter] <;> simp [unionG]

omit [Fintype V] [Fintype W] [DecidableEq E] [DecidableEq D] in
lemma degL (i : Fin m) (v : V) : (unionG H K m).deg (.inl (i,v)) = H.deg v := by
  rw [HG.deg,incL,card_map]; rfl

omit [Fintype V] [Fintype W] [DecidableEq E] [DecidableEq D] in
lemma degR (w : W) : (unionG H K m).deg (.inr w) = K.deg w := by
  rw [HG.deg,incR,card_map]; rfl

omit [DecidableEq E] [DecidableEq D] in
lemma degrees (h : ∀ v, H.deg v = 3) (k : K.DegreeProfile) :
    (unionG H K m).DegreeProfile := by
  refine ⟨?_,fun c => ?_⟩
  · rintro (⟨i,v⟩|w)
    · exact Or.inr ((degL _ _ _ _).trans (h v))
    · rw [degR]; exact k.1 w
  rw [← k.2 c,← card_map (right : W ↪ Blocks m V W)]
  congr 1
  ext (⟨i,v⟩|w)
  · simp [right,degL,h]
  · simp [right,degR]
    intro _; rfl

def join {α : Type} (x : Fin m → E → α) (y : D → α) : Blocks m E D → α
  | .inl (i,e) => x i e
  | .inr d => y d

omit [Fintype V] [Fintype W] [DecidableEq E] [DecidableEq D] in
lemma pm {x : E → Bool} {y : D → Bool} (h : H.IsPM x) (k : K.IsPM y) :
    (unionG H K m).IsPM (join (fun _ => x) y) := by
  rintro (⟨i,v⟩|w) <;> simp_rw [and_comm,← filter_filter]
  · rw [incL,filter_map,card_map,filter_filter]
    change (univ.filter fun e => v ∈ H.edge e ∧ x e = true).card = 1
    simp_rw [and_comm]
    exact h v
  · rw [incR,filter_map,card_map,filter_filter]
    change (univ.filter fun e => w ∈ K.edge e ∧ y e = true).card = 1
    simp_rw [and_comm]
    exact k w

omit [Fintype V] [Fintype W] [DecidableEq E] [DecidableEq D] in
lemma restrict {x : Blocks m E D → ℝ} (hx : x ∈ (unionG H K m).poly) (i : Fin m) :
    (fun e => x (.inl (i,e))) ∈ H.poly := by
  refine ⟨fun e => hx.1 _,fun v => ?_⟩
  have hh := hx.2 (.inl (i,v))
  rw [incL,sum_map] at hh
  exact hh

omit [Fintype V] [Fintype W] [DecidableEq E] [DecidableEq D] in
lemma lift {x : Fin m → E → ℝ} {y : D → ℝ} (h : ∀ i, x i ∈ H.poly) (k : y ∈ K.poly) :
    join x y ∈ (unionG H K m).poly := by
  constructor
  · rintro (⟨i,e⟩|d)
    · exact (h i).1 e
    · exact k.1 d
  · rintro (⟨i,v⟩|w)
    · rw [incL,sum_map]; exact (h i).2 v
    · rw [incR,sum_map]; exact k.2 w

end Blocks

end Lemmata.PolyhedralPPAD.WeakNash
