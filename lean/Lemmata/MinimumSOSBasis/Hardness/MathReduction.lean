module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Lemmata.MinimumSOSBasis.Hardness.Visitor
public import Lemmata.MinimumSOSBasis.Hardness.Boost

@[expose] public section

noncomputable section
namespace Lemmata.MinimumSOSBasis.Hardness
open _root_.Lemmata.MinimumSOSBasis.Dependency.Complexity _root_.Lemmata.MinimumSOSBasis.Dependency.Complexity.StackTableauEmitter Finset
attribute [local instance] Classical.propDecidable

lemma hasClique_comap {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph W) (e : V ≃ W) (k : ℕ) : HasClique (G.comap e) k ↔ HasClique G k := by
  classical
  constructor
  · rintro ⟨S,hs,hS⟩
    refine ⟨S.image e,by simpa [card_image_of_injective _ e.injective] using hs,?_⟩
    rintro _ hi _ hj hne
    obtain ⟨i,hiS,rfl⟩ := mem_image.mp hi
    obtain ⟨j,hjS,rfl⟩ := mem_image.mp hj
    exact hS i hiS j hjS (fun he => hne (congrArg e he))
  · rintro ⟨S,hs,hS⟩
    refine ⟨S.image e.symm,by simpa [card_image_of_injective _ e.symm.injective] using hs,?_⟩
    rintro _ hi _ hj hne
    obtain ⟨i,hiS,rfl⟩ := mem_image.mp hi
    obtain ⟨j,hjS,rfl⟩ := mem_image.mp hj
    simpa using hS i hiS j hjS (fun he => hne (congrArg e.symm he))

def vertexCount {n : ℕ} (p : ClauseProgram n) (B : ℕ) : ℕ := (slotCount p B+1)*width p

def vertexEquiv {n B : ℕ} (p : ClauseProgram n) :
    (Slots p B ⊕ Fin 1) × Fin (width p) ≃ Fin (vertexCount p B) :=
  (Equiv.prodCongr (familyEquiv p) (Equiv.refl _)).trans finProdFinEquiv

@[simp] theorem vertexEquiv_val {n B : ℕ} (p : ClauseProgram n)
    (s : Slots p B ⊕ Fin 1) (j : Fin (width p)) :
    (vertexEquiv p (s,j)).val = j.val + width p * (familyEquiv p s).val := rfl

def emittedGraph {n : ℕ} (p : ClauseProgram n) (B : ℕ) (input : Word) (env : Env n) :
    SimpleGraph (Fin (vertexCount p B)) :=
  (familyGraph (slotFamily p B input env) (width p)).comap (vertexEquiv p).symm

theorem satisfiable_iff_clique {n B : ℕ} (p : ClauseProgram n) (input : Word) (env : Env n)
    (hfit : p.Fits input env B) (hB : 0 < B) :
    SAT.Satisfiable (p.emit input env) ↔ HasClique (emittedGraph p B input env) (slotCount p B+1) := by
  have hcard : Fintype.card (Slots p B ⊕ Fin 1) = slotCount p B+1 := by
    simpa using Fintype.card_congr (familyEquiv (B:=B) p)
  have hp := slotCount_pos p hB
  rw [← hcard]
  exact (familySAT_iff p input env hfit).symm.trans
    ((familySAT_iff_clique _ _ (slotFamily_width p input env) (by omega)).trans
      (hasClique_comap _ (vertexEquiv p).symm _).symm)

def boosterCount {n : ℕ} (p : ClauseProgram n) (B : ℕ) := vertexCount p B * vertexCount p B + 1

def outputVariables {n : ℕ} (p : ClauseProgram n) (B : ℕ) := vertexCount p B + boosterCount p B

def outputBudget {n : ℕ} (p : ClauseProgram n) (B : ℕ) :=
  boosterCount p B * (vertexCount p B - (slotCount p B+1)) + vertexCount p B * vertexCount p B

def outputThreshold {n : ℕ} (p : ClauseProgram n) (B : ℕ) := outputVariables p B + outputBudget p B

theorem satisfiable_iff_sparseGram {n B : ℕ} (p : ClauseProgram n) (input : Word) (env : Env n)
    (hfit : p.Fits input env B) (hB : 0 < B) :
    SAT.Satisfiable (p.emit input env) ↔
      SparseGramDecision (boost (M:=boosterCount p B) (emittedGraph p B input env)) (outputThreshold p B) := by
  have hk : slotCount p B+1 ≤ vertexCount p B := by
    have hw := width_pos p
    dsimp [vertexCount]
    nlinarith
  exact (satisfiable_iff_clique p input env hfit hB).trans
    ((clique_iff_clusterDeletion _ hk).trans (reduction_correct _ _))

end Lemmata.MinimumSOSBasis.Hardness
