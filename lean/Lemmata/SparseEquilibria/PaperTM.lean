module

public import Lemmata.SparseEquilibria.SparseWitness
public import Lemmata.PolyhedralPPAD.Complexity.FiniteTM

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped Classical
noncomputable section
namespace Lemmata.SparseEquilibria.PaperTM

open Lemmata.PolyhedralPPAD
open Superstring.BitCode Complexity Asm

section Sparse
open SparseVI Exchange

def Formats (c t : ℕ) : Prop :=
  ∃ (build : List Bool → Game) (dt : List Bool × List QEnt → List Bool)
    (dw : List Bool × Weighted → List Bool) (du : List Bool × Uniform → List Bool),
    FiniteTM build ∧ FiniteTM dt ∧ FiniteTM dw ∧ FiniteTM du ∧ ∀ E : EndOfLine,
    let g := build E.encode
    ∃ (n : ℕ) (A B : Pay n), GameOK g A B ∧ ∀ π : Law n,
      (CE A B π (target c g) ∨ CCE A B π (target c g)) →
      (∀ xs, TableOK xs π → (π.rank ≤ t ∨ NonnegRankLE π t) → solvesCode E (dt (E.encode,xs))) ∧
      (∀ ws, WeightedOK ws π t → solvesCode E (dw (E.encode,ws))) ∧
      (∀ us, UniformOK us π t → solvesCode E (du (E.encode,us)))

theorem formats {c t : ℕ} (h : HardFormats c t) : Formats c t := by
  obtain ⟨b,d,w,u,hb,hd,hw,hu,sound⟩ := h
  exact ⟨b,d,w,u,hb.finiteTM,hd.finiteTM,hw.finiteTM,hu.finiteTM,sound⟩

theorem sparse {t : ℕ} (ht : 0 < t) :
    ∃ c : ℕ, 0 < c ∧ Formats c t ∧ ShortAnswers c t ∧
      FiniteTM (instanceBytes c) ∧ FiniteTM (readW c) ∧ FiniteTM (readU t c) ∧ FiniteTM (readT c) ∧
      AllFormats c t := by
  obtain ⟨c,hc,hard,short,b,w,u,r,h⟩ := sparse_bounded_complete ht
  exact ⟨c,hc,formats hard,short,b.finiteTM,w.finiteTM,u.finiteTM,r.finiteTM,h⟩

theorem marginal {t : ℕ} (ht : 0 < t) :
    ∃ H lam c : ℕ, 0 < H ∧ 0 < lam ∧ 0 < c ∧
      ∃ (build : List Bool → Game) (decode : List Bool × List QEnt → List Bool),
      FiniteTM build ∧ FiniteTM decode ∧ ∀ E : EndOfLine,
        let A := numberedA (actionIndex H lam E) (instF_pos E)
        let B := numberedB (actionIndex H lam E) (instF_pos E)
        GameOK (build E.encode) A B ∧
        ∀ (π : Law (finN (instF E) H lam)), CCE A B π (target c (build E.encode)) →
          π.rank ≤ t → ∀ ys, VectorOK ys (colMarg π) → solvesCode E (decode (E.encode,ys)) := by
  obtain ⟨H,l,c,hH,hl,hc,b,d,hb,hd,h⟩ := marginal_hardness ht
  exact ⟨H,l,c,hH,hl,hc,b,d,hb.finiteTM,hd.finiteTM,h⟩

end Sparse

end Lemmata.SparseEquilibria.PaperTM
