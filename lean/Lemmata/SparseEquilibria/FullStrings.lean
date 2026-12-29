module

public import Lemmata.SparseEquilibria.FullLetters
public import Lemmata.SparseEquilibria.Strings

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Strings over the alphabet of `thm:finite`

"Every power `p(z)^{⊗λ}` is legal. For a legal law the next letter given any prefix of positive
probability has a distribution in `p(S)`." "… the legal column law `u = p_*^{⊗λ}` … every entry of
`u` is at least `β_*^λ`."

For a class (2) instance `A` (`0 < A.n`), with `E = (finLetter A H).sliceE`:

* `LetterMap.mem_sliceE`: `p(z) ∈ E` for every `z ∈ S`;
* **`finPow_legal`**: `p(z)^{⊗λ}` is a legal law (nonnegative, mass one) for `z ∈ S`;
* **`finU_legal`**, **`finU_ge`**: the strict law `u = p_*^{⊗λ}` is legal and every entry is at
  least `β_*^λ`;
* **`fin_next_letter`**: for a legal nonnegative law on strings and a prefix of positive
  probability, the conditional next-letter law is `p(z)` for a pair `z` of lifted points (one of
  the row lift, one of the column lift).
-/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax

lemma LetterMap.mem_sliceE {V : Type*} {rs : List (SRow V)} {Λ : Type*} [Fintype Λ]
    (P : LetterMap rs Λ) {z : V → ℝ} (hz : SatAll rs z) : P.p z ∈ P.sliceE :=
  Submodule.subset_span ⟨z, satAll_eqSet hz, rfl⟩

variable {A : FullInstance} {H : ℕ} (lam : ℕ)

/-- **Every power `p(z)^{⊗λ}`, `z ∈ S`, is a legal law.** -/
theorem finPow_legal (hn : 0 < A.n) {z : FVar A H ⊕ FVar A H → ℝ} (hz : SatAll (finRows A H) z) :
    StrLegal (finLetter A H).sliceE lam (powLaw ((finLetter A H).p z)) ∧
      (∀ s : Str _ lam, 0 ≤ powLaw ((finLetter A H).p z) s) ∧
        ∑ s : Str _ lam, powLaw ((finLetter A H).p z) s = 1 :=
  ⟨powLaw_legal lam ((finLetter A H).mem_sliceE hz),
    powLaw_nonneg lam (finLetter_nonneg hn z hz), powLaw_mass lam ((finLetter A H).mass z)⟩

/-- **The strict law `u = p_*^{⊗λ}` is legal.** -/
theorem finU_legal (hn : 0 < A.n) :
    StrLegal (finLetter A H).sliceE lam (powLaw ((finLetter A H).p (finStrict hn))) :=
  (finPow_legal lam hn (finStrict_mem hn)).1

/-- **Every entry of `u` is at least `β_*^λ`.** -/
theorem finU_ge (hn : 0 < A.n) (s : Str (Alph (FinVis A H) (finRows A H)) lam) :
    βStar A H ^ lam ≤ powLaw ((finLetter A H).p (finStrict hn)) s := by
  unfold powLaw pureT
  rw [← Fin.prod_const lam (βStar A H)]
  exact Finset.prod_le_prod₀ (fun _ _ => (βStar_pos (H := H) hn).le)
    fun i _ => finLetter_strict_ge hn (s i)

/-- **The next-letter lemma for `thm:finite`**: the conditional next letter of a legal law after
a prefix of positive probability is distributed as `p(z)` for a pair `z` of lifted points. -/
theorem fin_next_letter (hn : 0 < A.n) {lam : ℕ} {μ : Str (Alph (FinVis A H) (finRows A H)) lam → ℝ}
    (hμ : StrLegal (finLetter A H).sliceE lam μ) (h0 : ∀ s, 0 ≤ μ s) (k : Fin lam)
    (w : Str (Alph (FinVis A H) (finRows A H)) lam) (hp : 0 < prefP μ k w) :
    ∃ z, (InLift (fullR A) LinearMap.id (devLines H) (ofVec (z ∘ Sum.inl)) ∧
      InLift (fullR A) (jmap A.M) (devLines H) (ofVec (z ∘ Sum.inr))) ∧
      (finLetter A H).p z = (prefP μ k w)⁻¹ • nextV μ k w := by
  obtain ⟨z, hz, e⟩ := next_letter (finLetter A H) (finLetter_nonneg hn) hμ h0 k w hp
  exact ⟨z, (satAll_finRows z).mp hz, e⟩

end Lemmata.SparseEquilibria.Exchange
