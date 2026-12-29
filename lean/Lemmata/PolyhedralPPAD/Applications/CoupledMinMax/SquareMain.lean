module

public import Lemmata.PolyhedralPPAD.Applications.CoupledMinMax.SquareResult
public import Lemmata.PolyhedralPPAD.Applications.CoupledMinMax.SquareStrict

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
Square-dimensional variant with a free cube factor. The live thm:minmax
uses the unpadded construction. Class (2) remains full-dimensional. For class (1) the
factor is essential by matching_not_square. The same core gap also works for
the unpadded all-parameters-constant family in thm:bounded.
-/

open Finset
noncomputable section
namespace Lemmata.PolyhedralPPAD.MinMax
open Superstring.BitCode Superstring.BitCode.Poly Complexity Asm OutF OutE PDBin PDDec
variable {n r : ℕ}

attribute [local irreducible] Asm.QE OutE.build1 PDBin.hardB rows1 rows2

/-- All four square builders, the strict point, the two bounded builders
and all decoders have polynomial clocks over finite alphabets. -/
def MachinesAt (a : ℚ) : Prop :=
  FiniteTM (squareE data1 a) ∧ FiniteTM (squareG data1 a) ∧
  FiniteTM (squareE data2 a) ∧ FiniteTM (squareG data2 a) ∧ FiniteTM supply ∧
  FiniteTM uDecE ∧ FiniteTM uDecF ∧
  FiniteTM (mmB1 a) ∧ FiniteTM (mmB2 a) ∧ FiniteTM bDecE ∧ FiniteTM bDecF

theorem square_machines (a : ℚ) : MachinesAt a := by
  obtain ⟨-, -, -, -, -, -, -, -, hE, hF, -⟩ := core_binary_complete
  exact ⟨(poly_squareE poly_data1 _).finiteTM,(poly_squareG poly_data1 _).finiteTM,
    (poly_squareE poly_data2 _).finiteTM,(poly_squareG poly_data2 _).finiteTM,
    poly_supply.finiteTM,hE.finiteTM,hF.finiteTM,(poly_mmB1 _).finiteTM,
    (poly_mmB2 _).finiteTM,poly_bDecE.finiteTM,poly_bDecF.finiteTM⟩

/-- At every common hard gap at most one, the same source instances give the
square reductions and the bounded reductions. The three polynomials bound
square witnesses, bounded witnesses and the reciprocal strict slack up to four. -/
def SquareReduction (ρ : ℚ) : Prop :=
  let a := ρ / 128
  MachinesAt a ∧ ∃ P B S : Polynomial ℕ, ∀ E : EndOfLine,
    (∃ (πE : Fin (instE E).H.ne ≃ Fin (instE E).H.ne)
        (πV : Fin (instE E).H.nv ≃ Fin (instE E).H.nv),
      let A := (instE E).perm πE πV
      Agree1 (build1 E.encode) A ∧
      SquareAt data1 E.encode (matchRows A.H) A.M a (EOLSol E)
        (fun xs => uDecE (E.encode,xs)) P) ∧
    SquareAt data2 E.encode (fullRows (outF E)) (outF E).M a (EOLSol E)
      (fun xs => uDecF (E.encode,xs)) P ∧
    Supplied E a (S.eval (bitSize E.encode)) ∧
    (HardAt a (mmB1 a E.encode) (EOLSol E) (fun xs => bDecE (E.encode,xs))
      (B.eval (bitSize E.encode)) ∧ ParamsB (mmB1 a E.encode) a) ∧
    (HardAt a (mmB2 a E.encode) (EOLSol E) (fun xs => bDecF (E.encode,xs))
      (B.eval (bitSize E.encode)) ∧ ParamsB (mmB2 a E.encode) a)

lemma square_class1 {l : List Bool} {A : MatchingInstance} {a : ℚ}
    {Sol : List Bool → Prop} {dec : List QEnt → List Bool} {P Q : Polynomial ℕ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hc : Agree1 (build1 l) A)
    (hE : HardAt a (mmE1 a l) Sol dec (P.eval (bitSize l)))
    (hG : ∀ γ δ, 0 < qval γ → 0 < qval δ →
      (qval δ : ℝ) ≤ 2 * a * ⌈Real.sqrt (mmG1 a (l,γ,δ)).1⌉₊ →
      HardAt a (mmG1 a (l,γ,δ)) Sol dec (P.eval (bitSize (l,γ,δ))))
    (hQ : ∀ xs, bitSize (padWitness xs) ≤ Q.eval (bitSize xs)) :
    SquareAt data1 l (matchRows A.H) A.M a Sol dec (Q.comp P) :=
  square_of ha ha1 hc.ne (srcOK1 hc) (rowsOK1 hc _) (mem_rows1 hc) (rows1_den _)
    (match_poly A) (fun _ hq => matchRows_range A.H (matchingInstance_deg_le A) hq)
    hE hG hQ

lemma square_class2 {l : List Bool} {A : FullInstance} {a : ℚ}
    {Sol : List Bool → Prop} {dec : List QEnt → List Bool} {P Q : Polynomial ℕ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hc : BAgree (hardB l) A) (hζ : (A.ζ : ℝ) ≤ 2)
    (hE : HardAt a (mmE2 a l) Sol dec (P.eval (bitSize l)))
    (hG : ∀ γ δ, 0 < qval γ → 0 < qval δ →
      (qval δ : ℝ) ≤ 2 * a * ⌈Real.sqrt (mmG2 a (l,γ,δ)).1⌉₊ →
      HardAt a (mmG2 a (l,γ,δ)) Sol dec (P.eval (bitSize (l,γ,δ))))
    (hQ : ∀ xs, bitSize (padWitness xs) ≤ Q.eval (bitSize xs)) :
    SquareAt data2 l (fullRows A) A.M a Sol dec (Q.comp P) :=
  square_of ha ha1 hc.n (srcOK2 hc) (rowsOK2 hc _) (mem_rows2 hc) (rows2_den hc.ζ_den)
    (full_poly A) (fun _ hq => fullRows_range _ hζ hq)
    hE hG hQ

theorem square_at_core {ρ : ℚ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (h : ∀ E : EndOfLine, Class1At E ρ ∧ ClassBAt E ρ) : SquareReduction ρ := by
  have ha : (0 : ℚ) < ρ / 128 := by positivity
  have ha1 : ρ / 128 ≤ 1 := by linarith
  obtain ⟨P,hP⟩ := minmax_witness_size ha
  obtain ⟨Q,hQ⟩ := poly_padWitness.output_size
  obtain ⟨S,hS⟩ := square_supplied (a := ((ρ / 128 : ℚ) : ℝ))
    (by exact_mod_cast ha) (by exact_mod_cast ha1)
  refine ⟨square_machines _,Q.comp P,P,S,fun E => ?_⟩
  obtain ⟨⟨πE,πV,-,hc,hd⟩,⟨-,hf,hd'⟩⟩ := h E
  let A := (instE E).perm πE πV
  have hr : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hr1 : (ρ : ℝ) ≤ 1 := by exact_mod_cast hρ1
  obtain ⟨hs1,hb1⟩ := match_sound A hr hr1 le_rfl (Sol := EOLSol E)
    (dec := fun xs => uDecE (E.encode,xs)) fun xs hx => hd xs hx
  obtain ⟨hs2,hb2⟩ := full_sound (outF E) hr hr1 le_rfl (Sol := EOLSol E)
    (dec := fun xs => uDecF (E.encode,xs)) fun xs hx => hd' xs hx
  obtain ⟨⟨wE1,wB1,wG1⟩,⟨wE2,wB2,wG2⟩⟩ := hP E
  obtain ⟨⟨pE1,pB1,pG1⟩,⟨pE2,pB2,pG2⟩⟩ := minmax_promises ha ha1 E
  have hn1 := dim1_pos E πE πV
  have hn2 := dim2_pos E
  have hse := hS E
  -- Keep the End-of-Line encoding opaque to conversion of the dimension projections.
  generalize E.encode = l at hse hc hf hs1 hb1 hs2 hb2 wE1 wB1 wG1 wE2 wB2 wG2 pE1 pB1 pG1 pE2 pB2 pG2 ⊢
  have eE1 : (mmE1 (ρ / 128) l).1 = A.H.ne := hc.ne
  have eG1 (γ δ : QEnt) : (mmG1 (ρ / 128) (l,γ,δ)).1 = A.H.ne := hc.ne
  have eB1 : (mmB1 (ρ / 128) l).1 = A.H.ne := hc.ne
  have eE2 : (mmE2 (ρ / 128) l).1 = (outF E).n := hf.n
  have eG2 (γ δ : QEnt) : (mmG2 (ρ / 128) (l,γ,δ)).1 = (outF E).n := hf.n
  have eB2 : (mmB2 (ρ / 128) l).1 = (outF E).n := hf.n
  refine ⟨⟨πE,πV,hc,?_⟩,?_,hse,
    ⟨⟨eB1 ▸ hn1,pB1.1,pB1.2.1,enc1B_sound hc hn1 hb1,wB1⟩,mmB_params _ _ _ _⟩,
    ⟨⟨eB2 ▸ hn2,pB2.1,pB2.2.1,enc2B_sound hf hn2 hb2,wB2⟩,mmB_params _ _ _ _⟩⟩
  · refine square_class1 ha ha1 hc
      ⟨eE1 ▸ hn1,pE1.1,pE1.2,enc1E_sound hc hn1 hρ hs1,wE1⟩ ?_ hQ
    intro γ δ hγ hδ hδq
    obtain ⟨q1,q2⟩ := pG1 γ δ hγ hδ hδq
    refine ⟨eG1 γ δ ▸ hn1,q1,q2,enc1G_sound hc hs1 hγ hδ ?_,wG1 γ δ hγ hδ hδq⟩
    push_cast at hδq
    exact hδq
  · refine square_class2 ha ha1 hf (outF_zeta_le E)
      ⟨eE2 ▸ hn2,pE2.1,pE2.2.1,enc2E_sound hf hn2 hρ hs2,wE2⟩ ?_ hQ
    intro γ δ hγ hδ hδq
    obtain ⟨q1,q2,-⟩ := pG2 γ δ hγ hδ hδq
    refine ⟨eG2 γ δ ▸ hn2,q1,q2,enc2G_sound hf hs2 hγ hδ ?_,wG2 γ δ hγ hδ hδq⟩
    push_cast at hδq
    exact hδq

/-- One explicit rational hard gap for both core classes and all six families. -/
theorem minmax_square : ∃ ρ : ℚ, 0 < ρ ∧ ρ ≤ 1 ∧
    (∀ E : EndOfLine, Class1At E ρ ∧ ClassBAt E ρ) ∧ SquareReduction ρ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ρ, -, hρ, -, h⟩ := core_binary_complete
  have he : ((min ρ 1 : ℚ) : ℝ) ≤ ρ := by exact_mod_cast min_le_left ρ 1
  refine ⟨min ρ 1,lt_min hρ one_pos,min_le_right _ _,?_⟩
  suffices hh : ∀ E : EndOfLine, Class1At E (min ρ 1 : ℚ) ∧ ClassBAt E (min ρ 1 : ℚ) from
    ⟨hh,square_at_core (lt_min hρ one_pos) (min_le_right _ _) hh⟩
  intro E
  obtain ⟨⟨πE,πV,hp,ha,hd⟩,⟨hf,hb,hs⟩⟩ := h E
  exact ⟨⟨πE,πV,hp,ha,fun xs hx => hd xs ⟨hx.1,hx.2.mono he⟩⟩,
    ⟨hf,hb,fun xs hx => hs xs (hx.mono he)⟩⟩

end Lemmata.PolyhedralPPAD.MinMax
