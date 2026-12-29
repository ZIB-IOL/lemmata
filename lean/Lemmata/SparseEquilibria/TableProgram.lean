module

public import Lemmata.SparseEquilibria.TableSystem
public import Lemmata.SparseEquilibria.FiniteProgram

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Uniform rational matrix output for the exchange game. The finite
compiler uses the same equation matrix, letter map and input numbering. -/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD Lemmata.PolyhedralPPAD.Exact
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax
open Asm Size
open Superstring.BitCode Superstring.BitCode.Poly Ranked Enum NumE
open Complexity PaperMembership
open OutF PDDec AllowE

open Matrix

set_option synthInstance.maxSize 4000

variable (H : ℕ)

def slackCode (F : FullInput) (a : SlackSlot (fullA F) H) := rk (slackOrder H F a)

lemma slackSpec (F : FullInput) :
    Number.Spec (slackCode H F) [] ((enumSlackSlot H).f F.encode) :=
  order_spec (slackOrder H F) ((enumSlackSlot H).nodup F) ((enumSlackSlot H).mem F)

theorem tableProgram :
    ∃ build : List Bool → TableData, Poly build ∧
      ∀ F : FullInput, TableSpec H F (build F.encode) := by
  obtain ⟨d,pd,ed⟩ := uniformData H 1
  obtain ⟨m,pm,em⟩ := denseProgram (z := fun F a => homV (slotRow (fullA F) a))
    (enumSlackSlot H).poly (enumHomVar H).poly (slackSpec H) (homSpec H) (gridSlack H)
  have pl := snd.comp pd
  refine ⟨_,(fst.comp pd).pair ((fst.comp pl).pair (pm.pair (fst.comp (snd.comp pl)))),
    fun F => ?_⟩
  obtain ⟨L,B,hL,hB,ht⟩ := (ed F).1
  obtain ⟨M,hM,he⟩ := em F
  refine ⟨L,M,B,hL,hM,hB,ht,fun z δ hd => ?_⟩
  let x := affineVec z ∘ (homIndex H F).symm
  have hx : x ∘ homIndex H F = affineVec z := by funext a; simp [x]
  have hm := he x
  change (M.map Rat.cast *ᵥ x) ∘ listingIndex _ _ (slackSpec H F) =
    fun a => homV (slotRow (fullA F) a) ⬝ᵥ (x ∘ homIndex H F) at hm
  rw [hx] at hm
  change (L.map Rat.cast *ᵥ x = 0 ∧ ∀ j, (M.map Rat.cast *ᵥ x) j ≤ -δ) ↔ _
  rw [ht.1 x,hx,← affine_constraints z hd]
  refine and_congr_right fun _ => ⟨fun h a => ?_,fun h j => ?_⟩
  · exact (congrFun hm a).symm.trans_le (h _)
  · obtain ⟨a,rfl⟩ := (listingIndex _ _ (slackSpec H F)).surjective j
    exact (congrFun hm a).trans_le (h a)

theorem toleranceProgram (lam : ℕ) :
    ∃ ε : List Bool → QEnt, Poly ε ∧ ∀ F : FullInput,
      0 < bv (ε F.encode).2 ∧ qval (ε F.encode) = finTol (fullA F) H lam := by
  have hd := RealOn.dbarCode H (E := id) (POn.input FullInput.encode)
  have hs := RealOn.scalePay lam (E := id) (POn.input FullInput.encode) (gammaProgram H)
  have he : RealOn FullInput.encode (fun F => (finTol (fullA F) H lam : ℝ)) := by
    refine ((hs.div hd).mul (RealOn.const (1/64))).congr fun F => ?_
    have hp := (finDbar_pos (H := H) (fullPos F)).ne'
    rw [finTol_cast]
    simp only [id_eq,finE0,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,mul_div_cancel_right₀ _ hp]
    ring
  obtain ⟨u,pu,eu⟩ := he
  refine ⟨_,poly_packFrac pu,fun F => ⟨(eu F).signed.1,?_⟩⟩
  have hx : (qval (packFrac (u F.encode)) : ℝ) = (finTol (fullA F) H lam : ℝ) :=
    (eu F).signed.2
  exact_mod_cast hx

/-- Class (2) metadata and the rational product system. The metadata
fixes the ordering of coordinates and histories for both readers. -/
abbrev TableCode := PDBin.BCode × TableData

theorem finiteProgram (lam : ℕ) (hl : 0 < lam) :
    ∃ build : TableCode → SparseVI.Game × QEnt, Poly build ∧
      ∀ (F : FullInput) (c : PDBin.BCode), standalone c = F.encode →
      ∀ d, TableSpec H F d →
        let g := build (c,d)
        SparseVI.GameOK g.1 (numberedA (actionIndex H lam F) (fullPos F))
          (numberedB (actionIndex H lam F) (fullPos F)) ∧
        0 < bv g.2.2 ∧ qval g.2 = finTol (fullA F) H lam := by
  obtain ⟨u,pu,eu⟩ := scaleProgram H lam
  obtain ⟨e,pe,ee⟩ := toleranceProgram H lam
  have pf : Poly (fun t : TableCode => standalone t.1) := poly_standalone.comp fst
  have pd : Poly (fun t : TableCode => (t.2.1,t.2.2.1,t.2.2.2.2,u (standalone t.1))) :=
    (fst.comp snd).pair ((fst.comp (snd.comp snd)).pair
      ((snd.comp (snd.comp (snd.comp snd))).pair (pu.comp pf)))
  refine ⟨_,((poly_gameFrom H lam).comp (pf.pair pd)).pair (pe.comp pf),
    fun F c hc d hd => ?_⟩
  obtain ⟨L,M,B,hL,_,hB,ht,_⟩ := hd
  dsimp only [Function.comp_apply]
  rw [hc]
  exact ⟨gameFrom_ok (E := F) (d := (d.1,d.2.1,d.2.2.2,u F.encode)) ⟨⟨L,B,hL,hB,ht⟩,eu F⟩ hl,ee F⟩

end Lemmata.SparseEquilibria.Exchange
