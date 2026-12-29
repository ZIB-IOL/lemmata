module

public import Lemmata.SparseEquilibria.SparseWitness

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! The intermediate output of thm:finite and the complete list in thm:tables.
The law coordinates are probabilities. Their density coordinates are obtained
by multiplying by the fixed table alphabet size. -/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax
open Asm Size
open Superstring.BitCode Superstring.BitCode.Poly Ranked Enum NumE
open Complexity PaperMembership
open OutF PDDec AllowE

variable {A : FullInstance} {H lam T : ℕ}

/-- A finite joint law of lifted strategies with the specified mean, information
budget and sum of regrets against all pairs of deviations. -/
def LiftMean (A : FullInstance) (H : ℕ) (L : ℝ) (b : Addr A.n H → Table H → ℝ) : Prop :=
  ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (J : Joint X Y)
    (row : X → Lift A.n H (fullRows A).length) (col : Y → Lift A.n H (fullRows A).length),
    (∀ x, InLift (fullR A) LinearMap.id (devLines H) (row x)) ∧
    (∀ y, InLift (fullR A) (jmap A.M) (devLines H) (col y)) ∧
    meanLaw J (fun y => (col y).law) = b ∧ J.mutualInfo ≤ L ∧
    ∀ p q, InLift (fullR A) LinearMap.id (devLines H) p →
      InLift (fullR A) (jmap A.M) (devLines H) q →
      (∑ y, J.pY y * pairL p.U (col y).law) + (∑ x, J.pX x * pairL q.U (row x).law) -
        ∑ x, ∑ y, J.μ x y * (pairL (row x).U (col y).law + pairL (col y).U (row x).law) ≤ 1

def fromMean (A : FullInstance) (b : Addr A.n H → Table H → ℝ) (h : History A H) :=
  jinv A.M (readField b h.1 h.2.1 h.2.2.2 h.2.2.1)

/-- Every history gives a feasible candidate, including histories that fail the gap test. -/
theorem LiftMean.feasible {L : ℝ} {b : Addr A.n H → Table H → ℝ} (hb : LiftMean A H L b)
    (hn : 0 < A.n) (h : History A H) : fromMean A b h ∈ A.polytope := by
  obtain ⟨X,Y,_,_,J,row,col,_,hc,rfl,_⟩ := hb
  obtain ⟨ι,k,s,o⟩ := h
  have hP := fullR_cube A
  have hJ := fun x hx => jmap_box A.M (hP x hx)
  let c : Y → Strat A.n H := fun y => decode hP hJ (hc y) hn
  have hleg : ∀ y, Legal (fullR A).poly (jmap A.M) (c y) :=
    fun y => decode_legal hP hJ (hc y) hn
  have he : z0v J c ι k s o = readField (meanLaw J fun y => (col y).law) ι k o s :=
    field_eq_read _ ι k o s
  change jinv A.M (readField _ ι k o s) ∈ A.polytope
  rw [← he,z0v_eq hleg,jinv_jmap,← fullR_poly]
  exact y0v_mem (fullR A).convex hleg ι k s o

theorem LiftMean.list {L ρ : ℝ} {b : Addr A.n H → Table H → ℝ} (hb : LiftMean A H L b)
    (hn : 0 < A.n) (hρ : 0 < ρ)
    (hH : 9 * (6 * ((2 * L + 1 + 2 * eta0) / cS) + 18 * 128 * L) < H * ρ ^ 2)
    (hs : List (History A H)) (hall : ∀ h, h ∈ hs) :
    (∀ x ∈ hs.map (fromMean A b), x ∈ A.polytope) ∧
    ∃ x ∈ hs.map (fromMean A b), GapLE A.polytope A.M x (2 * ρ / 3) := by
  constructor
  · intro x hx
    obtain ⟨h,_,rfl⟩ := List.mem_map.mp hx
    exact hb.feasible hn h
  obtain ⟨X,Y,_,_,J,row,col,hr,hc,rfl,hl,hgap⟩ := hb
  obtain ⟨ι,k,s,o,_,hg⟩ := tables_full A hn J row col hr hc hρ hl hgap hH
  exact ⟨_,List.mem_map.mpr ⟨(ι,k,s,o),hall _,rfl⟩,hg⟩

/-- The actual repaired column mean admits a joint witness before any VI decoding. -/
theorem finite_mean (hn : 0 < A.n) (hl : 0 < lam) {μ : FStr A H lam → FStr A H lam → ℝ}
    (h : RegLE (finA01 A H lam) (finB01 A H lam) μ (finEps A H lam * finE0 / 4))
    (hT0 : 0 < T) (hT : Matrix.rank (tab μ) ≤ T)
    (hlam : 4 * (16 * capB H) ^ 4 * (T : ℝ) ^ 2 ≤ lam) :
    LiftMean A H (log T) (directMean (colM μ)) := by
  have h4 := regLE_resc h
  have hgap := h4.sumGap
  rw [show 2 * (4 * (finEps A H lam * finE0 / 4)) = 2 * finEps A H lam * finE0 by ring] at hgap
  obtain ⟨hp,hq,hμ',hpμ,hqμ,hl1,hrk⟩ := fin_force hn hl h4.1 hgap
  set p := finRep hn (rowM μ)
  set q := finRep hn (colM μ)
  set μ' := couple μ p q
  have hT' : Matrix.rank (tab μ') ≤ T := hrk.trans hT
  refine ⟨_,_,_,_,suppJ μ' hμ',fun x => finRowL hn p x.1,fun y => finColL hn q y.1,
    fun x => finRowL_mem hn p x.1,fun y => finColL_mem hn q y.1,?_,suppJ_info hμ' hT0 hT',?_⟩
  · funext ι φ
    unfold meanLaw
    rw [← finColMean_direct hn hl,finColMean_eq hn hl hq.2.1 hq.1,
      suppJ_sumY hμ' (fun t => (finColL hn q t).law ι φ),hqμ]
  intro P Q hP hQ
  let z : FVar A H ⊕ FVar A H → ℝ := Sum.elim (vec P) (vec Q)
  have hz : SatAll (finRows A H) z := (satAll_finRows z).mpr ⟨hP,hQ⟩
  have hg := fin_gap hn hl hgap hp hq hμ' hpμ hqμ hl1 hT' hz hz
  rw [suppJ_sumY hμ' (fun t => pairL P.U (finColL hn q t).law),
    suppJ_sumX hμ' (fun s => pairL Q.U (finRowL hn p s).law),
    suppJ_sum2 hμ' (fun s t => pairL (finRowL hn p s).U (finColL hn q t).law +
      pairL (finColL hn q t).U (finRowL hn p s).law),hqμ,hpμ]
  exact hg.trans (fin_err_le hn hT0 hlam)

theorem numbered_mean (e : StringIndex A H lam) (hn : 0 < A.n) (hl : 0 < lam)
    {w : SparseVI.Law (finN A H lam)} {ε : ℝ}
    (hw : SparseVI.CCE (numberedA e hn) (numberedB e hn) w ε)
    (hε : ε ≤ (finTol A H lam : ℝ)) (ht : 0 < T) (hr : w.rank ≤ T)
    (hlam : 4 * (16 * capB H) ^ 4 * (T : ℝ) ^ 2 ≤ lam) :
    LiftMean A H (log T) (directMean (SparseVI.colMarg w ∘ e)) := by
  rw [numbered_cce_iff,fin_cce_iff] at hw
  rw [finTol_cast] at hε
  rw [← oldLaw_col,← finLaw_colM]
  exact finite_mean hn hl (hw.mono hε) ht (by rw [finLaw_rank,oldLaw_rank]; exact hr) hlam

end Lemmata.SparseEquilibria.Exchange
