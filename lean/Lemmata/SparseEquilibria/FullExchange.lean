module

public import Lemmata.SparseEquilibria.TableProgram
public import Lemmata.SparseEquilibria.MeanList

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Standalone statements of the two intermediate reductions of sections/cce.tex.
The programs operate on binary full-instance codes. The bound on reciprocal
source slack is needed only for the two reciprocal output bounds. -/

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

variable {H lam T : ℕ} {L ρ : ℝ} {A : FullInstance}

def VIList (A : FullInstance) (ρ : ℝ) (ys : List (List QEnt)) : Prop :=
  (∀ y ∈ ys, SparseVI.VectorOK y (ptOf y A.n) ∧ ptOf y A.n ∈ A.polytope) ∧
  ∃ y ∈ ys, GapLE A.polytope A.M (ptOf y A.n) ρ

/-- Input agreement is the only link between a code and a mathematical
instance. The list decoder receives just the input and the density mean. -/
def TablesAt (H : ℕ) (L ρ : ℝ) (build : PDBin.BCode → TableCode)
    (read : PDBin.BCode × List QEnt → List (List QEnt)) : Prop :=
  ∀ {A : FullInstance} {c : PDBin.BCode} (hc : PDBin.BAgree c A) (hn : 0 < A.n),
    let F := FullInput.given hc hn
    (build c).1 = c ∧ TableSpec H F (build c).2 ∧
    ∀ (b : Addr A.n H → Table H → ℝ), LiftMean A H L b →
      (let ys := (historyList H F).map (fromMean A b)
       (∀ x ∈ ys, x ∈ A.polytope) ∧ ∃ x ∈ ys, GapLE A.polytope A.M x (2 * ρ / 3)) ∧
      ∀ xs, MeanOK F xs b → VIList A ρ (read (c,xs))

theorem tables_standalone (hL : 1 ≤ L) (hρ : 0 < ρ) :
    ∃ H : ℕ, 0 < H ∧
    ∃ (build : PDBin.BCode → TableCode) (read : PDBin.BCode × List QEnt → List (List QEnt)),
      FiniteTM build ∧ FiniteTM read ∧ TablesAt H L ρ build read ∧
      ∀ R : Polynomial ℕ, ∃ P : Polynomial ℕ,
        ∀ {A : FullInstance} {c : PDBin.BCode}, PDBin.BAgree c A → 0 < A.n →
          (A.ζ : ℝ)⁻¹ ≤ (R.eval (bitSize c) : ℕ) →
          mBar A H ≤ (P.eval (bitSize c) : ℕ) ∧ (finδ A H)⁻¹ ≤ (P.eval (bitSize c) : ℕ) := by
  let D := 9 * (6 * ((2 * L + 1 + 2 * eta0) / cS) + 18 * 128 * L)
  obtain ⟨H,hH⟩ := exists_nat_gt (max L (D / ρ ^ 2))
  have hh : 0 < H := by
    exact_mod_cast (show (0 : ℝ) < H by linarith [(max_lt_iff.mp hH).1])
  have hd : D < H * ρ ^ 2 := (div_lt_iff₀ (by positivity)).mp (max_lt_iff.mp hH).2
  obtain ⟨d,pd,ed⟩ := tableProgram H
  obtain ⟨p,pp,_,ep⟩ := tables_uniform H
  have pb := Poly.id.pair (pd.comp poly_standalone)
  have pr : Poly (fun z : PDBin.BCode × List QEnt => p (standalone z.1,z.2)) :=
    pp.comp ((poly_standalone.comp fst).pair snd)
  refine ⟨H,hh,_,_,pb.finiteTM,pr.finiteTM,?_,fun R => ?_⟩
  · intro A c hc hn
    let F := FullInput.given hc hn
    refine ⟨rfl,ed F,fun b hb => ⟨hb.list hn hρ hd (historyList H F) (historyList_mem H F),
      fun xs hx => ?_⟩⟩
    obtain ⟨hv,y,hy,hg⟩ := ep F xs b hx L ρ hb hρ hd
    exact ⟨hv,y,hy,hg.mono (by linarith)⟩
  · obtain ⟨P,hP⟩ := full_accuracy H 1 R
    exact ⟨P,fun h hn hz => ⟨(hP h hn hz).1,(hP h hn hz).2.1⟩⟩

/-- The compiler accepts the displayed equation and letter matrices of any
correctly encoded exchange system. Only a numerical column marginal is read. -/
def FiniteAt (H lam T : ℕ) (build : TableCode → SparseVI.Game × QEnt)
    (read : TableCode × List QEnt → List QEnt) : Prop :=
  ∀ {A : FullInstance} {c : PDBin.BCode} (hc : PDBin.BAgree c A) (hn : 0 < A.n)
    (d : TableData), TableSpec H (FullInput.given hc hn) d →
    let F := FullInput.given hc hn
    let g := build (c,d)
    let U := numberedA (actionIndex H lam F) hn
    let V := numberedB (actionIndex H lam F) hn
    SparseVI.GameOK g.1 U V ∧ 0 < bv g.2.2 ∧ qval g.2 = finTol A H lam ∧ 0 < qval g.2 ∧
      ∀ w, SparseVI.CCE U V w (qval g.2) → w.rank ≤ T →
        ∀ xs, SparseVI.VectorOK xs (SparseVI.colMarg w) →
          ∃ b, MeanOK F (read ((c,d),xs)) b ∧ LiftMean A H (log T) b

theorem finite_standalone (H : ℕ) (ht : 0 < T) :
    ∃ lam : ℕ, 0 < lam ∧
    ∃ (build : TableCode → SparseVI.Game × QEnt) (read : TableCode × List QEnt → List QEnt),
      FiniteTM build ∧ FiniteTM read ∧ FiniteAt H lam T build read ∧
      ∀ R : Polynomial ℕ, ∃ P : Polynomial ℕ,
        ∀ {A : FullInstance} {c : PDBin.BCode}, PDBin.BAgree c A → 0 < A.n →
          (A.ζ : ℝ)⁻¹ ≤ (R.eval (bitSize c) : ℕ) →
          (finTol A H lam : ℝ)⁻¹ ≤ (P.eval (bitSize c) : ℕ) := by
  obtain ⟨lam,h⟩ := exists_nat_gt (max 0 (4 * (16 * capB H) ^ 4 * (T : ℝ) ^ 2))
  have hl : 0 < lam := by exact_mod_cast (max_lt_iff.mp h).1
  obtain ⟨g,pg,eg⟩ := finiteProgram H lam hl
  obtain ⟨m,pm,em⟩ := meanProgram H lam
  have pr : Poly (fun z : TableCode × List QEnt => m (standalone z.1.1,z.2)) :=
    pm.comp ((poly_standalone.comp (fst.comp fst)).pair snd)
  refine ⟨lam,hl,g,_,pg.finiteTM,pr.finiteTM,?_,fun R => ?_⟩
  · intro A c hc hn d hd
    let F := FullInput.given hc hn
    obtain ⟨hg,he,hv⟩ := eg F c rfl d hd
    refine ⟨hg,he,hv,hv.symm ▸ finTol_pos hn,fun w hw hr xs hx =>
      ⟨_,em F xs _ hx,?_⟩⟩
    exact numbered_mean _ _ hl hw (le_of_eq (congrArg Rat.cast hv)) ht hr (max_lt_iff.mp h).2.le
  · obtain ⟨P,hP⟩ := full_accuracy H lam R
    exact ⟨P,fun h hn hz => (hP h hn hz).2.2⟩

/-- Every rational mean can be supplied in the reader's format, independently
of how the law realizing it is represented. -/
theorem mean_encodable (F : FullInput) (b : Addr (fullA F).n H → Table H → ℝ)
    (hb : ∀ i t, b i t ∈ ratS) : ∃ xs, MeanOK F xs b := by
  let f := fun a => rk (pairOrder H F a)
  have hs : Number.Spec f [] ((enumPair H).f F.encode) :=
    order_spec (pairOrder H F) ((enumPair H).nodup F) ((enumPair H).mem F)
  let e := listingIndex _ _ hs
  choose q hq using fun i t => mem_ratS.mp (mul_mem
    (natCast_mem_ratS (Fintype.card (Table H))) (hb i t))
  let v := fun j => binaryRat (q (e.symm j).1 (e.symm j).2)
  refine ⟨List.ofFn v,by rw [List.length_ofFn]; exact hs.card,fun i t => ?_⟩
  have he : meanPos H F i t = (e (i,t)).val := (listingIndex_val _ _ hs _).symm
  have hv : Complexity.entry (List.ofFn v) (meanPos H F i t) = binaryRat (q i t) := by
    rw [he,Complexity.entry,List.getElem?_eq_getElem (by
      rw [List.length_ofFn]; exact (e (i,t)).isLt)]
    simp [v]
  rw [hv,(binaryRat_ok _).2]
  exact ⟨(binaryRat_ok _).1,hq i t⟩

lemma LiftMean.weaken {b : Addr A.n H → Table H → ℝ} {K : ℝ}
    (h : LiftMean A H L b) (hL : L ≤ K) : LiftMean A H K b := by
  obtain ⟨X,Y,x,y,J,p,q,hp,hq,he,hi,hr⟩ := h
  exact ⟨X,Y,x,y,J,p,q,hp,hq,he,hi.trans hL,hr⟩

/-- Composition at the paper's height and rank parameters. The only
answer input of the two readers together is the column marginal. -/
theorem exchange_standalone (ht : 0 < T) (hρ : 0 < ρ) :
    let K : ℝ := max 1 (⌈log T⌉₊ : ℝ)
    ∃ H lam : ℕ, 0 < H ∧ 0 < lam ∧
    ∃ (tables : PDBin.BCode → TableCode) (points : PDBin.BCode × List QEnt → List (List QEnt))
      (game : TableCode → SparseVI.Game × QEnt) (mean : TableCode × List QEnt → List QEnt),
      FiniteTM tables ∧ FiniteTM points ∧ FiniteTM game ∧ FiniteTM mean ∧
      TablesAt H K ρ tables points ∧ FiniteAt H lam T game mean ∧
      ∀ {A : FullInstance} {c : PDBin.BCode} (hc : PDBin.BAgree c A) (hn : 0 < A.n),
        let F := FullInput.given hc hn
        let g := game (tables c)
        let U := numberedA (actionIndex H lam F) hn
        let V := numberedB (actionIndex H lam F) hn
        SparseVI.GameOK g.1 U V ∧ 0 < qval g.2 ∧
        ∀ w, SparseVI.CCE U V w (qval g.2) → w.rank ≤ T →
          ∀ xs, SparseVI.VectorOK xs (SparseVI.colMarg w) →
            let bs := mean (tables c,xs)
            (∃ b, MeanOK F bs b ∧ LiftMean A H (log T) b) ∧ VIList A ρ (points (c,bs)) := by
  intro K
  obtain ⟨H,hh,t,p,pt,pp,et,_⟩ := tables_standalone (L := K) (le_max_left _ _) hρ
  obtain ⟨lam,hl,g,m,pg,pm,eg,_⟩ := finite_standalone H ht
  refine ⟨H,lam,hh,hl,t,p,g,m,pt,pp,pg,pm,et,eg,?_⟩
  intro A c hc hn
  obtain ⟨he,hd,ep⟩ := et hc hn
  have eq : (c,(t c).2) = t c := Prod.ext he.symm rfl
  have e := eg hc hn _ hd
  rw [eq] at e
  obtain ⟨hg,_,_,hp,er⟩ := e
  refine ⟨hg,hp,fun w hw hr xs hx => ?_⟩
  obtain ⟨b,hb,hj⟩ := er w hw hr xs hx
  have hk : log T ≤ K := (Nat.le_ceil _).trans (le_max_right _ _)
  exact ⟨⟨b,hb,hj⟩,(ep b (hj.weaken hk)).2 _ hb⟩

end Lemmata.SparseEquilibria.Exchange
