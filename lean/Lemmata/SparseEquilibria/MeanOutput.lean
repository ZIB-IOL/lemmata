module

public import Lemmata.SparseEquilibria.ExchangeMean
public import Lemmata.PolyhedralPPAD.Complexity.FiniteTM

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! A uniform program returning the full density array of thm:finite. -/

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

variable {A : FullInstance} {H lam T : ℕ}

def meanPos (H : ℕ) (E : FullInput) (u : Addr (fullA E).n H) (φ : Table H) :=
  Number.posOf ((enumPair H).f E.encode) (rk (pairOrder H E (u,φ)))

/-- The probability law of the lift is serialized in the manuscript's density units. -/
def MeanOK (E : FullInput) (xs : List QEnt) (b : Addr (fullA E).n H → Table H → ℝ) : Prop :=
  xs.length = ((enumPair H).f E.encode).length ∧
  ∀ u φ, 0 < bv (entry xs (meanPos H E u φ)).2 ∧
    (qval (entry xs (meanPos H E u φ)) : ℝ) = Fintype.card (Table H) * b u φ

abbrev MeanQuery (H lam : ℕ) :=
  Σ E : FullInput, (Σ xs : List QEnt,
    {v : SparseVI.Actions (finN (fullA E) H lam) // SparseVI.VectorOK xs v}) ×
      (Addr (fullA E).n H × Table H)

def MeanQuery.code (p : MeanQuery H lam) : HistoryInput :=
  ((p.1.encode,p.2.1.1),pc (rk (ordAddr H (fullπ p.1) p.2.2.1)) (rk p.2.2.2))

def writeMean (H : ℕ) (f : HistoryInput → FractionCode) (p : List Bool × List QEnt) :=
  ((enumPair H).f p.1).map fun a => packFrac (f (p,a))

theorem poly_writeMean {f : HistoryInput → FractionCode} (hf : Poly f) (H : ℕ) :
    Poly (writeMean H f) :=
  mapFn (poly_packFrac hf) ((enumPair H).poly.comp fst)

lemma writeMean_ok {f : HistoryInput → FractionCode} (E : FullInput)
    (xs : List QEnt) (b : Addr (fullA E).n H → Table H → ℝ)
    (hf : ∀ u φ, Represents (f ((E.encode,xs),rk (pairOrder H E (u,φ))))
      (Fintype.card (Table H) * b u φ)) : MeanOK E (writeMean H f (E.encode,xs)) b := by
  refine ⟨by simp [writeMean],fun u φ => ?_⟩
  have hm := ((enumPair H).mem E _).mpr ⟨pairOrder H E (u,φ),rfl⟩
  simp only [Complexity.entry,writeMean,meanPos,List.getElem?_map,List.getElem?_eq_getElem
    (Number.posOf_lt hm),Number.getElem_posOf hm,Option.map_some,Option.getD_some]
  exact (hf u φ).signed

lemma columnInputs {I : Type} (a : I → List Bool) (x : I → List QEnt) (r : I → List ℕ) :
    POn (fun i => ((a i,x i),r i)) a ∧ POn (fun i => ((a i,x i),r i)) x ∧
    POn (fun i => ((a i,x i),r i)) r := by
  have hp := POn.input (fun i => ((a i,x i),r i))
  exact ⟨hp.fst.fst,hp.fst.snd,hp.snd⟩

lemma RealOn.repairedPair {I : Type} {E : I → FullInput} {xs : I → List QEnt}
    {q : ∀ i, SparseVI.Actions (finN (fullA (E i)) H lam)}
    {u : ∀ i, Addr (fullA (E i)).n H} {φ : I → Table H}
    (hv : ∀ i, SparseVI.VectorOK (xs i) (q i)) :
    RealOn (fun i => (((E i).encode,xs i),pc (rk (ordAddr H (fullπ (E i)) (u i))) (rk (φ i))))
      (fun i => directMean (q i ∘ actionIndex H lam (E i)) (u i) (φ i)) := by
  obtain ⟨d,pd,ed⟩ := uniformData H lam
  let c := fun i => rk (ordAddr H (fullπ (E i)) (u i))
  let r := fun i => pc (c i) (rk (φ i))
  let e := fun i => (((E i).encode,xs i),r i)
  obtain ⟨he,hx,hr⟩ := columnInputs (fun i => (E i).encode) xs r
  have hu : POn e c := hr.left.congr fun i => pfst_pc _ (rk (φ i))
  have ht : POn e (fun i => rk (φ i)) := hr.right.congr fun i => psnd_pc (c i) _
  exact RealOn.casesOf (a := φ)
    (z := fun i => directMean (q i ∘ actionIndex H lam (E i)) (u i)) ht
    (RealOn.repaired (E := E) (q := q) (u := u) pd ed he hx hv hu)

lemma meanQueries (H lam : ℕ) :
    RealOn (@MeanQuery.code H lam) (fun p =>
      directMean (p.2.1.2.val ∘ actionIndex H lam p.1) p.2.2.1 p.2.2.2) :=
  RealOn.repairedPair (I := MeanQuery H lam) (E := fun p => p.1)
    (xs := fun p => p.2.1.1) (q := fun p => p.2.1.2.val)
    (u := fun p => p.2.2.1) (φ := fun p => p.2.2.2) (fun p => p.2.1.2.property)

theorem meanProgram (H lam : ℕ) :
    ∃ read : List Bool × List QEnt → List QEnt, Poly read ∧
      ∀ (E : FullInput) (xs : List QEnt) (q : SparseVI.Actions (finN (fullA E) H lam)),
      SparseVI.VectorOK xs q → MeanOK E (read (E.encode,xs)) (directMean (q ∘ actionIndex H lam E)) := by
  have h := meanQueries H lam
  obtain ⟨f,hf,ef⟩ := (RealOn.ofNat (Fintype.card (Table H))).mul h
  refine ⟨writeMean H f,poly_writeMean hf H,fun E xs q hv => writeMean_ok _ _ _ ?_⟩
  intro u φ
  exact ef ⟨E,⟨xs,q,hv⟩,u,φ⟩

/-- For every positive fixed height and rank bound the game and mean reader are
uniform over the compiled full instances. The tolerance uses the actual game size. -/
theorem finite_mean_uniform (hH : 0 < H) (ht : 0 < T) :
    ∃ lam c : ℕ, 0 < lam ∧ 0 < c ∧
    ∃ (build : List Bool → SparseVI.Game) (read : List Bool × List QEnt → List QEnt),
    FiniteTM build ∧ FiniteTM read ∧ ∀ E : EndOfLine,
      let A := numberedA (actionIndex H lam E) (instF_pos E)
      let B := numberedB (actionIndex H lam E) (instF_pos E)
      SparseVI.GameOK (build E.encode) A B ∧
      ∀ w, SparseVI.CCE A B w (SparseVI.target c (build E.encode)) → w.rank ≤ T →
        ∀ xs, SparseVI.VectorOK xs (SparseVI.colMarg w) →
          ∃ b, MeanOK E (read (E.encode,xs)) (H := H) b ∧ LiftMean (instF E) H (log T) b := by
  obtain ⟨lam,h⟩ := exists_nat_gt (max 0 (4 * (16 * capB H) ^ 4 * (T : ℝ) ^ 2))
  have hl : 0 < lam := by exact_mod_cast (max_lt_iff.mp h).1
  obtain ⟨c,hc,hc'⟩ := fin_target_le hH hl
  obtain ⟨a,ha,ha'⟩ := target_of_count hH hl hc
  obtain ⟨d,pd,ed⟩ := uniformData H lam
  obtain ⟨r,pr,er⟩ := meanProgram H lam
  have hg := (poly_gameFrom H lam).comp (Poly.id.pair pd)
  refine ⟨lam,a,hl,ha,_,r,hg.finiteTM,pr.finiteTM,fun E => ?_⟩
  have hk := gameFrom_ok (ed E) hl
  refine ⟨hk,fun w hw hr xs hx => ⟨_,er E xs _ hx,?_⟩⟩
  exact numbered_mean _ _ hl hw ((ha' E _ hk.1).trans (hc' E)) ht hr (max_lt_iff.mp h).2.le

end Lemmata.SparseEquilibria.Exchange
