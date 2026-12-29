module

public import Lemmata.SparseEquilibria.MeanOutput

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! The second decoder reads only the visible density mean. -/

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

section Read
variable {I B : Type} [Coded B] {e : I → B} {E : I → FullInput}
  {ys : I → List QEnt} {b : ∀ i, Addr (fullA (E i)).n H → Table H → ℝ}
  {u : ∀ i, Addr (fullA (E i)).n H}
  {j : ∀ i, Fin (fullA (E i)).n} {h : ∀ i, History (fullA (E i)) H}

theorem RealOn.meanLawEntry (he : POn e (fun i => (E i).encode)) (hy : POn e ys)
    (hv : ∀ i, MeanOK (E i) (ys i) (b i))
    (hu : POn e (fun i => rk (ordAddr H (fullπ (E i)) (u i)))) (φ : Table H) :
    RealOn e (fun i => b i (u i) φ) := by
  have hc := (hu.pair (POn.const (rk φ))).comp poly_pc
  have hp : POn e (fun i => meanPos H (E i) (u i) φ) :=
    ((he.comp (enumPair H).poly).pair hc).comp (Poly.poly_posOf [])
  have hr := (hy.atD hp Complexity.dflt).rat (fun i => ((hv i).2 (u i) φ).1)
  apply (hr.div (RealOn.ofNat (Fintype.card (Table H)))).congr
  intro i
  have hv' := ((hv i).2 (u i) φ).2
  unfold Complexity.entry at hv'
  rw [hv']
  have hpos : (0 : ℝ) < Fintype.card (Table H) := by exact_mod_cast Fintype.card_pos
  field_simp

theorem RealOn.meanBranch (he : POn e (fun i => (E i).encode)) (hy : POn e ys)
    (hv : ∀ i, MeanOK (E i) (ys i) (b i))
    (hu : POn e (fun i => rk (ordAddr H (fullπ (E i)) (u i))))
    (hj : POn e (fun i => (fullπ (E i) (j i)).val)) (k : Fin H) (s o : Signs H) :
    RealOn e (fun i => readField (b i) (u i) k s o (j i)) := by
  have ht := RealOn.meanLawEntry (u := fun i => Function.update (u i) k (j i))
    he hy hv (POn.updateAddr hu hj k)
  have hn := RealOn.filteredSum (z := fun i => b i (Function.update (u i) k (j i))) ht
    (fun θ => Agrees θ s o k.val ∧ θ k (pre o k) = true)
  have hm := RealOn.filteredSum (z := fun i => b i (Function.update (u i) k (j i))) ht
    (fun θ => Agrees θ s o k.val)
  have h16 : RealOn e (fun _ => 16) := (RealOn.const 16).congr (by norm_num)
  have hh : RealOn e (fun _ => 1 / 2) := (RealOn.const (1/2)).congr (by norm_num)
  exact h16.mul ((hn.div hm).sub hh)

def lawHistory (E : FullInput) (b : Addr (fullA E).n H → Table H → ℝ)
    (h : History (fullA E) H) :=
  readField b h.1 h.2.1 h.2.2.2 h.2.2.1

theorem RealOn.meanField (he : POn e (fun i => (E i).encode)) (hy : POn e ys)
    (hv : ∀ i, MeanOK (E i) (ys i) (b i))
    (hh : POn e (fun i => historyCode H (E i) (h i)))
    (hj : POn e (fun i => (fullπ (E i) (j i)).val)) :
    RealOn e (fun i => lawHistory (E i) (b i) (h i) (j i)) := by
  have hu : POn e (fun i => rk (ordAddr H (fullπ (E i)) (h i).1)) :=
    hh.left.congr fun i => pfst_pc _ (rk (h i).2)
  have hk : POn e (fun i => rk (h i).2) :=
    hh.right.congr fun i => psnd_pc (rk (ordAddr H (fullπ (E i)) (h i).1)) _
  exact RealOn.casesOf (a := fun i => (h i).2)
    (z := fun i v => lawHistory (E i) (b i) ((h i).1,v) (j i)) hk fun v =>
      RealOn.meanBranch (E := E) (b := b) (j := j) (u := fun i => (h i).1) he hy hv hu hj v.1 v.2.2 v.2.1

theorem RealOn.meanPoint (he : POn e (fun i => (E i).encode)) (hy : POn e ys)
    (hv : ∀ i, MeanOK (E i) (ys i) (b i))
    (hh : POn e (fun i => historyCode H (E i) (h i)))
    (hj : POn e (fun i => (fullπ (E i) (j i)).val)) :
    RealOn e (fun i => fromMean (fullA (E i)) (b i) (h i) (j i)) := by
  let c := fun i => coordCode (E i)
  have hk : POn (inputWith e c) (fun p => (fullπ (E p.1) p.2).val) :=
    POn.num ((POn.arg e c).congr fun p => coordCode_val (E p.1) p.2)
  have hx := RealOn.meanField (I := Σ i, Fin (fullA (E i)).n) (e := inputWith e c)
    (H := H) (E := fun p => E p.1) (b := fun p => b p.1)
    (j := fun p => p.2) (h := fun p => h p.1)
    (POn.base c he) (POn.base c hy) (fun p => hv p.1) (POn.base c hh) hk
  unfold fromMean jinv
  simp only [Pi.sub_apply]
  exact (RealOn.meanField he hy hv hh hj).sub (RealOn.matching he hj
    (x := fun i => lawHistory (E i) (b i) (h i)) hx)

end Read

abbrev ListQuery (H : ℕ) :=
  Σ E : FullInput, (Σ xs : List QEnt,
    {b : Addr (fullA E).n H → Table H → ℝ // MeanOK E xs b}) × History (fullA E) H

def ListQuery.code (p : ListQuery H) : HistoryInput :=
  ((p.1.encode,p.2.1.1),historyCode H p.1 p.2.2)

theorem meanPointProgram (H : ℕ) :
    ∃ point : HistoryInput → List QEnt, Poly point ∧ ∀ (E : FullInput) (xs : List QEnt)
      (b : Addr (fullA E).n H → Table H → ℝ), MeanOK E xs b → ∀ h,
      let ys := point ((E.encode,xs),historyCode H E h)
      SparseVI.VectorOK ys (ptOf ys (fullA E).n) ∧
        ptOf ys (fullA E).n ∘ fullπ E = fromMean (fullA E) b h := by
  let c := fun p : ListQuery H => fun i : Fin (fullA p.1).n => (fullπ p.1 i).val
  have hp := POn.input (@ListQuery.code H)
  have hc := RealOn.meanPoint (I := Σ p : ListQuery H, Fin (fullA p.1).n)
    (e := inputWith ListQuery.code c) (E := fun p => p.1.1) (H := H)
    (b := fun p => p.1.2.1.2.val) (j := fun p => p.2) (h := fun p => p.1.2.2)
    (POn.base c hp.fst.fst) (POn.base c hp.fst.snd) (fun p => p.1.2.1.2.property)
    (POn.base c hp.snd) (POn.arg ListQuery.code c)
  obtain ⟨u,hu,eu⟩ := hc
  refine ⟨pointList u,poly_pointList hu,fun E xs b hv a => ?_⟩
  have h (i : Fin (fullA E).n) : Represents
      (u (((E.encode,xs),historyCode H E a),(fullπ E i).val)) (fromMean (fullA E) b a i) :=
    eu ⟨⟨E,⟨xs,b,hv⟩,a⟩,i⟩
  refine ⟨⟨by simp [pointList,gameDim_eq],?_,rfl⟩,pointList_eq _ _ _ _ _ h⟩
  intro q hq
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rw [gameDim_eq] at hj
  let i : Fin (fullA E).n := ⟨j,List.mem_range.mp hj⟩
  have hd := (h ((fullπ E).symm i)).signed.1
  rw [Equiv.apply_symm_apply] at hd
  exact hd

/-- For all encoded full instances the list reader takes just the source and
the mean. Every entry lies in the polytope and some entry has small gap. -/
theorem tables_uniform (H : ℕ) :
    ∃ read : List Bool × List QEnt → List (List QEnt), Poly read ∧ FiniteTM read ∧
      ∀ (E : FullInput) (xs : List QEnt) (b : Addr (fullA E).n H → Table H → ℝ),
      MeanOK E xs b → ∀ L ρ : ℝ, LiftMean (fullA E) H L b → 0 < ρ →
      9 * (6 * ((2 * L + 1 + 2 * eta0) / cS) + 18 * 128 * L) < H * ρ ^ 2 →
      let ys := read (E.encode,xs)
      let val := fun y => ptOf y (fullA E).n ∘ fullπ E
      (∀ y ∈ ys, SparseVI.VectorOK y (ptOf y (fullA E).n) ∧ val y ∈ (fullA E).polytope) ∧
        ∃ y ∈ ys, GapLE (fullA E).polytope (fullA E).M (val y) (2 * ρ / 3) := by
  obtain ⟨p,hp,ep⟩ := meanPointProgram H
  let read := fun z : List Bool × List QEnt => ((enumHistory H).f z.1).map fun a => p (z,a)
  have hc : Poly read := mapFn hp ((enumHistory H).poly.comp fst)
  refine ⟨read,hc,hc.finiteTM,fun E xs b hv L ρ hb hr hH => ?_⟩
  have eqn : read (E.encode,xs) = (historyList H E).map
      (fun h => p ((E.encode,xs),historyCode H E h)) := by
    simp only [read,← historyList_codes,List.map_map,Function.comp_def]
  dsimp only
  rw [eqn]
  constructor
  · intro y hy
    obtain ⟨h,_,rfl⟩ := List.mem_map.mp hy
    exact ⟨(ep E xs b hv h).1,(ep E xs b hv h).2.symm ▸ hb.feasible (fullPos E) h⟩
  obtain ⟨x,hx,hg⟩ := (hb.list (fullPos E) hr hH (historyList H E) (historyList_mem H E)).2
  obtain ⟨h,hm,rfl⟩ := List.mem_map.mp hx
  refine ⟨_,List.mem_map_of_mem hm,?_⟩
  rw [(ep E xs b hv h).2]
  exact hg

/-- The finite game, the visible mean, and the feasible list use one height.
The third program receives the mean and the source alone. -/
theorem finite_tables_chain (ht : 0 < T) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ H lam c : ℕ, 0 < H ∧ 0 < lam ∧ 0 < c ∧
    ∃ (build : List Bool → SparseVI.Game) (mean : List Bool × List QEnt → List QEnt)
      (points : List Bool × List QEnt → List (List QEnt)),
    FiniteTM build ∧ FiniteTM mean ∧ FiniteTM points ∧ ∀ E : EndOfLine,
      let A := numberedA (actionIndex H lam E) (instF_pos E)
      let B := numberedB (actionIndex H lam E) (instF_pos E)
      SparseVI.GameOK (build E.encode) A B ∧
      ∀ w, SparseVI.CCE A B w (SparseVI.target c (build E.encode)) → w.rank ≤ T →
        ∀ xs, SparseVI.VectorOK xs (SparseVI.colMarg w) →
          let ms := mean (E.encode,xs)
          let ys := points (E.encode,ms)
          let val := fun y => ptOf y (instF E).n ∘ πF E
          (∃ b, MeanOK E ms (H := H) b ∧ LiftMean (instF E) H (log T) b) ∧
          (∀ y ∈ ys, SparseVI.VectorOK y (ptOf y (instF E).n) ∧ val y ∈ (instF E).polytope) ∧
          ∃ y ∈ ys, GapLE (instF E).polytope (instF E).M (val y) (2 * ρ / 3) := by
  let L := log T
  let D := 9 * (6 * ((2 * L + 1 + 2 * eta0) / cS) + 18 * 128 * L)
  obtain ⟨H,hH⟩ := exists_nat_gt (max 0 (D / ρ ^ 2))
  have hh : 0 < H := by exact_mod_cast (max_lt_iff.mp hH).1
  have hd : D < H * ρ ^ 2 := (div_lt_iff₀ (by positivity)).mp (max_lt_iff.mp hH).2
  obtain ⟨lam,c,hl,hc,g,m,pg,pm,hg⟩ := finite_mean_uniform hh ht
  obtain ⟨p,-,pp,hp⟩ := tables_uniform H
  refine ⟨H,lam,c,hh,hl,hc,g,m,p,pg,pm,pp,fun E => ⟨(hg E).1,fun w hw hr xs hx => ?_⟩⟩
  obtain ⟨b,hb,hj⟩ := (hg E).2 w hw hr xs hx
  exact ⟨⟨b,hb,hj⟩,hp E _ b hb L ρ hj hρ hd⟩

end Lemmata.SparseEquilibria.Exchange
