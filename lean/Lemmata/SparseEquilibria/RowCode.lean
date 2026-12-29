module

public import Lemmata.SparseEquilibria.UniformGame

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Computing a homogeneous row on a basis vector

Transport a basis query to the two sides of the lift. The variable tags
are independent of both input dimensions.
-/

open Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD Lemmata.PolyhedralPPAD.Exact
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax
open Asm Size
open Superstring.BitCode Superstring.BitCode.Poly Ranked Enum NumE
open Complexity PaperMembership
open OutF
open PDDec AllowE

set_option synthInstance.maxSize 4000

variable {H : ℕ} {I A : Type} [Coded A] {e : I → A} {E : I → FullInput}
  {o : ∀ i, HomCoord (fullA (E i)) H}

def basisVal {V : Type} [DecidableEq V] (o : V) : V → ℝ := Pi.single o 1

def sideVal (F : FullInput) (b : Bool) (o : HomCoord (fullA F) H) (v : FVar (fullA F) H) :=
  basisVal o (some (finSide b v))

def rowVal (F : FullInput) (b : Bool) (r : SRow (FVar (fullA F) H)) (o : HomCoord (fullA F) H) :=
  homV (r.mapV (finSide b)) o

lemma rowVal_eq (F : FullInput) (b : Bool) (r : SRow (FVar (fullA F) H))
    (o : HomCoord (fullA F) H) :
    rowVal F b r o = tval r.terms (sideVal F b o) - r.rhs * basisVal o none := by
  rw [rowVal, ← dotProduct_single_one (homV _) o, homV_dot]
  simp only [SRow.mapV, tval_map]
  rfl

theorem POn.combine {f g : I → List ℕ} (h : POn e f) (k : POn e g) :
    POn e (fun i => pc (f i) (g i)) := (h.pair k).comp poly_pc

theorem POn.prefix {f : I → List ℕ} (h : POn e f) (a : ℕ) :
    POn e (fun i => a :: f i) := ((POn.const a).pair h).comp Poly.cons

theorem POn.tag {f : I → List ℕ} (h : POn e f) (n : ℕ) :
    POn e (fun i => List.replicate n 1 ++ (0 :: f i)) :=
  ((POn.const (List.replicate n 1)).pair (POn.prefix h 0)).comp Poly.append

theorem POn.firstCode {f g : I → List ℕ} (h : POn e (fun i => pc (f i) (g i))) : POn e f :=
  h.left.congr fun i => pfst_pc (f i) (g i)

theorem POn.lastCode {f g : I → List ℕ} (h : POn e (fun i => pc (f i) (g i))) : POn e g :=
  h.right.congr fun i => psnd_pc (f i) (g i)

theorem RealOn.basis {v : ∀ i, HomCoord (fullA (E i)) H}
    (ho : POn e (fun i => homCode H (E i) (o i)))
    (hv : POn e (fun i => homCode H (E i) (v i))) :
    RealOn e (fun i => basisVal (o i) (v i)) := by
  refine (RealOn.pick (hv.test ho) RealOn.one RealOn.zero).congr fun i => ?_
  simp only [basisVal, Pi.single_apply, (homSpec H (E i)).inj.eq_iff]

theorem RealOn.atNone (ho : POn e (fun i => homCode H (E i) (o i))) :
    RealOn e (fun i => basisVal (o i) none) :=
  RealOn.basis (v := fun _ => none) ho (POn.const [0])

theorem RealOn.atVar (b : Bool) {v : ∀ i, FVar (fullA (E i)) H}
    (ho : POn e (fun i => homCode H (E i) (o i)))
    (hv : POn e (fun i => rk (variableOrder H (E i) (v i)))) :
    RealOn e (fun i => sideVal (E i) b (o i) (v i)) := by
  apply RealOn.basis (v := fun i => some (finSide b (v i))) ho
  cases b
  · exact POn.prefix (POn.prefix hv 0) 1
  · exact POn.prefix (POn.prefix hv 1) 1

def histCode (H : ℕ) (F : FullInput) (h : LHist (fullA F).n H) :=
  rk (ordHist H (fullπ F) h)

variable {a : ∀ i, Addr (fullA (E i)).n H} {h : ∀ i, LHist (fullA (E i)).n H}
  {k : ∀ i, Fin (fullA (E i)).n} {j : ∀ i, Fin (fullRows (fullA (E i))).length}

theorem POn.addressAt (ha : POn e (fun i => addrCode H (E i) (a i))) (t : Fin H) :
    POn e (fun i => (fullπ (E i) (a i t)).val) :=
  POn.num (POn.coord (u := fun i => ordAddr H (fullπ (E i)) (a i)) ha t)

theorem POn.historyAt (ha : POn e (fun i => addrCode H (E i) (a i)))
    (s r : Signs H) (t : Fin H) :
    POn e (fun i => histCode H (E i) (histAt (a i) s r t)) := by
  have hp : POn e (fun i => rk (ordAddr t.val (fullπ (E i)) (pre (a i) t))) := by
    apply POn.tuple (u := fun i => ordAddr t.val (fullπ (E i)) (pre (a i) t))
    intro l
    exact POn.single (POn.addressAt ha (Fin.castLT l (l.isLt.trans t.isLt)))
  exact POn.combine (POn.const (rk t)) (POn.combine hp (POn.const (rk (pre s t, pre r t))))

theorem RealOn.hitLaw (b : Bool) (ho : POn e (fun i => homCode H (E i) (o i)))
    (ha : POn e (fun i => addrCode H (E i) (a i))) (θ : Table H) :
    RealOn e (fun i => sideVal (E i) b (o i) (vLaw (a i) θ)) :=
  RealOn.atVar (v := fun i => vLaw (a i) θ) b ho
    (POn.tag (POn.combine ha (POn.const (rk θ))) 0)

theorem RealOn.hitAv (b : Bool) (ho : POn e (fun i => homCode H (E i) (o i)))
    (hh : POn e (fun i => histCode H (E i) (h i))) :
    RealOn e (fun i => sideVal (E i) b (o i) (vAv (h i))) :=
  RealOn.atVar (v := fun i => vAv (h i)) b ho
    (POn.tag hh 1)

theorem RealOn.hitX (b : Bool) (ho : POn e (fun i => homCode H (E i) (o i)))
    (hh : POn e (fun i => histCode H (E i) (h i)))
    (hk : POn e (fun i => coordCode (E i) (k i))) :
    RealOn e (fun i => sideVal (E i) b (o i) (vX (h i) (k i))) :=
  RealOn.atVar (v := fun i => vX (h i) (k i)) b ho
    (POn.tag (POn.combine hh hk) 2)

theorem RealOn.hitT (b : Bool) (ho : POn e (fun i => homCode H (E i) (o i)))
    (hh : POn e (fun i => histCode H (E i) (h i)))
    (hk : POn e (fun i => coordCode (E i) (k i))) :
    RealOn e (fun i => sideVal (E i) b (o i) (vT (h i) (k i))) :=
  RealOn.atVar (v := fun i => vT (h i) (k i)) b ho
    (POn.tag (POn.combine hh hk) 3)

theorem RealOn.hitHh (b : Bool) (ho : POn e (fun i => homCode H (E i) (o i)))
    (hh : POn e (fun i => histCode H (E i) (h i))) :
    RealOn e (fun i => sideVal (E i) b (o i) (vHh (h i))) :=
  RealOn.atVar (v := fun i => vHh (h i)) b ho
    (POn.tag hh 4)

theorem RealOn.hitMu0 (b : Bool) (ho : POn e (fun i => homCode H (E i) (o i)))
    (hh : POn e (fun i => histCode H (E i) (h i))) :
    RealOn e (fun i => sideVal (E i) b (o i) (vMu0 (h i))) :=
  RealOn.atVar (v := fun i => vMu0 (h i)) b ho
    (POn.tag hh 5)

theorem RealOn.hitMu (b : Bool) (ho : POn e (fun i => homCode H (E i) (o i)))
    (hh : POn e (fun i => histCode H (E i) (h i)))
    (hj : POn e (fun i => rowCode (E i) (j i))) :
    RealOn e (fun i => sideVal (E i) b (o i) (vMu (h i) (j i))) :=
  RealOn.atVar (v := fun i => vMu (h i) (j i)) b ho
    (POn.tag (POn.combine hh hj) 6)

theorem RealOn.hitDd (b : Bool) (ho : POn e (fun i => homCode H (E i) (o i)))
    (ha : POn e (fun i => addrCode H (E i) (a i))) (w : Signs H × Signs H) (θ : Table H) :
    RealOn e (fun i => sideVal (E i) b (o i) (vDd (a i, w, θ))) :=
  RealOn.atVar (v := fun i => vDd (a i, w, θ)) b ho
    (POn.tag (POn.combine ha (POn.const (rk (w, θ)))) 7)

theorem RealOn.hitGp (b : Bool) (ho : POn e (fun i => homCode H (E i) (o i)))
    (hh : POn e (fun i => histCode H (E i) (h i)))
    (hk : POn e (fun i => coordCode (E i) (k i))) (σ : Bool) :
    RealOn e (fun i => sideVal (E i) b (o i) (vGp (h i) (k i) σ)) :=
  RealOn.atVar (v := fun i => vGp (h i) (k i) σ) b ho
    (POn.tag (POn.combine hh (POn.combine hk (POn.const (rk σ)))) 8)

theorem RealOn.hitGq (b : Bool) (ho : POn e (fun i => homCode H (E i) (o i)))
    (hh : POn e (fun i => histCode H (E i) (h i)))
    (hk : POn e (fun i => coordCode (E i) (k i))) :
    RealOn e (fun i => sideVal (E i) b (o i) (vGq (h i) (k i))) :=
  RealOn.atVar (v := fun i => vGq (h i) (k i)) b ho
    (POn.tag (POn.combine hh hk) 9)

theorem RealOn.hitRr (b : Bool) (ho : POn e (fun i => homCode H (E i) (o i)))
    (ha : POn e (fun i => addrCode H (E i) (a i))) (w : Signs H × Signs H) (θ : Table H) :
    RealOn e (fun i => sideVal (E i) b (o i) (vRr (a i, w, θ))) :=
  RealOn.atVar (v := fun i => vRr (a i, w, θ)) b ho
    (((POn.const (List.replicate 10 1)).pair (POn.combine ha (POn.const (rk (w, θ))))).comp Poly.append)

theorem RealOn.muAlpha (b : Bool) (he : POn e (fun i => (E i).encode))
    (ho : POn e (fun i => homCode H (E i) (o i)))
    (hh : POn e (fun i => histCode H (E i) (h i)))
    (hk : POn e (fun i => coordCode (E i) (k i))) :
    RealOn e (fun i => ∑ j, (-(fullR (fullA (E i))).α j (k i)) *
      sideVal (E i) b (o i) (vMu (h i) j)) := by
  let c := fun i => rowCode (E i)
  refine RealOn.enumSum (c := c) (z := fun i j => (-(fullR (fullA (E i))).α j (k i)) *
      sideVal (E i) b (o i) (vMu (h i) j))
    (he.comp enumConstraint.poly) (fun i => order_spec (rowOrder (E i))
      (enumConstraint.nodup _) (enumConstraint.mem _)) ?_
  have hv : POn (inputWith e c) (fun p => (rowOrder (E p.1) p.2).val) :=
    POn.num ((POn.arg e c).congr fun p => rowCode_val (E p.1) p.2)
  have ha := RealOn.alphaCode (I := Σ i, Fin (fullRows (fullA (E i))).length) (e := inputWith e c)
    (E := fun p => E p.1) (j := fun p => p.2) (k := fun p => k p.1)
    (POn.base c he) hv (POn.num (POn.base c hk))
  have ht := RealOn.hitMu (I := Σ i, Fin (fullRows (fullA (E i))).length) (e := inputWith e c)
    (E := fun p => E p.1) (H := H) (o := fun p => o p.1) (h := fun p => h p.1)
    (j := fun p => p.2) b (POn.base c ho) (POn.base c hh) (POn.arg e c)
  exact ha.neg.mul ht

theorem RealOn.muBeta (b : Bool) (he : POn e (fun i => (E i).encode))
    (ho : POn e (fun i => homCode H (E i) (o i)))
    (hh : POn e (fun i => histCode H (E i) (h i))) :
    RealOn e (fun i => ∑ j, (-(fullR (fullA (E i))).β j) *
      sideVal (E i) b (o i) (vMu (h i) j)) := by
  let c := fun i => rowCode (E i)
  refine RealOn.enumSum (c := c) (z := fun i j => (-(fullR (fullA (E i))).β j) *
      sideVal (E i) b (o i) (vMu (h i) j))
    (he.comp enumConstraint.poly) (fun i => order_spec (rowOrder (E i))
      (enumConstraint.nodup _) (enumConstraint.mem _)) ?_
  have hv : POn (inputWith e c) (fun p => (rowOrder (E p.1) p.2).val) :=
    POn.num ((POn.arg e c).congr fun p => rowCode_val (E p.1) p.2)
  have ha := RealOn.betaCode (I := Σ i, Fin (fullRows (fullA (E i))).length) (e := inputWith e c)
    (E := fun p => E p.1) (j := fun p => p.2) (POn.base c he) hv
  have ht := RealOn.hitMu (I := Σ i, Fin (fullRows (fullA (E i))).length) (e := inputWith e c)
    (E := fun p => E p.1) (H := H) (o := fun p => o p.1) (h := fun p => h p.1)
    (j := fun p => p.2) b (POn.base c ho) (POn.base c hh) (POn.arg e c)
  exact ha.neg.mul ht

theorem RealOn.xMatch (b : Bool) (he : POn e (fun i => (E i).encode))
    (ho : POn e (fun i => homCode H (E i) (o i)))
    (hh : POn e (fun i => histCode H (E i) (h i)))
    (hk : POn e (fun i => coordCode (E i) (k i))) :
    RealOn e (fun i => ∑ l, (-(LinearMap.toMatrix' (sideMap b (fullA (E i))) (k i) l / 16)) *
      sideVal (E i) b (o i) (vX (h i) l)) := by
  let c := fun i => coordCode (E i)
  refine RealOn.enumSum (c := c) (z := fun i l => (-(LinearMap.toMatrix' (sideMap b (fullA (E i))) (k i) l / 16)) *
      sideVal (E i) b (o i) (vX (h i) l))
    (he.comp enumCoord.poly) (fun i => order_spec (fullπ (E i))
      (enumCoord.nodup _) (enumCoord.mem _)) ?_
  have hv : POn (inputWith e c) (fun p => (fullπ (E p.1) p.2).val) :=
    POn.num ((POn.arg e c).congr fun p => coordCode_val (E p.1) p.2)
  have ha := RealOn.sideEntry (I := Σ i, Fin (fullA (E i)).n) (e := inputWith e c)
    (E := fun p => E p.1) (j := fun p => k p.1) (k := fun p => p.2)
    b (POn.base c he) (POn.num (POn.base c hk)) hv
  have ht := RealOn.hitX (I := Σ i, Fin (fullA (E i)).n) (e := inputWith e c)
    (E := fun p => E p.1) (H := H) (o := fun p => o p.1) (h := fun p => h p.1)
    (k := fun p => p.2) b (POn.base c ho) (POn.base c hh) (POn.arg e c)
  exact (ha.div (RealOn.fixed (ofNat_mem ratS 16))).neg.mul ht

theorem RealOn.xMember (b : Bool) (he : POn e (fun i => (E i).encode))
    (ho : POn e (fun i => homCode H (E i) (o i)))
    (hh : POn e (fun i => histCode H (E i) (h i)))
    (hj : POn e (fun i => rowCode (E i) (j i))) :
    RealOn e (fun i => ∑ k, (fullR (fullA (E i))).α (j i) k *
      sideVal (E i) b (o i) (vX (h i) k)) := by
  let c := fun i => coordCode (E i)
  refine RealOn.enumSum (c := c) (z := fun i k => (fullR (fullA (E i))).α (j i) k *
      sideVal (E i) b (o i) (vX (h i) k))
    (he.comp enumCoord.poly) (fun i => order_spec (fullπ (E i))
      (enumCoord.nodup _) (enumCoord.mem _)) ?_
  have hv : POn (inputWith e c) (fun p => (fullπ (E p.1) p.2).val) :=
    POn.num ((POn.arg e c).congr fun p => coordCode_val (E p.1) p.2)
  have ha := RealOn.alphaCode (I := Σ i, Fin (fullA (E i)).n) (e := inputWith e c)
    (E := fun p => E p.1) (j := fun p => j p.1) (k := fun p => p.2)
    (POn.base c he) (POn.num (POn.base c hj)) hv
  have ht := RealOn.hitX (I := Σ i, Fin (fullA (E i)).n) (e := inputWith e c)
    (E := fun p => E p.1) (H := H) (o := fun p => o p.1) (h := fun p => h p.1)
    (k := fun p => p.2) b (POn.base c ho) (POn.base c hh) (POn.arg e c)
  exact ha.mul ht

end Lemmata.SparseEquilibria.Exchange
