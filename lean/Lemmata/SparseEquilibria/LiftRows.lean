module

public import Lemmata.SparseEquilibria.LiftBounds

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The lifted polytope of `thm:tables` as an explicit finite row system

"For fixed `H` the size and the bit complexity are polynomial." The constraints `InLift` are
written as an explicit list of sparse linear rows over a finite set of variables:

* `LHist n H`: the histories `(k, ι_{<k}, s_{<k}, o_{<k})`; `Cell n H`: the triples
  `(ι, w, Θ)` of a list, a full transcript and an opposing table;
* `LVar n H m`: the variables, one for each coordinate of `Lift n H m` (law, reach, `a_v x_v`,
  `a_v t_v`, `a_v h_v`, `μ₀`, `μ_j`, `a_w d_w`, the three scaled scores); `vec`/`ofVec` are
  mutually inverse (`vec_ofVec`, `ofVec_vec`);
* `SRow V`: a sparse row (a list of `(variable, coefficient)` terms, a right side, and whether it
  is an equation); `SRow.Sat`;
* `liftRows R A L`: 23 families of rows, one per field of `InLift` (the sign-line field split
  into its `+`, `−` and lower-bound parts; the cell conditions `χ = 1`, `χ = 0` by trivial rows);
  the reach `a(ι, s, o, k)` is the `0/1` sum `reachT` of law entries;
* **`inLift_iff_rows`**: `InLift R A L p ↔ ∀ r ∈ liftRows R A L, r.Sat (vec p)`, hence (with
  `ofVec`) the row system has exactly the points of the lifted polytope (`rows_iff_inLift`).
-/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse

variable {n H m : ℕ}

/-! ### Sparse rows -/

/-- A sparse linear row: `Σ_t c_t x_{v_t} = rhs` (`eq`) or `≤ rhs`. -/
structure SRow (V : Type*) where
  terms : List (V × ℝ)
  rhs : ℝ
  eq : Bool

/-- The value of a list of terms. -/
def tval {V : Type*} (l : List (V × ℝ)) (x : V → ℝ) : ℝ := (l.map fun t => t.2 * x t.1).sum

/-- A point satisfies a row. -/
def SRow.Sat {V : Type*} (r : SRow V) (x : V → ℝ) : Prop :=
  if r.eq then tval r.terms x = r.rhs else tval r.terms x ≤ r.rhs

/-- The terms `(v i, c i)` over a finite index type. -/
def sumT {V I : Type*} [Fintype I] (f : I → V × ℝ) : List (V × ℝ) := (univ : Finset I).toList.map f

/-- The rows `f i` over a finite index type. -/
def fam {V I : Type*} [Fintype I] (f : I → SRow V) : List (SRow V) := (univ : Finset I).toList.map f

/-- `Σ ≤ rhs`. -/
def leRow {V : Type*} (l : List (V × ℝ)) (c : ℝ) : SRow V := ⟨l, c, false⟩
/-- `Σ = rhs`. -/
def eqRow {V : Type*} (l : List (V × ℝ)) (c : ℝ) : SRow V := ⟨l, c, true⟩
/-- The trivial row `0 ≤ 0`. -/
def trivRow {V : Type*} : SRow V := ⟨[], 0, false⟩

section RowLemmas
variable {V : Type*} (x : V → ℝ)

@[simp] lemma tval_nil : tval ([] : List (V × ℝ)) x = 0 := rfl
@[simp] lemma tval_cons (t : V × ℝ) (l : List (V × ℝ)) : tval (t :: l) x = t.2 * x t.1 + tval l x := by
  simp [tval]
@[simp] lemma tval_append (l l' : List (V × ℝ)) : tval (l ++ l') x = tval l x + tval l' x := by
  simp [tval]
@[simp] lemma tval_sumT {I : Type*} [Fintype I] (f : I → V × ℝ) :
    tval (sumT f) x = ∑ i, (f i).2 * x (f i).1 := by
  unfold tval sumT; rw [List.map_map]; exact Finset.sum_map_toList _ _

@[simp] lemma sat_leRow (l : List (V × ℝ)) (c : ℝ) : (leRow l c).Sat x ↔ tval l x ≤ c := by
  simp [leRow, SRow.Sat]
@[simp] lemma sat_eqRow (l : List (V × ℝ)) (c : ℝ) : (eqRow l c).Sat x ↔ tval l x = c := by
  simp [eqRow, SRow.Sat]
@[simp] lemma sat_trivRow : (trivRow : SRow V).Sat x := by simp [trivRow, SRow.Sat]

lemma forall_mem_fam {I : Type*} [Fintype I] (f : I → SRow V) (P : SRow V → Prop) :
    (∀ r ∈ fam f, P r) ↔ ∀ i, P (f i) := by
  simp [fam]

end RowLemmas

/-! ### The variables -/

/-- Histories `(k, ι_{<k}, s_{<k}, o_{<k})`. -/
abbrev LHist (n H : ℕ) := Σ k : Fin H, (Fin k → Fin n) × (Fin k → Bool) × (Fin k → Bool)

/-- Cells `(ι, w, Θ)`. -/
abbrev Cell (n H : ℕ) := Addr n H × (Signs H × Signs H) × Table H

/-- The variables of the lifted polytope: law, reach, `X`, `T`, `hh`, `μ₀`, `μ`, `dd`, `gp`, `gq`,
`rr`. -/
abbrev LVar (n H m : ℕ) :=
  (Addr n H × Table H) ⊕ LHist n H ⊕ (LHist n H × Fin n) ⊕ (LHist n H × Fin n) ⊕ LHist n H ⊕
    LHist n H ⊕ (LHist n H × Fin m) ⊕ Cell n H ⊕ (LHist n H × Fin n × Bool) ⊕
    (LHist n H × Fin n) ⊕ Cell n H

def vLaw (ι : Addr n H) (θ : Table H) : LVar n H m := .inl (ι, θ)
def vAv (h : LHist n H) : LVar n H m := .inr (.inl h)
def vX (h : LHist n H) (i : Fin n) : LVar n H m := .inr (.inr (.inl (h, i)))
def vT (h : LHist n H) (i : Fin n) : LVar n H m := .inr (.inr (.inr (.inl (h, i))))
def vHh (h : LHist n H) : LVar n H m := .inr (.inr (.inr (.inr (.inl h))))
def vMu0 (h : LHist n H) : LVar n H m := .inr (.inr (.inr (.inr (.inr (.inl h)))))
def vMu (h : LHist n H) (j : Fin m) : LVar n H m := .inr (.inr (.inr (.inr (.inr (.inr (.inl (h, j)))))))
def vDd (c : Cell n H) : LVar n H m := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl c)))))))
def vGp (h : LHist n H) (i : Fin n) (σ : Bool) : LVar n H m :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (h, i, σ)))))))))
def vGq (h : LHist n H) (i : Fin n) : LVar n H m :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (h, i))))))))))
def vRr (c : Cell n H) : LVar n H m :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr c)))))))))

/-- The coordinate vector of a lifted point. -/
def vec (p : Lift n H m) : LVar n H m → ℝ
  | .inl x => p.law x.1 x.2
  | .inr (.inl h) => p.av h.1 h.2.1 h.2.2.1 h.2.2.2
  | .inr (.inr (.inl x)) => p.X x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2
  | .inr (.inr (.inr (.inl x))) => p.T x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2
  | .inr (.inr (.inr (.inr (.inl h)))) => p.hh h.1 h.2.1 h.2.2.1 h.2.2.2
  | .inr (.inr (.inr (.inr (.inr (.inl h))))) => p.mu0 h.1 h.2.1 h.2.2.1 h.2.2.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) => p.mu x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl c))))))) => p.dd c.1 c.2.1 c.2.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) =>
      p.gp x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) =>
      p.gq x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr c))))))))) => p.rr c.1 c.2.1 c.2.2

/-- The lifted point of a coordinate vector. -/
def ofVec (x : LVar n H m → ℝ) : Lift n H m where
  law ι θ := x (vLaw ι θ)
  av k a b c := x (vAv ⟨k, (a, b, c)⟩)
  X k a b c i := x (vX ⟨k, (a, b, c)⟩ i)
  T k a b c i := x (vT ⟨k, (a, b, c)⟩ i)
  hh k a b c := x (vHh ⟨k, (a, b, c)⟩)
  mu0 k a b c := x (vMu0 ⟨k, (a, b, c)⟩)
  mu k a b c j := x (vMu ⟨k, (a, b, c)⟩ j)
  dd ι w φ := x (vDd (ι, w, φ))
  gp k a b c i σ := x (vGp ⟨k, (a, b, c)⟩ i σ)
  gq k a b c i := x (vGq ⟨k, (a, b, c)⟩ i)
  rr ι w φ := x (vRr (ι, w, φ))

lemma ofVec_vec (p : Lift n H m) : ofVec (vec p) = p := rfl

lemma vec_ofVec (x : LVar n H m → ℝ) : vec (ofVec x) = x := by
  funext v
  rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

section VecLemmas
variable (p : Lift n H m)
@[simp] lemma vec_law (ι : Addr n H) (θ : Table H) : vec p (vLaw ι θ) = p.law ι θ := rfl
@[simp] lemma vec_av (h : LHist n H) : vec p (vAv h) = p.av h.1 h.2.1 h.2.2.1 h.2.2.2 := rfl
@[simp] lemma vec_X (h : LHist n H) (i : Fin n) : vec p (vX h i) = p.X h.1 h.2.1 h.2.2.1 h.2.2.2 i := rfl
@[simp] lemma vec_T (h : LHist n H) (i : Fin n) : vec p (vT h i) = p.T h.1 h.2.1 h.2.2.1 h.2.2.2 i := rfl
@[simp] lemma vec_hh (h : LHist n H) : vec p (vHh h) = p.hh h.1 h.2.1 h.2.2.1 h.2.2.2 := rfl
@[simp] lemma vec_mu0 (h : LHist n H) : vec p (vMu0 h) = p.mu0 h.1 h.2.1 h.2.2.1 h.2.2.2 := rfl
@[simp] lemma vec_mu (h : LHist n H) (j : Fin m) :
    vec p (vMu h j) = p.mu h.1 h.2.1 h.2.2.1 h.2.2.2 j := rfl
@[simp] lemma vec_dd (c : Cell n H) : vec p (vDd c) = p.dd c.1 c.2.1 c.2.2 := rfl
@[simp] lemma vec_gp (h : LHist n H) (i : Fin n) (σ : Bool) :
    vec p (vGp h i σ) = p.gp h.1 h.2.1 h.2.2.1 h.2.2.2 i σ := rfl
@[simp] lemma vec_gq (h : LHist n H) (i : Fin n) :
    vec p (vGq h i) = p.gq h.1 h.2.1 h.2.2.1 h.2.2.2 i := rfl
@[simp] lemma vec_rr (c : Cell n H) : vec p (vRr c) = p.rr c.1 c.2.1 c.2.2 := rfl
end VecLemmas

/-! ### The rows -/

/-- The history of `(ι, s, o)` at depth `k`. -/
def histAt (ι : Addr n H) (s o : Signs H) (k : Fin H) : LHist n H := ⟨k, (pre ι k, pre s k, pre o k)⟩

/-- The `0/1` reach sum `c · a(ι, s, o, k) = Σ_θ c [θ agrees] law(ι, θ)`. -/
def reachT (c : ℝ) (ι : Addr n H) (s o : Signs H) (k : ℕ) : List (LVar n H m × ℝ) :=
  sumT fun θ : Table H => (vLaw ι θ, if Agrees θ s o k then c else 0)

@[simp] lemma tval_reachT (p : Lift n H m) (c : ℝ) (ι : Addr n H) (s o : Signs H) (k : ℕ) :
    tval (reachT c ι s o k) (vec p) = c * reach (p.law ι) s o k := by
  simp only [reachT, tval_sumT, vec_law, reach, mul_sum]
  exact Finset.sum_congr rfl fun θ _ => by split_ifs <;> simp

section Rows
variable (R : Rows n m) (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) {ε : ℝ}
  (L : ScoreLines ε (dLow H) (Fintype.card (Table H) + 1))

/-- `−law(ι, θ) ≤ −lawLow`. -/
def lawLowR (x : Addr n H × Table H) : SRow (LVar n H m) :=
  leRow [(vLaw x.1 x.2, -1)] (-lawLow H)
/-- `Σ_θ law(ι, θ) = 1`. -/
def lawSumR (ι : Addr n H) : SRow (LVar n H m) := eqRow (sumT fun θ => (vLaw ι θ, 1)) 1
/-- `Σ_θ [agrees] law(ι, θ) − a_v = 0`. -/
def reachR (x : Addr n H × Signs H × Signs H × Fin H) : SRow (LVar n H m) :=
  eqRow (reachT 1 x.1 x.2.1 x.2.2.1 x.2.2.2.val ++
    [(vAv (histAt x.1 x.2.1 x.2.2.1 x.2.2.2), -1)]) 0
/-- `Σ_θ [agrees, θ = +] law − a_v/2 − Σ_i (A_{ι_k i}/16) X_i = 0`. -/
def plusR (x : Addr n H × Signs H × Signs H × Fin H) : SRow (LVar n H m) :=
  eqRow ((sumT fun θ : Table H => (vLaw x.1 θ,
      if Agrees θ x.2.1 x.2.2.1 x.2.2.2.val ∧ θ x.2.2.2 (pre x.2.2.1 x.2.2.2) = true then 1 else 0)) ++
    [(vAv (histAt x.1 x.2.1 x.2.2.1 x.2.2.2), -(1 / 2))] ++
    sumT fun i => (vX (histAt x.1 x.2.1 x.2.2.1 x.2.2.2) i,
      -(LinearMap.toMatrix' A (x.1 x.2.2.2) i / 16))) 0
/-- `Σ_i α_{ji} X_i − β_j a_v ≤ 0`. -/
def memR (x : LHist n H × Fin m) : SRow (LVar n H m) :=
  leRow (sumT (fun i => (vX x.1 i, R.α x.2 i)) ++ [(vAv x.1, -R.β x.2)]) 0
/-- `−3 a_v − T_i ≤ 0`. -/
def tloR (x : LHist n H × Fin n) : SRow (LVar n H m) := leRow [(vAv x.1, -3), (vT x.1 x.2, -1)] 0
/-- `T_i − 3 a_v ≤ 0`. -/
def thiR (x : LHist n H × Fin n) : SRow (LVar n H m) := leRow [(vT x.1 x.2, 1), (vAv x.1, -3)] 0
/-- `hh − 4 a_v ≤ 0`. -/
def hboxR (h : LHist n H) : SRow (LVar n H m) := leRow [(vHh h, 1), (vAv h, -4)] 0
/-- `−μ₀ ≤ 0`. -/
def mu0R (h : LHist n H) : SRow (LVar n H m) := leRow [(vMu0 h, -1)] 0
/-- `−μ_j ≤ 0`. -/
def muR (x : LHist n H × Fin m) : SRow (LVar n H m) := leRow [(vMu x.1 x.2, -1)] 0
/-- `T_i / n − Σ_j α_{ji} μ_j = 0`. -/
def dualTR (x : LHist n H × Fin n) : SRow (LVar n H m) :=
  eqRow ((vT x.1 x.2, 1 / n) :: sumT fun j => (vMu x.1 j, -R.α j x.2)) 0
/-- `hh − μ₀ − Σ_j β_j μ_j = 0`. -/
def dualHR (h : LHist n H) : SRow (LVar n H m) :=
  eqRow ((vHh h, 1) :: (vMu0 h, -1) :: sumT fun j => (vMu h j, -R.β j)) 0
/-- On the cell: `dLow · a_w − dd ≤ 0`. -/
def dLowR (x : Cell n H) : SRow (LVar n H m) :=
  if chi x.2.1 x.2.2 = 1 then leRow (reachT (dLow H) x.1 x.2.1.1 x.2.1.2 H ++ [(vDd x, -1)]) 0
  else trivRow
/-- Off the cell: `dd = 0`. -/
def dOffR (x : Cell n H) : SRow (LVar n H m) :=
  if chi x.2.1 x.2.2 = 0 then eqRow [(vDd x, 1)] 0 else trivRow
/-- `Σ_Θ χ dd − a_w = 0`. -/
def dSumR (x : Addr n H × (Signs H × Signs H)) : SRow (LVar n H m) :=
  eqRow (sumT (fun φ => (vDd (x.1, x.2, φ), chi x.2 φ)) ++ reachT (-1) x.1 x.2.1 x.2.2 H) 0
/-- `gp₊ − q₁(X + T) − q₂ a_v ≤ 0` for the line `q` of the `+` family. -/
def gpPlusR (x : LHist n H × Fin n × Fin L.plus.N) : SRow (LVar n H m) :=
  leRow [(vGp x.1 x.2.1 true, 1), (vX x.1 x.2.1, -((L.plus.A x.2.2).1 : ℝ)),
    (vT x.1 x.2.1, -((L.plus.A x.2.2).1 : ℝ)), (vAv x.1, -((L.plus.A x.2.2).2 : ℝ))] 0
/-- `gp₋ − q₁(X + T) − q₂ a_v ≤ 0` for the line `q` of the `−` family. -/
def gpMinusR (x : LHist n H × Fin n × Fin L.minus.N) : SRow (LVar n H m) :=
  leRow [(vGp x.1 x.2.1 false, 1), (vX x.1 x.2.1, -((L.minus.A x.2.2).1 : ℝ)),
    (vT x.1 x.2.1, -((L.minus.A x.2.2).1 : ℝ)), (vAv x.1, -((L.minus.A x.2.2).2 : ℝ))] 0
/-- The lower sign constant. -/
def signLo (σ : Bool) : ℝ := if σ then L.plus.lo else L.minus.lo
/-- `m_𝒜 a_v − gp ≤ 0`. -/
def gpLowR (x : LHist n H × Fin n × Bool) : SRow (LVar n H m) :=
  leRow [(vAv x.1, signLo L x.2.2), (vGp x.1 x.2.1 x.2.2, -1)] 0
/-- `gq − q₁(X − T) − q₂ a_v ≤ 0`. -/
def gqLeR (x : LHist n H × Fin n × Fin L.quad.N) : SRow (LVar n H m) :=
  leRow [(vGq x.1 x.2.1, 1), (vX x.1 x.2.1, -((L.quad.A x.2.2).1 : ℝ)),
    (vT x.1 x.2.1, ((L.quad.A x.2.2).1 : ℝ)), (vAv x.1, -((L.quad.A x.2.2).2 : ℝ))] 0
/-- `m_𝒜 a_v − gq ≤ 0`. -/
def gqGeR (x : LHist n H × Fin n) : SRow (LVar n H m) :=
  leRow [(vAv x.1, L.quad.lo), (vGq x.1 x.2, -1)] 0
/-- On the cell: `rr − q₁ |F_w| dd − q₂ a_w ≤ 0`. -/
def rrLeR (x : Cell n H × Fin L.rest.N) : SRow (LVar n H m) :=
  if chi x.1.2.1 x.1.2.2 = 1 then
    leRow ((vRr x.1, 1) :: (vDd x.1, -(((L.rest.A x.2).1 : ℝ) * cardF x.1.2.1)) ::
      reachT (-((L.rest.A x.2).2 : ℝ)) x.1.1 x.1.2.1.1 x.1.2.1.2 H) 0
  else trivRow
/-- On the cell: `m_𝒜 a_w − rr ≤ 0`. -/
def rrGeR (x : Cell n H) : SRow (LVar n H m) :=
  if chi x.2.1 x.2.2 = 1 then leRow (reachT L.rest.lo x.1 x.2.1.1 x.2.1.2 H ++ [(vRr x, -1)]) 0
  else trivRow
/-- Off the cell: `rr = 0`. -/
def rrOffR (x : Cell n H) : SRow (LVar n H m) :=
  if chi x.2.1 x.2.2 = 0 then eqRow [(vRr x, 1)] 0 else trivRow

/-- **The rows of the lifted polytope.** -/
def liftRows : List (SRow (LVar n H m)) :=
  fam lawLowR ++ fam lawSumR ++ fam reachR ++ fam (plusR A) ++ fam (memR R) ++ fam tloR ++
    fam thiR ++ fam hboxR ++ fam mu0R ++ fam muR ++ fam (dualTR R) ++ fam (dualHR R) ++
    fam dLowR ++ fam dOffR ++ fam dSumR ++ fam (gpPlusR L) ++ fam (gpMinusR L) ++
    fam (gpLowR L) ++ fam (gqLeR L) ++ fam (gqGeR L) ++ fam (rrLeR L) ++ fam (rrGeR L) ++
    fam rrOffR

/-! ### Each family is the corresponding constraint -/

variable {R A L} (p : Lift n H m)

lemma sat_lawLow (x : Addr n H × Table H) :
    (lawLowR x).Sat (vec p) ↔ lawLow H ≤ p.law x.1 x.2 := by
  simp [lawLowR]

lemma sat_lawSum (ι : Addr n H) : (lawSumR ι).Sat (vec p) ↔ ∑ θ, p.law ι θ = 1 := by
  simp [lawSumR]

lemma sat_reach (x : Addr n H × Signs H × Signs H × Fin H) :
    (reachR x).Sat (vec p) ↔
      reach (p.law x.1) x.2.1 x.2.2.1 x.2.2.2.val = p.av.at x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  simp only [reachR, sat_eqRow, tval_append, tval_reachT, tval_cons, tval_nil, vec_av, histAt,
    HFun.at]
  constructor <;> intro h <;> linarith

lemma sat_plus (x : Addr n H × Signs H × Signs H × Fin H) :
    (plusR A x).Sat (vec p) ↔
      (∑ θ, if Agrees θ x.2.1 x.2.2.1 x.2.2.2.val ∧ θ x.2.2.2 (pre x.2.2.1 x.2.2.2) = true
        then p.law x.1 θ else 0) =
      p.av.at x.1 x.2.1 x.2.2.1 x.2.2.2 / 2 +
        A (p.X x.2.2.2 (pre x.1 x.2.2.2) (pre x.2.1 x.2.2.2) (pre x.2.2.1 x.2.2.2)) (x.1 x.2.2.2) / 16 := by
  set Xv := p.X x.2.2.2 (pre x.1 x.2.2.2) (pre x.2.1 x.2.2.2) (pre x.2.2.1 x.2.2.2)
  have hA : A Xv (x.1 x.2.2.2) = ∑ i, LinearMap.toMatrix' A (x.1 x.2.2.2) i * Xv i := by
    rw [← LinearMap.toMatrix'_mulVec A Xv]; rfl
  have hS : (∑ θ : Table H, (if Agrees θ x.2.1 x.2.2.1 x.2.2.2.val ∧
      θ x.2.2.2 (pre x.2.2.1 x.2.2.2) = true then (1 : ℝ) else 0) * p.law x.1 θ) =
      ∑ θ, if Agrees θ x.2.1 x.2.2.1 x.2.2.2.val ∧ θ x.2.2.2 (pre x.2.2.1 x.2.2.2) = true
        then p.law x.1 θ else 0 :=
    Finset.sum_congr rfl fun θ _ => by split_ifs <;> simp
  have hX : (∑ i, -(LinearMap.toMatrix' A (x.1 x.2.2.2) i / 16) * Xv i) =
      -(A Xv (x.1 x.2.2.2) / 16) := by
    rw [hA, sum_div, ← sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [plusR, sat_eqRow, tval_append, tval_sumT, tval_cons, tval_nil, vec_law, vec_av,
    vec_X, histAt, HFun.at]
  rw [hS]
  change _ + _ + (∑ i, -(LinearMap.toMatrix' A (x.1 x.2.2.2) i / 16) * Xv i) = 0 ↔ _
  rw [hX]
  constructor <;> intro h <;> linarith

lemma sat_mem (x : LHist n H × Fin m) :
    (memR R x).Sat (vec p) ↔ ∑ i, R.α x.2 i * p.X x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 i ≤
      R.β x.2 * p.av x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 := by
  simp only [memR, sat_leRow, tval_append, tval_sumT, tval_cons, tval_nil, vec_X, vec_av]
  constructor <;> intro h <;> linarith

lemma sat_tlo (x : LHist n H × Fin n) :
    (tloR x).Sat (vec p) ↔ -(3 * p.av x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2) ≤
      p.T x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2 := by
  simp only [tloR, sat_leRow, tval_cons, tval_nil, vec_T, vec_av]
  constructor <;> intro h <;> linarith

lemma sat_thi (x : LHist n H × Fin n) :
    (thiR x).Sat (vec p) ↔ p.T x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2 ≤
      3 * p.av x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 := by
  simp only [thiR, sat_leRow, tval_cons, tval_nil, vec_T, vec_av]
  constructor <;> intro h <;> linarith

lemma sat_hbox (h : LHist n H) :
    (hboxR h).Sat (vec p) ↔ p.hh h.1 h.2.1 h.2.2.1 h.2.2.2 ≤ 4 * p.av h.1 h.2.1 h.2.2.1 h.2.2.2 := by
  simp only [hboxR, sat_leRow, tval_cons, tval_nil, vec_hh, vec_av]
  constructor <;> intro h <;> linarith

lemma sat_mu0 (h : LHist n H) : (mu0R h).Sat (vec p) ↔ 0 ≤ p.mu0 h.1 h.2.1 h.2.2.1 h.2.2.2 := by
  simp only [mu0R, sat_leRow, tval_cons, tval_nil, vec_mu0]
  constructor <;> intro h <;> linarith

lemma sat_mu (x : LHist n H × Fin m) :
    (muR x).Sat (vec p) ↔ 0 ≤ p.mu x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2 := by
  simp only [muR, sat_leRow, tval_cons, tval_nil, vec_mu]
  constructor <;> intro h <;> linarith

lemma sat_dualT (x : LHist n H × Fin n) :
    (dualTR R x).Sat (vec p) ↔ p.T x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2 / n =
      ∑ j, p.mu x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 j * R.α j x.2 := by
  have e : (∑ j, -R.α j x.2 * p.mu x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 j) =
      -∑ j, p.mu x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 j * R.α j x.2 := by
    rw [← sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  simp only [dualTR, sat_eqRow, tval_cons, tval_sumT, vec_T, vec_mu]
  rw [e, one_div_mul_eq_div]
  constructor <;> intro h <;> linarith

lemma sat_dualH (h : LHist n H) :
    (dualHR R h).Sat (vec p) ↔ p.hh h.1 h.2.1 h.2.2.1 h.2.2.2 =
      p.mu0 h.1 h.2.1 h.2.2.1 h.2.2.2 + ∑ j, p.mu h.1 h.2.1 h.2.2.1 h.2.2.2 j * R.β j := by
  have e : (∑ j, -R.β j * p.mu h.1 h.2.1 h.2.2.1 h.2.2.2 j) =
      -∑ j, p.mu h.1 h.2.1 h.2.2.1 h.2.2.2 j * R.β j := by
    rw [← sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  simp only [dualHR, sat_eqRow, tval_cons, tval_sumT, vec_hh, vec_mu0, vec_mu]
  rw [e]
  constructor <;> intro h <;> linarith

lemma sat_dLow (x : Cell n H) :
    (dLowR x).Sat (vec p) ↔ (chi x.2.1 x.2.2 = 1 →
      dLow H * reach (p.law x.1) x.2.1.1 x.2.1.2 H ≤ p.dd x.1 x.2.1 x.2.2) := by
  unfold dLowR
  split_ifs with hc
  · simp only [sat_leRow, tval_append, tval_reachT, tval_cons, tval_nil, vec_dd, hc, true_implies]
    constructor <;> intro h <;> linarith
  · simp [hc]

lemma sat_dOff (x : Cell n H) :
    (dOffR x).Sat (vec p) ↔ (chi x.2.1 x.2.2 = 0 → p.dd x.1 x.2.1 x.2.2 = 0) := by
  unfold dOffR
  split_ifs with hc
  · simp [hc]
  · simp [hc]

lemma sat_dSum (x : Addr n H × (Signs H × Signs H)) :
    (dSumR x).Sat (vec p) ↔ ∑ φ, chi x.2 φ * p.dd x.1 x.2 φ = reach (p.law x.1) x.2.1 x.2.2 H := by
  simp only [dSumR, sat_eqRow, tval_append, tval_sumT, tval_reachT, vec_dd]
  constructor <;> intro h <;> linarith

lemma sat_gpPlus (x : LHist n H × Fin n × Fin L.plus.N) :
    (gpPlusR L x).Sat (vec p) ↔ p.gp x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 true ≤
      lineScaled (L.plus.A x.2.2) (p.X x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 +
        p.T x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1) (p.av x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2) := by
  simp only [gpPlusR, sat_leRow, tval_cons, tval_nil, vec_gp, vec_X, vec_T, vec_av, lineScaled,
    mul_add]
  constructor <;> intro h <;> linarith

lemma sat_gpMinus (x : LHist n H × Fin n × Fin L.minus.N) :
    (gpMinusR L x).Sat (vec p) ↔ p.gp x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 false ≤
      lineScaled (L.minus.A x.2.2) (p.X x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 +
        p.T x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1) (p.av x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2) := by
  simp only [gpMinusR, sat_leRow, tval_cons, tval_nil, vec_gp, vec_X, vec_T, vec_av, lineScaled,
    mul_add]
  constructor <;> intro h <;> linarith

lemma sat_gpLow (x : LHist n H × Fin n × Bool) :
    (gpLowR L x).Sat (vec p) ↔ p.av x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 * signLo L x.2.2 ≤
      p.gp x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2 := by
  simp only [gpLowR, sat_leRow, tval_cons, tval_nil, vec_gp, vec_av]
  constructor <;> intro h <;> linarith

lemma sat_gqLe (x : LHist n H × Fin n × Fin L.quad.N) :
    (gqLeR L x).Sat (vec p) ↔ p.gq x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 ≤
      lineScaled (L.quad.A x.2.2) (p.X x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 -
        p.T x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1) (p.av x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2) := by
  simp only [gqLeR, sat_leRow, tval_cons, tval_nil, vec_gq, vec_X, vec_T, vec_av, lineScaled,
    mul_sub]
  constructor <;> intro h <;> linarith

lemma sat_gqGe (x : LHist n H × Fin n) :
    (gqGeR L x).Sat (vec p) ↔ p.av x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 * L.quad.lo ≤
      p.gq x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2 := by
  simp only [gqGeR, sat_leRow, tval_cons, tval_nil, vec_gq, vec_av]
  constructor <;> intro h <;> linarith

lemma sat_rrLe (x : Cell n H × Fin L.rest.N) :
    (rrLeR L x).Sat (vec p) ↔ (chi x.1.2.1 x.1.2.2 = 1 → p.rr x.1.1 x.1.2.1 x.1.2.2 ≤
      lineScaled (L.rest.A x.2) (cardF x.1.2.1 * p.dd x.1.1 x.1.2.1 x.1.2.2)
        (reach (p.law x.1.1) x.1.2.1.1 x.1.2.1.2 H)) := by
  unfold rrLeR
  split_ifs with hc
  · simp only [sat_leRow, tval_reachT, tval_cons, vec_dd, vec_rr, hc, true_implies, lineScaled]
    constructor <;> intro h <;> linarith
  · simp [hc]

lemma sat_rrGe (x : Cell n H) :
    (rrGeR L x).Sat (vec p) ↔ (chi x.2.1 x.2.2 = 1 →
      reach (p.law x.1) x.2.1.1 x.2.1.2 H * L.rest.lo ≤ p.rr x.1 x.2.1 x.2.2) := by
  unfold rrGeR
  split_ifs with hc
  · simp only [sat_leRow, tval_append, tval_reachT, tval_cons, tval_nil, vec_rr, hc, true_implies]
    constructor <;> intro h <;> linarith
  · simp [hc]

lemma sat_rrOff (x : Cell n H) :
    (rrOffR x).Sat (vec p) ↔ (chi x.2.1 x.2.2 = 0 → p.rr x.1 x.2.1 x.2.2 = 0) := by
  unfold rrOffR
  split_ifs with hc
  · simp [hc]
  · simp [hc]

/-! ### The equivalence -/

lemma signLines_iff {σ : Bool} {g au a : ℝ} :
    signLines L σ g au a ↔ (σ = true → ∀ j, g ≤ lineScaled (L.plus.A j) au a) ∧
      (σ = false → ∀ j, g ≤ lineScaled (L.minus.A j) au a) ∧ a * signLo L σ ≤ g := by
  cases σ <;> simp [signLines, signLo]

/-- The rows family by family. -/
lemma forall_liftRows (P : SRow (LVar n H m) → Prop) :
    (∀ r ∈ liftRows R A L, P r) ↔
      (∀ x, P (lawLowR x)) ∧ (∀ x, P (lawSumR x)) ∧ (∀ x, P (reachR x)) ∧ (∀ x, P (plusR A x)) ∧
      (∀ x, P (memR R x)) ∧ (∀ x, P (tloR x)) ∧ (∀ x, P (thiR x)) ∧ (∀ x, P (hboxR x)) ∧
      (∀ x, P (mu0R x)) ∧ (∀ x, P (muR x)) ∧ (∀ x, P (dualTR R x)) ∧ (∀ x, P (dualHR R x)) ∧
      (∀ x, P (dLowR x)) ∧ (∀ x, P (dOffR x)) ∧ (∀ x, P (dSumR x)) ∧ (∀ x, P (gpPlusR L x)) ∧
      (∀ x, P (gpMinusR L x)) ∧ (∀ x, P (gpLowR L x)) ∧ (∀ x, P (gqLeR L x)) ∧
      (∀ x, P (gqGeR L x)) ∧ (∀ x, P (rrLeR L x)) ∧ (∀ x, P (rrGeR L x)) ∧ (∀ x, P (rrOffR x)) := by
  unfold liftRows
  simp only [List.forall_mem_append]
  simp only [forall_mem_fam]
  simp only [and_assoc]

/-- **The row system is the lifted polytope.** -/
theorem inLift_iff_rows : InLift R A L p ↔ ∀ r ∈ liftRows R A L, r.Sat (vec p) := by
  rw [forall_liftRows]
  constructor
  · intro hp
    have gl := fun k a b c i σ => signLines_iff.mp (hp.gp_lines k a b c i σ)
    exact ⟨fun x => (sat_lawLow p x).mpr (hp.law_low _ _),
      fun x => (sat_lawSum p x).mpr (hp.law_sum _),
      fun x => (sat_reach p x).mpr (hp.reach_eq _ _ _ _),
      fun x => (sat_plus p x).mpr (hp.plus _ _ _ _),
      fun x => (sat_mem p x).mpr (hp.mem _ _ _ _ _),
      fun x => (sat_tlo p x).mpr (hp.tlo _ _ _ _ _),
      fun x => (sat_thi p x).mpr (hp.thi _ _ _ _ _),
      fun x => (sat_hbox p x).mpr (hp.hbox _ _ _ _),
      fun x => (sat_mu0 p x).mpr (hp.mu0_nonneg _ _ _ _),
      fun x => (sat_mu p x).mpr (hp.mu_nonneg _ _ _ _ _),
      fun x => (sat_dualT p x).mpr (hp.dual_t _ _ _ _ _),
      fun x => (sat_dualH p x).mpr (hp.dual_h _ _ _ _),
      fun x => (sat_dLow p x).mpr (hp.d_low _ _ _),
      fun x => (sat_dOff p x).mpr (hp.d_off _ _ _),
      fun x => (sat_dSum p x).mpr (hp.d_sum _ _),
      fun x => (sat_gpPlus p x).mpr ((gl _ _ _ _ _ true).1 rfl _),
      fun x => (sat_gpMinus p x).mpr ((gl _ _ _ _ _ false).2.1 rfl _),
      fun x => (sat_gpLow p x).mpr (gl _ _ _ _ _ _).2.2,
      fun x => (sat_gqLe p x).mpr (hp.gq_le _ _ _ _ _ _),
      fun x => (sat_gqGe p x).mpr (hp.gq_ge _ _ _ _ _),
      fun x => (sat_rrLe p x).mpr fun hc => hp.rr_le _ _ _ hc _,
      fun x => (sat_rrGe p x).mpr (hp.rr_ge _ _ _),
      fun x => (sat_rrOff p x).mpr (hp.rr_off _ _ _)⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23⟩
    exact {
      law_low := fun ι θ => (sat_lawLow p (ι, θ)).mp (h1 _)
      law_sum := fun ι => (sat_lawSum p ι).mp (h2 _)
      reach_eq := fun ι s o k => (sat_reach p (ι, s, o, k)).mp (h3 _)
      plus := fun ι s o k => (sat_plus p (ι, s, o, k)).mp (h4 _)
      mem := fun k a b c j => (sat_mem p (⟨k, (a, b, c)⟩, j)).mp (h5 _)
      tlo := fun k a b c i => (sat_tlo p (⟨k, (a, b, c)⟩, i)).mp (h6 _)
      thi := fun k a b c i => (sat_thi p (⟨k, (a, b, c)⟩, i)).mp (h7 _)
      hbox := fun k a b c => (sat_hbox p ⟨k, (a, b, c)⟩).mp (h8 _)
      mu0_nonneg := fun k a b c => (sat_mu0 p ⟨k, (a, b, c)⟩).mp (h9 _)
      mu_nonneg := fun k a b c j => (sat_mu p (⟨k, (a, b, c)⟩, j)).mp (h10 _)
      dual_t := fun k a b c i => (sat_dualT p (⟨k, (a, b, c)⟩, i)).mp (h11 _)
      dual_h := fun k a b c => (sat_dualH p ⟨k, (a, b, c)⟩).mp (h12 _)
      d_low := fun ι w φ => (sat_dLow p (ι, w, φ)).mp (h13 _)
      d_off := fun ι w φ => (sat_dOff p (ι, w, φ)).mp (h14 _)
      d_sum := fun ι w => (sat_dSum p (ι, w)).mp (h15 _)
      gp_lines := fun k a b c i σ => signLines_iff.mpr
        ⟨fun hσ j => by subst hσ; exact (sat_gpPlus p (⟨k, (a, b, c)⟩, i, j)).mp (h16 _),
          fun hσ j => by subst hσ; exact (sat_gpMinus p (⟨k, (a, b, c)⟩, i, j)).mp (h17 _),
          (sat_gpLow p (⟨k, (a, b, c)⟩, i, σ)).mp (h18 _)⟩
      gq_le := fun k a b c i j => (sat_gqLe p (⟨k, (a, b, c)⟩, i, j)).mp (h19 _)
      gq_ge := fun k a b c i => (sat_gqGe p (⟨k, (a, b, c)⟩, i)).mp (h20 _)
      rr_le := fun ι w φ hc j => (sat_rrLe p ((ι, w, φ), j)).mp (h21 _) hc
      rr_ge := fun ι w φ => (sat_rrGe p (ι, w, φ)).mp (h22 _)
      rr_off := fun ι w φ => (sat_rrOff p (ι, w, φ)).mp (h23 _) }

/-- **The points of the row system are exactly the lifted points.** -/
theorem rows_iff_inLift (x : LVar n H m → ℝ) :
    (∀ r ∈ liftRows R A L, r.Sat x) ↔ InLift R A L (ofVec x) := by
  rw [inLift_iff_rows, vec_ofVec]

end Rows

end Lemmata.SparseEquilibria.Exchange
