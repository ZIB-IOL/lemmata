module

public import Lemmata.PolyhedralPPAD.Complexity.WeakCircD

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The door-graph circuit, part E: moves, selection and the final circuits

* `Gad.fn`: the function a gadget computes; `muxE` (multiplexer of `κ`-indexed outputs);
  `decF_toBits`, `incF_toBits` (exact canonical words).
* `mkF`, `fenc x`: the field bits of a node; `fenc_eq` (`Rep y x → y = fenc x`), `encW_posE`.
* The move gadgets on field bits: `swpG` (static rewiring by a transposition), `bwdG` (dimension
  `k`, decrement `q (π (k − 1))`, static rewiring by `(cycleRange (k − 1))⁻¹`), `fwdG` (dynamic
  dimension drop, increment `q (π 0)`, dynamic rotation of `π`); `RG k`, the result of candidate
  `k`, with **`RG_spec`**: on a link `(dOf x k, k)` of a valid node it is `fenc (nbr …)`.
-/

namespace Lemmata.PolyhedralPPAD
namespace Circ

open WeakBits

variable {ι κ : Type}

/-- The function a gadget computes. -/
def Gad.fn {f : (ι → Bool) → κ → Bool} (_ : Gad ι κ f) : (ι → Bool) → κ → Bool := f

lemma fn_gDite_pos {c : Prop} [Decidable c] {f₁ : c → (ι → Bool) → κ → Bool}
    {f₂ : (ι → Bool) → κ → Bool} (G₁ : (h : c) → Gad ι κ (f₁ h)) (G₂ : Gad ι κ f₂) (h : c) :
    (gDite c G₁ G₂).fn = (G₁ h).fn := by
  funext x j
  show (if h' : c then f₁ h' x j else f₂ x j) = _
  simp [h]; rfl

lemma fn_gDite_neg {c : Prop} [Decidable c] {f₁ : c → (ι → Bool) → κ → Bool}
    {f₂ : (ι → Bool) → κ → Bool} (G₁ : (h : c) → Gad ι κ (f₁ h)) (G₂ : Gad ι κ f₂) (h : ¬ c) :
    (gDite c G₁ G₂).fn = G₂.fn := by
  funext x j
  show (if h' : c then f₁ h' x j else f₂ x j) = _
  simp [h]; rfl

/-- Multiplexer of gadgets with outputs indexed by `κ ≃ Fin K`. -/
def muxE {K : ℕ} (e : κ ≃ Fin K) {fs : (ι → Bool) → Unit → Bool} {fa fb : (ι → Bool) → κ → Bool}
    (S : Gad ι Unit fs) (A : Gad ι κ fa) (B : Gad ι κ fb) :
    Gad ι κ (fun x z => if fs x () then fa x z else fb x z) :=
  ((S.par (A.par B)).seq (famE e (fun z => muxG (.inl ()) (.inr (.inl z)) (.inr (.inr z))))).cast
    (by funext x z; rfl)

lemma size_muxE {K : ℕ} (e : κ ≃ Fin K) {fs : (ι → Bool) → Unit → Bool}
    {fa fb : (ι → Bool) → κ → Bool} (S : Gad ι Unit fs) (A : Gad ι κ fa) (B : Gad ι κ fb) :
    (muxE e S A B).size = S.size + (A.size + B.size) + 4 * K := by
  simp only [muxE, Gad.size_cast, Gad.size_seq, Gad.size_par, size_famE, size_muxG]
  simp [mul_comm]

lemma fn_muxE {K : ℕ} (e : κ ≃ Fin K) {fs : (ι → Bool) → Unit → Bool}
    {fa fb : (ι → Bool) → κ → Bool} (S : Gad ι Unit fs) (A : Gad ι κ fa) (B : Gad ι κ fb)
    (x : ι → Bool) : (muxE e S A B).fn x = if S.fn x () then A.fn x else B.fn x := by
  funext z
  show (if fs x () then fa x z else fb x z) = (if fs x () then fa x else fb x) z
  cases fs x () <;> rfl

lemma decF_toBits {w v : ℕ} (c : Bool) (hv : v < 2 ^ w) (hc : c.toNat ≤ v) :
    decF c (toBits w v) = toBits w (v - c.toNat) := by
  rw [← toBits_ofBits (decF c (toBits w v)), ofBits_decF c _ (by rwa [ofBits_toBits hv]),
    ofBits_toBits hv]

lemma incF_toBits {w v : ℕ} (c : Bool) (hv : v + c.toNat < 2 ^ w) :
    incF c (toBits w v) = toBits w (v + c.toNat) := by
  rw [← toBits_ofBits (incF c (toBits w v)),
    ofBits_incF c _ (by rwa [ofBits_toBits (by omega)]), ofBits_toBits (by omega)]

end Circ

namespace WeakCirc

open WeakEOL WeakBits Circ Function

variable {n N : ℕ} {col : (Fin n → ℕ) → ℕ}

/-! ### Field bits of nodes -/

/-- Field bits from the three field words. -/
def mkF (a : Fin (Nat.size n) → Bool) (b : Fin n → Fin (Nat.size N) → Bool)
    (c : Fin n → Fin (Nat.size n) → Bool) : FI n N → Bool :=
  Sum.elim a (Sum.elim (fun p => b p.1 p.2) (fun p => c p.1 p.2))

/-- The field bits of a node. -/
def fenc (x : Node n) : FI n N → Bool :=
  mkF (toBits _ x.e) (fun i => toBits _ (x.q i)) (fun i => toBits _ (x.π i).val)

@[simp] lemma fenc_iE (x : Node n) (t : Fin (Nat.size n)) :
    fenc (N := N) x (iE t) = toBits _ x.e t := rfl
@[simp] lemma fenc_iQ (x : Node n) (i : Fin n) (t : Fin (Nat.size N)) :
    fenc (N := N) x (iQ i t) = toBits _ (x.q i) t := rfl
@[simp] lemma fenc_iP (x : Node n) (i : Fin n) (t : Fin (Nat.size n)) :
    fenc (N := N) x (iP i t) = toBits _ (x.π i).val t := rfl

/-- Bits carrying the fields of `x` are the field bits of `x`. -/
lemma fenc_eq {y : FI n N → Bool} {x : Node n} (hr : Rep y x) : y = fenc x := by
  funext z
  rcases z with t | ⟨i, t⟩ | ⟨i, t⟩
  · have h := congrFun (toBits_ofBits (fun t => y (iE t))) t
    rw [show ofBits (fun t => y (iE t)) = x.e from hr.e] at h
    exact h.symm
  · have h := congrFun (toBits_ofBits (fun t => y (iQ i t))) t
    rw [show ofBits (fun t => y (iQ i t)) = x.q i from hr.q i] at h
    exact h.symm
  · have h := congrFun (toBits_ofBits (fun t => y (iP i t))) t
    rw [show ofBits (fun t => y (iP i t)) = (x.π i).val from hr.p i] at h
    exact h.symm

lemma layout_symm_posE (f : Fields n N) (z : FI n N) :
    (layout n N).symm f (posE n N z) =
      Sum.elim f.1 (Sum.elim (fun p => f.2.1 p.1 p.2) (fun p => f.2.2 p.1 p.2)) z := by
  have h := layout_apply ((layout n N).symm f)
  rw [Equiv.apply_symm_apply] at h
  rcases z with t | ⟨i, t⟩ | ⟨i, t⟩
  · exact (congrFun (congrArg Prod.fst h) t).symm
  · exact (congrFun (congrFun (congrArg (fun p => p.2.1) h) i) t).symm
  · exact (congrFun (congrFun (congrArg (fun p => p.2.2) h) i) t).symm

lemma encW_posE (x : Node n) (z : FI n N) :
    encW (N := N) x (posE n N z) = xor (fenc x z) (cW n N (posE n N z)) := by
  rw [encW, layout_symm_posE]
  rcases z with t | ⟨i, t⟩ | ⟨i, t⟩ <;> rfl

lemma e_lt {x : Node n} (hx : Valid N x) : x.e < 2 ^ Nat.size n :=
  lt_of_le_of_lt hx.e_le (Nat.lt_size_self n)

lemma q_lt' {x : Node n} (hx : Valid N x) (i : Fin n) : x.q i < 2 ^ Nat.size N :=
  lt_of_le_of_lt (hx.q_le i) (Nat.lt_size_self N)

lemma p_lt (x : Node n) (i : Fin n) : (x.π i).val < 2 ^ Nat.size n :=
  (x.π i).isLt.trans (Nat.lt_size_self n)

/-- Assemble field bits from gadgets for the three fields. -/
def fieldG {ι : Type} {fa : (ι → Bool) → Fin (Nat.size n) → Bool}
    {fb : (ι → Bool) → Fin n × Fin (Nat.size N) → Bool}
    {fc : (ι → Bool) → Fin n × Fin (Nat.size n) → Bool}
    (A : Gad ι _ fa) (B : Gad ι _ fb) (C : Gad ι _ fc) :
    Gad ι (FI n N) (fun x => mkF (fa x) (fun i t => fb x (i, t)) (fun i t => fc x (i, t))) :=
  (A.par (B.par C)).cast (by funext x z; rcases z with _ | _ | _ <;> rfl)

@[simp] lemma size_fieldG {ι : Type} {fa : (ι → Bool) → Fin (Nat.size n) → Bool}
    {fb : (ι → Bool) → Fin n × Fin (Nat.size N) → Bool}
    {fc : (ι → Bool) → Fin n × Fin (Nat.size n) → Bool}
    (A : Gad ι _ fa) (B : Gad ι _ fb) (C : Gad ι _ fc) :
    (fieldG (N := N) A B C).size = A.size + (B.size + C.size) := rfl

/-! ### The swap move -/

/-- `swp x k`, `0 < k < n`: rewire `π` by the transposition `(k − 1, k)`. -/
def swpG (k : ℕ) (h : 0 < k ∧ k < n) :
    Gad (FI n N) (FI n N) (fun y => mkF (fun t => y (iE t)) (fun i t => y (iQ i t))
      (fun p t => y (iP (Equiv.swap (⟨k - 1, by omega⟩ : Fin n) ⟨k, h.2⟩ p) t))) :=
  fieldG (wire (fun t => iE t)) (wire (fun p => iQ p.1 p.2))
    (wire (fun p => iP (Equiv.swap (⟨k - 1, by omega⟩ : Fin n) ⟨k, h.2⟩ p.1) p.2))

lemma swpG_spec (x : Node n) (k : ℕ) (h : 0 < k ∧ k < n) :
    (swpG (N := N) k h).fn (fenc x) = fenc (swp x k) := by
  simp only [Gad.fn, fenc, swp_e, swp_q, swp_π h, Equiv.Perm.mul_apply]
  rfl

/-! ### The backward move -/

/-- Coordinate `i` of `bwd x k`: decrement if `π (k − 1) = i` (and `q i > 0`). -/
def bwdQ (k : ℕ) (h : 0 < k ∧ k ≤ n) (i : Fin n) :
    Gad (FI n N) (Fin (Nat.size N)) (fun y =>
      decF (decide (ofBits (fun t => y (iP ⟨k - 1, by omega⟩ t)) = i.val) &&
        decide (0 < ofBits (fun t => y (iQ i t)))) (fun t => y (iQ i t))) :=
  (((andB (eqCG _ (fun t => iP ⟨k - 1, by omega⟩ t) i.val) (gtCG _ (fun t => iQ i t) 0)).par
    (wire (fun t => iQ i t))).seq (decG _)).cast (by funext y t; rfl)

/-- `bwd x k`, `0 < k ≤ n`. -/
def bwdG (k : ℕ) (h : 0 < k ∧ k ≤ n) :
    Gad (FI n N) (FI n N) (fun y => mkF (toBits (Nat.size n) k) (fun i => (bwdQ (N := N) k h i).fn y)
      (fun p t => y (iP ((Fin.cycleRange (⟨k - 1, by omega⟩ : Fin n)).symm p) t))) :=
  (fieldG (constW (ι := FI n N) (Nat.size n) k) (vec n (fun i => bwdQ (N := N) k h i))
    (wire (fun p => (iP ((Fin.cycleRange (⟨k - 1, by omega⟩ : Fin n)).symm p.1) p.2 : FI n N)))).cast
    (by funext y z; rfl)

lemma toNat_and_pos_le (a : Bool) (v : ℕ) : (a && decide (0 < v)).toNat ≤ v := by
  cases a <;> by_cases h : 0 < v <;> simp [h] <;> omega

lemma bwdQ_spec {x : Node n} (hx : Valid N x) (k : ℕ) (h : 0 < k ∧ k ≤ n) (i : Fin n) :
    (bwdQ (N := N) k h i).fn (fenc x) = toBits _ ((bwd x k).q i) := by
  have hbq : (bwd x k).q = update x.q (x.π ⟨k - 1, by omega⟩) (x.q (x.π ⟨k - 1, by omega⟩) - 1) := by
    simp [bwd, h]
  show decF (decide (ofBits (toBits _ (x.π ⟨k - 1, by omega⟩).val) = i.val) &&
    decide (0 < ofBits (toBits _ (x.q i)))) (toBits _ (x.q i)) = _
  rw [ofBits_toBits (p_lt x _), ofBits_toBits (q_lt' hx i),
    decF_toBits _ (q_lt' hx i) (toNat_and_pos_le _ _), hbq]
  congr 1
  by_cases hi : x.π ⟨k - 1, by omega⟩ = i
  · subst hi
    rw [update_self]
    by_cases h0 : 0 < x.q (x.π ⟨k - 1, by omega⟩) <;> simp [h0] <;> omega
  · rw [update_of_ne (Ne.symm hi)]
    have : ¬ (x.π ⟨k - 1, by omega⟩).val = i.val := fun h' => hi (Fin.ext h')
    simp [this]

lemma bwdG_spec {x : Node n} (hx : Valid N x) (k : ℕ) (h : 0 < k ∧ k ≤ n) :
    (bwdG (N := N) k h).fn (fenc x) = fenc (bwd x k) := by
  have hbe : (bwd x k).e = k := by simp [bwd, h]
  have hbπ : (bwd x k).π = x.π * (Fin.cycleRange (⟨k - 1, by omega⟩ : Fin n))⁻¹ := by
    simp [bwd, h]
  show mkF (N := N) (toBits (Nat.size n) k) (fun i => (bwdQ (N := N) k h i).fn (fenc x))
    (fun p t => fenc x (iP ((Fin.cycleRange (⟨k - 1, by omega⟩ : Fin n)).symm p) t)) = _
  simp only [bwdQ_spec hx]
  simp only [fenc, hbe, hbπ, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  rfl

/-! ### The forward move -/

section Fwd

variable (hn : 0 < n)

/-- `q (π 0) = N − 1`. -/
def topG : Gad (FI n N) Unit (fun y _ => decide (∃ i : Fin n,
    (decide (ofBits (fun t => y (iP ⟨0, hn⟩ t)) = i.val) &&
      decide (ofBits (fun t => y (iQ i t)) = N - 1)) = true)) :=
  anyV n (fun i => andB (eqCG _ (fun t => (iP ⟨0, hn⟩ t : FI n N)) i.val)
    (eqCG _ (fun t => (iQ i t : FI n N)) (N - 1)))

/-- The dimension of `fwd x`: drop by one if `q (π 0) + 1 = N`. -/
def fwdE : Gad (FI n N) (Fin (Nat.size n))
    (fun y => decF ((topG (N := N) hn).fn y ()) (fun t => y (iE t))) :=
  (((topG (N := N) hn).par (wire (fun t => (iE t : FI n N)))).seq (decG _)).cast
    (by funext y t; rfl)

/-- Coordinate `i` of `fwd x`: increment if `π 0 = i`. -/
def fwdQ (i : Fin n) : Gad (FI n N) (Fin (Nat.size N)) (fun y =>
    incF (decide (ofBits (fun t => y (iP ⟨0, hn⟩ t)) = i.val)) (fun t => y (iQ i t))) :=
  (((eqCG _ (fun t => (iP ⟨0, hn⟩ t : FI n N)) i.val).par
    (wire (fun t => (iQ i t : FI n N)))).seq (incG _)).cast (by funext y t; rfl)

/-- Entry `p` of the permutation of `fwd x`: `π (p + 1)` if `p + 1 < e`, `π 0` if `p + 1 = e`,
else `π p`. -/
def fwdP (p : Fin n) : Gad (FI n N) (Fin (Nat.size n)) (fun y t =>
    if decide (p.val + 1 < ofBits (fun t => y (iE t))) then
      (if h : p.val + 1 < n then y (iP ⟨p.val + 1, h⟩ t) else toBits (Nat.size n) 0 t)
    else if decide (ofBits (fun t => y (iE t)) = p.val + 1) then y (iP ⟨0, hn⟩ t)
      else y (iP p t)) :=
  (iteW (gtCG _ (fun t => (iE t : FI n N)) (p.val + 1))
    (gDite (p.val + 1 < n) (fun h => wire (fun t => (iP ⟨p.val + 1, h⟩ t : FI n N)))
      (constW _ 0))
    (iteW (eqCG _ (fun t => (iE t : FI n N)) (p.val + 1))
      (wire (fun t => (iP ⟨0, hn⟩ t : FI n N))) (wire (fun t => (iP p t : FI n N))))).cast
    (by funext y t; rfl)

/-- `fwd N x`, `0 < n`. -/
def fwdG : Gad (FI n N) (FI n N) (fun y => mkF ((fwdE (N := N) hn).fn y)
    (fun i => (fwdQ (N := N) hn i).fn y) (fun p => (fwdP (N := N) hn p).fn y)) :=
  (fieldG (fwdE (N := N) hn) (vec n (fwdQ (N := N) hn)) (vec n (fwdP (N := N) hn))).cast
    (by funext y z; rfl)

variable {x : Node n} (hx : Valid N x) (he : 0 < x.e)
include hx he

lemma topG_spec : (topG (N := N) hn).fn (fenc x) () = decide (x.q (x.π ⟨0, hn⟩) + 1 = N) := by
  have hQ : ∀ i, ofBits (toBits (Nat.size N) (x.q i)) = x.q i := fun i => ofBits_toBits (q_lt' hx i)
  have hN : x.q (x.π ⟨0, hn⟩) < N := hx.q_lt _ (hx.apply_lt (by simp only; omega))
  show decide (∃ i : Fin n, (decide (ofBits (toBits _ (x.π ⟨0, hn⟩).val) = i.val) &&
    decide (ofBits (toBits _ (x.q i)) = N - 1)) = true) = _
  simp only [ofBits_toBits (p_lt x _), hQ]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Fin.val_inj, exists_eq_left']
  omega

lemma fwdE_spec : (fwdE (N := N) hn).fn (fenc x) = toBits _ (fwd N x).e := by
  have hfe : 0 < x.e ∧ x.e ≤ n := ⟨he, hx.e_le⟩
  show decF ((topG (N := N) hn).fn (fenc x) ()) (toBits _ x.e) = _
  rw [topG_spec hn hx he, decF_toBits _ (e_lt hx) (by
    have := toNat_le_one (decide (x.q (x.π ⟨0, hn⟩) + 1 = N)); omega), fwd_e hfe]
  by_cases hq : x.q (x.π ⟨0, hn⟩) + 1 = N <;> simp [hq]

variable (hv : Valid N (fwd N x))
include hv

lemma fwdQ_spec (i : Fin n) : (fwdQ (N := N) hn i).fn (fenc x) = toBits _ ((fwd N x).q i) := by
  have hfe : 0 < x.e ∧ x.e ≤ n := ⟨he, hx.e_le⟩
  show incF (decide (ofBits (toBits _ (x.π ⟨0, hn⟩).val) = i.val)) (toBits _ (x.q i)) = _
  rw [ofBits_toBits (p_lt x _)]
  have key : x.q i + (decide ((x.π ⟨0, hn⟩).val = i.val)).toNat = (fwd N x).q i := by
    rw [fwd_q hfe]
    by_cases hi : x.π ⟨0, hn⟩ = i
    · subst hi; simp
    · rw [update_of_ne (Ne.symm hi)]
      have : ¬ (x.π ⟨0, hn⟩).val = i.val := fun h' => hi (Fin.ext h')
      simp [this]
  rw [incF_toBits _ (by rw [key]; exact q_lt' hv i), key]

omit hv in
lemma fwdP_spec (p : Fin n) :
    (fwdP (N := N) hn p).fn (fenc x) = toBits _ ((fwd N x).π p).val := by
  have hfe : 0 < x.e ∧ x.e ≤ n := ⟨he, hx.e_le⟩
  funext t
  simp only [Gad.fn, fenc_iE, fenc_iP, ofBits_toBits (e_lt hx)]
  rw [fwd_π hfe, Equiv.Perm.mul_apply]
  by_cases h1 : p.val + 1 < x.e
  · have hpn : p.val + 1 < n := by have := hx.e_le; omega
    have : Fin.cycleRange (⟨x.e - 1, by omega⟩ : Fin n) p = ⟨p.val + 1, hpn⟩ :=
      Fin.ext (by rw [cr_val]; simp only; split_ifs <;> omega)
    simp [h1, hpn, this]
  · by_cases h2 : x.e = p.val + 1
    · have : Fin.cycleRange (⟨x.e - 1, by omega⟩ : Fin n) p = ⟨0, hn⟩ :=
        Fin.ext (by rw [cr_val]; simp only; split_ifs <;> omega)
      rw [this]; simp [h2]
    · have : Fin.cycleRange (⟨x.e - 1, by omega⟩ : Fin n) p = p :=
        Fin.ext (by rw [cr_val]; simp only; split_ifs <;> omega)
      simp [h1, h2, this]

lemma fwdG_spec : (fwdG (N := N) hn).fn (fenc x) = fenc (fwd N x) := by
  show mkF (N := N) ((fwdE (N := N) hn).fn (fenc x)) (fun i => (fwdQ (N := N) hn i).fn (fenc x))
    (fun p => (fwdP (N := N) hn p).fn (fenc x)) = _
  rw [fwdE_spec hn hx he]
  simp only [fwdQ_spec hn hx he hv, fwdP_spec hn hx he]
  rfl

end Fwd

/-! ### The result of a candidate -/

/-- The result fields of candidate `k`: `fwd` for `k = 0`; for `k ≥ 1`, `swp` if `k < e`, else
`bwd x k`; the input where no link is possible. -/
def RG (k : ℕ) :=
  gDite (k = 0 ∧ 0 < n) (fun h => fwdG (N := N) h.2)
    (gDite (0 < k ∧ k < n) (fun h => muxE (posE n N) (gtCG _ (fun t => (iE t : FI n N)) k)
        (swpG (N := N) k h) (bwdG (N := N) k ⟨h.1, h.2.le⟩))
      (gDite (0 < k ∧ k ≤ n) (fun h => bwdG (N := N) k h) (wire (id : FI n N → FI n N))))

/-- **The result of a true candidate**: on a link `(dOf x k, k)` of a valid node, `RG k` computes
the field bits of the neighbour `nbr N x (dOf x k) k`. -/
theorem RG_spec (hc : Colouring n N col) (hN : 0 < N) {x : Node n} (hx : Valid N x) {k : ℕ}
    (hl : Link col x (dOf x k) k) :
    (RG (N := N) k).fn (fenc x) = fenc (nbr N x (dOf x k) k) := by
  have hv := (link_recip hc hN hx hl).1
  have hd1 : 1 ≤ dOf x k := hl.1
  have hdn : dOf x k ≤ n := hl.2.1
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hd : dOf x 0 = x.e := by simp [dOf]
    rw [hd] at hd1 hdn
    have hn : 0 < n := by omega
    simp only [nbr, ↓reduceIte] at hv ⊢
    unfold RG
    rw [fn_gDite_pos _ _ ⟨rfl, hn⟩]
    exact fwdG_spec hn hx (by omega) hv
  · have hk0 : ¬ (k = 0 ∧ 0 < n) := fun h => by omega
    unfold RG
    rw [fn_gDite_neg _ _ hk0]
    by_cases hke : k < x.e
    · have hd : dOf x k = x.e := by simp [dOf, hke.le]
      have hkn : 0 < k ∧ k < n := ⟨hk, by have := hx.e_le; omega⟩
      simp only [hd, nbr, show ¬ k = 0 by omega, show ¬ k = x.e by omega, ↓reduceIte]
      rw [fn_gDite_pos _ _ hkn, fn_muxE]
      have : (gtCG _ (fun t => (iE t : FI n N)) k).fn (fenc x) () = true := by
        show decide (k < ofBits (toBits _ x.e)) = true
        rw [ofBits_toBits (e_lt hx)]; simpa using hke
      rw [this]
      exact swpG_spec x k hkn
    · have hd : dOf x k = k := by simp only [dOf]; split_ifs <;> omega
      rw [hd] at hdn
      simp only [hd, nbr, show ¬ k = 0 by omega, ↓reduceIte]
      by_cases hkn : k < n
      · rw [fn_gDite_pos _ _ ⟨hk, hkn⟩, fn_muxE]
        have : (gtCG _ (fun t => (iE t : FI n N)) k).fn (fenc x) () = false := by
          show decide (k < ofBits (toBits _ x.e)) = false
          rw [ofBits_toBits (e_lt hx)]; simpa using hke
        rw [this]
        exact bwdG_spec hx k ⟨hk, hdn⟩
      · rw [fn_gDite_neg _ _ (fun h => hkn h.2), fn_gDite_pos _ _ ⟨hk, hdn⟩]
        exact bwdG_spec hx k ⟨hk, hdn⟩

/-! ### Selection among the candidates -/

section Chain

variable {ι : Type} (cwi : ℕ → ι) (F2 : FI n N → ι)

/-- The selected result: that of the first candidate of `l` whose bit is set, else the input
fields. -/
def chainV (R : ℕ → (FI n N → Bool) → FI n N → Bool) : List ℕ → (ι → Bool) → FI n N → Bool
  | [], x => fun z => x (F2 z)
  | k :: l, x => fun z => if x (cwi k) then R k (fun z => x (F2 z)) z else chainV R l x z

/-- The selection chain: one multiplexer stage per candidate. -/
def chainG {R : ℕ → (FI n N → Bool) → FI n N → Bool}
    (RG : (k : ℕ) → Gad (FI n N) (FI n N) (R k)) :
    (l : List ℕ) → Gad ι (FI n N) (chainV cwi F2 R l)
  | [] => (wire F2).cast (by funext x z; rfl)
  | k :: l => (muxE (posE n N) (inG (cwi k)) ((RG k).pre F2) (chainG RG l)).cast
      (by funext x z; rfl)

lemma chainV_find (R : ℕ → (FI n N → Bool) → FI n N → Bool) (l : List ℕ) (x : ι → Bool) :
    chainV cwi F2 R l x = match l.find? (fun k => x (cwi k)) with
      | some k => R k (fun z => x (F2 z))
      | none => fun z => x (F2 z) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    funext z
    simp only [chainV, List.find?_cons]
    cases h : x (cwi k)
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
    · rfl

end Chain

lemma find?_congr' {α : Type} {p q : α → Bool} :
    {l : List α} → (∀ a ∈ l, p a = q a) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.find?_cons, h a (by simp)]
    rw [find?_congr' (fun b hb => h b (by simp [hb]))]

/-- **The selector**: searching `0, …, m − 1` with the range test `k < e` gives the search of
`0, …, e − 1`. -/
lemma find?_range_cut (p : ℕ → Bool) {e m : ℕ} (h : e ≤ m) :
    (List.range m).find? (fun k => decide (k < e) && p k) = (List.range e).find? p := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  have h2 : ∀ l' : List ℕ, (∀ k ∈ l', e ≤ k) →
      l'.find? (fun k => decide (k < e) && p k) = none := fun l' hl' =>
    List.find?_eq_none.2 (fun k hk => by
      rw [decide_eq_false (by have := hl' k hk; omega)]; simp)
  rw [List.range_add, List.find?_append,
    find?_congr' (l := List.range e) (q := p) (fun k hk => by
      rw [decide_eq_true (List.mem_range.1 hk)]; rfl), h2]
  · simp
  · intro k hk
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hk
    omega

/-! ### The door circuit -/

/-- Wires after the colour stage: fields and the colours of the vertices `0, …, n`. -/
abbrev W1 (n N : ℕ) := FI n N ⊕ (Fin (n + 1) × Fin (Nat.size n + 1))
/-- Wires after the candidate stage: the above, the candidate bits and the acceptance bit. -/
abbrev W2 (n N : ℕ) := W1 n N ⊕ ((Fin (n + 2) × Unit) ⊕ Unit)

def wF1 (z : FI n N) : W1 n N := .inl z
def wC1 (j : Fin (n + 1)) (t : Fin (Nat.size n + 1)) : W1 n N := .inr (j, t)
def wF2 (z : FI n N) : W2 n N := .inl (.inl z)
def wK2 (k : ℕ) : W2 n N := .inr (.inl (⟨k % (n + 2), Nat.mod_lt _ (by omega)⟩, ()))
def wA2 : W2 n N := .inr (.inr ())

/-- The candidate stage (sign `s`): candidate bits `0, …, n + 1` and acceptance, kept next to the
fields and colours. -/
def candStage (s : ℤˣ) :=
  keep ((vec (n + 2) (fun k => candG (wF1 (n := n) (N := N)) wC1 s k.val)).par
    (accG (wF1 (n := n) (N := N))))

/-- The selection stage: the first true candidate's result if accepted, else the input. -/
def selStage :=
  muxE (posE n N) (inG (wA2 (n := n) (N := N)))
    (chainG wK2 wF2 (fun k => RG (n := n) (N := N) k) (List.range (n + 2)))
    (wire (wF2 (n := n) (N := N)))

/-- The output stage: restore the shift. -/
def outStage (n N : ℕ) :=
  wordV (width n N) (fun j => bitC (ι := FI n N) ((posE n N).symm j) (cW n N j))

/-- **The door-graph move circuit** for sign `s` (`-1`: successor, `1`: predecessor), as a
gadget on words: unshift, colours, candidates and acceptance, selection, output. -/
def doorG (C : ColCirc n N col) (s : ℤˣ) :=
  (unshG n N).seq ((colStage C).seq ((candStage (n := n) (N := N) s).seq
    ((selStage (n := n) (N := N)).seq (outStage n N))))

lemma colStage_cX (C : ColCirc n N col) (y : FI n N → Bool) (j : Fin (n + 1)) :
    cX wC1 ((colStage C).fn y) j = colV C y j.val := rfl

lemma sel_spec (hc : Colouring n N col) (hN : 0 < N) {xn : Node n} (hv : Valid N xn) (s : ℤˣ)
    (x2 : W2 n N → Bool) (hF : ∀ z, x2 (wF2 z) = fenc xn z)
    (hK : ∀ k < n + 2, x2 (wK2 k) = (decide (k < xn.e + 2) && isLinkS col s xn k)) :
    (chainG wK2 wF2 (fun k => RG (n := n) (N := N) k) (List.range (n + 2))).fn x2 =
      fenc (stepC N col s xn) := by
  show chainV wK2 wF2 (fun k => (RG (n := n) (N := N) k).fn) (List.range (n + 2)) x2 = _
  rw [chainV_find]
  have hx2 : (fun z => x2 (wF2 z)) = fenc xn := funext hF
  rw [find?_congr' (fun k hk => hK k (List.mem_range.1 hk)),
    find?_range_cut _ (by have := hv.e_le; omega), hx2]
  unfold stepC
  cases hf : (List.range (xn.e + 2)).find? (isLinkS col s xn) with
  | none => rfl
  | some k =>
    have hk := List.find?_some hf
    simp only [isLinkS, decide_eq_true_eq] at hk
    exact RG_spec hc hN hv hk.1

/-- **The door circuit computes the word-level move.** -/
theorem doorG_fn (C : ColCirc n N col) (hc : Colouring n N col) (hN : 0 < N) (s : ℤˣ) :
    (doorG C s).fn = liftC (stepC N col s) := by
  funext b j
  have hfn : (doorG C s).fn b j = xor ((selStage (n := n) (N := N)).fn
      ((candStage s).fn ((colStage C).fn (unsh b))) ((posE n N).symm j)) (cW n N j) := rfl
  have hacc : (inG (wA2 (n := n) (N := N))).fn ((candStage s).fn ((colStage C).fn (unsh b))) () =
      accept b := accF_unsh b
  rw [hfn, selStage, fn_muxE, hacc]
  unfold liftC
  cases hp : parse b with
  | none =>
    have : accept b = false := by simp [accept, hp]
    rw [this]
    show xor (unsh b ((posE n N).symm j)) (cW n N j) = b j
    simp [unsh]
  | some xn =>
    have : accept b = true := by simp [accept, hp]
    rw [this]; simp only [↓reduceIte]
    obtain ⟨hv, -⟩ := parse_sound hp
    have hr := rep_of_parse hp
    have hcol : ∀ j : Fin (n + 1), j.val ≤ xn.e →
        cX wC1 ((colStage C).fn (unsh b)) j = col (vert xn j) := fun j hj => by
      rw [colStage_cX]; exact colV_eq C hr hv hj
    rw [sel_spec hc hN hv s ((candStage s).fn ((colStage C).fn (unsh b)))
      (fun z => congrFun (fenc_eq hr) z) (fun k hk => by
        show candF wF1 wC1 s (k % (n + 2)) ((colStage C).fn (unsh b)) = _
        rw [Nat.mod_eq_of_lt hk]
        have hr' : Rep (fun z => (colStage C).fn (unsh b) (wF1 z)) xn := hr
        exact candG_spec (F := wF1) (Cw := wC1) (x := (colStage C).fn (unsh b)) hc hr' hv hcol s
          (by omega))]
    have := encW_posE (N := N) (stepC N col s xn) ((posE n N).symm j)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm

/-- The door circuit as a Boolean circuit on `width n N` wires (`n ≥ 1`). -/
def doorCirc (hn : 0 < n) (C : ColCirc n N col) (s : ℤˣ) : BooleanCircuit (width n N) :=
  toCircuit (width_pos hn) (doorG C s)

theorem doorCirc_eval (hn : 0 < n) (C : ColCirc n N col) (hc : Colouring n N col) (hN : 0 < N)
    (s : ℤˣ) : (doorCirc hn C s).eval = liftC (stepC N col s) := by
  rw [doorCirc, toCircuit_eval]; exact doorG_fn C hc hN s

/-- **The successor circuit evaluates as the lifted successor.** -/
theorem doorCirc_succ (hn : 0 < n) (C : ColCirc n N col) (hc : Colouring n N col) (hN : 0 < N) :
    (doorCirc hn C (-1)).eval = (nodeCode n N).lift (succ N col) :=
  (doorCirc_eval hn C hc hN _).trans (succW_eq hc)

/-- **The predecessor circuit evaluates as the lifted predecessor.** -/
theorem doorCirc_pred (hn : 0 < n) (C : ColCirc n N col) (hc : Colouring n N col) (hN : 0 < N) :
    (doorCirc hn C 1).eval = (nodeCode n N).lift (pred N col) :=
  (doorCirc_eval hn C hc hN _).trans (predW_eq hc)

/-- **The End-of-Line instance from the explicit door circuits**, given the colour circuit. -/
noncomputable def doorEOL (hc : Colouring n N col) (hN : 0 < N) (hn : 0 < n)
    (C : ColCirc n N col) : EndOfLine :=
  weakEOL hc hN hn (doorCirc hn C (-1)) (doorCirc hn C 1) (doorCirc_succ hn C hc hN)
    (doorCirc_pred hn C hc hN)

theorem doorEOL_solution (hc : Colouring n N col) (hN : 0 < N) (hn : 0 < n) (C : ColCirc n N col)
    (b : Word (width n N)) (hb : (doorEOL hc hN hn C).IsSolution b) :
    ∃ x, (nodeCode n N).dec b = some x ∧ Valid N x ∧ (nodeCode n N).enc x = b ∧ x ≠ F0 N ∧
      x.e = n ∧ FC col x :=
  weakEOL_solution hc hN hn _ _ _ _ b hb

/-! ### Gate counts -/

section Size

variable {ι : Type} {w : ℕ}

lemma size_iteW {fs : (ι → Bool) → Unit → Bool} {fa fb : (ι → Bool) → Fin w → Bool}
    (S : Gad ι Unit fs) (A : Gad ι (Fin w) fa) (B : Gad ι (Fin w) fb) :
    (iteW S A B).size = S.size + (A.size + B.size) + 4 * w := by
  simp only [iteW, Gad.size_cast, Gad.size_seq, Gad.size_par, size_muxW]

lemma size_gDite {c : Prop} [Decidable c] {κ : Type} {f₁ : c → (ι → Bool) → κ → Bool}
    {f₂ : (ι → Bool) → κ → Bool} (G₁ : (h : c) → Gad ι κ (f₁ h)) (G₂ : Gad ι κ f₂) :
    (gDite c G₁ G₂).size = if h : c then (G₁ h).size else G₂.size := by
  unfold gDite; split <;> simp_all

lemma sum_le_mul {m B : ℕ} (g : Fin m → ℕ) (h : ∀ i, g i ≤ B) : ∑ i, g i ≤ m * B := by
  calc ∑ i, g i ≤ ∑ _i : Fin m, B := Finset.sum_le_sum fun i _ => h i
    _ = m * B := by simp

@[simp] lemma size_swpG (k : ℕ) (h : 0 < k ∧ k < n) : (swpG (N := N) k h).size = 0 := rfl

lemma size_bwdQ_le (k : ℕ) (h : 0 < k ∧ k ≤ n) (i : Fin n) :
    (bwdQ (N := N) k h i).size ≤ 15 * Nat.size n + 15 * Nat.size N + 12 := by
  have h1 := size_eqCG_le (Nat.size n) (fun t => (iP (N := N) ⟨k - 1, by omega⟩ t : FI n N)) i.val
  have h2 := size_gtCG_le (Nat.size N) (fun t => (iQ (N := N) i t : FI n N)) 0
  simp only [bwdQ, Gad.size_cast, Gad.size_seq, Gad.size_par, size_andB, size_wire, size_decG]
  omega

lemma size_bwdG_le (k : ℕ) (h : 0 < k ∧ k ≤ n) :
    (bwdG (N := N) k h).size ≤ 3 * Nat.size n + n * (15 * Nat.size n + 15 * Nat.size N + 12) := by
  have h1 := size_constW_le (ι := FI n N) (Nat.size n) k
  have h2 := sum_le_mul _ (size_bwdQ_le (N := N) k h)
  simp only [bwdG, Gad.size_cast, size_fieldG, size_vec, size_wire]
  omega

lemma size_topG_le (hn : 0 < n) :
    (topG (N := N) hn).size ≤ n * (15 * Nat.size n + 15 * Nat.size N + 17) + n + 3 := by
  refine (size_anyV_le _).trans ?_
  have := sum_le_mul (m := n) (B := 15 * Nat.size n + 15 * Nat.size N + 17) (fun i =>
    (andB (eqCG _ (fun t => (iP ⟨0, hn⟩ t : FI n N)) i.val)
      (eqCG _ (fun t => (iQ i t : FI n N)) (N - 1))).size) (fun i => by
    have h1 := size_eqCG_le (Nat.size n) (fun t => (iP ⟨0, hn⟩ t : FI n N)) i.val
    have h2 := size_eqCG_le (Nat.size N) (fun t => (iQ i t : FI n N)) (N - 1)
    simp only [size_andB]; omega)
  omega

lemma size_fwdG_le (hn : 0 < n) : (fwdG (N := N) hn).size ≤
    n * (15 * Nat.size n + 15 * Nat.size N + 17) + n + 3 + 6 * Nat.size n +
      n * (15 * Nat.size n + 5 * Nat.size N + 8) + n * (35 * Nat.size n + 11) := by
  have h1 := size_topG_le (N := N) hn
  have h2 := sum_le_mul (m := n) (B := 15 * Nat.size n + 5 * Nat.size N + 8)
    (fun i => (fwdQ (N := N) hn i).size) (fun i => by
      have := size_eqCG_le (Nat.size n) (fun t => (iP (N := N) ⟨0, hn⟩ t : FI n N)) i.val
      simp only [fwdQ, Gad.size_cast, Gad.size_seq, Gad.size_par, size_wire, size_incG]
      omega)
  have h3 := sum_le_mul (m := n) (B := 35 * Nat.size n + 11)
    (fun p => (fwdP (N := N) hn p).size) (fun p => by
      have e1 := size_gtCG_le (Nat.size n) (fun t => (iE (N := N) t : FI n N)) (p.val + 1)
      have e2 := size_eqCG_le (Nat.size n) (fun t => (iE (N := N) t : FI n N)) (p.val + 1)
      have e3 := size_constW_le (ι := FI n N) (Nat.size n) 0
      have e4 : (fwdP (N := N) hn p).size = (iteW (gtCG _ (fun t => (iE t : FI n N)) (p.val + 1))
          (gDite (p.val + 1 < n) (fun h => wire (fun t => (iP ⟨p.val + 1, h⟩ t : FI n N)))
            (constW _ 0))
          (iteW (eqCG _ (fun t => (iE t : FI n N)) (p.val + 1))
            (wire (fun t => (iP ⟨0, hn⟩ t : FI n N))) (wire (fun t => (iP p t : FI n N))))).size :=
        rfl
      rw [e4, size_iteW, size_iteW, size_gDite]
      simp only [size_wire]
      split <;> omega)
  have e5 : (fwdG (N := N) hn).size = (topG (N := N) hn).size + 0 + 6 * Nat.size n +
      ((∑ i, (fwdQ (N := N) hn i).size) + ∑ p, (fwdP (N := N) hn p).size) := by
    rw [← size_vec, ← size_vec, ← size_decG]; rfl
  rw [e5]
  omega

/-- A bound on the result gadget of one candidate. -/
def rBound (n N : ℕ) : ℕ :=
  (n * (15 * Nat.size n + 15 * Nat.size N + 17) + n + 3 + 6 * Nat.size n +
      n * (15 * Nat.size n + 5 * Nat.size N + 8) + n * (35 * Nat.size n + 11)) +
    (9 * Nat.size n + 3 + 4 * width n N) +
    2 * (3 * Nat.size n + n * (15 * Nat.size n + 15 * Nat.size N + 12))

lemma size_RG_le (k : ℕ) : (RG (n := n) (N := N) k).size ≤ rBound n N := by
  unfold RG rBound
  rw [size_gDite]
  split
  · next h => have := size_fwdG_le (N := N) h.2; omega
  · rw [size_gDite]
    split
    · next h =>
      have e1 := size_gtCG_le (Nat.size n) (fun t => (iE (N := N) t : FI n N)) k
      have e2 := size_bwdG_le (N := N) k ⟨h.1, h.2.le⟩
      rw [size_muxE, size_swpG]
      have : width n N = Fintype.card (FI n N) := by simp [width, FI]
      omega
    · rw [size_gDite]
      split
      · next h => have := size_bwdG_le (N := N) k h; omega
      · simp

lemma size_chainG {ι : Type} (cwi : ℕ → ι) (F2 : FI n N → ι) {R : ℕ → (FI n N → Bool) → FI n N → Bool}
    (RG : (k : ℕ) → Gad (FI n N) (FI n N) (R k)) :
    (l : List ℕ) → (chainG cwi F2 RG l).size = (l.map (fun k => (RG k).size + 4 * width n N)).sum
  | [] => rfl
  | k :: l => by
    rw [List.map_cons, List.sum_cons, ← size_chainG cwi F2 RG l]
    simp only [chainG, Gad.size_cast, size_muxE, size_inG, Gad.size_pre]
    omega

/-- **The selection stage** is at most `(n + 2) (rBound + 4 width) + 4 width` gates. -/
lemma size_selStage_le : (selStage (n := n) (N := N)).size ≤
    (n + 2) * (rBound n N + 4 * width n N) + 4 * width n N := by
  simp only [selStage, size_muxE, size_inG, size_wire, size_chainG]
  have : ((List.range (n + 2)).map (fun k => (RG (n := n) (N := N) k).size + 4 * width n N)).sum ≤
      (n + 2) * (rBound n N + 4 * width n N) := by
    refine (List.sum_le_length_nsmul (n := rBound n N + 4 * width n N) _ fun a ha => ?_).trans
      (by simp)
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 ha
    have := size_RG_le (n := n) (N := N) k
    omega
  omega

lemma size_outStage_le : (outStage n N).size ≤ width n N := by
  simp only [outStage, size_wordV]
  exact (sum_le_mul _ fun j => size_bitC_le _ _).trans (by simp)

/-- The gate count of the door circuit, stage by stage. -/
lemma size_doorG (C : ColCirc n N col) (s : ℤˣ) : (doorG C s).size = (unshG n N).size +
    (colStage C).size + (candStage (n := n) (N := N) s).size + (selStage (n := n) (N := N)).size +
    (outStage n N).size := by
  simp only [doorG, Gad.size_seq]; omega

end Size

end WeakCirc
end Lemmata.PolyhedralPPAD
