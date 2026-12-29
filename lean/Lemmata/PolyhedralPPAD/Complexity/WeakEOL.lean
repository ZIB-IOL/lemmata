module

public import Mathlib.GroupTheory.Perm.Fin
public import Lemmata.PolyhedralPPAD.Basic.WeakFP

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Weak fixed points: the oriented door graph

Manuscript: `lem:weakfp` (appendix `membership.tex`), second paragraph of the proof. "For
`e ≥ 1` a door is a facet with colours `0, …, e − 1`. … Thus all degrees are two except at `F₀`
and at the fully coloured simplices of dimension `n`. … Give `F₀` the upward sign `−1` and orient
from negative to positive. Neighbours are computable locally: omitting an intermediate vertex
swaps two adjacent increments, omitting the first or the last vertex shifts the base point and
rotates the permutation, a boundary door drops an increment, and the upward move prepends a
coordinate with base `N − 1`."

Purely combinatorial: an abstract colouring `col` of the integer grid `{0, …, N}^n`
(`Colouring`: colours `≤ n`, no `0` where a coordinate is `0`, no `i + 1` where coordinate `i` is
`N`). Circuits, bit encodings and the rational evaluation of `T` are separate.

* `Node`, `Valid`: padded nodes `(e, q, π)` on `Fin n` (`q = N` and `π = id` on coordinates
  `≥ e`), so all faces `F_e` share one type and `vert` at `e = n` is `WeakFP.vtx` (`vert_vtx`).
  `F0 = (0, N, 1)`; `Valid.eq_F0`.
* `labN`/`lab`, `Link x d k` (injective label: a door `(e, k)`, or the upward link
  `(e + 1, e + 1)` of a fully coloured node), `Link.cover`, `link_of_cover`, `Link.kind`.
* `isign x d k = (−1)^d · sgn π · sgn(label)` (the determinant of the manuscript, combinatorially:
  the Kuhn determinant is `sgn π`).
* Moves `fwd` (door `0`, also the boundary drop to `F_{e−1}`), `bwd` (door `e`, and with
  `d = e + 1` the upward move), `swp` (intermediate doors), `nbr`.
* **`link_recip`**: the neighbour across a link is valid, has a link back, with the opposite
  sign. **`link_unique`**: two links of equal sign coincide. **`both_signs`**: away from `F₀` and
  the fully coloured `n`-simplices a node with a link has links of both signs.
* `succ`/`pred` (`step` across the link of sign `−1`/`+1`), `pred_succ`, `succ_pred`,
  **`endpoint`**: a valid `x ≠ F₀` with `pred (succ x) ≠ x` or `succ (pred x) ≠ x` has `e = n` and
  is fully coloured. `pred_F0`, `succ_F0`, `succ_F0_ne`, `pred_succ_F0` (`n ≥ 1`), `dim_zero`.
* Bridge to `WeakFP`: `gridColour T N`, `gridColour_colouring`, `fc_iff`,
  **`endpoint_residual`**.
-/

open Equiv Function

namespace Lemmata.PolyhedralPPAD
namespace WeakEOL

variable {n : ℕ}

section CycleRange

/-- ℕ-level values of `Fin.cycleRange`. -/
lemma cr_val (i j : Fin n) :
    (Fin.cycleRange i j).val = if j.val < i.val then j.val + 1 else if j.val = i.val then 0
      else j.val := by
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp (Fin.pos j)⟩
  split_ifs with h1 h2
  · exact Fin.coe_cycleRange_of_lt (Fin.lt_def.mpr h1)
  · rw [Fin.cycleRange_of_eq (Fin.ext h2)]; rfl
  · rw [Fin.cycleRange_of_gt (Fin.lt_def.mpr (by omega))]

/-- ℕ-level values of the inverse of `Fin.cycleRange`. -/
lemma cr_symm_val (i p : Fin n) :
    ((Fin.cycleRange i).symm p).val = if p.val = 0 then i.val else if p.val ≤ i.val then
      p.val - 1 else p.val := by
  have h := congrArg Fin.val ((Fin.cycleRange i).apply_symm_apply p)
  rw [cr_val] at h
  generalize ((Fin.cycleRange i).symm p) = r at h ⊢
  have := r.isLt; have := i.isLt
  split_ifs at h ⊢ <;> omega

end CycleRange

/-- Inverting a right factor: `(σ * τ)⁻¹ (σ p) = τ⁻¹ p`. -/
lemma mul_symm_apply (σ τ : Perm (Fin n)) (p : Fin n) : (σ * τ).symm (σ p) = τ.symm p := by
  rw [Equiv.symm_apply_eq, Perm.mul_apply, Equiv.apply_symm_apply]

section Nodes

/-- A node of the door graph in padded form: dimension `e`, base point `q` and permutation `π`
of `Fin n`. In a valid node the coordinates `≥ e` carry `q = N` and are fixed by `π`, so the
simplex lies in the face `F_e = [0,N]^e × {N}^{n−e}` and at `e = n` it is the Kuhn simplex
`vtx` of `WeakFP`. -/
@[ext] structure Node (n : ℕ) where
  e : ℕ
  q : Fin n → ℕ
  π : Perm (Fin n)

/-- Validity of a padded node. -/
structure Valid (N : ℕ) (x : Node n) : Prop where
  e_le : x.e ≤ n
  q_lt : ∀ i : Fin n, i.val < x.e → x.q i < N
  q_eq : ∀ i : Fin n, x.e ≤ i.val → x.q i = N
  π_fix : ∀ i : Fin n, x.e ≤ i.val → x.π i = i

/-- Vertex `k` of a node: `q + ∑_{j<k} e_{π j}` (meaningful for `k ≤ e`). -/
def vert (x : Node n) (k : ℕ) : Fin n → ℕ :=
  fun i => x.q i + if (x.π.symm i).val < k then 1 else 0

/-- The starting node `F₀`: the single point `(N, …, N)`. -/
def F0 (N : ℕ) : Node n := ⟨0, fun _ => N, 1⟩

variable {N : ℕ} {x : Node n}

lemma Valid.symm_fix (hx : Valid N x) {i : Fin n} (hi : x.e ≤ i.val) : x.π.symm i = i := by
  rw [Equiv.symm_apply_eq]; exact (hx.π_fix i hi).symm

lemma Valid.symm_lt (hx : Valid N x) {i : Fin n} (hi : i.val < x.e) :
    (x.π.symm i).val < x.e := by
  by_contra h
  have h1 := hx.π_fix _ (not_lt.mp h)
  rw [Equiv.apply_symm_apply] at h1
  rw [← h1] at h; exact h hi

lemma Valid.apply_lt (hx : Valid N x) {i : Fin n} (hi : i.val < x.e) : (x.π i).val < x.e := by
  by_contra h
  have h1 := hx.symm_fix (not_lt.mp h)
  rw [Equiv.symm_apply_apply] at h1
  rw [← h1] at h; exact h hi

lemma Valid.vert_eq_N (hx : Valid N x) {k : ℕ} (hk : k ≤ x.e) {i : Fin n} (hi : x.e ≤ i.val) :
    vert x k i = N := by
  simp only [vert, hx.symm_fix hi, hx.q_eq i hi]
  simp [show ¬ i.val < k by omega]

lemma Valid.vert_le (hx : Valid N x) {k : ℕ} (hk : k ≤ x.e) (i : Fin n) : vert x k i ≤ N := by
  by_cases hi : i.val < x.e
  · have := hx.q_lt i hi; simp only [vert]; split_ifs <;> omega
  · rw [hx.vert_eq_N hk (not_lt.mp hi)]

/-- A valid node of dimension `0` is `F₀`. -/
lemma Valid.eq_F0 (hx : Valid N x) (he : x.e = 0) : x = F0 N := by
  obtain ⟨e, q, π⟩ := x
  simp only at he; subst he
  simp only [F0, Node.mk.injEq, true_and]
  exact ⟨funext fun i => hx.q_eq i (Nat.zero_le _),
    Equiv.ext fun i => hx.π_fix i (Nat.zero_le _)⟩

lemma valid_F0 : Valid N (F0 N : Node n) :=
  ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ => rfl⟩

end Nodes

section Colouring

/-- The abstract colouring of the integer grid `{0, …, N}^n`: colours at most `n`, colour `0`
never where a coordinate is `0`, colour `i + 1` never where coordinate `i` is `N`. -/
structure Colouring (n N : ℕ) (col : (Fin n → ℕ) → ℕ) : Prop where
  le : ∀ v : Fin n → ℕ, (∀ i, v i ≤ N) → col v ≤ n
  zero : ∀ v : Fin n → ℕ, (∀ i, v i ≤ N) → ∀ i, v i = 0 → col v ≠ 0
  top : ∀ v : Fin n → ℕ, (∀ i, v i ≤ N) → ∀ i : Fin n, v i = N → col v ≠ i.val + 1

variable {N : ℕ} {col : (Fin n → ℕ) → ℕ} {x : Node n}

/-- The vertices of a valid node of dimension `e` have colours at most `e`. -/
lemma Colouring.le_e (hc : Colouring n N col) (hx : Valid N x) {k : ℕ} (hk : k ≤ x.e) :
    col (vert x k) ≤ x.e := by
  by_contra h
  have h1 := hc.le _ (hx.vert_le hk)
  exact hc.top _ (hx.vert_le hk) ⟨col (vert x k) - 1, by omega⟩
    (hx.vert_eq_N hk (by simp only; omega)) (by simp only; omega)

/-- `F₀ = (N, …, N)` has colour `0`. -/
lemma Colouring.col_F0 (hc : Colouring n N col) : col (vert (F0 N : Node n) 0) = 0 := by
  have hv : ∀ i, vert (F0 N : Node n) 0 i = N := fun i => by simp [vert, F0]
  have hle : ∀ i, vert (F0 N : Node n) 0 i ≤ N := fun i => (hv i).le
  by_contra h
  have h1 := hc.le _ hle
  exact hc.top _ hle ⟨col (vert (F0 N : Node n) 0) - 1, by omega⟩ (hv _) (by simp only; omega)

end Colouring

section Labels

variable {col : (Fin n → ℕ) → ℕ} {x : Node n} {d k : ℕ}

/-- The label of vertex index `j` at the link `(d, k)`: `d` at the omitted index `k`, the colour
at the other indices `≤ d`, the identity above `d`. -/
def labN (col : (Fin n → ℕ) → ℕ) (x : Node n) (d k j : ℕ) : ℕ :=
  if j = k then d else if j ≤ d then col (vert x j) else j

/-- The label map on `Fin (n + 1)` (clamped at `n`; the clamp is inactive on valid nodes). -/
def lab (col : (Fin n → ℕ) → ℕ) (x : Node n) (d k : ℕ) : Fin (n + 1) → Fin (n + 1) :=
  fun j => ⟨min (labN col x d k j) n, by omega⟩

/-- The sign of a self-map of `Fin m`: its permutation sign if it is injective, else `1`. -/
noncomputable def sgnF {m : ℕ} (f : Fin m → Fin m) : ℤˣ := by
  classical
  exact if h : Injective f then
    Perm.sign (Equiv.ofBijective f (Finite.injective_iff_bijective.mp h)) else 1

lemma sgnF_comp {m : ℕ} {f : Fin m → Fin m} (hf : Injective f) (σ : Perm (Fin m)) :
    sgnF (f ∘ σ) = sgnF f * Perm.sign σ := by
  classical
  have hfσ : Injective (f ∘ σ) := hf.comp σ.injective
  unfold sgnF
  simp only [hfσ, hf, ↓reduceDIte, ← Perm.sign_mul]
  exact congrArg _ (Equiv.ext fun _ => rfl)

lemma sgnF_id {m : ℕ} : sgnF (id : Fin m → Fin m) = 1 := by
  classical
  unfold sgnF
  simp only [injective_id, ↓reduceDIte]
  have : Equiv.ofBijective (id : Fin m → Fin m)
      (Finite.injective_iff_bijective.mp injective_id) = 1 := Equiv.ext fun _ => rfl
  rw [this, Perm.sign_one]

/-- The incidence sign of the link `(d, k)`: `(−1)^d · sgn π · sgn(label)`. It is the sign of the
Kuhn determinant (`sgn π`) times the sign of the vertex order "door vertices by colour, then the
omitted vertex", times `(−1)^d`. -/
noncomputable def isign (col : (Fin n → ℕ) → ℕ) (x : Node n) (d k : ℕ) : ℤˣ :=
  (-1) ^ d * Perm.sign x.π * sgnF (lab col x d k)

/-- A link of `x`: a door `(d, k) = (e, k)` (the facet omitting vertex `k` carries the colours
`0, …, e − 1`), or the upward link `(e + 1, e + 1)` of a fully coloured node with `e < n`. Both
say that the label map is injective. -/
def Link (col : (Fin n → ℕ) → ℕ) (x : Node n) (d k : ℕ) : Prop :=
  1 ≤ d ∧ d ≤ n ∧ k ≤ d ∧ (d = x.e ∨ (d = x.e + 1 ∧ k = d)) ∧ Injective (lab col x d k)

lemma lab_val_k (hd : d ≤ n) (hk : k ≤ n) : (lab col x d k ⟨k, by omega⟩).val = d := by
  simp [lab, labN, hd]

lemma lab_val_of_le {j : ℕ} (hj : j ≤ d) (hjk : j ≠ k) (hjn : j ≤ n) (hcn : col (vert x j) ≤ n) :
    (lab col x d k ⟨j, by omega⟩).val = col (vert x j) := by
  simp [lab, labN, hjk, hj, hcn]

/-- The facet of a link carries every colour below `d`. -/
lemma Link.cover (h : Link col x d k) {c : ℕ} (hcd : c < d) :
    ∃ j ≤ x.e, j ≤ d ∧ j ≠ k ∧ col (vert x j) = c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.mp h5) ⟨c, by omega⟩
  have hj' := congrArg Fin.val hj
  simp only [lab, labN] at hj'
  split_ifs at hj' with hjk hjd
  · omega
  · refine ⟨j.val, ?_, hjd, hjk, by omega⟩
    rcases h4 with h4 | ⟨h4, h4'⟩ <;> omega
  · omega

/-- Conversely a cover of the colours below `d` by the other indices gives a link. -/
lemma link_of_cover (h1 : 1 ≤ d) (h2 : d ≤ n) (h3 : k ≤ d) (h4 : d = x.e ∨ (d = x.e + 1 ∧ k = d))
    (hcov : ∀ c < d, ∃ j ≤ d, j ≠ k ∧ col (vert x j) = c) : Link col x d k := by
  refine ⟨h1, h2, h3, h4, Finite.injective_iff_surjective.mpr fun v => ?_⟩
  rcases lt_trichotomy v.val d with hv | hv | hv
  · obtain ⟨j, hjd, hjk, hjc⟩ := hcov v.val hv
    refine ⟨⟨j, by omega⟩, Fin.ext ?_⟩
    simp only [lab, labN, hjk, hjd, hjc, ite_false, ite_true]; omega
  · exact ⟨⟨k, by omega⟩, Fin.ext (by simp [lab, labN]; omega)⟩
  · refine ⟨v, Fin.ext ?_⟩
    simp only [lab, labN, show v.val ≠ k by omega, show ¬ v.val ≤ d by omega, ite_false]
    have := v.isLt; omega

/-- Transposing two equally coloured indices exchanges their labels. -/
lemma lab_swap {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ d) (hk₂ : k₂ ≤ d) (hd : d ≤ n)
    (hcol : col (vert x k₁) = col (vert x k₂)) :
    lab col x d k₂ = lab col x d k₁ ∘ Equiv.swap ⟨k₁, by omega⟩ ⟨k₂, by omega⟩ := by
  funext j
  apply Fin.ext
  simp only [lab, comp]
  congr 1
  rw [Equiv.swap_apply_def]
  split_ifs with ha hb
  · subst ha
    by_cases h12 : k₁ = k₂
    · subst h12; rfl
    · simp [labN, h12, Ne.symm h12, hk₁, hk₂, hcol]
  · subst hb; simp [labN]
  · have ha' : j.val ≠ k₁ := fun h => ha (Fin.ext h)
    have hb' : j.val ≠ k₂ := fun h => hb (Fin.ext h)
    simp [labN, ha', hb']

end Labels

section Moves

/-- Crossing the door opposite vertex `0`: the base moves by `e_{π 0}` and the permutation
rotates. If the new base would leave the grid (`q_{π 0} + 1 = N`), the facet is a boundary facet
and the same formula is the fully coloured node of dimension `e − 1` it lies in. -/
def fwd (N : ℕ) (x : Node n) : Node n :=
  if h : 0 < x.e ∧ x.e ≤ n then
    { e := if x.q (x.π ⟨0, by omega⟩) + 1 = N then x.e - 1 else x.e
      q := update x.q (x.π ⟨0, by omega⟩) (x.q (x.π ⟨0, by omega⟩) + 1)
      π := x.π * Fin.cycleRange ⟨x.e - 1, by omega⟩ }
  else x

/-- Crossing the door opposite vertex `d` in dimension `d`: the inverse rotation. With
`d = e + 1` this is the upward move of a fully coloured node: base `(q, N − 1)` in the new
coordinate `e`, which becomes `π' 0`. -/
def bwd (x : Node n) (d : ℕ) : Node n :=
  if h : 0 < d ∧ d ≤ n then
    { e := d
      q := update x.q (x.π ⟨d - 1, by omega⟩) (x.q (x.π ⟨d - 1, by omega⟩) - 1)
      π := x.π * (Fin.cycleRange ⟨d - 1, by omega⟩)⁻¹ }
  else x

/-- Crossing the door opposite an intermediate vertex `k`: transpose `π (k − 1)` and `π k`. -/
def swp (x : Node n) (k : ℕ) : Node n :=
  if h : 0 < k ∧ k < n then { x with π := x.π * Equiv.swap ⟨k - 1, by omega⟩ ⟨k, h.2⟩ } else x

/-- The neighbour across the link `(d, k)`. -/
def nbr (N : ℕ) (x : Node n) (d k : ℕ) : Node n :=
  if k = 0 then fwd N x else if k = d then bwd x d else swp x k

variable {N : ℕ} {x : Node n} {col : (Fin n → ℕ) → ℕ}

section Fwd

variable (h : 0 < x.e ∧ x.e ≤ n)
include h

lemma fwd_e : (fwd N x).e =
    if x.q (x.π ⟨0, by omega⟩) + 1 = N then x.e - 1 else x.e := by simp [fwd, h]

lemma fwd_q : (fwd N x).q =
    update x.q (x.π ⟨0, by omega⟩) (x.q (x.π ⟨0, by omega⟩) + 1) := by simp [fwd, h]

lemma fwd_π : (fwd N x).π = x.π * Fin.cycleRange ⟨x.e - 1, by omega⟩ := by simp [fwd, h]

/-- The vertices of `fwd x` are the vertices `1, …, e` of `x`. -/
lemma vert_fwd {j : ℕ} (hj : j < x.e) : vert (fwd N x) j = vert x (j + 1) := by
  funext i
  obtain ⟨p, rfl⟩ := x.π.surjective i
  rw [vert, vert, fwd_q h, fwd_π h, mul_symm_apply, Equiv.symm_apply_apply, update_apply]
  simp only [x.π.injective.eq_iff]
  by_cases hp : p.val = 0
  · have e0 : p = ⟨0, by omega⟩ := Fin.ext hp
    rw [e0, cr_symm_val]
    simp [show ¬ x.e - 1 < j by omega]
  · have hp' : ¬ p = ⟨0, by omega⟩ := fun h' => hp (by rw [h'])
    rw [cr_symm_val]
    simp only [hp', hp, ↓reduceIte]
    split_ifs <;> omega

/-- The label of the door opposite `e` in `fwd x` is the label of the door opposite `0` in `x`
after the cycle `(0 1 … e)`. -/
lemma lab_fwd : lab col (fwd N x) x.e x.e =
    lab col x x.e 0 ∘ Fin.cycleRange (⟨x.e, by omega⟩ : Fin (n + 1)) := by
  funext j
  apply Fin.ext
  simp only [lab, comp]
  congr 1
  have hc := cr_val (⟨x.e, by omega⟩ : Fin (n + 1)) j
  simp only at hc
  simp only [labN, hc]
  have hj := j.isLt
  split_ifs <;> first | omega | contradiction | (rw [vert_fwd h (by omega)])

lemma bwd_fwd : bwd (fwd N x) x.e = x := by
  have hb : 0 < x.e ∧ x.e ≤ n := h
  simp only [bwd, hb, and_self, ↓reduceDIte, fwd_q h, fwd_π h]
  have h0 : (Fin.cycleRange (⟨x.e - 1, by omega⟩ : Fin n)) ⟨x.e - 1, by omega⟩ = ⟨0, by omega⟩ :=
    Fin.ext (by rw [cr_val]; simp)
  ext
  · rfl
  · simp [Perm.mul_apply, h0]
  · simp [mul_assoc]

/-- The sign of the door opposite `e` in `fwd x` is the opposite of the sign of the door
opposite `0` in `x`. -/
lemma isign_fwd (hinj : Injective (lab col x x.e 0)) :
    isign col (fwd N x) x.e x.e = -isign col x x.e 0 := by
  rw [isign, isign, lab_fwd h, sgnF_comp hinj, fwd_π h, Perm.sign_mul, Fin.sign_cycleRange,
    Fin.sign_cycleRange]
  simp only
  obtain ⟨m, hm⟩ : ∃ m, x.e = m + 1 := ⟨x.e - 1, by omega⟩
  rw [hm, Nat.add_sub_cancel]
  rcases neg_one_pow_eq_or ℤˣ m with hp | hp <;>
    rcases Int.units_eq_one_or (Perm.sign x.π) with hs | hs <;>
    rcases Int.units_eq_one_or (sgnF (lab col x (m + 1) 0)) with ht | ht <;>
    simp [pow_succ, hp, hs, ht]

end Fwd

lemma swp_π {k : ℕ} (h : 0 < k ∧ k < n) :
    (swp x k).π = x.π * Equiv.swap ⟨k - 1, by omega⟩ ⟨k, h.2⟩ := by simp [swp, h]

lemma swp_e {k : ℕ} : (swp x k).e = x.e := by unfold swp; split_ifs <;> rfl

lemma swp_q {k : ℕ} : (swp x k).q = x.q := by unfold swp; split_ifs <;> rfl

lemma vert_swp {k j : ℕ} (h : 0 < k ∧ k < n) (hj : j ≠ k) : vert (swp x k) j = vert x j := by
  funext i
  obtain ⟨p, rfl⟩ := x.π.surjective i
  rw [vert, vert, swp_q, swp_π h, mul_symm_apply, Equiv.symm_apply_apply, Equiv.symm_swap,
    Equiv.swap_apply_def]
  split_ifs with h1 h2 h3 h4 h5 <;> simp_all [Fin.ext_iff] <;> omega

lemma lab_swp {k : ℕ} (h : 0 < k ∧ k < n) (d : ℕ) : lab col (swp x k) d k = lab col x d k := by
  funext j
  simp only [lab, labN]
  split_ifs with h1 <;> try rfl
  simp only [vert_swp h h1]

lemma swp_swp {k : ℕ} (h : 0 < k ∧ k < n) : swp (swp x k) k = x := by
  ext
  · rw [swp_e, swp_e]
  · rw [swp_q, swp_q]
  · rw [swp_π h, swp_π h, mul_assoc, Equiv.swap_mul_self, mul_one]

lemma isign_swp {k : ℕ} (h : 0 < k ∧ k < n) (d : ℕ) :
    isign col (swp x k) d k = -isign col x d k := by
  rw [isign, isign, lab_swp h, swp_π h, Perm.sign_mul, Perm.sign_swap]
  · simp
  · intro h'; have := congrArg Fin.val h'; simp at this; omega

end Moves

section Recip

variable {N : ℕ} {x : Node n} {col : (Fin n → ℕ) → ℕ} {d k : ℕ}

/-- A link is a door in the node's own dimension `e ≥ 1`, or the upward link `(e + 1, e + 1)`. -/
lemma Link.kind (hl : Link col x d k) :
    (d = x.e ∧ 1 ≤ x.e ∧ k ≤ x.e) ∨ (d = x.e + 1 ∧ k = d) := by
  obtain ⟨h1, -, h3, h4 | h4, -⟩ := hl
  · exact Or.inl ⟨h4, by omega, by omega⟩
  · exact Or.inr h4

lemma Link.inj (hl : Link col x d k) : Injective (lab col x d k) := hl.2.2.2.2

/-- **Door opposite vertex `0`.** Crossing it gives a valid node (of dimension `e − 1` exactly at
a boundary facet, which then lies in `F_{e−1}`), whose door opposite its last vertex leads back,
with the opposite incidence sign. -/
theorem fwd_link (hc : Colouring n N col) (hx : Valid N x) (hl : Link col x x.e 0) :
    Valid N (fwd N x) ∧ Link col (fwd N x) x.e x.e ∧ bwd (fwd N x) x.e = x ∧
      isign col (fwd N x) x.e x.e = -isign col x x.e 0 := by
  have h : 0 < x.e ∧ x.e ≤ n := ⟨hl.1, hl.2.1⟩
  obtain ⟨a, ha0, hsa⟩ : ∃ a : Fin n, x.π ⟨0, by omega⟩ = a ∧ x.π.symm a = ⟨0, by omega⟩ :=
    ⟨_, rfl, Equiv.symm_apply_apply _ _⟩
  have hq := fwd_q (N := N) h
  have he := fwd_e (N := N) h
  have hπ := fwd_π (N := N) h
  rw [ha0] at hq he
  have hae : a.val < x.e := ha0 ▸ hx.apply_lt (by simp only; omega)
  have hqa := hx.q_lt a hae
  have hc0 : (Fin.cycleRange (⟨x.e - 1, by omega⟩ : Fin n)) ⟨x.e - 1, by omega⟩ = ⟨0, by omega⟩ :=
    Fin.ext (by rw [cr_val]; simp)
  have hcfix : ∀ i : Fin n, x.e - 1 < i.val →
      (Fin.cycleRange (⟨x.e - 1, by omega⟩ : Fin n)) i = i :=
    fun i hi => Fin.cycleRange_of_gt (Fin.lt_def.mpr hi)
  have hv : Valid N (fwd N x) := by
    by_cases hb : x.q a + 1 = N
    · have hae' : a.val = x.e - 1 := by
        by_contra hne
        obtain ⟨j, hje, -, hj0, hjc⟩ := hl.cover (c := a.val + 1) (by omega)
        have hva : vert x j a = N := by
          simp only [vert, hsa]; simp [show 0 < j by omega]; omega
        exact hc.top _ (hx.vert_le hje) a hva hjc
      simp only [hb, ↓reduceIte] at he
      refine ⟨by omega, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
      · rw [he] at hi
        rw [hq, update_of_ne (fun h' => by rw [h'] at hi; omega)]
        exact hx.q_lt i (by omega)
      · rw [he] at hi
        rw [hq]
        rcases eq_or_ne i a with rfl | hia
        · rw [update_self, hb]
        · rw [update_of_ne hia]
          exact hx.q_eq i (by
            by_contra h'
            exact hia (Fin.ext (by omega)))
      · rw [he] at hi
        rw [hπ, Perm.mul_apply]
        rcases eq_or_lt_of_le hi with hi | hi
        · have : i = ⟨x.e - 1, by omega⟩ := Fin.ext hi.symm
          rw [this, hc0, ha0]; exact Fin.ext (by simp only; omega)
        · rw [hcfix i hi]; exact hx.π_fix i (by omega)
    · simp only [hb, ↓reduceIte] at he
      refine ⟨by omega, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
      · rw [he] at hi
        rw [hq]
        rcases eq_or_ne i a with rfl | hia
        · rw [update_self]; omega
        · rw [update_of_ne hia]; exact hx.q_lt i hi
      · rw [he] at hi
        rw [hq, update_of_ne (fun h' => by rw [h'] at hi; omega)]
        exact hx.q_eq i hi
      · rw [he] at hi
        rw [hπ, Perm.mul_apply, hcfix i (by omega)]
        exact hx.π_fix i hi
  refine ⟨hv, ⟨hl.1, hl.2.1, le_rfl, ?_, ?_⟩, bwd_fwd h, isign_fwd h hl.inj⟩
  · rw [he]; split_ifs
    · exact Or.inr ⟨by omega, rfl⟩
    · exact Or.inl rfl
  · rw [lab_fwd h]; exact hl.inj.comp (Fin.cycleRange _).injective

/-- Undoing `bwd`: if `q_{π(d−1)} ≥ 1` and the boundary test of `fwd` returns dimension `x.e`. -/
lemma fwd_bwd (h : 0 < d ∧ d ≤ n) (h1 : 1 ≤ x.q (x.π ⟨d - 1, by omega⟩))
    (he : (if x.q (x.π ⟨d - 1, by omega⟩) = N then d - 1 else d) = x.e) :
    fwd N (bwd x d) = x := by
  have hbe : (bwd x d).e = d := by simp [bwd, h]
  have hb : 0 < (bwd x d).e ∧ (bwd x d).e ≤ n := by omega
  have hbπ : (bwd x d).π = x.π * (Fin.cycleRange ⟨d - 1, by omega⟩)⁻¹ := by simp [bwd, h]
  have hbq : (bwd x d).q =
      update x.q (x.π ⟨d - 1, by omega⟩) (x.q (x.π ⟨d - 1, by omega⟩) - 1) := by simp [bwd, h]
  have h0 : (bwd x d).π ⟨0, by omega⟩ = x.π ⟨d - 1, by omega⟩ := by
    rw [hbπ, Perm.mul_apply]
    congr 1
    exact Fin.ext (by rw [Perm.inv_def, cr_symm_val]; simp)
  ext
  · rw [fwd_e hb, h0, hbq, update_self, Nat.sub_add_cancel h1, hbe, he]
  · rw [fwd_q hb, h0, hbq, update_self, Nat.sub_add_cancel h1, update_idem, update_eq_self]
  · rw [fwd_π hb, hbπ]
    simp only [hbe, mul_assoc, inv_mul_cancel, mul_one]

/-- **Door opposite the last vertex `d`** (`d = e`, an interior door, or `d = e + 1`, the upward
link of a fully coloured node). Crossing it gives a valid node of dimension `d` whose door
opposite vertex `0` leads back, with the opposite incidence sign. -/
theorem bwd_link (hc : Colouring n N col) (hN : 0 < N) (hx : Valid N x) (hl : Link col x d d) :
    Valid N (bwd x d) ∧ Link col (bwd x d) d 0 ∧ fwd N (bwd x d) = x ∧
      isign col (bwd x d) d 0 = -isign col x d d := by
  have h : 0 < d ∧ d ≤ n := ⟨hl.1, hl.2.1⟩
  obtain ⟨a, ha0, hsa⟩ : ∃ a : Fin n, x.π ⟨d - 1, by omega⟩ = a ∧
      x.π.symm a = ⟨d - 1, by omega⟩ := ⟨_, rfl, Equiv.symm_apply_apply _ _⟩
  have hbe : (bwd x d).e = d := by simp [bwd, h]
  have hbπ : (bwd x d).π = x.π * (Fin.cycleRange ⟨d - 1, by omega⟩)⁻¹ := by simp [bwd, h]
  have hbq : (bwd x d).q = update x.q a (x.q a - 1) := by rw [← ha0]; simp [bwd, h]
  -- the facts about `a = π (d − 1)` in the two cases
  have hcase : (d = x.e ∧ a.val < x.e ∧ 1 ≤ x.q a ∧ x.q a < N) ∨
      (d = x.e + 1 ∧ a.val = x.e ∧ x.q a = N) := by
    rcases hl.kind with ⟨hd, hd1, -⟩ | ⟨hd, -⟩
    · have hae : a.val < x.e := ha0 ▸ hx.apply_lt (by simp only; omega)
      refine Or.inl ⟨hd, hae, ?_, hx.q_lt a hae⟩
      by_contra hq0
      obtain ⟨j, hje, hjd, hjk, hjc⟩ := hl.cover (c := 0) (by omega)
      have hva : vert x j a = 0 := by
        simp only [vert, hsa]; simp [show ¬ d - 1 < j by omega]; omega
      exact hc.zero _ (hx.vert_le hje) a hva hjc
    · have hfix := hx.π_fix ⟨x.e, by omega⟩ le_rfl
      have hae : a = ⟨x.e, by omega⟩ := by
        rw [← ha0, ← hfix]; congr 1; exact Fin.ext (by simp only; omega)
      exact Or.inr ⟨hd, by rw [hae], hx.q_eq a (by rw [hae])⟩
  have hfb : fwd N (bwd x d) = x := by
    refine fwd_bwd h (by rw [ha0]; rcases hcase with h' | h' <;> omega) ?_
    rw [ha0]
    rcases hcase with ⟨h1, -, -, h4⟩ | ⟨h1, -, h3⟩
    · simp only [show ¬ x.q a = N by omega, ↓reduceIte]; exact h1
    · simp only [h3, ↓reduceIte]; omega
  have hv : Valid N (bwd x d) := by
    refine ⟨by omega, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [hbe] at hi
      rw [hbq]
      rcases eq_or_ne i a with rfl | hia
      · rw [update_self]; rcases hcase with h' | h' <;> omega
      · rw [update_of_ne hia]
        rcases hcase with ⟨h1, -⟩ | ⟨h1, h2, -⟩
        · exact hx.q_lt i (by omega)
        · exact hx.q_lt i (by
            by_contra h'
            exact hia (Fin.ext (by omega)))
    · rw [hbe] at hi
      rw [hbq, update_of_ne (fun h' => by rw [h'] at hi; rcases hcase with h' | h' <;> omega)]
      exact hx.q_eq i (by rcases hcase with h' | h' <;> omega)
    · rw [hbe] at hi
      rw [hbπ, Perm.mul_apply]
      have : (Fin.cycleRange (⟨d - 1, by omega⟩ : Fin n))⁻¹ i = i :=
        Fin.ext (by rw [Perm.inv_def, cr_symm_val]; simp only; split_ifs <;> omega)
      rw [this]
      exact hx.π_fix i (by rcases hcase with h' | h' <;> omega)
  have hb : 0 < (bwd x d).e ∧ (bwd x d).e ≤ n := by omega
  have key := lab_fwd (N := N) (col := col) hb
  have hsg := isign_fwd (N := N) (col := col) hb
  clear hbπ hbq
  generalize bwd x d = y at hb hbe hfb hv key hsg ⊢
  subst hfb hbe
  have hinj : Injective (lab col y y.e 0) := by
    have h1 := hl.inj
    rw [key] at h1
    exact h1.of_comp_right (Fin.cycleRange _).surjective
  refine ⟨hv, ⟨hl.1, hl.2.1, Nat.zero_le _, Or.inl rfl, hinj⟩, rfl, ?_⟩
  rw [hsg hinj, neg_neg]

lemma swp_valid (hx : Valid N x) (h : 0 < k ∧ k < x.e) : Valid N (swp x k) := by
  have h' : 0 < k ∧ k < n := ⟨h.1, by have := hx.e_le; omega⟩
  refine ⟨?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩ <;> rw [swp_e] at * <;>
    try rw [swp_q]
  · exact hx.e_le
  · exact hx.q_lt i hi
  · exact hx.q_eq i hi
  · rw [swp_π h', Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne] <;>
      first | exact hx.π_fix i hi | (intro h''; rw [h''] at hi; simp at hi; omega)

/-- **Reciprocity.** The neighbour across a link is a valid node with a link back, and the two
incidences of the edge have opposite signs. -/
theorem link_recip (hc : Colouring n N col) (hN : 0 < N) (hx : Valid N x)
    (hl : Link col x d k) :
    Valid N (nbr N x d k) ∧ ∃ d' k', Link col (nbr N x d k) d' k' ∧
      nbr N (nbr N x d k) d' k' = x ∧ isign col (nbr N x d k) d' k' = -isign col x d k := by
  by_cases hk0 : k = 0
  · subst hk0
    obtain rfl : d = x.e := by rcases hl.kind with h | h <;> omega
    obtain ⟨hv, hl', hb, hs⟩ := fwd_link hc hx hl
    have hne : x.e ≠ 0 := by have := hl.1; omega
    simp only [nbr, ↓reduceIte]
    refine ⟨hv, x.e, x.e, hl', ?_, hs⟩
    simp only [hne, ↓reduceIte, hb]
  by_cases hkd : k = d
  · subst hkd
    obtain ⟨hv, hl', hb, hs⟩ := bwd_link hc hN hx hl
    simp only [nbr, hk0, ↓reduceIte]
    exact ⟨hv, k, 0, hl', by simp only [↓reduceIte, hb], hs⟩
  · obtain ⟨rfl, -, hke⟩ : d = x.e ∧ 1 ≤ x.e ∧ k ≤ x.e := by
      rcases hl.kind with h | h
      · exact h
      · exact absurd h.2 hkd
    have hke' : 0 < k ∧ k < x.e := ⟨by omega, by omega⟩
    have h' : 0 < k ∧ k < n := ⟨hke'.1, by have := hx.e_le; omega⟩
    simp only [nbr, hk0, hkd, ↓reduceIte]
    refine ⟨swp_valid hx hke', x.e, k, ⟨hl.1, hl.2.1, hl.2.2.1, Or.inl swp_e.symm, ?_⟩, ?_,
      isign_swp h' _⟩
    · rw [lab_swp h']; exact hl.inj
    · simp only [hk0, hkd, ↓reduceIte, swp_swp h']

end Recip

section Degree

variable {N : ℕ} {x : Node n} {col : (Fin n → ℕ) → ℕ} {d k : ℕ}

/-- Every colour `0, …, e` occurs at a vertex of `x`. -/
def FC (col : (Fin n → ℕ) → ℕ) (x : Node n) : Prop := ∀ c ≤ x.e, ∃ j ≤ x.e, col (vert x j) = c

/-- Two doors of one node are equally coloured vertices. -/
lemma colour_eq_of_doors (hc : Colouring n N col) (hx : Valid N x) {k₁ k₂ : ℕ}
    (h₁ : Link col x x.e k₁) (h₂ : Link col x x.e k₂) (hne : k₁ ≠ k₂) :
    col (vert x k₁) = col (vert x k₂) := by
  have hk₁ := h₁.2.2.1
  have hk₂ := h₂.2.2.1
  have hen := hx.e_le
  have hc₁ := hc.le_e hx hk₁
  have hv₁ := lab_val_of_le (col := col) (x := x) hk₁ hne (by omega) (by omega)
  have hv₂ := lab_val_k (col := col) (x := x) (d := x.e) hen (by omega : k₂ ≤ n)
  have hlt : col (vert x k₁) < x.e := by
    refine lt_of_le_of_ne hc₁ fun heq => hne ?_
    have := h₂.inj (Fin.ext (hv₁.trans (heq.trans hv₂.symm)))
    simpa using this
  obtain ⟨j, hje, -, hjk, hjc⟩ := h₁.cover hlt
  by_contra hne'
  have hj₂ : j ≠ k₂ := fun h' => hne' (h' ▸ hjc.symm)
  have hvj := lab_val_of_le (col := col) (x := x) hje hj₂ (by omega) (by rw [hjc]; omega)
  have := h₂.inj (Fin.ext (hvj.trans (hjc.trans hv₁.symm)))
  exact hjk (by simpa using this)

/-- Two distinct doors have opposite incidence signs. -/
lemma isign_doors (hc : Colouring n N col) (hx : Valid N x) {k₁ k₂ : ℕ}
    (h₁ : Link col x x.e k₁) (h₂ : Link col x x.e k₂) (hne : k₁ ≠ k₂) :
    isign col x x.e k₂ = -isign col x x.e k₁ := by
  rw [isign, isign, lab_swap h₁.2.2.1 h₂.2.2.1 hx.e_le (colour_eq_of_doors hc hx h₁ h₂ hne),
    sgnF_comp h₁.inj, Perm.sign_swap]
  · simp
  · intro h'; exact hne (by simpa using h')

/-- The door of a fully coloured node is its vertex of colour `e`, and its label is that of the
upward link. -/
lemma lab_door_up (hc : Colouring n N col) (hx : Valid N x)
    (h₁ : Link col x x.e k) (h₂ : Link col x (x.e + 1) (x.e + 1)) :
    lab col x x.e k = lab col x (x.e + 1) (x.e + 1) := by
  have hk := h₁.2.2.1
  have hen : x.e + 1 ≤ n := h₂.2.1
  have hck : col (vert x k) = x.e := by
    refine le_antisymm (hc.le_e hx hk) (not_lt.mp fun hlt => ?_)
    obtain ⟨j, hje, -, hjk, hjc⟩ := h₁.cover hlt
    have hv₁ := lab_val_of_le (col := col) (x := x) (d := x.e + 1) (k := x.e + 1) (j := j)
      (by omega) (by omega) (by omega) (by rw [hjc]; omega)
    have hv₂ := lab_val_of_le (col := col) (x := x) (d := x.e + 1) (k := x.e + 1) (j := k)
      (by omega) (by omega) (by omega) (by omega)
    have := h₂.inj (Fin.ext (hv₁.trans (hjc.trans hv₂.symm)))
    exact hjk (by simpa using this)
  funext j
  apply Fin.ext
  simp only [lab, labN]
  congr 1
  have := j.isLt
  split_ifs <;> first | omega | (subst_vars; omega)

lemma isign_door_up (hc : Colouring n N col) (hx : Valid N x)
    (h₁ : Link col x x.e k) (h₂ : Link col x (x.e + 1) (x.e + 1)) :
    isign col x (x.e + 1) (x.e + 1) = -isign col x x.e k := by
  rw [isign, isign, lab_door_up hc hx h₁ h₂, pow_succ]
  simp

/-- **At most one link of each sign.** Two links with the same incidence sign coincide. -/
theorem link_unique (hc : Colouring n N col) (hx : Valid N x) {d₁ k₁ d₂ k₂ : ℕ}
    (h₁ : Link col x d₁ k₁) (h₂ : Link col x d₂ k₂)
    (hs : isign col x d₁ k₁ = isign col x d₂ k₂) : d₁ = d₂ ∧ k₁ = k₂ := by
  rcases h₁.kind with ⟨rfl, -⟩ | ⟨rfl, rfl⟩ <;> rcases h₂.kind with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
  · refine ⟨rfl, by_contra fun hne => ?_⟩
    rw [isign_doors hc hx h₁ h₂ hne] at hs
    exact units_ne_neg_self _ hs
  · rw [isign_door_up hc hx h₁ h₂] at hs
    exact absurd hs (units_ne_neg_self _)
  · rw [isign_door_up hc hx h₂ h₁] at hs
    exact absurd hs.symm (units_ne_neg_self _)
  · exact ⟨rfl, rfl⟩

/-- Fully coloured nodes are exactly those with the upward label injective. -/
lemma Link.fc (hl : Link col x (x.e + 1) (x.e + 1)) : FC col x := fun c hc => by
  obtain ⟨j, hje, -, -, hjc⟩ := hl.cover (c := c) (by omega)
  exact ⟨j, hje, hjc⟩

/-- **Degree two away from the ends.** A valid node with a link that is neither `F₀` nor a fully
coloured node of dimension `n` has two links of opposite signs. -/
theorem both_signs (hc : Colouring n N col) (hx : Valid N x) (hl : Link col x d k)
    (hF : x ≠ F0 N) (htop : ¬ (x.e = n ∧ FC col x)) :
    ∃ d₁ k₁ d₂ k₂, Link col x d₁ k₁ ∧ Link col x d₂ k₂ ∧
      isign col x d₂ k₂ = -isign col x d₁ k₁ := by
  have hen := hx.e_le
  by_cases hfc : FC col x
  · have he0 : x.e ≠ 0 := fun h => hF (hx.eq_F0 h)
    have hen' : x.e < n := by
      by_contra h'; exact htop ⟨by omega, hfc⟩
    obtain ⟨k₀, hk₀, hck⟩ := hfc x.e le_rfl
    have hup : Link col x (x.e + 1) (x.e + 1) :=
      link_of_cover (by omega) (by omega) le_rfl (Or.inr ⟨rfl, rfl⟩) fun c hcd => by
        obtain ⟨j, hj, hjc⟩ := hfc c (by omega)
        exact ⟨j, by omega, by omega, hjc⟩
    have hdoor : Link col x x.e k₀ :=
      link_of_cover (by omega) hen hk₀ (Or.inl rfl) fun c hcd => by
        obtain ⟨j, hj, hjc⟩ := hfc c (by omega)
        exact ⟨j, hj, fun h' => by subst h'; omega, hjc⟩
    exact ⟨_, _, _, _, hdoor, hup, isign_door_up hc hx hdoor hup⟩
  · rcases hl.kind with ⟨rfl, hd1, hk⟩ | ⟨rfl, rfl⟩
    · have hck := hc.le_e hx hk
      have hlt : col (vert x k) < x.e := by
        refine lt_of_le_of_ne hck fun heq => hfc fun c hcd => ?_
        rcases eq_or_lt_of_le hcd with rfl | hlt
        · exact ⟨k, hk, heq⟩
        · obtain ⟨j, hj, -, -, hjc⟩ := hl.cover hlt
          exact ⟨j, hj, hjc⟩
      obtain ⟨j, hje, -, hjk, hjc⟩ := hl.cover hlt
      have hj : Link col x x.e j := by
        refine ⟨hl.1, hl.2.1, hje, Or.inl rfl, ?_⟩
        rw [lab_swap hk hje hen hjc.symm]
        exact hl.inj.comp (Equiv.swap _ _).injective
      exact ⟨_, _, _, _, hl, hj, isign_doors hc hx hl hj (Ne.symm hjk)⟩
    · exact absurd hl.fc hfc

end Degree

section Orientation

variable {N : ℕ} {x : Node n} {col : (Fin n → ℕ) → ℕ} {d k : ℕ}

/-- The neighbour across the link of incidence sign `s`, or `x` itself if there is none. -/
noncomputable def step (N : ℕ) (col : (Fin n → ℕ) → ℕ) (s : ℤˣ) (x : Node n) : Node n := by
  classical
  exact if h : ∃ l : ℕ × ℕ, Link col x l.1 l.2 ∧ isign col x l.1 l.2 = s then
    nbr N x h.choose.1 h.choose.2 else x

/-- Successor: across the link of sign `−1` (the upward link of `F₀` has sign `−1`). -/
noncomputable def succ (N : ℕ) (col : (Fin n → ℕ) → ℕ) : Node n → Node n := step N col (-1)

/-- Predecessor: across the link of sign `+1`. -/
noncomputable def pred (N : ℕ) (col : (Fin n → ℕ) → ℕ) : Node n → Node n := step N col 1

lemma step_of_link (hc : Colouring n N col) (hx : Valid N x) {s : ℤˣ} (hl : Link col x d k)
    (hs : isign col x d k = s) : step N col s x = nbr N x d k := by
  classical
  have hex : ∃ l : ℕ × ℕ, Link col x l.1 l.2 ∧ isign col x l.1 l.2 = s := ⟨(d, k), hl, hs⟩
  unfold step
  simp only [hex, ↓reduceDIte]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  obtain ⟨e1, e2⟩ := link_unique hc hx h1 hl (h2.trans hs.symm)
  rw [e1, e2]

lemma step_of_not {s : ℤˣ} (h : ¬ ∃ d k, Link col x d k ∧ isign col x d k = s) :
    step N col s x = x := by
  classical
  unfold step
  simp only [show ¬ ∃ l : ℕ × ℕ, Link col x l.1 l.2 ∧ isign col x l.1 l.2 = s from
    fun ⟨l, hl⟩ => h ⟨l.1, l.2, hl⟩, ↓reduceDIte]

lemma step_valid (hc : Colouring n N col) (hN : 0 < N) (hx : Valid N x) (s : ℤˣ) :
    Valid N (step N col s x) := by
  by_cases h : ∃ d k, Link col x d k ∧ isign col x d k = s
  · obtain ⟨d, k, hl, hs⟩ := h
    rw [step_of_link hc hx hl hs]
    exact (link_recip hc hN hx hl).1
  · rw [step_of_not h]; exact hx

/-- Crossing the link of sign `s` and then the link of sign `−s` returns. -/
theorem step_step (hc : Colouring n N col) (hN : 0 < N) (hx : Valid N x) {s : ℤˣ}
    (hl : Link col x d k) (hs : isign col x d k = s) :
    step N col (-s) (step N col s x) = x := by
  rw [step_of_link hc hx hl hs]
  obtain ⟨hv, d', k', hl', hb, hs'⟩ := link_recip hc hN hx hl
  rw [step_of_link hc hv hl' (by rw [hs', hs]), hb]

lemma succ_valid (hc : Colouring n N col) (hN : 0 < N) (hx : Valid N x) :
    Valid N (succ N col x) := step_valid hc hN hx _

lemma pred_valid (hc : Colouring n N col) (hN : 0 < N) (hx : Valid N x) :
    Valid N (pred N col x) := step_valid hc hN hx _

lemma pred_succ (hc : Colouring n N col) (hN : 0 < N) (hx : Valid N x) (hl : Link col x d k)
    (hs : isign col x d k = -1) : pred N col (succ N col x) = x := by
  have := step_step hc hN hx hl hs
  rwa [neg_neg] at this

lemma succ_pred (hc : Colouring n N col) (hN : 0 < N) (hx : Valid N x) (hl : Link col x d k)
    (hs : isign col x d k = 1) : succ N col (pred N col x) = x :=
  step_step hc hN hx hl hs

/-- **The endpoint guarantee.** A valid node other than `F₀` at which the successor and the
predecessor are not mutually inverse is a fully coloured simplex of dimension `n`. -/
theorem endpoint (hc : Colouring n N col) (hN : 0 < N) (hx : Valid N x) (hF : x ≠ F0 N)
    (h : pred N col (succ N col x) ≠ x ∨ succ N col (pred N col x) ≠ x) :
    x.e = n ∧ FC col x := by
  by_contra htop
  by_cases hl : ∃ d k, Link col x d k
  · obtain ⟨d, k, hl⟩ := hl
    obtain ⟨d₁, k₁, d₂, k₂, h₁, h₂, hs⟩ := both_signs hc hx hl hF htop
    rcases Int.units_eq_one_or (isign col x d₁ k₁) with hs₁ | hs₁ <;>
      rw [hs₁] at hs
    · exact h.elim (fun h' => h' (pred_succ hc hN hx h₂ hs))
        (fun h' => h' (succ_pred hc hN hx h₁ hs₁))
    · rw [neg_neg] at hs
      exact h.elim (fun h' => h' (pred_succ hc hN hx h₁ hs₁))
        (fun h' => h' (succ_pred hc hN hx h₂ hs))
  · have hn : ∀ s : ℤˣ, step N col s x = x := fun s =>
      step_of_not fun ⟨d, k, hl', _⟩ => hl ⟨d, k, hl'⟩
    exact h.elim (fun h' => h' (by rw [succ, pred, hn, hn]))
      (fun h' => h' (by rw [succ, pred, hn, hn]))

/-- The upward link of `F₀`. -/
lemma link_F0 (hc : Colouring n N col) (hn : 0 < n) : Link col (F0 N : Node n) 1 1 :=
  link_of_cover le_rfl hn le_rfl (Or.inr ⟨rfl, rfl⟩) fun c hc' =>
    ⟨0, Nat.zero_le _, by omega, by rw [hc.col_F0]; omega⟩

/-- The only links of `F₀` are `(1, 1)`. -/
lemma Link.of_F0 (hl : Link col (F0 N : Node n) d k) : d = 1 ∧ k = 1 := by
  rcases hl.kind with ⟨-, h, -⟩ | ⟨h1, h2⟩
  · exact absurd h (by simp [F0])
  · simp only [F0] at h1; omega

lemma isign_F0 (hc : Colouring n N col) : isign col (F0 N : Node n) 1 1 = -1 := by
  have hid : lab col (F0 N : Node n) 1 1 = id := by
    funext j
    apply Fin.ext
    simp only [lab, labN, id]
    have := j.isLt
    split_ifs with h1 h2
    · omega
    · have hj : j.val = 0 := by omega
      rw [hj, hc.col_F0]; omega
    · omega
  rw [isign, hid, sgnF_id]
  simp [F0]

/-- `F₀` has no predecessor. -/
theorem pred_F0 (hc : Colouring n N col) : pred N col (F0 N : Node n) = F0 N := by
  refine step_of_not fun ⟨d, k, hl, hs⟩ => ?_
  obtain ⟨rfl, rfl⟩ := hl.of_F0
  rw [isign_F0 hc] at hs
  exact units_ne_neg_self 1 hs.symm

/-- For `n ≥ 1` the successor of `F₀` is its upward neighbour, of dimension `1`. -/
theorem succ_F0 (hc : Colouring n N col) (hn : 0 < n) :
    succ N col (F0 N : Node n) = bwd (F0 N) 1 ∧ (succ N col (F0 N : Node n)).e = 1 := by
  have h := step_of_link (N := N) hc valid_F0 (link_F0 hc hn) (isign_F0 hc)
  simp only [nbr, one_ne_zero, ↓reduceIte] at h
  refine ⟨h, ?_⟩
  rw [succ, h]
  simp [bwd, show 1 ≤ n by omega]

theorem succ_F0_ne (hc : Colouring n N col) (hn : 0 < n) :
    succ N col (F0 N : Node n) ≠ F0 N := fun h => by
  have := (succ_F0 (N := N) hc hn).2
  rw [h] at this
  simp [F0] at this

theorem pred_succ_F0 (hc : Colouring n N col) (hN : 0 < N) (hn : 0 < n) :
    pred N col (succ N col (F0 N : Node n)) = F0 N :=
  pred_succ hc hN valid_F0 (link_F0 hc hn) (isign_F0 hc)

/-- The case `n = 0`: the only valid node is `F₀`, which is then itself a fully coloured simplex
of dimension `n`. -/
theorem dim_zero (hc : Colouring n N col) (hn : n = 0) (hx : Valid N x) :
    x = F0 N ∧ x.e = n ∧ FC col x := by
  have he : x.e = 0 := by have := hx.e_le; omega
  have hx0 := hx.eq_F0 he
  subst hx0
  refine ⟨rfl, by simp [F0, hn], fun c hc' => ⟨0, le_rfl, ?_⟩⟩
  simp only [F0] at hc'
  rw [hc.col_F0]; omega

end Orientation

section Bridge

open WeakFP

variable {T : (Fin n → ℝ) → (Fin n → ℝ)} {N : ℕ}

/-- The colouring of the integer grid induced by `T`: the `WeakFP.colour` of `v / N`. -/
noncomputable def gridColour (T : (Fin n → ℝ) → (Fin n → ℝ)) (N : ℕ) : (Fin n → ℕ) → ℕ :=
  fun v => colour T fun i => (v i : ℝ) / N

/-- `gridColour` satisfies the three restrictions of an abstract colouring. -/
theorem gridColour_colouring (hTc : ∀ x ∈ cube (Fin n), T x ∈ cube (Fin n)) (hN : 0 < N) :
    Colouring n N (gridColour T N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hcube : ∀ v : Fin n → ℕ, (∀ i, v i ≤ N) → (fun i => (v i : ℝ) / N) ∈ cube (Fin n) :=
    fun v hv i => ⟨div_nonneg (Nat.cast_nonneg _) hN'.le,
      (div_le_one hN').mpr (by exact_mod_cast hv i)⟩
  refine ⟨fun v _ => colour_le, fun v _ i hi => colour_ne_zero_of_zero (i := i) ?_,
    fun v hv i hi => colour_ne_of_one (hTc _ (hcube v hv)) (i := i) ?_⟩
  · simp [hi]
  · simp only [hi]; exact div_self hN'.ne'

/-- The vertices of a node, scaled by `1/N`, are the Kuhn vertices `vtx`. -/
lemma vert_vtx (x : Node n) (k : ℕ) :
    (fun i => (vert x k i : ℝ) / N) = vtx N x.q x.π k := by
  funext i
  simp only [vert, vtx]
  push_cast
  rfl

/-- At dimension `n`, `FC` is `WeakFP.FullyColoured` of the base and permutation. -/
lemma fc_iff (x : Node n) (he : x.e = n) :
    FC (gridColour T N) x ↔ FullyColoured T N x.q x.π := by
  simp only [FC, FullyColoured, gridColour, vert_vtx, he]

/-- **`lem:weakfp`, the door graph.** For the colouring induced by `T`, every valid node other
than `F₀` at which successor and predecessor are not mutually inverse has a colour-zero vertex
of sup residual at most `η`, once `N ≥ (1 + L)/η`. -/
theorem endpoint_residual {L : ℝ} (hT : SupLip T L)
    (hTc : ∀ x ∈ cube (Fin n), T x ∈ cube (Fin n)) (hN : 0 < N) {x : Node n} (hx : Valid N x)
    (hF : x ≠ F0 N)
    (h : pred N (gridColour T N) (succ N (gridColour T N) x) ≠ x ∨
      succ N (gridColour T N) (pred N (gridColour T N) x) ≠ x)
    {η : ℝ} (hη : 0 < η) (hNη : (1 + L) / η ≤ N) :
    ∃ k ≤ n, colour T (vtx N x.q x.π k) = 0 ∧ SupLE (T (vtx N x.q x.π k) - vtx N x.q x.π k) η := by
  obtain ⟨he, hfc⟩ := endpoint (gridColour_colouring hTc hN) hN hx hF h
  exact weakfp_residual hT hTc (fun i => hx.q_lt i (by rw [he]; exact i.isLt)) ((fc_iff x he).mp hfc) hη hNη

end Bridge

end WeakEOL
end Lemmata.PolyhedralPPAD
