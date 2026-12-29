module

public import Lemmata.PolyhedralPPAD.Applications.CoupledMinMax.CircuitB

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Coupled min–max: the encoded constraint function `g` (max of affine functions)

Manuscript: `thm:minmax` (the constraint function "is the maximum of the affine row violations of
`P` in both copies and of the band inequalities `±(xᵢ−yᵢ)−a ≤ 0`, divided by four") and
`thm:bounded` (constants divided by `q`).

**Format.** A rational is `WQ = (Word, den)` with value `(bv w⁺ − bv w⁻) / bv den` (signed
binary numerator as a difference, binary denominator; no binary subtraction is needed). An
affine function of `(x, y)` is `AffE = (cx, cy, c)` with dense coefficient lists (missing
entries are `0`); the encoded constraint is `gE L = max(−1, max_{h ∈ L} h)`. A row of `P` is
`PRowE = (α, βₙ, β_d)`: integer coefficients and the bound `βₙ / β_d`.

* `bandE n R aN aD qb`: the rows of `bandRows` from encoded rows `R`, the band width
  `a = aN / aD` and the scale `q = bv qb`. **`gE_bandE`**: `gE (bandE …) = gOf (bandRows R' a q)`
  for the decoded rows `R'`.
* `rows1 c` (class (1), from `MICode`), `rows2 q` (class (2), from `BCode`):
  **`gE_rows1`**, **`gE_rows2`**: under `Agree1` / `BAgree` the encoded `g` equals
  `gOf (bandRows (matchRows H) a q)` / `gOf (bandRows (fullRows A) a q)` pointwise.
* **`poly_rows1E`**, **`poly_rows2E`**: the builders are `Poly`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.MinMax

open Complexity (bv QEnt qval mulB bv_mulB addB bv_addB)
open Superstring.BitCode Superstring.BitCode.Poly
open PDDec (Word val zw natW wneg val_neg val_zw val_natW)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Comparing maxima of affine functions -/

omit [DecidableEq ι] in
lemma gOf_le_iff (L : List (Aff ι)) (x y : ι → ℝ) (t : ℝ) :
    gOf L x y ≤ t ↔ -1 ≤ t ∧ ∀ h ∈ L, h.eval x y ≤ t := by
  induction L with
  | nil => simp [gOf]
  | cons h l ih =>
    simp only [gOf, List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp] at ih ⊢
    rw [ih]; tauto

omit [DecidableEq ι] in
/-- `gOf` only depends on the set of listed affine functions. -/
lemma gOf_congr {L L' : List (Aff ι)} (h1 : ∀ a ∈ L, a ∈ L') (h2 : ∀ a ∈ L', a ∈ L)
    (x y : ι → ℝ) : gOf L x y = gOf L' x y := by
  have key : ∀ {A B : List (Aff ι)}, (∀ a ∈ A, a ∈ B) → gOf A x y ≤ gOf B x y := by
    intro A B hAB
    obtain ⟨hm, hB⟩ := (gOf_le_iff B x y _).1 le_rfl
    exact (gOf_le_iff A x y _).2 ⟨hm, fun a ha => hB a (hAB a ha)⟩
  exact le_antisymm (key h1) (key h2)

lemma bandRows_congr {R R' : List (ARow ι)} (h1 : ∀ r ∈ R, r ∈ R') (h2 : ∀ r ∈ R', r ∈ R)
    (a q : ℝ) (x y : ι → ℝ) : gOf (bandRows R a q) x y = gOf (bandRows R' a q) x y := by
  have key : ∀ {A B : List (ARow ι)}, (∀ r ∈ A, r ∈ B) → ∀ h ∈ bandRows A a q, h ∈ bandRows B a q := by
    intro A B hAB h hh
    rcases mem_bandRows.1 hh with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | hb
    · exact mem_bandRows.2 (Or.inl ⟨r, hAB r hr, rfl⟩)
    · exact mem_bandRows.2 (Or.inr (Or.inl ⟨r, hAB r hr, rfl⟩))
    · exact mem_bandRows.2 (Or.inr (Or.inr hb))
  exact gOf_congr (key h1) (key h2) x y

/-! ### Encoded rationals, affine functions and rows -/

/-- A rational `(signed binary numerator, binary denominator)`. -/
abbrev WQ := Word × List Bool

/-- Its value. -/
noncomputable def wq (r : WQ) : ℝ := (val r.1 : ℝ) / bv r.2

/-- The rational `0`. -/
def wz : WQ := (zw, [true])

@[simp] lemma wq_wz : wq wz = 0 := by simp [wq, wz]

/-- An encoded affine function `(cx, cy, c)`. -/
abbrev AffE := List WQ × List WQ × WQ

/-- The coefficient at `i` (missing entries are `0`). -/
noncomputable def coef (l : List WQ) (i : ℕ) : ℝ := wq (l.getD i wz)

/-- The affine function an encoding denotes. -/
noncomputable def decA {n : ℕ} (h : AffE) : Aff (Fin n) :=
  ⟨fun i => coef h.1 i, fun i => coef h.2.1 i, wq h.2.2⟩

/-- **The encoded constraint function** `max(−1, max_{h ∈ L} h(x, y))`. -/
noncomputable def gE {n : ℕ} (L : List AffE) (x y : Fin n → ℝ) : ℝ :=
  L.foldr (fun h m => max ((decA h : Aff (Fin n)).eval x y) m) (-1)

lemma gE_eq {n : ℕ} (L : List AffE) (x y : Fin n → ℝ) : gE L x y = gOf (L.map decA) x y := by
  induction L with
  | nil => rfl
  | cons h l ih => simp only [gE, gOf, List.foldr_cons, List.map_cons] at ih ⊢; rw [ih]

/-- An encoded row `⟨α, x⟩ ≤ βₙ / β_d` with integer coefficients. -/
abbrev PRowE := List Word × Word × List Bool

/-- The row it denotes. -/
noncomputable def decP {n : ℕ} (r : PRowE) : ARow (Fin n) :=
  ⟨fun i => (val (r.1.getD i zw) : ℝ), (val r.2.1 : ℝ) / bv r.2.2⟩

/-! ### The band rows -/

/-- The binary number `4`. -/
def four : List Bool := [false, false, true]

@[simp] lemma bv_four : bv four = 4 := rfl

/-- `±eᵢ / 4` as a dense coefficient list of length `n`. -/
def unitQ (n i : ℕ) (neg : Bool) : List WQ :=
  (List.range n).map fun k => if k = i then (if neg then wneg (natW 1) else natW 1, four) else wz

/-- **The rows of `bandRows`**, encoded: both copies of each row of `R` (coefficients `/4`,
constant `−β/(4q)`) and the band rows `±(xᵢ − yᵢ)/4 − a/(4q)`. -/
def bandE (n : ℕ) (R : List PRowE) (aN : Word) (aD qb : List Bool) : List AffE :=
  R.map (fun r => (r.1.map (fun w => (w, four)), [], (wneg r.2.1, mulB four (mulB qb r.2.2)))) ++
  R.map (fun r => ([], r.1.map (fun w => (w, four)), (wneg r.2.1, mulB four (mulB qb r.2.2)))) ++
  ((List.range n).map fun i =>
    [(unitQ n i false, unitQ n i true, (wneg aN, mulB four (mulB qb aD))),
     (unitQ n i true, unitQ n i false, (wneg aN, mulB four (mulB qb aD)))]).flatten

lemma coef_map4 (l : List Word) (i : ℕ) : coef (l.map fun w => (w, four)) i = (val (l.getD i zw) : ℝ) / 4 := by
  unfold coef
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi]; simp [wq]
  · rw [List.getD_eq_default _ _ (by simpa using hi), List.getD_eq_default _ _ (by omega)]; simp

lemma coef_nil (i : ℕ) : coef [] i = 0 := by simp [coef]

lemma coef_unitQ {n : ℕ} (i : Fin n) (neg : Bool) (k : Fin n) :
    coef (unitQ n i neg) k = (if neg then -1 else 1) * ((1 / 4 : ℝ) * (Pi.single i (1 : ℝ) : Fin n → ℝ) k) := by
  unfold coef unitQ
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  by_cases hk : k = i
  · subst hk; cases neg <;> simp [wq, val_natW]; norm_num
  · have : (k : ℕ) ≠ i := fun h => hk (Fin.ext h)
    simp [this, hk]

lemma wq_band (qb r2 : List Bool) (b : Word) (hq : bv qb ≠ 0) (hd : bv r2 ≠ 0) :
    wq (wneg b, mulB four (mulB qb r2)) = -(((val b : ℝ) / bv r2) / bv qb) / 4 := by
  have hq' : (bv qb : ℝ) ≠ 0 := by exact_mod_cast hq
  have hd' : (bv r2 : ℝ) ≠ 0 := by exact_mod_cast hd
  simp only [wq, val_neg, bv_mulB, bv_four]; push_cast; field_simp

/-- **The encoded band rows denote `bandRows`** of the decoded rows (positive denominators). -/
theorem gE_bandE {n : ℕ} (R : List PRowE) (aN : Word) (aD qb : List Bool) (hq : bv qb ≠ 0)
    (ha : bv aD ≠ 0) (hR : ∀ r ∈ R, bv r.2.2 ≠ 0) (x y : Fin n → ℝ) :
    gE (bandE n R aN aD qb) x y =
      gOf (bandRows (R.map decP) ((val aN : ℝ) / bv aD) (bv qb)) x y := by
  rw [gE_eq]
  apply gOf_congr _ _ x y
  · intro h hh
    simp only [bandE, List.map_append, List.mem_append, List.mem_map, List.mem_flatten,
      List.mem_range] at hh
    rcases hh with (⟨_, ⟨r, hr, rfl⟩, rfl⟩ | ⟨_, ⟨r, hr, rfl⟩, rfl⟩) | ⟨_, ⟨l, ⟨i, hi, rfl⟩, hl⟩, rfl⟩
    · refine mem_bandRows.2 (Or.inl ⟨decP r, List.mem_map_of_mem hr, ?_⟩)
      simp only [decA, decP]
      congr 1
      · funext k; rw [coef_map4]; simp; ring
      · funext k; simp [coef_nil]
      · exact wq_band qb r.2.2 r.2.1 hq (hR r hr)
    · refine mem_bandRows.2 (Or.inr (Or.inl ⟨decP r, List.mem_map_of_mem hr, ?_⟩))
      simp only [decA, decP]
      congr 1
      · funext k; simp [coef_nil]
      · funext k; rw [coef_map4]; simp; ring
      · exact wq_band qb r.2.2 r.2.1 hq (hR r hr)
    · refine mem_bandRows.2 (Or.inr (Or.inr ⟨⟨i, hi⟩, ?_⟩))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · left; simp only [decA]
        congr 1
        · funext k; refine (coef_unitQ (n := n) ⟨i, hi⟩ _ k).trans ?_; simp
        · funext k; refine (coef_unitQ (n := n) ⟨i, hi⟩ _ k).trans ?_; simp
        · exact wq_band qb aD aN hq ha
      · right; simp only [decA]
        congr 1
        · funext k; refine (coef_unitQ (n := n) ⟨i, hi⟩ _ k).trans ?_; simp
        · funext k; refine (coef_unitQ (n := n) ⟨i, hi⟩ _ k).trans ?_; simp
        · exact wq_band qb aD aN hq ha
  · intro h hh
    simp only [bandE, List.map_append, List.mem_append, List.mem_map, List.mem_flatten,
      List.mem_range]
    rcases mem_bandRows.1 hh with ⟨r', hr', rfl⟩ | ⟨r', hr', rfl⟩ | ⟨i, rfl | rfl⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      refine Or.inl (Or.inl ⟨_, ⟨r, hr, rfl⟩, ?_⟩)
      simp only [decA, decP]
      congr 1
      · funext k; rw [coef_map4]; simp; ring
      · funext k; simp [coef_nil]
      · exact wq_band qb r.2.2 r.2.1 hq (hR r hr)
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      refine Or.inl (Or.inr ⟨_, ⟨r, hr, rfl⟩, ?_⟩)
      simp only [decA, decP]
      congr 1
      · funext k; simp [coef_nil]
      · funext k; rw [coef_map4]; simp; ring
      · exact wq_band qb r.2.2 r.2.1 hq (hR r hr)
    · refine Or.inr ⟨_, ⟨_, ⟨i.val, i.isLt, rfl⟩, List.mem_cons_self⟩, ?_⟩
      simp only [decA]
      congr 1
      · funext k; rw [coef_unitQ]; simp
      · funext k; rw [coef_unitQ]; simp
      · exact wq_band qb aD aN hq ha
    · refine Or.inr ⟨_, ⟨_, ⟨i.val, i.isLt, rfl⟩, List.mem_cons_of_mem _ List.mem_cons_self⟩, ?_⟩
      simp only [decA]
      congr 1
      · funext k; rw [coef_unitQ]; simp
      · funext k; rw [coef_unitQ]; simp
      · exact wq_band qb aD aN hq ha

/-! ### The rows of the two core classes -/

/-- `±1` at the positions satisfying `p`, as a dense integer list of length `n`. -/
def indW (n : ℕ) (p : ℕ → Bool) (neg : Bool) : List Word :=
  (List.range n).map fun k => if p k then (if neg then wneg (natW 1) else natW 1) else zw

lemma val_indW {n : ℕ} (p : ℕ → Bool) (neg : Bool) {k : ℕ} (hk : k < n) :
    (val ((indW n p neg).getD k zw) : ℝ) = if p k then (if neg then -1 else 1) else 0 := by
  unfold indW
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]
  by_cases h : p k <;> cases neg <;> simp [h]

/-- The box rows `−xᵢ ≤ 0`, `xᵢ ≤ 1`. -/
def boxE (n : ℕ) : List PRowE :=
  ((List.range n).map fun i =>
    [(indW n (fun k => decide (k = i)) true, zw, [true]),
     (indW n (fun k => decide (k = i)) false, natW 1, [true])]).flatten

/-- Class (1): box rows and `±∑_{e ∋ v} x_e ≤ ±1` for every vertex `v`. -/
def rows1 (c : OutE.MICode) : List PRowE :=
  boxE c.2.1 ++ ((List.range c.1).map fun v =>
    [(indW c.2.1 (fun e => decide (v ∈ c.2.2.1.getD e [])) false, natW 1, [true]),
     (indW c.2.1 (fun e => decide (v ∈ c.2.2.1.getD e [])) true, wneg (natW 1), [true])]).flatten

/-- Class (2): box rows and `∑_S x ≤ 1 + ζ`, `−∑_S x ≤ ζ − 1` for every set `S`
(`ζ = zₙ / z_d` binary, numerators `z_d + zₙ` and `zₙ − z_d` as words). -/
def rows2 (q : PDBin.BCode) : List PRowE :=
  boxE q.1 ++ (q.2.1.map fun L =>
    [(indW q.1 (fun k => decide (k ∈ L)) false, (addB q.2.2.1.2 q.2.2.1.1, []), q.2.2.1.2),
     (indW q.1 (fun k => decide (k ∈ L)) true, (q.2.2.1.1, q.2.2.1.2), q.2.2.1.2)]).flatten

lemma decP_box {n : ℕ} (i : Fin n) :
    (decP (indW n (fun k => decide (k = i.val)) true, zw, [true]) : ARow (Fin n)) =
      ⟨-Pi.single i 1, 0⟩ ∧
    (decP (indW n (fun k => decide (k = i.val)) false, natW 1, [true]) : ARow (Fin n)) =
      ⟨Pi.single i 1, 1⟩ := by
  constructor <;> simp only [decP] <;> congr 1 <;> try (funext k; rw [val_indW _ _ k.isLt])
  all_goals first
    | (by_cases hk : k = i
       · subst hk; simp
       · have : (k : ℕ) ≠ i := fun h => hk (Fin.ext h)
         simp [this, hk])
    | simp

lemma mem_boxE {n : ℕ} (r : ARow (Fin n)) :
    r ∈ (boxE n).map decP ↔ r ∈ (boxRows : List (ARow (Fin n))) := by
  simp only [boxE, boxRows, List.mem_map, List.mem_flatten, List.mem_range, List.mem_flatMap,
    Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r', ⟨l, ⟨i, hi, rfl⟩, hl⟩, rfl⟩
    refine ⟨⟨i, hi⟩, ?_⟩
    have hb := decP_box (n := n) ⟨i, hi⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
    rcases hl with rfl | rfl
    · exact Or.inl hb.1
    · exact Or.inr hb.2
  · rintro ⟨i, hr⟩
    have hb := decP_box (n := n) i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, ⟨_, ⟨i.val, i.isLt, rfl⟩, List.mem_cons_self⟩, hb.1⟩
    · exact ⟨_, ⟨_, ⟨i.val, i.isLt, rfl⟩, by simp⟩, hb.2⟩

/-- **Class (1) rows**: under `Agree1`, the decoded rows of `rows1 c` are those of `matchRows`. -/
theorem mem_rows1 {c : OutE.MICode} {A : MatchingInstance} (h : OutE.Agree1 c A) (r : ARow (Fin A.H.ne)) :
    r ∈ (rows1 c).map decP ↔ r ∈ matchRows A.H := by
  obtain ⟨nv, ne, edges, rest⟩ := c
  have hne : ne = A.H.ne := h.ne
  have hnv : nv = A.H.nv := h.nv
  subst hne hnv
  have hind : ∀ (v : Fin A.H.nv) (neg : Bool),
      (fun k : Fin A.H.ne => (val ((indW A.H.ne (fun e => decide (v.val ∈ edges.getD e [])) neg).getD k zw) : ℝ))
        = (if neg then -1 else 1) • ind (incE A.H v) := by
    intro v neg
    funext k
    rw [val_indW _ _ k.isLt]
    have hiff : (v.val ∈ edges.getD k.val []) ↔ k ∈ incE A.H v := by
      rw [← h.edge k v]; simp [incE]
    by_cases hk : k ∈ incE A.H v
    · rw [decide_eq_true (hiff.2 hk)]; cases neg <;> simp [hk, ind]
    · rw [decide_eq_false (mt hiff.1 hk)]; cases neg <;> simp [hk, ind]
  simp only [rows1, List.map_append, List.mem_append, matchRows]
  refine or_congr (mem_boxE r) ?_
  rw [mem_matchRows_vert]
  simp only [List.mem_map, List.mem_flatten, List.mem_range]
  constructor
  · rintro ⟨r', ⟨l, ⟨v, hv, rfl⟩, hl⟩, rfl⟩
    refine ⟨⟨v, hv⟩, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · left; simp only [decP]; congr 1
      · have := hind ⟨v, hv⟩ false; simpa using this
      · simp
    · right; simp only [decP]; congr 1
      · have := hind ⟨v, hv⟩ true; simpa using this
      · simp
  · rintro ⟨v, hr | hr⟩
    · refine ⟨_, ⟨_, ⟨v.val, v.isLt, rfl⟩, List.mem_cons_self⟩, ?_⟩
      rw [hr]; simp only [decP]; congr 1
      · have := hind v false; simpa using this
      · simp
    · refine ⟨_, ⟨_, ⟨v.val, v.isLt, rfl⟩, List.mem_cons_of_mem _ List.mem_cons_self⟩, ?_⟩
      rw [hr]; simp only [decP]; congr 1
      · have := hind v true; simpa using this
      · simp

lemma val_indW_set {n : ℕ} {L : List ℕ} {S : Finset (Fin n)}
    (hLS : L.toFinset = S.map Fin.valEmbedding) (neg : Bool) :
    (fun k : Fin n => (val ((indW n (fun k => decide (k ∈ L)) neg).getD k zw) : ℝ))
      = (if neg then -1 else 1) • ind S := by
  funext k
  rw [val_indW _ _ k.isLt]
  have hiff : k.val ∈ L ↔ k ∈ S := by
    rw [← List.mem_toFinset, hLS, Finset.mem_map]
    exact ⟨fun ⟨a, ha, he⟩ => (Fin.ext he : a = k) ▸ ha, fun hk => ⟨k, hk, rfl⟩⟩
  by_cases hk : k ∈ S
  · rw [decide_eq_true (hiff.2 hk)]; cases neg <;> simp [hk, ind]
  · rw [decide_eq_false (mt hiff.1 hk)]; cases neg <;> simp [hk, ind]

/-- **Class (2) rows**: under `BAgree`, the decoded rows of `rows2 q` are those of `fullRows`. -/
theorem mem_rows2 {q : PDBin.BCode} {A : FullInstance} (h : PDBin.BAgree q A) (r : ARow (Fin A.n)) :
    r ∈ (rows2 q).map decP ↔ r ∈ fullRows A := by
  obtain ⟨n, sets, ⟨zn, zd⟩, rest⟩ := q
  have hn : n = A.n := h.n
  subst hn
  have hsets : sets.map List.toFinset = A.sets.map (Finset.map Fin.valEmbedding) := h.sets
  have hd : 0 < bv zd := h.ζ_den
  have hz : (bv zn : ℝ) / bv zd = A.ζ := by
    have := congrArg (fun t : ℚ => (t : ℝ)) h.ζ
    simp only [PDBin.expand, PDBin.unpack, OutF.qv] at this; push_cast at this; exact this
  have hd' : (bv zd : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hb1 : (val (addB zd zn, ([] : List Bool)) : ℝ) / bv zd = 1 + A.ζ := by
    rw [← hz]; simp [PDDec.val, bv_addB]; field_simp
  have hb2 : (val (zn, zd) : ℝ) / bv zd = A.ζ - 1 := by
    rw [← hz]; simp [PDDec.val]; field_simp
  simp only [rows2, List.map_append, List.mem_append, fullRows]
  refine or_congr (mem_boxE r) ?_
  rw [mem_fullRows_sets]
  simp only [List.mem_map, List.mem_flatten]
  constructor
  · rintro ⟨r', ⟨l, ⟨L, hL, rfl⟩, hl⟩, rfl⟩
    obtain ⟨S, hS, hSL⟩ : ∃ S ∈ A.sets, S.map Fin.valEmbedding = L.toFinset := by
      have : L.toFinset ∈ sets.map List.toFinset := List.mem_map_of_mem hL
      rw [hsets, List.mem_map] at this; exact this
    refine ⟨S, hS, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · left; simp only [decP]; congr 1
      · have := val_indW_set hSL.symm false; simpa using this
    · right; simp only [decP]; congr 1
      · have := val_indW_set hSL.symm true; simpa using this
  · rintro ⟨S, hS, hr | hr⟩
    all_goals
      obtain ⟨L, hL, hLS⟩ : ∃ L ∈ sets, L.toFinset = S.map Fin.valEmbedding := by
        have : S.map Fin.valEmbedding ∈ A.sets.map (Finset.map Fin.valEmbedding) :=
          List.mem_map_of_mem hS
        rw [← hsets, List.mem_map] at this; exact this
    · refine ⟨_, ⟨_, ⟨L, hL, rfl⟩, List.mem_cons_self⟩, ?_⟩
      rw [hr]; simp only [decP]; congr 1
      · have := val_indW_set hLS false; simpa using this
    · refine ⟨_, ⟨_, ⟨L, hL, rfl⟩, List.mem_cons_of_mem _ List.mem_cons_self⟩, ?_⟩
      rw [hr]; simp only [decP]; congr 1
      · have := val_indW_set hLS true; simpa using this

lemma rows1_den (c : OutE.MICode) : ∀ r ∈ rows1 c, bv r.2.2 ≠ 0 := by
  intro r hr
  simp only [rows1, boxE, List.mem_append, List.mem_flatten, List.mem_map, List.mem_range] at hr
  rcases hr with ⟨l, ⟨i, _, rfl⟩, hl⟩ | ⟨l, ⟨v, _, rfl⟩, hl⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;> rcases hl with rfl | rfl <;> simp

lemma rows2_den {q : PDBin.BCode} (hd : 0 < bv q.2.2.1.2) : ∀ r ∈ rows2 q, bv r.2.2 ≠ 0 := by
  intro r hr
  simp only [rows2, boxE, List.mem_append, List.mem_flatten, List.mem_map, List.mem_range] at hr
  rcases hr with ⟨l, ⟨i, _, rfl⟩, hl⟩ | ⟨l, ⟨L, _, rfl⟩, hl⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;> rcases hl with rfl | rfl <;>
    simp [hd.ne']

/-- **The encoded constraint of a class (1) instance** is `gOf (bandRows (matchRows H) a q)`. -/
theorem gE_rows1 {c : OutE.MICode} {A : MatchingInstance} (h : OutE.Agree1 c A) (aN : Word)
    (aD qb : List Bool) (hq : bv qb ≠ 0) (ha : bv aD ≠ 0) (x y : Fin A.H.ne → ℝ) :
    gE (bandE c.2.1 (rows1 c) aN aD qb) x y =
      gOf (bandRows (matchRows A.H) ((val aN : ℝ) / bv aD) (bv qb)) x y := by
  rw [h.ne, gE_bandE _ _ _ _ hq ha (rows1_den c)]
  exact bandRows_congr (fun r hr => (mem_rows1 h r).1 hr) (fun r hr => (mem_rows1 h r).2 hr) _ _ x y

/-- **The encoded constraint of a class (2) instance** is `gOf (bandRows (fullRows A) a q)`. -/
theorem gE_rows2 {q : PDBin.BCode} {A : FullInstance} (h : PDBin.BAgree q A) (aN : Word)
    (aD qb : List Bool) (hq : bv qb ≠ 0) (ha : bv aD ≠ 0) (x y : Fin A.n → ℝ) :
    gE (bandE q.1 (rows2 q) aN aD qb) x y =
      gOf (bandRows (fullRows A) ((val aN : ℝ) / bv aD) (bv qb)) x y := by
  have hn : q.1 = A.n := h.n
  rw [hn, gE_bandE _ _ _ _ hq ha (rows2_den h.ζ_den)]
  exact bandRows_congr (fun r hr => (mem_rows2 h r).1 hr) (fun r hr => (mem_rows2 h r).2 hr) _ _ x y

/-! ### The builders are polynomial time -/

section PolyR

variable {α : Type} [Coded α]

@[fun_prop] theorem poly_unitQFn {n i : α → ℕ} {b : α → Bool} (hn : Poly n) (hi : Poly i)
    (hb : Poly b) : Poly (fun a => unitQ (n a) (i a) (b a)) := by
  unfold unitQ; fun_prop

@[fun_prop] theorem poly_indWFn {n : α → ℕ} {p : α × ℕ → Bool} {b : α → Bool} (hn : Poly n)
    (hp : Poly p) (hb : Poly b) : Poly (fun a => indW (n a) (fun k => p (a, k)) (b a)) := by
  unfold indW; fun_prop

theorem poly_bandE : Poly (fun p : ℕ × List PRowE × Word × List Bool × List Bool =>
    bandE p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold bandE; fun_prop

theorem poly_boxE : Poly boxE := by
  have h1 := poly_indWFn (n := fun c : ℕ × ℕ => c.1) (p := fun q => decide (q.2 = q.1.2))
    (b := fun _ => true) fst (eqFn snd (snd.comp fst)) (Superstring.BitCode.Poly.const _)
  have h2 := poly_indWFn (n := fun c : ℕ × ℕ => c.1) (p := fun q => decide (q.2 = q.1.2))
    (b := fun _ => false) fst (eqFn snd (snd.comp fst)) (Superstring.BitCode.Poly.const _)
  have : Poly (fun c : ℕ × ℕ => [(indW c.1 (fun k => decide (k = c.2)) true, zw, [true]),
      (indW c.1 (fun k => decide (k = c.2)) false, natW 1, [true])]) := by fun_prop
  unfold boxE
  exact Superstring.BitCode.Poly.flatten.comp (mapFn this Superstring.BitCode.Poly.range)

theorem poly_rows1 : Poly rows1 := by
  have hp : Poly (fun q : (OutE.MICode × ℕ) × ℕ => decide (q.1.2 ∈ q.1.1.2.2.1.getD q.2 [])) :=
    memFn (snd.comp fst) (Circ.getDFnL [] (fst.comp (snd.comp (snd.comp (fst.comp fst)))) snd)
  have h1 := poly_indWFn (n := fun c : OutE.MICode × ℕ => c.1.2.1) (b := fun _ => false)
    (fst.comp (snd.comp fst)) hp (Superstring.BitCode.Poly.const _)
  have h2 := poly_indWFn (n := fun c : OutE.MICode × ℕ => c.1.2.1) (b := fun _ => true)
    (fst.comp (snd.comp fst)) hp (Superstring.BitCode.Poly.const _)
  have : Poly (fun c : OutE.MICode × ℕ =>
      [(indW c.1.2.1 (fun e => decide (c.2 ∈ c.1.2.2.1.getD e [])) false, natW 1, [true]),
       (indW c.1.2.1 (fun e => decide (c.2 ∈ c.1.2.2.1.getD e [])) true, wneg (natW 1), [true])]) := by
    fun_prop
  have hb := poly_boxE
  unfold rows1
  exact Superstring.BitCode.Poly.append.comp ((hb.comp (fst.comp snd)).pair
    (Superstring.BitCode.Poly.flatten.comp (mapFn this (Superstring.BitCode.Poly.range.comp fst))))

theorem poly_rows2 : Poly rows2 := by
  have hp : Poly (fun q : (PDBin.BCode × List ℕ) × ℕ => decide (q.2 ∈ q.1.2)) :=
    memFn snd (snd.comp fst)
  have h1 := poly_indWFn (n := fun c : PDBin.BCode × List ℕ => c.1.1) (b := fun _ => false)
    (fst.comp fst) hp (Superstring.BitCode.Poly.const _)
  have h2 := poly_indWFn (n := fun c : PDBin.BCode × List ℕ => c.1.1) (b := fun _ => true)
    (fst.comp fst) hp (Superstring.BitCode.Poly.const _)
  have : Poly (fun c : PDBin.BCode × List ℕ =>
      [(indW c.1.1 (fun k => decide (k ∈ c.2)) false, (addB c.1.2.2.1.2 c.1.2.2.1.1, ([] : List Bool)),
          c.1.2.2.1.2),
       (indW c.1.1 (fun k => decide (k ∈ c.2)) true, (c.1.2.2.1.1, c.1.2.2.1.2), c.1.2.2.1.2)]) := by
    fun_prop
  have hb := poly_boxE
  unfold rows2
  exact Superstring.BitCode.Poly.append.comp ((hb.comp fst).pair
    (Superstring.BitCode.Poly.flatten.comp (mapFn this (fst.comp snd))))

end PolyR

end Lemmata.PolyhedralPPAD.MinMax
