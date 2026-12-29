module

public import Lemmata.PolyhedralPPAD.Applications.CoupledMinMax.BoundedTransfer
public import Lemmata.PolyhedralPPAD.Basic.Polytope

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Coupled min–max: the explicit affine constraint function

Manuscript: proofs of Theorems `thm:minmax` and `thm:bounded` ("The constraint function is the
maximum of the affine row violations of `P` in both copies and of the band inequalities
`±(xᵢ−yᵢ)−a ≤ 0`, divided by four"; for `thm:bounded`, "divide the constants in the affine rows
(including the box bounds) by `q`"), and BCCF Equation (4): `g = maxⱼ hⱼ` with `hⱼ` affine in
`(x,y)`, range in `[−1,1]` on the cube, `K = {g ≤ 0}`.

For a list `R` of rows `⟨α, x⟩ ≤ β` describing `P`, `bandRows R a q` lists the affine functions
`(⟨α,x⟩ − β/q)/4`, `(⟨α,y⟩ − β/q)/4` and `(±(xᵢ − yᵢ) − a/q)/4`, and
`gOf L = max(−1, max_{h ∈ L} h)` (the constant row `−1` makes the maximum total and does not
change `{g ≤ 0}`). We prove `{gOf ≤ 0} = sband P a q` (`= band P a` for `q = 1`), the range
`[−1,1]` on the whole cube whenever every row satisfies `|⟨α,x⟩ − β/q| ≤ 4` there, and the
strict-point bound. The actual rows of both core classes are `matchRows H` (box rows and the
two inequalities of each vertex equation) and `fullRows A` (box rows and the two inequalities
`±(∑_S x − 1) ≤ ζ` of each set). The matching polytope has equality rows, so class (1) has no
strict point; class (2) has the supplied strict point `x₀` of slack `ζ/4`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.MinMax

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An affine row `⟨α, x⟩ ≤ β`. -/
structure ARow (ι : Type*) where
  α : ι → ℝ
  β : ℝ

/-- The polyhedron of a list of rows. -/
def polyOf (R : List (ARow ι)) : Set (ι → ℝ) := {x | ∀ r ∈ R, dot r.α x ≤ r.β}

/-- An affine function `⟨cx, x⟩ + ⟨cy, y⟩ + c` of `(x,y)`. -/
structure Aff (ι : Type*) where
  cx : ι → ℝ
  cy : ι → ℝ
  c : ℝ

def Aff.eval (h : Aff ι) (x y : ι → ℝ) : ℝ := dot h.cx x + dot h.cy y + h.c

/-- `g = max(−1, max_{h ∈ L} h(x,y))`. -/
def gOf (L : List (Aff ι)) (x y : ι → ℝ) : ℝ := L.foldr (fun h m => max (h.eval x y) m) (-1)

/-- Indicator vector of a set of coordinates. -/
def ind (s : Finset ι) : ι → ℝ := fun i => if i ∈ s then 1 else 0

/-- The constraint rows of `K' = {(x,y) : (qx, qy) ∈ band (polyOf R) a}`, divided by four. -/
noncomputable def bandRows (R : List (ARow ι)) (a q : ℝ) : List (Aff ι) :=
  R.map (fun r => ⟨(1 / 4 : ℝ) • r.α, 0, -(r.β / q) / 4⟩) ++
  R.map (fun r => ⟨0, (1 / 4 : ℝ) • r.α, -(r.β / q) / 4⟩) ++
  (univ : Finset ι).toList.flatMap (fun i =>
    [⟨(1 / 4 : ℝ) • Pi.single i 1, -((1 / 4 : ℝ) • Pi.single i 1), -(a / q) / 4⟩,
     ⟨-((1 / 4 : ℝ) • Pi.single i 1), (1 / 4 : ℝ) • Pi.single i 1, -(a / q) / 4⟩])

/-- The box rows `−xᵢ ≤ 0`, `xᵢ ≤ 1`. -/
noncomputable def boxRows : List (ARow ι) :=
  (univ : Finset ι).toList.flatMap (fun i => [⟨-Pi.single i 1, 0⟩, ⟨Pi.single i 1, 1⟩])

/-! ### Generic facts -/

lemma dot_ind (s : Finset ι) (x : ι → ℝ) : dot (ind s) x = ∑ i ∈ s, x i := by
  classical
  simp only [dot, ind, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma dot_single (i : ι) (x : ι → ℝ) : dot (Pi.single i 1) x = x i := by
  simp [dot, Pi.single_apply]

omit [DecidableEq ι] in
lemma dot_zero_left (x : ι → ℝ) : dot 0 x = 0 := by simp [dot]

omit [DecidableEq ι] in
lemma dot_neg_left (u x : ι → ℝ) : dot (-u) x = -dot u x := by simp [dot, sum_neg_distrib]

omit [DecidableEq ι] in
lemma gOf_le_zero_iff (L : List (Aff ι)) (x y : ι → ℝ) :
    gOf L x y ≤ 0 ↔ ∀ h ∈ L, h.eval x y ≤ 0 := by
  induction L with
  | nil => simp [gOf]
  | cons h t ih =>
    simp only [gOf, List.foldr_cons, List.mem_cons, forall_eq_or_imp, max_le_iff] at ih ⊢
    rw [ih]

omit [DecidableEq ι] in
lemma gOf_range (L : List (Aff ι)) (x y : ι → ℝ)
    (h : ∀ h ∈ L, -1 ≤ h.eval x y ∧ h.eval x y ≤ 1) : -1 ≤ gOf L x y ∧ gOf L x y ≤ 1 := by
  induction L with
  | nil => simp [gOf]
  | cons k t ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    obtain ⟨i1, i2⟩ := ih h.2
    simp only [gOf, List.foldr_cons] at i1 i2 ⊢
    exact ⟨le_max_of_le_right i1, max_le h.1.2 i2⟩

omit [DecidableEq ι] in
lemma gOf_le_of (L : List (Aff ι)) (x y : ι → ℝ) {m : ℝ} (hm : m ≤ 1)
    (h : ∀ h ∈ L, h.eval x y ≤ -m) : gOf L x y ≤ -m := by
  induction L with
  | nil => simp only [gOf, List.foldr_nil]; linarith
  | cons k t ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [gOf, List.foldr_cons] at ih ⊢
    exact max_le h.1 (ih h.2)

lemma mem_bandRows {R : List (ARow ι)} {a q : ℝ} {h : Aff ι} :
    h ∈ bandRows R a q ↔
      (∃ r ∈ R, h = ⟨(1 / 4 : ℝ) • r.α, 0, -(r.β / q) / 4⟩) ∨
      (∃ r ∈ R, h = ⟨0, (1 / 4 : ℝ) • r.α, -(r.β / q) / 4⟩) ∨
      (∃ i, h = ⟨(1 / 4 : ℝ) • Pi.single i 1, -((1 / 4 : ℝ) • Pi.single i 1), -(a / q) / 4⟩ ∨
        h = ⟨-((1 / 4 : ℝ) • Pi.single i 1), (1 / 4 : ℝ) • Pi.single i 1, -(a / q) / 4⟩) := by
  simp only [bandRows, List.mem_append, List.mem_map, List.mem_flatMap, Finset.mem_toList,
    Finset.mem_univ, true_and, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ((⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨i, hi⟩)
    · exact Or.inl ⟨r, hr, rfl⟩
    · exact Or.inr (Or.inl ⟨r, hr, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, hi⟩)
  · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨i, hi⟩)
    · exact Or.inl (Or.inl ⟨r, hr, rfl⟩)
    · exact Or.inl (Or.inr ⟨r, hr, rfl⟩)
    · exact Or.inr ⟨i, hi⟩

omit [DecidableEq ι] in
lemma eval_rowX (r : ARow ι) (q : ℝ) (x y : ι → ℝ) :
    (⟨(1 / 4 : ℝ) • r.α, 0, -(r.β / q) / 4⟩ : Aff ι).eval x y = (dot r.α x - r.β / q) / 4 := by
  simp only [Aff.eval, dot_smul_left, dot_zero_left]; ring

omit [DecidableEq ι] in
lemma eval_rowY (r : ARow ι) (q : ℝ) (x y : ι → ℝ) :
    (⟨0, (1 / 4 : ℝ) • r.α, -(r.β / q) / 4⟩ : Aff ι).eval x y = (dot r.α y - r.β / q) / 4 := by
  simp only [Aff.eval, dot_smul_left, dot_zero_left]; ring

lemma eval_band1 (i : ι) (a q : ℝ) (x y : ι → ℝ) :
    (⟨(1 / 4 : ℝ) • Pi.single i 1, -((1 / 4 : ℝ) • Pi.single i 1), -(a / q) / 4⟩ : Aff ι).eval x y
      = (x i - y i - a / q) / 4 := by
  simp only [Aff.eval, dot_neg_left, dot_smul_left, dot_single]; ring

lemma eval_band2 (i : ι) (a q : ℝ) (x y : ι → ℝ) :
    (⟨-((1 / 4 : ℝ) • Pi.single i 1), (1 / 4 : ℝ) • Pi.single i 1, -(a / q) / 4⟩ : Aff ι).eval x y
      = (y i - x i - a / q) / 4 := by
  simp only [Aff.eval, dot_neg_left, dot_smul_left, dot_single]; ring

/-- `{g ≤ 0}` is exactly the scaled band `K' = {(x,y) : (qx,qy) ∈ band (polyOf R) a}`. -/
theorem gOf_bandRows_iff {R : List (ARow ι)} {a q : ℝ} (hq : 0 < q) (x y : ι → ℝ) :
    gOf (bandRows R a q) x y ≤ 0 ↔ (x, y) ∈ sband (polyOf R) a q := by
  rw [gOf_le_zero_iff]
  have hr : ∀ (r : ARow ι) (z : ι → ℝ), (dot r.α z - r.β / q) / 4 ≤ 0 ↔ dot r.α (q • z) ≤ r.β := by
    intro r z
    rw [dot_smul_right, div_le_iff₀ (by norm_num : (0:ℝ) < 4), zero_mul, sub_nonpos,
      le_div_iff₀ hq, mul_comm]
  have hb : ∀ i, ((x i - y i - a / q) / 4 ≤ 0 ∧ (y i - x i - a / q) / 4 ≤ 0) ↔
      |(q • x - q • y) i| ≤ a := by
    intro i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, abs_le]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : x i - y i ≤ a / q := by linarith
      have h2' : y i - x i ≤ a / q := by linarith
      rw [le_div_iff₀ hq] at h1' h2'
      constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      have h1' : x i - y i ≤ a / q := by rw [le_div_iff₀ hq]; nlinarith
      have h2' : y i - x i ≤ a / q := by rw [le_div_iff₀ hq]; nlinarith
      constructor <;> linarith
  constructor
  · intro h
    refine ⟨fun r hrR => (hr r x).1 ?_, fun r hrR => (hr r y).1 ?_, fun i => (hb i).1 ⟨?_, ?_⟩⟩
    · rw [← eval_rowX r q x y]; exact h _ (mem_bandRows.2 (Or.inl ⟨r, hrR, rfl⟩))
    · rw [← eval_rowY r q x y]; exact h _ (mem_bandRows.2 (Or.inr (Or.inl ⟨r, hrR, rfl⟩)))
    · rw [← eval_band1 i a q x y]; exact h _ (mem_bandRows.2 (Or.inr (Or.inr ⟨i, Or.inl rfl⟩)))
    · rw [← eval_band2 i a q x y]; exact h _ (mem_bandRows.2 (Or.inr (Or.inr ⟨i, Or.inr rfl⟩)))
  · rintro ⟨hx, hy, hxy⟩ h hh
    rcases mem_bandRows.1 hh with ⟨r, hrR, rfl⟩ | ⟨r, hrR, rfl⟩ | ⟨i, rfl | rfl⟩
    · rw [eval_rowX]; exact (hr r x).2 (hx r hrR)
    · rw [eval_rowY]; exact (hr r y).2 (hy r hrR)
    · rw [eval_band1]; exact ((hb i).2 (hxy i)).1
    · rw [eval_band2]; exact ((hb i).2 (hxy i)).2

omit [Fintype ι] [DecidableEq ι] in
lemma sband_one (P : Set (ι → ℝ)) (a : ℝ) : sband P a 1 = band P a := by
  ext p; simp [sband]

/-- Range: if every row satisfies `|⟨α,x⟩ − β/q| ≤ 4` on the cube and `0 ≤ a/q ≤ 3`, then
`g` takes values in `[−1,1]` on the whole cube. -/
theorem gOf_bandRows_range {R : List (ARow ι)} {a q : ℝ} (ha : 0 ≤ a / q) (ha3 : a / q ≤ 3)
    (hR : ∀ r ∈ R, ∀ x ∈ cube ι, |dot r.α x - r.β / q| ≤ 4) {x y : ι → ℝ}
    (hx : x ∈ cube ι) (hy : y ∈ cube ι) :
    -1 ≤ gOf (bandRows R a q) x y ∧ gOf (bandRows R a q) x y ≤ 1 := by
  refine gOf_range _ _ _ fun h hh => ?_
  rcases mem_bandRows.1 hh with ⟨r, hrR, rfl⟩ | ⟨r, hrR, rfl⟩ | ⟨i, rfl | rfl⟩
  · rw [eval_rowX]; have := abs_le.1 (hR r hrR x hx); constructor <;> linarith
  · rw [eval_rowY]; have := abs_le.1 (hR r hrR y hy); constructor <;> linarith
  · rw [eval_band1]; have := hx i; have := hy i; constructor <;> linarith
  · rw [eval_band2]; have := hx i; have := hy i; constructor <;> linarith

/-- Strict point: if `x₀` has slack `s > 0` in every row of `R`, then `(x₀/q, x₀/q)` has
`g ≤ −min(s,a)/(4q) < 0`, for `q ≥ 1` and `0 < a ≤ 1`. -/
theorem gOf_bandRows_strict {R : List (ARow ι)} {a q s : ℝ} (hq : 1 ≤ q) (ha : 0 < a)
    (ha1 : a ≤ 1) (hs : 0 < s) {x0 : ι → ℝ} (hx0 : ∀ r ∈ R, dot r.α x0 ≤ r.β - s) :
    gOf (bandRows R a q) (q⁻¹ • x0) (q⁻¹ • x0) ≤ -(min s a / (4 * q)) ∧
      0 < min s a / (4 * q) := by
  have hq0 : 0 < q := by linarith
  have hm : min s a / (4 * q) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [min_le_right s a]
  refine ⟨gOf_le_of _ _ _ hm fun h hh => ?_, by positivity⟩
  have key : ∀ t : ℝ, t ≤ -min s a → t / (4 * q) ≤ -(min s a / (4 * q)) := by
    intro t ht
    rw [← neg_div]
    exact div_le_div_of_nonneg_right ht (by positivity)
  rcases mem_bandRows.1 hh with ⟨r, hrR, rfl⟩ | ⟨r, hrR, rfl⟩ | ⟨i, rfl | rfl⟩
  · rw [eval_rowX, dot_smul_right]
    have e : (q⁻¹ * dot r.α x0 - r.β / q) / 4 = (dot r.α x0 - r.β) / (4 * q) := by
      field_simp
    rw [e]; exact key _ (by linarith [hx0 r hrR, min_le_left s a])
  · rw [eval_rowY, dot_smul_right]
    have e : (q⁻¹ * dot r.α x0 - r.β / q) / 4 = (dot r.α x0 - r.β) / (4 * q) := by
      field_simp
    rw [e]; exact key _ (by linarith [hx0 r hrR, min_le_left s a])
  · rw [eval_band1]
    have e : ((q⁻¹ • x0) i - (q⁻¹ • x0) i - a / q) / 4 = -a / (4 * q) := by field_simp; ring
    rw [e]; exact key _ (by linarith [min_le_right s a])
  · rw [eval_band2]
    have e : ((q⁻¹ • x0) i - (q⁻¹ • x0) i - a / q) / 4 = -a / (4 * q) := by field_simp; ring
    rw [e]; exact key _ (by linarith [min_le_right s a])

/-! ### The actual rows of the two core classes -/

omit [DecidableEq ι] in
lemma polyOf_append (R R' : List (ARow ι)) :
    polyOf (R ++ R') = polyOf R ∩ polyOf R' := by
  ext x; simp only [polyOf, List.mem_append, Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · intro h; exact ⟨fun r hr => h r (Or.inl hr), fun r hr => h r (Or.inr hr)⟩
  · rintro ⟨h1, h2⟩ r (hr | hr); exacts [h1 r hr, h2 r hr]

lemma mem_boxRows {r : ARow ι} :
    r ∈ (boxRows : List (ARow ι)) ↔ ∃ i, r = ⟨-Pi.single i 1, 0⟩ ∨ r = ⟨Pi.single i 1, 1⟩ := by
  simp [boxRows]

lemma polyOf_boxRows : polyOf (boxRows : List (ARow ι)) = cube ι := by
  ext x
  simp only [polyOf, Set.mem_ofPred_eq, cube]
  constructor
  · intro h i
    have h1 := h _ (mem_boxRows.2 ⟨i, Or.inl rfl⟩)
    have h2 := h _ (mem_boxRows.2 ⟨i, Or.inr rfl⟩)
    simp only [dot_neg_left, dot_single] at h1 h2
    exact ⟨by linarith, h2⟩
  · intro h r hr
    obtain ⟨i, rfl | rfl⟩ := mem_boxRows.1 hr
    · simp only [dot_neg_left, dot_single]; linarith [(h i).1]
    · simp only [dot_single]; exact (h i).2

/-- Box rows have `|⟨α,x⟩ − β/q| ≤ 1` on the cube for `q ≥ 1`. -/
lemma boxRows_range {q : ℝ} (hq : 1 ≤ q) :
    ∀ r ∈ (boxRows : List (ARow ι)), ∀ x ∈ cube ι, |dot r.α x - r.β / q| ≤ 4 := by
  intro r hr x hx
  have h1 : 1 / q ≤ 1 := by rw [div_le_one (by linarith)]; exact hq
  have h0 : 0 ≤ 1 / q := by positivity
  obtain ⟨i, rfl | rfl⟩ := mem_boxRows.1 hr
  · simp only [dot_neg_left, dot_single, zero_div, sub_zero, abs_neg]
    rw [abs_of_nonneg (hx i).1]; linarith [(hx i).2]
  · simp only [dot_single]; rw [abs_le]; constructor <;> linarith [(hx i).1, (hx i).2]

omit [Fintype ι] [DecidableEq ι] in
lemma sum_le_three {s : Finset ι} (hs : s.card ≤ 3) {x : ι → ℝ} (hx : x ∈ cube ι) :
    0 ≤ ∑ i ∈ s, x i ∧ ∑ i ∈ s, x i ≤ 3 := by
  refine ⟨sum_nonneg fun i _ => (hx i).1, ?_⟩
  calc ∑ i ∈ s, x i ≤ ∑ _i ∈ s, (1 : ℝ) := sum_le_sum fun i _ => (hx i).2
    _ = s.card := by simp
    _ ≤ 3 := by exact_mod_cast hs

/-- An inequality pair `⟨±ind s, ·⟩` with `|s| ≤ 3` and constants `c ∈ [−1,3]` (scaled by `q`). -/
lemma pair_range {s : Finset ι} (hs : s.card ≤ 3) {q b b' : ℝ} (hb : 0 ≤ b / q ∧ b / q ≤ 3)
    (hb' : -1 ≤ b' / q ∧ b' / q ≤ 1) {x : ι → ℝ} (hx : x ∈ cube ι) :
    |dot (ind s) x - b / q| ≤ 4 ∧ |dot (-ind s) x - b' / q| ≤ 4 := by
  obtain ⟨h0, h3⟩ := sum_le_three hs hx
  rw [dot_neg_left, dot_ind]
  constructor <;> rw [abs_le] <;> constructor <;> linarith [hb.1, hb.2, hb'.1, hb'.2]

/-- The rows of a class (2) polytope: box rows and `±(∑_S x − 1) ≤ ζ` for each set `S`. -/
noncomputable def fullRows (A : FullInstance) : List (ARow (Fin A.n)) :=
  boxRows ++ A.sets.flatMap (fun S => [⟨ind S, 1 + (A.ζ : ℝ)⟩, ⟨-ind S, (A.ζ : ℝ) - 1⟩])

lemma mem_fullRows_sets {A : FullInstance} {r : ARow (Fin A.n)} :
    r ∈ A.sets.flatMap (fun S => [(⟨ind S, 1 + (A.ζ : ℝ)⟩ : ARow (Fin A.n)), ⟨-ind S, (A.ζ : ℝ) - 1⟩])
      ↔ ∃ S ∈ A.sets, r = ⟨ind S, 1 + (A.ζ : ℝ)⟩ ∨ r = ⟨-ind S, (A.ζ : ℝ) - 1⟩ := by
  simp

theorem polyOf_fullRows (A : FullInstance) : polyOf (fullRows A) = A.polytope := by
  rw [fullRows, polyOf_append, polyOf_boxRows]
  ext x
  simp only [Set.mem_inter_iff, FullInstance.polytope, Set.mem_ofPred_eq, polyOf]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h S hS
    have h1 := h _ (mem_fullRows_sets.2 ⟨S, hS, Or.inl rfl⟩)
    have h2 := h _ (mem_fullRows_sets.2 ⟨S, hS, Or.inr rfl⟩)
    simp only [dot_neg_left, dot_ind] at h1 h2
    rw [abs_le]; constructor <;> linarith
  · intro h r hr
    obtain ⟨S, hS, rfl | rfl⟩ := mem_fullRows_sets.1 hr
    · simp only [dot_ind]; linarith [(abs_le.1 (h S hS)).2]
    · simp only [dot_neg_left, dot_ind]; linarith [(abs_le.1 (h S hS)).1]

/-- Class (2) rows: `|⟨α,x⟩ − β/q| ≤ 4` on the cube, for `q ≥ 1` and `ζ ≤ 2`. -/
theorem fullRows_range (A : FullInstance) (hζ : (A.ζ : ℝ) ≤ 2) {q : ℝ} (hq : 1 ≤ q) :
    ∀ r ∈ fullRows A, ∀ x ∈ cube (Fin A.n), |dot r.α x - r.β / q| ≤ 4 := by
  intro r hr x hx
  rcases List.mem_append.1 hr with hr | hr
  · exact boxRows_range hq r hr x hx
  obtain ⟨S, hS, rfl | rfl⟩ := mem_fullRows_sets.1 hr
  · have hz : (0 : ℝ) < A.ζ := by exact_mod_cast A.ζ_pos
    have hq0 : 0 < q := by linarith
    refine (pair_range (A.card_le S hS) ⟨by positivity, ?_⟩ (b' := 0) ⟨by simp, by simp⟩ hx).1
    rw [div_le_iff₀ hq0]; linarith
  · have hz : (0 : ℝ) < A.ζ := by exact_mod_cast A.ζ_pos
    have hq0 : 0 < q := by linarith
    refine (pair_range (A.card_le S hS) (b := 0) ⟨by simp, by simp⟩ ⟨?_, ?_⟩ hx).2
    · rw [le_div_iff₀ hq0]; linarith
    · rw [div_le_iff₀ hq0]; linarith

/-- Class (2) strict point: the supplied `x₀` has slack `ζ/4` in every row. -/
theorem fullRows_strict (A : FullInstance) :
    ∀ r ∈ fullRows A, dot r.α (fun i => (A.x0 i : ℝ)) ≤ r.β - (A.ζ : ℝ) / 4 := by
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨i, rfl | rfl⟩ := mem_boxRows.1 hr
    · simp only [dot_neg_left, dot_single]
      have := (A.strict_box i).1; have : (A.ζ : ℝ) / 4 ≤ A.x0 i := by exact_mod_cast this
      linarith
    · simp only [dot_single]
      have := (A.strict_box i).2; exact_mod_cast this
  · obtain ⟨S, hS, rfl | rfl⟩ := mem_fullRows_sets.1 hr
    · have h := A.strict_rows S hS
      have h' : |∑ i ∈ S, (A.x0 i : ℝ) - 1| ≤ (A.ζ : ℝ) - A.ζ / 4 := by exact_mod_cast h
      simp only [dot_ind]; linarith [(abs_le.1 h').2]
    · have h := A.strict_rows S hS
      have h' : |∑ i ∈ S, (A.x0 i : ℝ) - 1| ≤ (A.ζ : ℝ) - A.ζ / 4 := by exact_mod_cast h
      simp only [dot_neg_left, dot_ind]; linarith [(abs_le.1 h').1]

/-- The edges at a vertex. -/
def incE (H : Hypergraph3) (v : Fin H.nv) : Finset (Fin H.ne) := univ.filter fun e => v ∈ H.edge e

/-- The rows of a class (1) polytope: box rows and the two inequalities of each vertex
equation `∑_{e ∋ v} x_e = 1`. -/
noncomputable def matchRows (H : Hypergraph3) : List (ARow (Fin H.ne)) :=
  boxRows ++ (univ : Finset (Fin H.nv)).toList.flatMap
    (fun v => [⟨ind (incE H v), 1⟩, ⟨-ind (incE H v), -1⟩])

lemma mem_matchRows_vert {H : Hypergraph3} {r : ARow (Fin H.ne)} :
    r ∈ (univ : Finset (Fin H.nv)).toList.flatMap
      (fun v => [(⟨ind (incE H v), 1⟩ : ARow (Fin H.ne)), ⟨-ind (incE H v), -1⟩])
      ↔ ∃ v, r = ⟨ind (incE H v), 1⟩ ∨ r = ⟨-ind (incE H v), -1⟩ := by
  simp

theorem polyOf_matchRows (H : Hypergraph3) : polyOf (matchRows H) = H.matchingPolytope := by
  rw [matchRows, polyOf_append, polyOf_boxRows]
  ext x
  simp only [Set.mem_inter_iff, Hypergraph3.matchingPolytope, Set.mem_ofPred_eq, polyOf]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h v
    have h1 := h _ (mem_matchRows_vert.2 ⟨v, Or.inl rfl⟩)
    have h2 := h _ (mem_matchRows_vert.2 ⟨v, Or.inr rfl⟩)
    simp only [dot_neg_left, dot_ind, incE] at h1 h2
    linarith
  · intro h r hr
    obtain ⟨v, rfl | rfl⟩ := mem_matchRows_vert.1 hr
    · simp only [dot_ind, incE]; exact (h v).le
    · simp only [dot_neg_left, dot_ind, incE]; linarith [h v]

/-- Class (1) rows: `|⟨α,x⟩ − β/q| ≤ 4` on the cube, for `q ≥ 1` and degrees `≤ 3`. -/
theorem matchRows_range (H : Hypergraph3) (hdeg : ∀ v, H.deg v ≤ 3) {q : ℝ} (hq : 1 ≤ q) :
    ∀ r ∈ matchRows H, ∀ x ∈ cube (Fin H.ne), |dot r.α x - r.β / q| ≤ 4 := by
  intro r hr x hx
  rcases List.mem_append.1 hr with hr | hr
  · exact boxRows_range hq r hr x hx
  have hq0 : 0 < q := by linarith
  have h1 : 1 / q ≤ 1 := by rw [div_le_one hq0]; exact hq
  obtain ⟨v, rfl | rfl⟩ := mem_matchRows_vert.1 hr
  · exact (pair_range (hdeg v) ⟨by positivity, by linarith⟩ (b' := 0) ⟨by simp, by simp⟩ hx).1
  · refine (pair_range (hdeg v) (b := 0) ⟨by simp, by simp⟩ ⟨?_, ?_⟩ hx).2
    · rw [neg_div]; linarith
    · rw [neg_div]; linarith [(by positivity : (0:ℝ) ≤ 1 / q)]

lemma matchingInstance_deg_le (A : MatchingInstance) (v : Fin A.H.nv) : A.H.deg v ≤ 3 := by
  rcases A.degrees.1 v with h | h <;> omega

end Lemmata.PolyhedralPPAD.MinMax
