module

public import Lemmata.SparseEquilibria.RatProj

public import Lemmata.PolyhedralPPAD.Complexity.Exact.RatBits
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Height bounds for the slice and tensor projectors

Select independent generators of a span. The coefficients of each projected
coordinate vector solve the nonsingular Gram system, so Cramer's rule controls
their binary height. Apply this twice, first to the homogeneous equality rows
and then to the images of projected coordinate vectors under `homP`.
-/

open Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD Lemmata.PolyhedralPPAD.Exact
namespace Lemmata.SparseEquilibria.Exchange

/-- Budget for Gram entries and right sides. -/
def gramBits (n b : ℕ) : ℕ := n * (b + b + 1) + b

/-- Budget for a single entry of the orthogonal projection onto a span. -/
def projBits (n b : ℕ) : ℕ :=
  n * (detBits n (gramBits n b) + detBits n (gramBits n b) + b + 1)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {b n : ℕ}

/-- Cramer's rule on the Gram equations for the actual orthogonal projection. -/
theorem projP_indep_bits {v : κ → ι → ℝ} (hv : LinearIndependent ℝ v)
    (hb : ∀ i j, RatBits b (v i j)) (hn : Fintype.card ι ≤ n) (j l : ι) :
    RatBits (projBits n b) (projP (Submodule.span ℝ (Set.range v)) (Pi.single j 1) l) := by
  let K := Submodule.span ℝ (Set.range v)
  let x : ι → ℝ := Pi.single j 1
  let G : Matrix κ κ ℝ := Matrix.of fun k i => v i ⬝ᵥ v k
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (projP_mem K x)
  have hk : Fintype.card κ ≤ n := hv.fintype_card_le_finrank.trans ((Module.finrank_pi ℝ).le.trans hn)
  have hg : ∀ k i, RatBits (gramBits n b) (G k i) := by
    intro k i
    change RatBits _ (∑ a, v i a * v k a)
    exact (RatBits.univSum fun a => (hb i a).mul (hb k a)).mono
      ((Nat.mul_le_mul_right _ hn).trans (Nat.le_add_right _ _))
  have hr : ∀ k, RatBits (gramBits n b) (∑ i, c i • G k i) := by
    intro k
    have h := projP_orth x (K := K) (k := v k) (Submodule.subset_span (Set.mem_range_self k))
    rw [sub_dotProduct, ← hc, sum_dotProduct] at h
    simp only [x, single_dotProduct, one_mul, smul_dotProduct] at h
    change RatBits _ (∑ i, c i • (v i ⬝ᵥ v k))
    rw [← sub_eq_zero.mp h]
    exact (hb k j).mono (Nat.le_add_left _ _)
  have hu := RatBits.cramer hk hg (gram_dot_ne_zero hv) hr
  change RatBits _ (projP K x l)
  rw [← hc, Finset.sum_apply]
  exact (RatBits.univSum fun i => (hu i).mul (hb i l)).mono (Nat.mul_le_mul_right _ hk)

/-- The number of input generators does not enter the bound. -/
theorem projP_span_bits {s : Set (ι → ℝ)} (hs : ∀ v ∈ s, ∀ i, RatBits b (v i))
    (hn : Fintype.card ι ≤ n) (i j : ι) :
    RatBits (projBits n b) (projP (Submodule.span ℝ s) (Pi.single j 1) i) := by
  obtain ⟨t, ht, hspan, hli⟩ := exists_linearIndependent ℝ s
  let _ : Fintype t := @Fintype.ofFinite _ hli.finite
  have hp := projP_indep_bits hli (fun v i => hs _ (ht v.2) i) hn j i
  rwa [Subtype.range_coe, hspan] at hp

lemma projP_dotKer_bits {s : Finset (ι → ℝ)} (hs : ∀ v ∈ s, ∀ i, RatBits b (v i))
    (hn : Fintype.card ι ≤ n) (i j : ι) :
    RatBits (projBits n b + 1) (projP (dotKer s) (Pi.single j 1) i) := by
  let x : ι → ℝ := Pi.single j 1
  let K := Submodule.span ℝ (s : Set (ι → ℝ))
  have hy : x - projP K x ∈ dotKer s := fun f hf => by
    rw [dotProduct_comm]; exact projP_orth x (Submodule.subset_span (mem_coe.2 hf))
  have he := projP_eq_of hy (fun k hk => by
    rw [sub_sub_cancel]; exact dotKer_orth hk (projP_mem K x))
  change RatBits _ (projP (dotKer s) x i)
  rw [he, Pi.sub_apply]
  simpa only [zero_add] using (RatBits.single j i).sub
    (projP_span_bits (s := (s : Set _)) hs hn i j)

/-- Projected coordinate vectors span every subspace, without a rationality hypothesis. -/
lemma span_projP_cols (K : Submodule ℝ (ι → ℝ)) :
    Submodule.span ℝ (Set.range fun j => projP K (Pi.single j 1)) = K := by
  refine le_antisymm (Submodule.span_le.2 ?_) (fun x hx => ?_)
  · rintro _ ⟨j, rfl⟩; exact projP_mem _ _
  · rw [← (projP_eq_self_iff K x).2 hx, projP_expand]
    exact sum_mem fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))

/-- Height of the letter projector from the homogeneous rows and the action of `homP`. -/
theorem projP_slice_bits {V Λ : Type*} [Fintype V] [Fintype Λ] {rs : List (SRow V)}
    (P : LetterMap rs Λ) {z₀ : V → ℝ} (hz₀ : z₀ ∈ eqSet rs)
    {m d : ℕ} (hm : Fintype.card (Option V) ≤ m) (hn : Fintype.card Λ ≤ n)
    (hr : ∀ f ∈ homRows rs, ∀ i, RatBits b (f i))
    (hp : ∀ y, (∀ i, RatBits (projBits m b + 1) (y i)) → ∀ i, RatBits d (homP P y i))
    (i j : Λ) : RatBits (projBits n d) (projP P.sliceE (Pi.single j 1) i) := by
  rw [sliceE_eq_map P hz₀, ← span_projP_cols (dotKer (homRows rs)), Submodule.map_span]
  refine projP_span_bits ?_ hn i j
  rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
  exact hp _ (fun k => projP_dotKer_bits hr hm k l)

/-! ### Tensor products -/

variable {Λ : Type*} [Fintype Λ] {lam : ℕ}

lemma pureT_dot (v w : Fin lam → Λ → ℝ) :
    pureT v ⬝ᵥ pureT w = ∏ i, v i ⬝ᵥ w i := by
  simp only [dotProduct, pureT, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => v i a * w i a)).symm

/-- On each coordinate vector the tensor projector factors into letter projectors. -/
theorem projP_tensPow_col (E : Submodule ℝ (Λ → ℝ)) (t : Str Λ lam) :
    projP (tensPow E lam) (Pi.single t 1) =
      pureT (fun i => projP E (Pi.single (t i) 1)) := by
  let v := fun i => projP E (Pi.single (t i) 1)
  have hv : pureT v ∈ tensPow E lam := Submodule.subset_span ⟨v, fun _ => projP_mem E _, rfl⟩
  apply projP_eq_of hv
  intro k hk
  induction hk using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w, hw, rfl⟩ := hu
    rw [sub_dotProduct, single_dotProduct, one_mul, pureT_dot, sub_eq_zero]
    refine prod_congr rfl fun i _ => ?_
    have h := projP_orth (Pi.single (t i) 1) (hw i)
    rw [sub_dotProduct, single_dotProduct, one_mul, sub_eq_zero] at h
    exact h
  | zero => exact dotProduct_zero _
  | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
  | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]

lemma projΨ_eq_single_sub [DecidableEq ι] (K : Submodule ℝ (ι → ℝ)) (i j : ι) :
    projΨ K i j = Pi.single (M := fun _ : ι => ℝ) j 1 i - projP K (Pi.single j 1) i := by
  unfold projΨ
  congr 1
  · by_cases h : i = j <;> simp [h]
  · apply congrArg (fun v => projP K v i)
    funext k
    by_cases h : k = j <;> simp [h]

theorem projΨ_tensPow_bits {E : Submodule ℝ (Λ → ℝ)}
    (he : ∀ i j, RatBits b (projP E (Pi.single j 1) i)) (s t : Str Λ lam) :
    RatBits (lam * b + 1) (projΨ (tensPow E lam) s t) := by
  have hd := RatBits.single t s
  rw [projΨ_eq_single_sub, projP_tensPow_col]
  simpa only [card_univ, Fintype.card_fin, zero_add, pureT, Pi.single_apply] using
    hd.sub (RatBits.prod (s := univ) (fun i _ => he (s i) (t i)))

end Lemmata.SparseEquilibria.Exchange
