module

public import Lemmata.SpanningTreeXcLowerBound.Cap.ObservedGrounds

@[expose] public section
namespace Lemmata.SpanningTreeXcLowerBound.Cap
open Lemmata.SpanningTreeXcLowerBound
open scoped Classical
noncomputable section

/-- One unknown G bit is summed, not conditioned to be independent of X. -/
theorem sum_g_atom {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1/16) (x : Bool) :
    ∑ g : Bool, obsMass p g x = 1/2 := by
  obtain ⟨_,_,h⟩ := theta_spec hp h1
  cases x <;> norm_num [Fintype.sum_bool,obsMass,overlap,mixed] <;> nlinarith [congrArg (· * theta p) h]

theorem sum_g_avoid {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1/16) :
    (∑ g : Bool, obsMass p g true * (if g then 1-q p else 1)) = (1/2)*(1-2*p) := by
  have h := sum_g_atom hp h1 true
  have hn := (overlap_pos hp h1).ne'
  have HQ : overlap p * q p = p := by unfold q; field_simp
  simp [obsMass] at h ⊢; nlinarith

/-- Exact averaging over all small grounds at fixed X. `E` excludes the forced
spine, so no artificial penalties occur at the middle vertex. -/
theorem average_forbidden {n : ℕ} {p : ℝ} (hp : 0 < p) (hb : p ≤ 1/16) (s : Spine n)
    (x : Fin n → Bool) (hx : ∀ i ∈ tags s, x i = true) (E : Finset (Fin n))
    (he : ∀ i ∈ E, x i = true) (het : Disjoint E (tags s)) :
    (∑ g : Fin n → Bool, viewMass p s (fun i => (g i,x i)) * ∏ i ∈ E, (if g i then 1-q p else 1)) =
      (1/2 : ℝ)^(n-3) * (1-2*p)^E.card := by
  classical
  let w (i : Fin n) (b : Bool) : ℝ :=
    (if i ∈ tags s then (if b = (pinned s i).1 then 1 else 0) else obsMass p b (x i)) *
    (if i ∈ E ∧ b = true then 1-q p else 1)
  have row (g : Fin n → Bool) : viewMass p s (fun i => (g i,x i)) * ∏ i ∈ E, (if g i then 1-q p else 1) = ∏ i, w i (g i) := by
    simp only [w,Finset.prod_mul_distrib]
    congr 1
    · by_cases hf : fits s (fun i => (g i,x i))
      · rw [viewMass_eq p s _ hf, ← Fintype.prod_ite_mem]
        apply Finset.prod_congr rfl; intro i _; by_cases h : i ∈ tags s
        · have e : g i = (pinned s i).1 := congrArg Prod.fst (hf i h); simp [h,e]
        · simp [h]
      · rw [viewMass_invalid p s _ hf]; symm
        have bad : ∃ i ∈ tags s, g i ≠ (pinned s i).1 := by
          by_contra! h; apply hf; intro i hi; exact Prod.ext (h i hi) (hx i hi)
        obtain ⟨i,hi,h⟩ := bad; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi,h])
    · rw [← Fintype.prod_ite_mem]; apply Finset.prod_congr rfl; intro i _; by_cases h : i ∈ E <;> simp [h]
  have col (i : Fin n) : (∑ b, w i b) = (if i ∈ (tags s)ᶜ then (1/2:ℝ) else 1) * (if i ∈ E then 1-2*p else 1) := by
    by_cases h : i ∈ tags s
    · have h' : i ∉ E := fun he' => Finset.disjoint_left.mp het he' h
      simp [w,h,h']
    · by_cases h' : i ∈ E
      · simpa [w,h,h',he i h'] using sum_g_avoid hp hb
      · simpa [w,h,h'] using sum_g_atom hp hb (x i)
  have card : (tags s)ᶜ.card = n-3 := by simp [Finset.card_compl,tags,s.ab,s.at',s.bt]; omega
  simp_rw [row]; rw [← Fintype.prod_sum]; simp_rw [col]; simp only [Finset.prod_mul_distrib,
    Fintype.prod_ite_mem,Finset.prod_const,card]

end
end Lemmata.SpanningTreeXcLowerBound.Cap
