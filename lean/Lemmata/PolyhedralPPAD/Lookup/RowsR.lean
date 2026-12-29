module

public import Lemmata.PolyhedralPPAD.Lookup.Robust
public import Lemmata.PolyhedralPPAD.Assembly.EqnR

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Extraction from approximate lookup equations

Manuscript: proof of `lem:lookup` with the tolerance ("Each table changes by at most `2ω` in
`ℓ₁` … every marginal relation … holds within `ξ`") and its use in `thm:core`, part 2
("the representatives satisfy every scalar constraint of the lookups within `ω`, and every
bound exactly").

`toPt_OKr`: an assignment of the lookup variables with values in `[0,1]` whose equations hold
within `δ` gives a point of the lookup polytope with line tables whose constraints hold within
`ε = |B|·|F|·δ` (`B` the branches, `F` the field), in the sense of `Pt.OKr`; the output
variables (`outV`) are within `ε` of the outputs of the point (`outV_close`) and have
`|c̄| ≤ 1`.
-/

open Finset Function

namespace Lemmata.PolyhedralPPAD.Lookup

open Coding LG Asm

namespace Enc

variable {Γ : LocalGraph} {𝔈 : Enc Γ}

/-- The outputs carried by the output variables. -/
def outV (a : 𝔈.LkV → ℝ) : Field.LkOut 𝔈.m where
  cb i := 2 * a (vO (Sum.inl (0, i)) true) - 1
  cp i := 2 * a (vO (Sum.inl (1, i)) true) - 1
  cm i := 2 * a (vO (Sum.inl (2, i)) true) - 1
  fp := a (vO (Sum.inr true) true)
  fm := a (vO (Sum.inr false) true)

/-- The error factor `|B|·|F|`. -/
def Dlk (𝔈 : Enc Γ) : ℕ := Fintype.card (Branch Γ) * Fintype.card 𝔈.F

/-- The line tables of an assignment. -/
def toL (a : 𝔈.LkV → ℝ) : 𝔈.LTab := fun β ℓ f => a (vL β ℓ f)

lemma out_lin_raw (a : 𝔈.LkV → ℝ) (k : Fin 3) (i : Fin 𝔈.m) :
    ∑ β, ∑ x, a (vT β (𝔈.eK i).1 x) * 𝔈.χ (x + 𝔈.shift k β (𝔈.eK i).1) (𝔈.eK i).2 =
      2 * ∑ y ∈ 𝔈.outSet (Sum.inl (k, i)), a y -
        ∑ q : Branch Γ × 𝔈.F, a (vT q.1 (𝔈.eK i).1 q.2) := by
  set j := (𝔈.eK i).1
  set v := (𝔈.eK i).2
  rw [outSet]
  simp only [sum_map, eT2_apply]
  rw [← Fintype.sum_prod_type' (f := fun β x => a (vT β j x) * 𝔈.χ (x + 𝔈.shift k β j) v)]
  rw [sum_filter]
  have : ∀ q : Branch Γ × 𝔈.F, a (vT q.1 j q.2) * 𝔈.χ (q.2 + 𝔈.shift k q.1 j) v =
      2 * (if 𝔈.χ (q.2 + 𝔈.shift k q.1 j) v = 1 then a (vT q.1 j q.2) else 0) -
        a (vT q.1 j q.2) := fun q => by
    rcases 𝔈.sign (q.2 + 𝔈.shift k q.1 j) v with h | h
    · simp [h]; ring
    · rw [h, if_neg (by norm_num)]; ring
  simp only [this, sum_sub_distrib, ← mul_sum]
  rfl

section Approx

variable {a : 𝔈.LkV → ℝ} {δ : ℝ} (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) (hQ : 𝔈.eqs.HoldsW a δ)
  (hδ : 0 ≤ δ)
include hQ

lemma eqW (e : 𝔈.LkE) : |∑ x ∈ 𝔈.lhs e, a x - 𝔈.eqs.val a e| ≤ δ := hQ e

lemma pinW : |a vPin - 1| ≤ δ := by
  have := eqW hQ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))
  simpa [lhs, EqFam.val, eqs, rhs] using this

lemma exclW {β : Branch Γ} {i : Sites 𝔈.F 𝔈.κ} {x : 𝔈.F} (h : ¬ 𝔈.allowT β i x) :
    |a (vT β i x)| ≤ δ := by
  have := eqW hQ (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(β, i, x), h⟩))))
  have hne : (vT β i x : 𝔈.LkV) ≠ vPin := by simp [vT, vPin]
  simp only [lhs, eqs, EqFam.val, rhs] at this
  rw [sum_pair hne, add_sub_cancel_right] at this
  exact this

lemma PW {β : Branch Γ} {π : Fin (Γ.preds β.1).length} {pat : Fin 3 → Bool}
    (h : ((Γ.preds β.1).get π).ok pat = false) : |a (vP β π pat)| ≤ δ := by
  have := eqW hQ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
    (Sum.inl ⟨⟨β, π, pat⟩, h⟩))))))
  have hne : (vP β π pat : 𝔈.LkV) ≠ vPin := by simp [vP, vPin]
  simp only [lhs, eqs, EqFam.val, rhs] at this
  rw [sum_pair hne, add_sub_cancel_right] at this
  exact this

lemma TsumW (β : Branch Γ) (i : Sites 𝔈.F 𝔈.κ) : |∑ x, a (vT β i x) - a (vW β)| ≤ δ := by
  have := eqW hQ (Sum.inr (Sum.inl (β, i)))
  simpa [lhs, eqs, EqFam.val, rhs, eT_apply] using this

lemma WsumW : |∑ β, a (vW β) - 1| ≤ δ := by
  have := eqW hQ (Sum.inl ())
  simpa [lhs, eqs, EqFam.val, rhs, eW_apply] using this

lemma LmargW (β : Branch Γ) (ℓ : Line 𝔈.F 𝔈.κ) (t x : 𝔈.F) :
    |∑ f ∈ univ.filter (fun f : 𝔈.RSW => f.1 t = x), a (vL β ℓ f) - a (vT β (onLine ℓ t) x)| ≤
      δ := by
  have := eqW hQ (Sum.inr (Sum.inr (Sum.inl (β, ℓ, t, x))))
  simpa [lhs, eqs, EqFam.val, rhs, eL_apply] using this

lemma PmargW (β : Branch Γ) (π : Fin (Γ.preds β.1).length) (k : Fin 3) (b : Bool) :
    |(∑ pat, if pat k = b then a (vP β π pat) else 0) -
      a (vT β (𝔈.site (Sum.inr (((Γ.preds β.1).get π).p k))) (𝔈.bitF b))| ≤ δ := by
  have := eqW hQ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨β, π, k, b⟩)))))
  simp only [lhs, eqs, EqFam.val, rhs, sum_map, eP_apply] at this
  rw [← sum_filter]; exact this

lemma outW (o : 𝔈.OutK) : |a (vO o true) - ∑ x ∈ 𝔈.outSet o, a x| ≤ 2 * δ := by
  have h1 := eqW hQ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
    (Sum.inr (o, true))))))))
  have h2 := eqW hQ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
    (Sum.inr (o, false))))))))
  have hn : vO o false ∉ 𝔈.outSet o := by
    rcases o with ⟨k, i⟩ | _ | _ <;> simp [outSet, vO, eT2_apply, eW_apply, vT, vW]
  have hne : (vO o true : 𝔈.LkV) ≠ vO o false := by simp [vO]
  simp only [lhs, eqs, EqFam.val, rhs] at h1 h2
  rw [sum_insert hn] at h1
  rw [sum_pair hne] at h2
  rw [abs_le] at *; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

include ha hδ

omit ha in
/-- A prescribed table entry is within `|F|δ` of the branch weight, the others within `δ`
of zero. -/
lemma presW (β : Branch Γ) (i : Sites 𝔈.F 𝔈.κ) (x0 : 𝔈.F)
    (hex : ∀ x, x ≠ x0 → ¬ 𝔈.allowT β i x) (x : 𝔈.F) :
    |a (vT β i x) - if x = x0 then a (vW β) else 0| ≤ Fintype.card 𝔈.F * δ := by
  have hF : (1 : ℝ) ≤ Fintype.card 𝔈.F := by exact_mod_cast Fintype.card_pos
  split_ifs with h
  · subst h
    have hs := TsumW hQ β i
    rw [← add_sum_erase _ _ (mem_univ x)] at hs
    have hr : |∑ y ∈ univ.erase x, a (vT β i y)| ≤ (Fintype.card 𝔈.F - 1) * δ := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum fun y hy => exclW hQ (hex y (ne_of_mem_erase hy))).trans ?_
      rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul]
      rw [Nat.cast_sub Fintype.card_pos]; push_cast; exact le_rfl
    rw [abs_le] at *; constructor <;> nlinarith [hs.1, hs.2, hr.1, hr.2]
  · rw [sub_zero]; exact (exclW hQ (hex x h)).trans (by nlinarith)

/-- **Extraction with tolerance.** -/
theorem toPt_OKr : (toPt a).OKr (toL a) (𝔈.Dlk * δ) := by
  have hB : (1 : ℝ) ≤ Fintype.card (Branch Γ) := by exact_mod_cast Fintype.card_pos
  have hF : (1 : ℝ) ≤ Fintype.card 𝔈.F := by exact_mod_cast Fintype.card_pos
  have hD : (Dlk 𝔈 : ℝ) = Fintype.card (Branch Γ) * Fintype.card 𝔈.F := by
    unfold Dlk; push_cast; ring
  have hBF : (1 : ℝ) ≤ Fintype.card (Branch Γ) * Fintype.card 𝔈.F :=
    one_le_mul_of_one_le_of_one_le hB hF
  have hδB : δ ≤ 𝔈.Dlk * δ := by rw [hD]; nlinarith
  have hBδ : Fintype.card (Branch Γ) * δ ≤ 𝔈.Dlk * δ := by
    rw [hD]
    have : 0 ≤ Fintype.card (Branch Γ) * δ * (Fintype.card 𝔈.F - 1) :=
      mul_nonneg (mul_nonneg (by linarith) hδ) (by linarith)
    nlinarith
  have hsumB : ∀ g : Branch Γ → ℝ, (∀ β, g β ≤ Fintype.card 𝔈.F * δ) →
      ∑ β, g β ≤ 𝔈.Dlk * δ := fun g hg => by
    refine (sum_le_sum fun β _ => hg β).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, hD]; ring
  have hsite : ∀ b b', 𝔈.site b = 𝔈.site b' → b = b' := fun b b' h =>
    𝔈.info_inj (emb_inj' 𝔈.lam_inj 𝔈.κ h)
  refine ⟨fun β => (ha _).1, (WsumW hQ).trans hδB, fun β i x => (ha _).1,
    fun β i => (TsumW hQ β i).trans hδB, fun i => ?_, fun β ℓ f => (ha _).1, fun ℓ t => ?_,
    fun b => ?_, fun z hz x hx => ?_, fun j x => ?_, fun k x => ?_, fun k x => ?_,
    fun β π pat => (ha _).1, fun β π pat h => (le_abs_self _).trans ((PW hQ h).trans hδB),
    fun β π k b => (PmargW hQ β π k b).trans hδB⟩
  · exact (sum_le_sum fun β _ => TsumW hQ β i).trans (by
      rw [sum_const, card_univ, nsmul_eq_mul]; exact hBδ)
  · -- line marginals
    have e : ∀ x, imageProb (fun f => ∑ β, toL a β ℓ f) (fun f => f.1 t) x -
        (toPt a).agg (onLine ℓ t) x = ∑ β, (∑ f ∈ univ.filter (fun f : 𝔈.RSW => f.1 t = x),
          a (vL β ℓ f) - a (vT β (onLine ℓ t) x)) := fun x => by
      unfold imageProb Pt.agg toL toPt
      simp only
      rw [sum_sub_distrib]
      congr 1
      rw [← sum_filter, sum_comm]
    simp only [e]
    calc ∑ x, |∑ β, (∑ f ∈ univ.filter (fun f : 𝔈.RSW => f.1 t = x), a (vL β ℓ f) -
          a (vT β (onLine ℓ t) x))|
        ≤ ∑ x : 𝔈.F, ∑ _β : Branch Γ, δ :=
          sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun β _ => LmargW hQ β ℓ t x)
      _ = 𝔈.Dlk * δ := by simp only [sum_const, card_univ, nsmul_eq_mul, hD]; ring
  · -- information sites carry bits
    calc ∑ x, (if x = 0 ∨ x = 1 then 0 else (toPt a).agg (𝔈.site b) x)
        ≤ ∑ x : 𝔈.F, ∑ _β : Branch Γ, δ := sum_le_sum fun x _ => by
          split_ifs with h
          · positivity
          · refine sum_le_sum fun β _ => ?_
            refine (le_abs_self _).trans (exclW hQ fun hal => h ?_)
            exact (hal.1 b rfl).1
      _ = 𝔈.Dlk * δ := by simp only [sum_const, card_univ, nsmul_eq_mul, hD]; ring
  · -- padding
    calc (toPt a).agg (emb 𝔈.lam 𝔈.κ z) x ≤ ∑ _β : Branch Γ, δ :=
          sum_le_sum fun β _ => (le_abs_self _).trans (exclW hQ fun hal => hx (hal.2 z rfl hz))
      _ ≤ 𝔈.Dlk * δ := by rw [sum_const, card_univ, nsmul_eq_mul]; exact hBδ
  · exact hsumB _ fun β => presW hQ hδ β _ _
      (fun y hy h => hy ((h.1 (Sum.inl j) rfl).2.1 j rfl)) x
  · exact hsumB _ fun β => presW hQ hδ β _ _
      (fun y hy h => hy ((h.1 _ rfl).2.2.1 k rfl)) x
  · exact hsumB _ fun β => presW hQ hδ β _ _
      (fun y hy h => hy ((h.1 _ rfl).2.2.2 k rfl)) x

omit ha hQ hδ in
lemma Dlk_ge : (Fintype.card (Branch Γ) : ℝ) + 5 ≤ 𝔈.Dlk := by
  have hB : (1 : ℝ) ≤ Fintype.card (Branch Γ) := by exact_mod_cast Fintype.card_pos
  have hk : (1 : ℝ) ≤ 𝔈.κ := by exact_mod_cast 𝔈.hκ
  have hF : (8 : ℝ) ≤ Fintype.card 𝔈.F := by have := 𝔈.hq; nlinarith
  unfold Dlk; push_cast; nlinarith

omit ha hδ in
lemma totW (j : Sites 𝔈.F 𝔈.κ) :
    |∑ q : Branch Γ × 𝔈.F, a (vT q.1 j q.2) - 1| ≤ (Fintype.card (Branch Γ) + 1) * δ := by
  rw [Fintype.sum_prod_type]
  have e : ∑ β, ∑ x, a (vT β j x) - 1 =
      ∑ β, (∑ x, a (vT β j x) - a (vW β)) + (∑ β, a (vW β) - 1) := by
    rw [sum_sub_distrib]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h1 : |∑ β, (∑ x, a (vT β j x) - a (vW β))| ≤ Fintype.card (Branch Γ) * δ :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun β _ => TsumW hQ β j).trans
      (by rw [sum_const, card_univ, nsmul_eq_mul]))
  have h2 := WsumW hQ
  linarith

lemma cbW (k : Fin 3) (i : Fin 𝔈.m) {c : ℝ}
    (hk : ∑ β, ∑ x, a (vT β (𝔈.eK i).1 x) * 𝔈.χ (x + 𝔈.shift k β (𝔈.eK i).1) (𝔈.eK i).2 = c) :
    |(2 * a (vO (Sum.inl (k, i)) true) - 1) - c| ≤ 𝔈.Dlk * δ := by
  have hDl := Dlk_ge (𝔈 := 𝔈)
  rw [← hk, out_lin_raw]
  have h1 := outW hQ (Sum.inl (k, i))
  have h2 := totW hQ (𝔈.eK i).1
  rw [abs_le] at *; constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

lemma flagW (s : Bool) (f : Branch Γ → Bool)
    (hs : 𝔈.outSet (Sum.inr s) = (univ.filter fun β => f β = true).map eW) :
    |a (vO (Sum.inr s) true) - ∑ β, a (vW β) * (if f β then 1 else 0)| ≤ 𝔈.Dlk * δ := by
  have hDl := Dlk_ge (𝔈 := 𝔈)
  have h1 := outW hQ (Sum.inr s)
  rw [hs, sum_map, sum_filter] at h1
  have e : ∑ β, (if f β = true then a (eW β) else 0) = ∑ β, a (vW β) * (if f β then 1 else 0) :=
    sum_congr rfl fun β _ => by split_ifs <;> simp [eW_apply]
  rw [e] at h1
  have : (0 : ℝ) ≤ Fintype.card (Branch Γ) := Nat.cast_nonneg _
  exact h1.trans (by nlinarith)

/-- The output variables are within `ε` of the outputs of the extracted point. -/
theorem outV_close : OutClose (outV a) (toPt a).out (𝔈.Dlk * δ) := by
  refine ⟨fun i => cbW ha hQ hδ 0 i ?_, fun i => cbW ha hQ hδ 1 i ?_,
    fun i => cbW ha hQ hδ 2 i ?_, flagW ha hQ hδ true exS rfl, flagW ha hQ hδ false exP rfl⟩
  · simp [Pt.out, toPt, shift]
  · simp [Pt.out, toPt, shift]
  · simp [Pt.out, toPt, shift]

omit hQ ha hδ in
lemma outV_cb (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) (i : Fin 𝔈.m) : |(outV a).cb i| ≤ 1 := by
  simp only [outV]; rw [abs_le]; constructor <;> linarith [ha (vO (Sum.inl (0, i)) true)]

end Approx

/-- **`lem:lookup` with tolerance, at the level of the equations.** If the lookup equations
hold within `δ` at an assignment with values in `[0,1]` and `(200κ + 200)·|B|·|F|·δ ≤ σ ≤
1/1000`, then the output variables satisfy both guarantees with the decoder `dec`. -/
theorem lem_lookup_rows {a : 𝔈.LkV → ℝ} {δ σ : ℝ} (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1)
    (hQ : 𝔈.eqs.HoldsW a δ) (hδ : 0 ≤ δ) (hσ0 : 0 < σ) (hσ : σ ≤ 1 / 1000)
    (hsmall : (200 * 𝔈.κ + 200) * (𝔈.Dlk * δ) ≤ σ) {vs : Γ.Label} (H : Γ.Recip vs) :
    Field.LookupGuar (𝔈.toCode H) σ (outV a) (Field.dec (𝔈.toCode H) (outV a)) :=
  lem_lookup_robust (toPt_OKr ha hQ hδ) hσ0 hσ (by positivity) hsmall (outV_cb ha)
    (outV_close ha hQ hδ) H

end Enc

end Lemmata.PolyhedralPPAD.Lookup
