module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Events

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound.Sharp
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem packed_enlarge {W : Finset V} {es : List (V × V)} (hm : Packed W es)
    {Z : Finset V} (hW : W ⊆ Z) : Packed Z es := by
  induction hm generalizing Z with
  | nil W => exact Packed.nil Z
  | @add W es a b hab ha hb hm ih =>
    have hsub : W ⊆ (Z.erase a).erase b := by
      intro v hv
      exact Finset.mem_erase.mpr ⟨(fun he => hb (he ▸ hv)),
        Finset.mem_erase.mpr ⟨(fun he => ha (he ▸ hv)), hW (by simp [hv])⟩⟩
    have haZ : a ∈ Z := hW (by simp)
    have hbZ : b ∈ Z := hW (by simp)
    have hZ : insert a (insert b ((Z.erase a).erase b)) = Z := by
      ext v
      simp only [Finset.mem_insert, Finset.mem_erase]
      grind
    rw [← hZ]
    exact Packed.add a b hab (by simp) (by simp) (ih hsub)

/-- Independent sampling respects a packed directed matching with exponentially
small probability. The ambient ground may contain unused vertices. -/
theorem packed_respect_prob (W : Finset V) (es : List (V × V)) (hm : Packed W es)
    {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1/2) :
    prob q (Respects es) ≤ Real.exp (-(q/2)*es.length) := by
  let x : ℝ := q / (1-q)
  have hb : 0 < 1-q := by linarith
  have hx : 0 ≤ x := div_nonneg hq.le hb.le
  have hnorm : (1-q)*(1+x) = 1 := by
    dsimp [x]
    field_simp
    ring
  have hpair : 1+x+x^2 = (1+x)^2 * (1-q*(1-q)) := by
    dsimp [x]
    field_simp
    ring
  have pc := packed_polynomial (packed_enlarge hm (Finset.subset_univ W)) x
  simp only [Finset.powerset_univ, Finset.card_univ] at pc
  rw [hpair, mul_pow] at pc
  have hpoly : (∑ S : Finset V, term x es S) =
      (1+x)^(Fintype.card V) * (1-q*(1-q))^es.length := by
    apply mul_right_cancel₀ (show ((1+x)^2)^es.length ≠ 0 by positivity)
    linear_combination pc
  have hweight (S : Finset V) : Cap.bias q S = (1-q)^(Fintype.card V) * x^S.card := by
    dsimp [Cap.bias, x]
    rw [div_pow, ← Nat.sub_add_cancel (Finset.card_le_univ S), pow_add]
    field_simp
    congr 1
    omega
  have hexact : prob q (Respects es) = (1-q*(1-q))^es.length := by
    calc
      prob q (Respects es) = (1-q)^(Fintype.card V) * ∑ S : Finset V, term x es S := by
        rw [Finset.mul_sum]
        unfold prob term
        apply Finset.sum_congr rfl
        intro S _
        split_ifs <;> simp [hweight]
      _ = (1-q*(1-q))^es.length := by
        rw [hpoly, ← mul_assoc, ← mul_pow, hnorm, one_pow, one_mul]
  rw [hexact, show -(q/2)*(es.length:ℝ) = (es.length:ℝ)*(-(q/2)) by ring,
    Real.exp_nat_mul]
  apply pow_le_pow_left₀
  · nlinarith [sq_nonneg q]
  · have he := Real.add_one_le_exp (-(q/2))
    nlinarith

end
end Lemmata.SpanningTreeXcLowerBound.Sharp
