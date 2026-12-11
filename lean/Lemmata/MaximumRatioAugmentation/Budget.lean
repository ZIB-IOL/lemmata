module

public import Lemmata.MaximumRatioAugmentation.Blocks

@[expose] public section

namespace Lemmata.MaximumRatioAugmentation
open Finset Arithmetic

private lemma prefix_budget {m q n : ℕ} (hm:12≤m) (hq:0<q) (hb:q≤30*m^2-1) (hd:prefixDim m q≤n) :
    BudgetRun n n (H m*q) := by
  have ed : dim m q≤n := (dimension hq).le.trans hd
  let k := n-dim m q
  have sz : dim m q+k=n := Nat.add_sub_of_le ed
  have cap (j : Fin (dim m q)) : |cost m q j|≤(2:ℤ)^n := by
    refine Fin.addCases (fun _ => by simp [cost]) (fun j => ?_) j
    refine Fin.addCases (fun _ => by simp [cost]) (fun i => ?_) j
    have hi := i.isLt; unfold dim at ed; have le : i.val≤n := by omega
    simpa [cost,abs_pow] using (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) le)
  have cap' (j : Fin (dim m q+k)) : |padCost k (cost m q) j|≤(2:ℤ)^n :=
    Fin.addCases (fun i => by simpa [padCost] using cap i) (fun _ => by simp [padCost]) j
  let g := ((concrete_geometry hm hb).pad k).full hm
  have p : BudgetRun (dim m q+k) n (H m*q) :=
    ⟨_,padCost k (cost m q),_,_,cap',Walk.of_run _ _ g.1 (fun i hi => real_step_int_iff.mpr (g.2.1 i hi)) (fun z hz => by simpa only [value_int,Int.cast_le] using g.2.2 z hz)⟩
  rwa [sz] at p

/-- The budget is an exponent, i.e. every integer coefficient has absolute
value at most 2^κ. A positive-length witness necessarily has nonzero cost. -/
theorem budget_lower {n κ : ℕ} (hn:1≤n) (hk:κ≤n) :
    ∃ T, BudgetRun n κ T ∧ (n:ℝ)*Real.sqrt κ < 86*T := by
  have np : (0:ℝ)<n := by exact_mod_cast hn
  by_cases small : κ<18
  · have hs : Real.sqrt κ < 86 := (Real.sqrt_lt' (by norm_num)).mpr (by exact_mod_cast (show κ<86^2 by omega))
    exact ⟨n,unit_blocks n κ,by linarith [mul_lt_mul_of_pos_left hs np]⟩
  by_cases mid : κ<2^14
  · obtain ⟨T,p,ct⟩ := linear_blocks (n:=n) (by omega)
    have hs : Real.sqrt κ < 128 := (Real.sqrt_lt' (by norm_num)).mpr (by exact_mod_cast (show κ<128^2 by omega))
    have h : (3:ℝ)*n≤2*T := by exact_mod_cast ct
    exact ⟨T,p.mono (by omega),by linarith [mul_lt_mul_of_pos_left hs np]⟩
  obtain ⟨m,q,hm,hq,hb,hd,_,long,_⟩ := large_parameters (n:=κ) (by omega)
  let B := H m*q; let f := n/κ; let r := n%κ
  have spec : r+κ*f=n := Nat.mod_add_div n κ
  have kp : 0<κ := by omega
  have rr : r<κ := Nat.mod_lt _ kp
  have fp : 1≤f := (Nat.one_le_div_iff kp).mpr hk
  have used : κ≤κ*f := by simpa using Nat.mul_le_mul_left κ fp
  have cover : n≤2*(κ*f) := by omega
  have p : BudgetRun n κ (r+B*f) := spec ▸ ((unit_blocks r κ).add ((prefix_budget hm hq hb hd).repeat f))
  have ff : (0:ℝ)<f := by exact_mod_cast fp
  have main : (κ:ℝ)*Real.sqrt κ < 10*B := long
  have hcov : (n:ℝ)≤2*((κ:ℝ)*f) := by exact_mod_cast cover
  have bound := mul_le_mul_of_nonneg_right hcov (Real.sqrt_nonneg (κ:ℝ))
  have strict := mul_lt_mul_of_pos_right main ff
  refine ⟨r+B*f,p,?_⟩; push_cast; nlinarith only [bound,strict,show 0≤(r:ℝ) by positivity,show 0≤(B:ℝ)*f by positivity]

lemma Walk.nonzero_of_pos {n} {S : Finset (Vertex n)} {c : Fin n → ℤ} {a z T} (p:Walk S (fun j => (c j:ℝ)) a z T) (ht:0<T) : c≠0 := by
  rintro rfl; cases p with
  | stop => omega
  | move _ step _ => simpa [value] using step.2.1
/-- Manuscript endpoint: actual nonzero integral cost, complete ordinary run,
strict count, and an entrywise binary budget on that very objective. -/
theorem coefficient_budget_run {n κ : ℕ} (hn:1≤n) (hk:κ≤n) :
    ∃ (S : Finset (Vertex n)) (c : Fin n → ℤ) (x : ℕ → Vertex n) (T : ℕ), c≠0 ∧
      (∀ j, |c j|≤(2:ℤ)^κ) ∧ Arithmetic.FullRun S c x T ∧ (n:ℝ)*Real.sqrt κ/86<T := by
  obtain ⟨T,⟨S,c,a,z,cap,p⟩,ct⟩ := budget_lower hn hk
  obtain ⟨x,_,_,hm,hs,ho⟩ := p.to_run
  have nn : 0≤(n:ℝ)*Real.sqrt κ := by positivity
  have pos : 0<T := by exact_mod_cast (show (0:ℝ)<T by linarith)
  exact ⟨S,c,x,T,p.nonzero_of_pos pos,cap,⟨hm,fun i hi => real_step_int_iff.mp (hs i hi),fun w hw => by simpa only [value_int,Int.cast_le] using ho w hw⟩,(div_lt_iff₀ (by norm_num)).mpr (by linarith)⟩
end Lemmata.MaximumRatioAugmentation
