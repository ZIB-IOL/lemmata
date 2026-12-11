module

public import Lemmata.MaximumRatioAugmentation.MixedLP
public import Lemmata.MaximumRatioAugmentation.IntegralCount
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! Sections 2.2 and 4: a mixed LP for one prescribed run, not all comparisons
on the cube. Here we may even retain its competitors on the original S. -/
namespace Lemmata.MaximumRatioAugmentation

noncomputable def value {n : ℕ} (c : Fin n → ℝ) (x : Vertex n) := ∑ j, c j * (bit (x j) : ℝ)

def RealStep {n : ℕ} (S : Finset (Vertex n)) (c : Fin n → ℝ) (x y : Vertex n) : Prop :=
  y ∈ S ∧ value c x < value c y ∧ ∀ z ∈ S,
    (value c z-value c x)*(hamming x y : ℝ) ≤ (value c y-value c x)*(hamming x z : ℝ)

def direction {n : ℕ} (x y : Vertex n) (j : Fin n) : ℤ := bit (y j)-bit (x j)
def comparison {n : ℕ} (x y z : Vertex n) : Fin n → ℤ :=
  (hamming x z : ℤ) • direction x y - (hamming x y : ℤ) • direction x z

lemma form_direction {n} (x y : Vertex n) (c : Fin n → ℝ) :
    form (direction x y) c = value c y - value c x := by
  simp [form_apply,direction,value,mul_comm,sub_mul,mul_sub,Finset.sum_sub_distrib]
lemma form_comparison {n} (x y z : Vertex n) (c : Fin n → ℝ) :
    form (comparison x y z) c = (hamming x z : ℝ)*(value c y-value c x) -
      (hamming x y : ℝ)*(value c z-value c x) := by
  rw [← form_direction, ← form_direction]
  simp [form_apply,comparison,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

@[simp] lemma value_int {n} (d : Fin n → ℤ) (x : Vertex n) :
    value (fun j => (d j : ℝ)) x = (objective d x : ℝ) := by simp [value,objective]

noncomputable def cap (n : ℕ) : ℝ := Real.sqrt n * ((n:ℝ)*Real.sqrt n)^(n-1)

/-- The selected positive moves remain possible with an integral objective.
No claim that other tie decisions follow the same path. -/
theorem compress_run {n : ℕ} (hn : 1 ≤ n) (S : Finset (Vertex n)) (c : Fin n → ℝ)
    (x : ℕ → Vertex n) (T : ℕ) (hs : ∀ i < T, RealStep S c (x i) (x (i+1))) :
    ∃ d : Fin n → ℤ, (∀ j, |(d j : ℝ)| ≤ cap n) ∧
      ∀ i < T, RatioMax S d (x i) (x (i+1)) := by
  classical
  let gainAt (i : Fin T) := value c (x (i.val+1))-value c (x i)
  have hp (i : Fin T) : 0 < gainAt i := sub_pos.mpr (hs i i.isLt).2.1
  let a := 1 + ∑ i : Fin T, (gainAt i)⁻¹
  have ha : 0 ≤ a := by have := Finset.sum_nonneg (s := Finset.univ) (fun (i : Fin T) _ => (inv_pos.mpr (hp i)).le); dsimp [a]; linarith
  let I := Fin T ⊕ (Fin T × ↥S)
  let w : I → Fin n → ℤ := Sum.elim (fun i => direction (x i) (x (i.val+1)))
    (fun p => comparison (x p.1) (x (p.1.val+1)) p.2.val)
  let b : I → ℤ := Sum.elim (fun _ => 1) (fun _ => 0)
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hw (i : I) (j : Fin n) : |(w i j : ℝ)| ≤ n := by
    cases i with
    | inl t =>
      change |((bit _-bit _ : ℤ):ℝ)| ≤ _
      cases hx : x t.val j <;> cases hy : x (t.val+1) j <;> simp [hx,hy,bit] <;> linarith
    | inr p =>
      exact_mod_cast comparison_entry_bound (x (p.1.val+1) j) (p.2.val j) (x p.1 j)
        (hamming (x p.1) (x (p.1.val+1))) (hamming (x p.1) p.2.val) n
        (by positivity) (by positivity) (by exact_mod_cast hamming_le_dimension _ _)
        (by exact_mod_cast hamming_le_dimension _ _)
  have hfeas (i : I) : (b i : ℝ) ≤ form (w i) (a • c) := by
    rw [map_smul, smul_eq_mul]
    cases i with
    | inl t =>
      simp only [w,b,Sum.elim_inl,Int.cast_one]
      rw [form_direction]
      have hi := Finset.single_le_sum (f := fun i : Fin T => (gainAt i)⁻¹)
        (fun i _ => (inv_pos.mpr (hp i)).le) (Finset.mem_univ t)
      have hi' : (gainAt t)⁻¹ ≤ a := by dsimp [a]; linarith
      calc 1 = (gainAt t)⁻¹ * gainAt t := (inv_mul_cancel₀ (hp t).ne').symm
           _ ≤ _ := mul_le_mul_of_nonneg_right hi' (hp t).le
    | inr p =>
      simp only [w,b,Sum.elim_inr,Int.cast_zero]
      rw [form_comparison]
      apply mul_nonneg ha
      have := (hs p.1 p.1.isLt).2.2 p.2.val p.2.property
      linarith
  obtain ⟨d,hd,hr⟩ := mixedLP_integer hnr w b (a • c) hw (by intro i; cases i <;> norm_num [b]) hfeas
  refine ⟨d,hd,?_⟩
  intro i hi
  let t : Fin T := ⟨i,hi⟩
  have hg := hr (.inl t)
  simp only [w,b,t,Sum.elim_inl,Int.cast_one] at hg
  rw [form_direction,value_int,value_int] at hg
  refine ⟨(hs i hi).1, ?_, ?_⟩
  · change 0 < objective d (x (i+1))-objective d (x i)
    exact_mod_cast (show (0:ℝ) < (objective d (x (i+1)):ℝ)-objective d (x i) by linarith)
  · intro z hz
    have h := hr (.inr (t,⟨z,hz⟩))
    simp only [w,b,t,Sum.elim_inr,Int.cast_zero] at h
    rw [form_comparison,value_int,value_int,value_int] at h
    dsimp [gain]
    exact_mod_cast (show ((objective d z : ℝ)-objective d (x i))*(hamming (x i) (x (i+1)) : ℝ) ≤
      ((objective d (x (i+1)):ℝ)-objective d (x i))*(hamming (x i) z : ℝ) by linarith)

lemma log_cap {n : ℕ} (hn : 1 ≤ n) : Real.log (cap n) = (3*(n:ℝ)-2)/2*Real.log n := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hs := Real.sqrt_pos.mpr hp
  rw [cap, Real.log_mul hs.ne' (pow_pos (mul_pos hp hs) _).ne', Real.log_pow,
    Real.log_mul hp.ne' hs.ne', Real.log_sqrt hp.le, Nat.cast_sub hn]
  push_cast; ring

/-- The literal exponent appearing in `lem:compression`. -/
theorem cap_eq_rpow {n : ℕ} (hn:1≤n) : cap n = (n:ℝ)^((3*(n:ℝ)-2)/2) := by
  have p : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have pc : 0<cap n := by unfold cap; positivity
  rw [Real.rpow_def_of_pos p,←Real.exp_log pc,log_cap hn,mul_comm]

lemma run_cardinality {n} {S : Finset (Vertex n)} {c : Fin n → ℝ} {x : ℕ → Vertex n} {T : ℕ}
    (hs : ∀ i < T, RealStep S c (x i) (x (i+1))) : T+1 ≤ 2^n := by
  let y (i : Fin (T+1)) := x i
  have hm : StrictMono (fun i : Fin (T+1) => value c (y i)) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact (hs i i.isLt).2.1
  have hi : Function.Injective y := by intro i j h; apply hm.injective; exact congrArg (value c) h
  simpa [Vertex] using Fintype.card_le_of_injective y hi

/-- Manuscript `thm:upper`, all real objectives, every tie, even nonterminal prefixes. -/
theorem upper_all_ties {n : ℕ} (hn : 2 ≤ n) (S : Finset (Vertex n)) (c : Fin n → ℝ)
    (x : ℕ → Vertex n) (T : ℕ) (hx : x 0 ∈ S) (hs : ∀ i < T, RealStep S c (x i) (x (i+1))) :
    (T:ℝ) ≤ 3*(n:ℝ)^2*Real.log n/2 := by
  by_cases small : n ≤ 3
  · have hh := run_cardinality hs
    interval_cases n <;> norm_num at hh ⊢
    · have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
      have ht : (T:ℝ) ≤ 3 := by exact_mod_cast (show T ≤ 3 by omega)
      norm_num at h; linarith
    · have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<3 by norm_num)
      have ht : (T:ℝ) ≤ 7 := by exact_mod_cast (show T ≤ 7 by omega)
      norm_num at h; linarith
  have hn1 : 1 ≤ n := by omega
  obtain ⟨d,hd,hr⟩ := compress_run hn1 S c x T hs
  have hn4 : (4:ℝ) ≤ n := by exact_mod_cast (show 4≤n by omega)
  have hsqrt : (1:ℝ) ≤ Real.sqrt n := by rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hC : 1 ≤ cap n := one_le_mul_of_one_le_of_one_le hsqrt
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) hsqrt))
  have bound := ratio_prefix_coefficient_bound hn1 S d x T hx hr _ hC hd
  have hceil := Nat.ceil_lt_add_one (a := (n:ℝ)*Real.log (cap n)) (mul_nonneg (by positivity) (Real.log_nonneg hC))
  rw [log_cap hn1] at hceil bound
  have hl4 : (5:ℝ)/4 ≤ Real.log n := by
    have h := Real.log_le_log (by norm_num) hn4
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_gt_d9]
  nlinarith [mul_nonneg (sub_nonneg.mpr hl4) (show (0:ℝ) ≤ n by positivity)]

/-- The nonzero-cost convention also holds for empty prefixes in positive
ambient dimension. On a singleton any cost admits the empty run. -/
theorem compress_run_nonzero {n : ℕ} (hn:1≤n) (S : Finset (Vertex n)) (c : Fin n → ℝ)
    (x : ℕ → Vertex n) (T : ℕ) (hs : ∀ i<T, RealStep S c (x i) (x (i+1))) :
    ∃ d : Fin n → ℤ, d≠0 ∧ (∀ j, |(d j:ℝ)|≤(n:ℝ)^((3*(n:ℝ)-2)/2)) ∧ ∀ i<T, RatioMax S d (x i) (x (i+1)) := by
  rcases T with _|T
  · refine ⟨fun _ => 1,fun e => ?_,fun _ => ?_,by simp⟩
    · have eq := congrFun e (⟨0,hn⟩ : Fin n); simp at eq
    · have hr : (1:ℝ)≤n := by exact_mod_cast hn
      simpa using Real.one_le_rpow hr (show 0≤(3*(n:ℝ)-2)/2 by linarith)
  · obtain ⟨d,hcap,step⟩ := compress_run hn S c x _ hs
    refine ⟨d,?_,fun j => (hcap j).trans_eq (cap_eq_rpow hn),step⟩
    rintro rfl; have hp := (step 0 (Nat.zero_lt_succ T)).2.1; simp [gain,objective] at hp

end Lemmata.MaximumRatioAugmentation
