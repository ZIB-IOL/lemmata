module

public import Lemmata.MaximumRatioAugmentation.PhaseRows

@[expose] public section

/-! A direct adaptation of the new exact proof, not a phase-count argument:
compress the fraction of the remaining gap earned by each accepted move. -/
namespace Lemmata.MaximumRatioAugmentation.Approx
open Finset

def progressRow {n} (x y z : Vertex n) : Fin n → ℤ :=
  (2*(n:ℤ)) • direction x y - direction x z
lemma progress_form {n} (x y z : Vertex n) (c : Fin n → ℝ) :
    form (progressRow x y z) c = 2*n*(value c y-value c x)-(value c z-value c x) := by
  rw [←form_direction,←form_direction]; simp [form_apply,progressRow,mul_assoc,sub_mul,sum_sub_distrib,mul_sum]

private lemma threshold_rows {n T} (hn:1≤n) {S : Finset (Vertex n)} {c : Fin n → ℝ} {x : ℕ → Vertex n} {μ₀ : ℝ}
    (trace : WeakTrace S c x T μ₀) (hμ:0<μ₀) (safe:∀ j, |c j|≤2*μ₀) :
    ∀ i<T, value c (x i)<value c (x (i+1)) ∧ ∀ z∈S, 0<form (progressRow (x i) (x (i+1)) z) c := by
  obtain ⟨μ,k,init,trace⟩ := trace
  have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have accepted (i) (hi:i<T) : μ (i+1) < value c (x (i+1))-value c (x i) := by
    obtain ⟨hp,hs,_,hpos,_⟩ := trace i hi
    rw [←hs] at hpos
    have hs' : 0<μ (i+1) := hs ▸ div_pos hp (by positivity)
    have he : x i≠x (i+1) := by intro e; simp [score,e,hamming] at hpos
    have hd : (1:ℝ)≤hamming (x i) (x (i+1)) := by exact_mod_cast hamming_pos he
    unfold score at hpos; nlinarith [mul_le_mul_of_nonneg_left hd hs'.le]
  have scale_gap (i) (hi:i<T) (prev : ∀ z∈S, value c z-value c (x i)≤2*n*μ i) :
      ∀ z∈S, value c z-value c (x i)≤2*n*μ (i+1) := by
    intro z hz; obtain ⟨hp,hs,_,_,fail⟩ := trace i hi
    cases e:k i with
    | zero => simpa [hs,e] using prev z hz
    | succ l =>
      have h := fail l (by omega) z hz
      have hh : μ i/2^l=2*μ (i+1) := by rw [hs,e,pow_succ]; field_simp
      unfold score at h; rw [hh] at h
      have hd : (hamming (x i) z:ℝ)≤n := by exact_mod_cast hamming_le_dimension (x i) z
      have pos : 0<μ (i+1) := hs ▸ div_pos hp (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hd pos.le]
  have prev (i) (hi:i≤T) (z) (hz:z∈S) : value c z-value c (x i)≤2*n*μ i := by
    induction i generalizing z with
    | zero =>
      rw [init,value,value,←sum_sub_distrib]
      calc _ ≤ ∑ _j : Fin n, 2*μ₀ := by
             apply sum_le_sum; intro j _; have hj := abs_le.mp (safe j)
             cases ez:z j <;> cases ex:x 0 j <;> simp [ez,ex,bit] <;> linarith
           _ = _ := by simp; ring
    | succ i ih =>
      have h := scale_gap i hi (ih (Nat.le_of_succ_le hi)) z hz
      have hgain := accepted i hi
      have hh := trace i hi; have pos : 0<μ (i+1) := hh.2.1 ▸ div_pos hh.1 (by positivity)
      linarith
  intro i hi
  have hgain := accepted i hi
  have hh := trace i hi; have pos : 0<μ (i+1) := hh.2.1 ▸ div_pos hh.1 (by positivity)
  refine ⟨by linarith,?_⟩; intro z hz
  have h := scale_gap i hi (prev i hi.le) z hz
  rw [progress_form]; nlinarith [mul_lt_mul_of_pos_left hgain hn']

noncomputable def weakCap (n : ℕ) := Real.sqrt n*(2*n*Real.sqrt n)^(n-1)

/-- The smaller initial gap `n*C`, rather than `2*n*C`, leaves at most `n`
unit improvements after the exponential phase. -/
private lemma sharp_gap_tail (n T : ℕ) (hn : 1 ≤ n) (C : ℝ) (hC : 1 ≤ C) (δ : ℕ → ℝ)
    (nonneg : ∀ i, 0 ≤ δ i) (initial : δ 0 ≤ (n:ℝ)*C)
    (contract : ∀ i, δ (i+1) ≤ (1-1/(2*(n:ℝ)))*δ i)
    (step : ∀ i<T, δ (i+1)+1 ≤ δ i) :
    (T:ℝ) ≤ (⌈2*(n:ℝ)*Real.log C⌉₊:ℝ)+n := by
  let D := 2*(n:ℝ)
  let t := ⌈D * Real.log C⌉₊
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hD : 1 ≤ D := by dsimp [D]; linarith
  have hc : 0<C := by linarith
  have hCp : 0 ≤ C/2 := by positivity
  have e : D*(C/2) = (n:ℝ)*C := by dsimp [D]; ring
  have he := exponential_gap_bound δ D (C/2) hD hCp (e ▸ initial) contract t
  have ht : D*Real.log C ≤ (t:ℝ) := Nat.le_ceil _
  have hDp : 0<D := by linarith
  have ex : Real.exp (-(t:ℝ)/D) ≤ Real.exp (-Real.log C) := by
    apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ hDp).mpr
    linarith [mul_comm D (Real.log C)]
  rw [e] at he
  have hsmall : δ t ≤ n := by
    have g := mul_le_mul_of_nonneg_left ex (show 0 ≤ (n:ℝ)*C by positivity)
    rw [Real.exp_neg, Real.exp_log hc] at g
    have g' : (n:ℝ)*C*C⁻¹ = n := by field_simp
    rw [g'] at g
    exact he.trans g
  by_cases h : t ≤ T
  · have hs := unit_progress_sum δ t (T-t) (fun i hi => step (t+i) (by omega))
    rw [Nat.add_sub_of_le h, Nat.cast_sub h] at hs
    linarith [nonneg T]
  · have hh : (T:ℝ) ≤ t := by exact_mod_cast (show T ≤ t by omega)
    linarith

/-- The gap to the *last point of this prefix* suffices. No assumed optimal
point for the replacement objective and no replay of a threshold query. -/
theorem weak_upper_sharp {n T} (hn:1≤n) (S : Finset (Vertex n)) (c : Fin n → ℝ) (x : ℕ → Vertex n)
    (start:x 0∈S) {μ₀ : ℝ} (pos:0<μ₀) (safe:∀ j, |c j|≤2*μ₀) (trace:WeakTrace S c x T μ₀) :
    (T:ℝ)≤(⌈2*n*Real.log (weakCap n)⌉₊:ℝ)+n := by
  classical
  have exactRows := threshold_rows hn trace pos safe
  have last : x T∈S := by
    cases T with
    | zero => exact start
    | succ t => obtain ⟨_,_,_,h⟩ := trace; exact (h t (by omega)).2.2.1
  let I := Fin T ⊕ Fin T
  let w : I → Fin n → ℤ := Sum.elim (fun i => direction (x i) (x (i.val+1))) (fun i => progressRow (x i) (x (i.val+1)) (x T))
  let b : I → ℤ := Sum.elim (fun _ => 1) (fun _ => 0)
  let scale := 1+∑ i : Fin T, (value c (x (i.val+1))-value c (x i))⁻¹
  have gainPos (i : Fin T) := sub_pos.mpr (exactRows i i.isLt).1
  have s_nonneg : 0≤scale := by
    have h := sum_nonneg (s:=univ) (fun (i : Fin T) _ => (inv_pos.mpr (gainPos i)).le); dsimp [scale]; linarith
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hw (i : I) (j : Fin n) : |(w i j:ℝ)| ≤ 2*n := by
    cases i with
    | inl i => exact (direction_abs ..).trans (by linarith)
    | inr i =>
      change |(progressRow (x i) (x (i.val+1)) (x T) j:ℝ)|≤2*n
      have he := comparison_entry_bound (x (i.val+1) j) (x T j) (x i j) 1 (2*(n:ℤ)) (2*n) (by decide) (by positivity) (by omega) le_rfl
      have he' : |progressRow (x i) (x (i.val+1)) (x T) j| ≤ 2*(n:ℤ) := by simpa [progressRow,direction] using he
      exact_mod_cast he'
  have feas (i : I) : (b i:ℝ)≤form (w i) (scale • c) := by
    rw [map_smul,smul_eq_mul]; cases i with
    | inl i =>
      simp only [w,b,Sum.elim_inl,Int.cast_one,form_direction]
      have h := single_le_sum (s:=univ) (fun (i : Fin T) _ => (inv_pos.mpr (gainPos i)).le) (mem_univ i)
      have hh : (value c (x (i.val+1))-value c (x i))⁻¹≤scale := by unfold scale; linarith
      calc 1 = _ := (inv_mul_cancel₀ (gainPos i).ne').symm
           _ ≤ _ := mul_le_mul_of_nonneg_right hh (gainPos i).le
    | inr i => simpa [b,w] using mul_nonneg s_nonneg ((exactRows i i.isLt).2 _ last).le
  obtain ⟨d,hd,hr⟩ := mixedLP_integer (show (1:ℝ)≤2*n by linarith) w b (scale • c) hw (by intro i; cases i <;> norm_num [b]) feas
  have dg (i) (hi:i<T) : (1:ℤ)≤gain d (x i) (x (i+1)) := by
    have h := hr (Sum.inl ⟨i,hi⟩); simp [b,w,form_direction] at h; exact_mod_cast h
  have dr (i) (hi:i<T) : (gain d (x i) (x T):ℝ)≤2*n*(gain d (x i) (x (i+1)):ℝ) := by
    have h := hr (Sum.inr ⟨i,hi⟩); simp only [w,b,Sum.elim_inr,Int.cast_zero,progress_form,value_int] at h
    simp only [gain,Int.cast_sub]; linarith
  let δ (i : ℕ) : ℝ := (gain d (x (min i T)) (x T):ℝ)
  have mono : StrictMono (fun i : Fin (T+1) => objective d (x i)) := by apply Fin.strictMono_iff_lt_succ.mpr; intro i; exact sub_pos.mp (dg i i.isLt)
  have nn (i) : 0≤δ i := by
    change (0:ℝ)≤(gain d (x (min i T)) (x T):ℝ)
    have he : objective d (x (min i T))≤objective d (x T) := mono.monotone (a:=⟨min i T,Nat.lt_succ_of_le (min_le_right i T)⟩) (b:=⟨T,Nat.lt_succ_self T⟩) (min_le_right i T)
    exact_mod_cast sub_nonneg.mpr he
  have telesc (i) (hi:i<T) : δ (i+1) = δ i - (gain d (x i) (x (i+1)):ℝ) := by simp [δ,min_eq_left hi.le,min_eq_left (show i+1≤T from hi),gain]
  have hsqrt : (1:ℝ)≤Real.sqrt n := Real.le_sqrt (by norm_num) (by positivity) |>.mpr (by linarith)
  have capOne : 1≤weakCap n := one_le_mul_of_one_le_of_one_le hsqrt (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) hsqrt))
  apply sharp_gap_tail n T hn (weakCap n) capOne δ nn
  · simpa [δ] using gain_le_dimension_mul_coefficient_bound d (weakCap n) (by linarith) hd (x 0) (x T)
  · intro i; by_cases hi:i<T
    · have h := dr i hi
      have he : (gain d (x i) (x T):ℝ)=δ i := by simp [δ,min_eq_left hi.le]
      rw [he] at h; rw [telesc i hi]; have p : 0<2*(n:ℝ) := by linarith
      have h' := (div_le_iff₀ p).mpr (show δ i≤(gain d (x i) (x (i+1)):ℝ)*(2*n) by linarith)
      linarith only [h',show (1/(2*(n:ℝ)))*δ i=δ i/(2*n) by ring]
    · have h : T ≤ i := by omega
      simp [δ,min_eq_right h,min_eq_right (h.trans (Nat.le_succ i)),gain]
  · intro i hi; rw [telesc i hi]; have h : (1:ℝ)≤(gain d (x i) (x (i+1)):ℝ) := by exact_mod_cast dg i hi
    linarith

/-- Backward-compatible form of the earlier `+2n` estimate. -/
theorem weak_upper_progress {n T} (hn:1≤n) (S : Finset (Vertex n)) (c : Fin n → ℝ) (x : ℕ → Vertex n)
    (start:x 0∈S) {μ₀ : ℝ} (pos:0<μ₀) (safe:∀ j, |c j|≤2*μ₀) (trace:WeakTrace S c x T μ₀) :
    (T:ℝ)≤(⌈2*n*Real.log (weakCap n)⌉₊:ℝ)+2*n := by
  linarith [weak_upper_sharp hn S c x start pos safe trace, show (0:ℝ)≤n by positivity]

private lemma weakCap_mul (n : ℕ) : weakCap n=(2:ℝ)^(n-1)*cap n := by
  unfold weakCap cap; rw [mul_assoc (2:ℝ),mul_pow]; ring

lemma weakCap_eq {n : ℕ} (hn:1≤n) :
    weakCap n=(2:ℝ)^(n-1)*(n:ℝ)^((3*(n:ℝ)-2)/2) := by
  rw [weakCap_mul, cap_eq_rpow hn]

lemma log_weakCap {n : ℕ} (hn:1≤n) : Real.log (weakCap n) =
    ((3*(n:ℝ)-2)/2)*Real.log n+((n:ℝ)-1)*Real.log 2 := by
  have p : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  rw [weakCap_mul,Real.log_mul (by positivity) (show cap n≠0 by unfold cap; positivity),Real.log_pow,log_cap hn,Nat.cast_sub hn]; push_cast; ring

private lemma weak_count_le_dimension {n : ℕ} (hn : 2≤n) :
    (⌈2*n*Real.log (weakCap n)⌉₊:ℝ)+n ≤ 5*(n:ℝ)^2*Real.log n := by
  have hn1 : 1≤n := by omega
  have hr : (2:ℝ)≤n := by exact_mod_cast hn
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<2) hr
  have hlo : (5:ℝ)/8≤Real.log n := by linarith [Real.log_two_gt_d9]
  have he := log_weakCap hn1
  have hc : 0≤2*(n:ℝ)*Real.log (weakCap n) := by
    rw [he]; apply mul_nonneg (by positivity); apply add_nonneg <;> apply mul_nonneg <;> linarith [Real.log_two_gt_d9]
  have ceil := Nat.ceil_lt_add_one hc
  rw [he] at ceil ⊢
  have h1 := mul_le_mul_of_nonneg_left hl (show 0≤2*(n:ℝ)*(n-1) by apply mul_nonneg <;> linarith)
  have h2 := mul_le_mul_of_nonneg_left hlo (show (0:ℝ)≤4*n by positivity)
  nlinarith only [ceil,h1,h2,hr]

/-- Both inequalities in the manuscript's weak upper bound, with its literal cap. -/
theorem weak_upper_printed {n T} (hn:2≤n) (S : Finset (Vertex n)) (c : Fin n → ℝ) (x : ℕ → Vertex n)
    (start:x 0∈S) {μ₀ : ℝ} (pos:0<μ₀) (safe:∀ j, |c j|≤2*μ₀) (trace:WeakTrace S c x T μ₀) :
    let C : ℝ := (2:ℝ)^(n-1)*(n:ℝ)^((3*(n:ℝ)-2)/2)
    (T:ℝ) ≤ (⌈2*n*Real.log C⌉₊:ℝ)+n ∧ (⌈2*n*Real.log C⌉₊:ℝ)+n ≤ 5*(n:ℝ)^2*Real.log n := by
  dsimp only
  rw [← weakCap_eq (show 1≤n by omega)]
  exact ⟨weak_upper_sharp (by omega) S c x start pos safe trace, weak_count_le_dimension hn⟩

/-- A simple dimension-only form. -/
theorem weak_upper_dimension {n T} (hn:2≤n) (S : Finset (Vertex n)) (c : Fin n → ℝ) (x : ℕ → Vertex n)
    (start:x 0∈S) {μ₀ : ℝ} (pos:0<μ₀) (safe:∀ j, |c j|≤2*μ₀) (trace:WeakTrace S c x T μ₀) :
    (T:ℝ)≤5*(n:ℝ)^2*Real.log n :=
  (weak_upper_sharp (by omega) S c x start pos safe trace).trans (weak_count_le_dimension hn)

end Lemmata.MaximumRatioAugmentation.Approx
