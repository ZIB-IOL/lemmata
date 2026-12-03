module

public import Lemmata.ThreeSpaceColoring.LatticeCells

/-! # Separation of the fifteen lattice colors -/

@[expose] public section

namespace Lemmata.ThreeSpaceColoring

private theorem max_coordinate_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hac : a ≤ c) (hbc : b ≤ c) (hc1 : c < 1) (hs : a+b+c < 3/2) :
    a^2+b^2+c^2 < 5/4 := by
  by_cases h : c ≤ 1/2
  · have H (x : ℝ) (hx : 0 ≤ x) (hxc : x ≤ c) : x^2 ≤ (1/2:ℝ)^2 :=
      (sq_le_sq₀ hx (by norm_num)).mpr (hxc.trans h)
    linarith [H a ha hac,H b hb hbc,H c hc le_rfl]
  · have h' : (a+b)^2 ≤ (3/2-c)^2 := (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)
    nlinarith [mul_nonneg ha hb,mul_pos (sub_pos.mpr (lt_of_not_ge h)) (sub_pos.mpr hc1)]

theorem openCell_norm {w : Space} (hw : openCell w) : ‖w‖ < Real.sqrt 5/2 := by
  let a := |w 0|
  let b := |w 1|
  let c := |w 2|
  have hs : a+b+c < 3/2 := by simpa only [Fin.sum_univ_three] using hw.2
  have H : a^2+b^2+c^2 < 5/4 := by
    rcases le_total a b with hab | hba
    · rcases le_total b c with hbc | hcb
      · exact max_coordinate_bound (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (hab.trans hbc) hbc (hw.1 2) hs
      · linarith [max_coordinate_bound (abs_nonneg (w 0)) (abs_nonneg (w 2)) (abs_nonneg (w 1)) hab hcb
          (hw.1 1) (by linarith : a+c+b<3/2)]
    · rcases le_total a c with hac | hca
      · exact max_coordinate_bound (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) hac (hba.trans hac) (hw.1 2) hs
      · linarith [max_coordinate_bound (abs_nonneg (w 1)) (abs_nonneg (w 2)) (abs_nonneg (w 0)) hba hca
          (hw.1 0) (by linarith : b+c+a<3/2)]
  have he : ‖w‖^2 = a^2+b^2+c^2 := by simp [a,b,c,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg 5,norm_nonneg w]

def latticeWeight (c : Fin 3 → ℤ) := 3*c 0+5*c 1-6*c 2

def latticeColor (c : Fin 3 → ℤ) : Fin 15 :=
  ⟨((latticeWeight c / 2) % 15).toNat,by omega⟩

private theorem weight_even (c : Fin 3 → ℤ) (hc : latticeParity c) : latticeWeight c % 2 = 0 := by
  dsimp [latticeWeight]
  have h0 := hc 0; have h1 := hc 1
  omega

/-- The arithmetic core is a finite check on the integer cube $[-4,4]^3$.
No nonzero lattice vector in the color kernel has both squared length less
than twenty and coordinate absolute sum less than seven. -/
theorem lattice_kernel {a b c : ℤ} (ha : -4 ≤ a ∧ a ≤ 4) (hb : -4 ≤ b ∧ b ≤ 4)
    (hc : -4 ≤ c ∧ c ≤ 4) (hp : a % 2 = c % 2 ∧ b % 2 = c % 2)
    (hw : (3*a+5*b-6*c) % 30 = 0) (hs : a^2+b^2+c^2 < 20) (hl : |a|+|b|+|c| < 7) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  let v (i : Fin 9) : ℤ := (i.val:ℤ)-4
  have check : ∀ i j k : Fin 9, let a := v i; let b := v j; let c := v k
      a%2=c%2 → b%2=c%2 → (3*a+5*b-6*c)%30=0 → a^2+b^2+c^2<20 →
      |a|+|b|+|c|<7 → a=0 ∧ b=0 ∧ c=0 := by decide
  have lift (x : ℤ) (h : -4 ≤ x ∧ x ≤ 4) : ∃ i : Fin 9, v i = x := by
    refine ⟨⟨(x+4).toNat,by omega⟩,?_⟩
    dsimp [v]; omega
  obtain ⟨i,rfl⟩ := lift a ha
  obtain ⟨j,rfl⟩ := lift b hb
  obtain ⟨k,rfl⟩ := lift c hc
  exact check i j k hp.1 hp.2 hw hs hl

/-- Two open cells with the same label realize no separation exactly $\\sqrt5$. -/
theorem lattice_same_color {x y : Space} {u v : Fin 3 → ℤ} (hu : latticeParity u) (hv : latticeParity v)
    (hx : openCell (x-latticePoint u)) (hy : openCell (y-latticePoint v))
    (hcol : latticeColor u = latticeColor v) : ‖x-y‖ ≠ Real.sqrt 5 := by
  intro hxy
  let d (j : Fin 3) := u j-v j
  let D := latticePoint u-latticePoint v
  let X := x-latticePoint u
  let Y := y-latticePoint v
  have hX : ‖X‖ < Real.sqrt 5/2 := openCell_norm hx
  have hY : ‖Y‖ < Real.sqrt 5/2 := openCell_norm hy
  have hD : ‖D‖ < 2*Real.sqrt 5 := by
    have H := norm_sub_le (x-y) (X-Y)
    have he : (x-y)-(X-Y) = D := by dsimp [X,Y,D]; abel
    rw [he,hxy] at H
    linarith [norm_sub_le X Y]
  have hdcoord (j) : D j = (d j : ℝ) := by change (u j:ℝ) - v j = ((u j-v j:ℤ):ℝ); push_cast; rfl
  have hdsq : d 0^2+d 1^2+d 2^2 < 20 := by
    have H := (sq_lt_sq₀ (norm_nonneg D) (by positivity)).mpr hD
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three] at H
    simp only [hdcoord,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)] at H
    norm_num at H
    exact_mod_cast H
  have hL : |d 0|+|d 1|+|d 2| < 7 := by
    let w := x-y
    have hw : ‖w‖^2 = 5 := by rw [show ‖w‖ = _ from hxy,Real.sq_sqrt (by norm_num)]
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three] at hw
    have hl : ∑ j, |w j| < 4 := by
      rw [Fin.sum_univ_three]
      nlinarith [sq_abs (w 0),sq_abs (w 1),sq_abs (w 2),sq_nonneg (|w 0|-|w 1|),
        sq_nonneg (|w 1|-|w 2|),sq_nonneg (|w 2|-|w 0|),abs_nonneg (w 0),abs_nonneg (w 1),abs_nonneg (w 2)]
    have he (j) : D j = w j-X j+Y j := by dsimp [D,w,X,Y]; simp
    have hj (j : Fin 3) : |D j| ≤ |w j|+|X j|+|Y j| := by
      rw [he j]
      have hsub : |w j-X j| ≤ |w j|+|X j| := by
        simpa only [sub_eq_add_neg,abs_neg] using (abs_add_le (w j) (-(X j)))
      linarith [abs_add_le (w j-X j) (Y j)]
    have H := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj j)
    have hX' : ∑ j, |X j| < 3/2 := hx.2
    have hY' : ∑ j, |Y j| < 3/2 := hy.2
    simp only [Finset.sum_add_distrib] at H
    have hh : ∑ j, |D j| < 7 := by linarith
    simp only [Fin.sum_univ_three,hdcoord] at hh
    exact_mod_cast hh
  have hb (j) : -4 ≤ d j ∧ d j ≤ 4 := by
    have hh (t : ℤ) (h : t^2 < 20) : -4 ≤ t ∧ t ≤ 4 := by constructor <;> by_contra! h' <;> nlinarith
    apply hh
    have h0 : d 0^2 < 20 := by linarith [sq_nonneg (d 1),sq_nonneg (d 2)]
    have h1 : d 1^2 < 20 := by linarith [sq_nonneg (d 0),sq_nonneg (d 2)]
    have h2 : d 2^2 < 20 := by linarith [sq_nonneg (d 0),sq_nonneg (d 1)]
    fin_cases j <;> first | exact h0 | exact h1 | exact h2
  have hp (j) : d j%2 = d 2%2 := by
    dsimp [d]; have ha := hu j; have ha' := hv j; omega
  have hc : latticeWeight u / 2 % 15 = latticeWeight v / 2 % 15 := by
    have H := congrArg Fin.val hcol
    change ((latticeWeight u / 2)%15).toNat = ((latticeWeight v / 2)%15).toNat at H
    omega
  have hwt : (3*d 0+5*d 1-6*d 2)%30 = 0 := by
    have ha := weight_even u hu; have hb := weight_even v hv
    have H : (latticeWeight u - latticeWeight v)%30 = 0 := by omega
    convert H using 2; dsimp [latticeWeight,d]; ring
  obtain ⟨h0,h1,h2⟩ := lattice_kernel (hb 0) (hb 1) (hb 2) ⟨hp 0,hp 1⟩ hwt hdsq hL
  have he : u = v := by
    ext j
    fin_cases j <;> first | exact sub_eq_zero.mp h0 | exact sub_eq_zero.mp h1 | exact sub_eq_zero.mp h2
  have hh : X-Y = x-y := by dsimp [X,Y]; rw [he]; abel
  have H := norm_sub_le X Y
  rw [hh,hxy] at H
  linarith

end Lemmata.ThreeSpaceColoring
