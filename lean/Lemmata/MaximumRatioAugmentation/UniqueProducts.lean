module

public import Lemmata.MaximumRatioAugmentation.Products
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section

/-! Unique maximum-ratio product prefixes. Ordinary complete walks in `Products`
use the literal concatenated cost and need neither uniqueness nor rescaling. -/
namespace Lemmata.MaximumRatioAugmentation
open Finset

noncomputable def stepRatio {n} (c : Fin n → ℝ) (x y : Vertex n) : ℝ :=
  (value c y-value c x)/(hamming x y : ℝ)

@[simp] lemma stepRatio_self {n} (c : Fin n → ℝ) (x : Vertex n) : stepRatio c x x=0 := by
  simp [stepRatio]

lemma stepRatio_mul {n} (c : Fin n → ℝ) (x y : Vertex n) :
    stepRatio c x y*hamming x y=value c y-value c x := by
  by_cases e : x=y
  · subst y; simp
  · have d : (0:ℝ)<hamming x y := by exact_mod_cast hamming_pos e
    exact div_mul_cancel₀ _ d.ne'

private lemma dist_pos {n} {x y : Vertex n} (h : x≠y) : (0:ℝ)<hamming x y := by
  exact_mod_cast hamming_pos h

/-- A strictly improving maximum-ratio step with no other maximizing point. -/
def RealUniqueStep {n} (S : Finset (Vertex n)) (c : Fin n → ℝ) (x y : Vertex n) : Prop :=
  y∈S ∧ 0<stepRatio c x y ∧ ∀ z∈S, z≠x → z≠y → stepRatio c x z<stepRatio c x y

private lemma RealUniqueStep.ne {n S c} {x y : Vertex n} (h : RealUniqueStep S c x y) : x≠y := by
  intro e; subst y; simpa using h.2.1

private lemma RealUniqueStep.gain_pos {n S c} {x y : Vertex n} (h : RealUniqueStep S c x y) : value c x<value c y := by
  rw [← sub_pos,←stepRatio_mul]; exact mul_pos h.2.1 (dist_pos h.ne)

/-- The largest ratio, with the additional zero candidate (including at an optimum). -/
noncomputable def bestRatio {n} (S : Finset (Vertex n)) (c : Fin n → ℝ) (x : Vertex n) : ℝ := by
  classical
  exact (insert x S).sup' (insert_nonempty _ _) (stepRatio c x)

private lemma bestRatio_ge {n S c} {x z : Vertex n} (hz:z∈S) : stepRatio c x z≤bestRatio S c x := by
  classical
  exact le_sup' (stepRatio c x) (mem_insert_of_mem hz)

private lemma bestRatio_nonneg {n} (S : Finset (Vertex n)) (c : Fin n → ℝ) (x : Vertex n) : 0≤bestRatio S c x := by
  classical
  rw [← stepRatio_self c x]
  exact le_sup' (stepRatio c x) (mem_insert_self x S)

private lemma bestRatio_le {n S c} {x : Vertex n} {r : ℝ} (nn:0≤r) (bd:∀ z∈S, stepRatio c x z≤r) :
    bestRatio S c x≤r := by
  classical
  apply sup'_le _ _; intro z hz
  rcases mem_insert.mp hz with rfl|hs
  · simpa using nn
  · exact bd z hs

private lemma RealUniqueStep.best_eq {n S c} {x y : Vertex n} (h : RealUniqueStep S c x y) :
    bestRatio S c x=stepRatio c x y := by
  apply le_antisymm _ (bestRatio_ge h.1)
  apply bestRatio_le h.2.1.le
  intro z hz; by_cases e:z=x
  · simpa [e] using h.2.1.le
  by_cases v:z=y
  · simp [v]
  exact (h.2.2 z hz e v).le

/-- A unique step strictly lowers the best positive ratio, even if the next
step would have a tie. A direct jump would otherwise contradict uniqueness. -/
theorem bestRatio_drop_of_unique {n S c} {x y : Vertex n} (h : RealUniqueStep S c x y) :
    bestRatio S c y < stepRatio c x y := by
  classical
  unfold bestRatio
  rw [sup'_lt_iff]
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · simpa using h.2.1
  by_cases e:z=y
  · simpa [e] using h.2.1
  by_cases e':z=x
  · subst z
    exact (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.gain_pos.le) (by positivity)).trans_lt h.2.1
  have d : (hamming x z:ℝ)≤hamming x y+hamming y z := by exact_mod_cast hamming_triangle x y z
  have s := mul_lt_mul_of_pos_right (h.2.2 z hz e' e) (dist_pos (Ne.symm e'))
  rw [stepRatio_mul] at s
  apply (div_lt_iff₀ (dist_pos (Ne.symm e))).mpr
  have bound := mul_le_mul_of_nonneg_left d h.2.1.le
  linarith only [s, bound, stepRatio_mul c x y, mul_add (stepRatio c x y) (hamming x y:ℝ) (hamming y z:ℝ)]

@[simp] private lemma value_scale {n} (l : ℝ) (c : Fin n → ℝ) (x : Vertex n) :
    value (fun j => l*c j) x=l*value c x := by
  simp [value, mul_sum, mul_assoc]

lemma stepRatio_scale {n} (l : ℝ) (c : Fin n → ℝ) (x y : Vertex n) :
    stepRatio (fun j => l*c j) x y=l*stepRatio c x y := by
  simp only [stepRatio,value_scale,←mul_sub,mul_div_assoc]

private lemma RealUniqueStep.scale {n S c} {x y : Vertex n} (h : RealUniqueStep S c x y) {l:ℝ} (pos:0<l) :
    RealUniqueStep S (fun j => l*c j) x y := by
  refine ⟨h.1,?_,?_⟩
  · rw [stepRatio_scale]; exact mul_pos pos h.2.1
  · intro z hz hzx hzy; simpa only [stepRatio_scale] using mul_lt_mul_of_pos_left (h.2.2 z hz hzx hzy) pos

private lemma scaled_best_le {n} (S : Finset (Vertex n)) (c : Fin n → ℝ) (x : Vertex n) {l:ℝ} (hl:0≤l) :
    bestRatio S (fun j => l*c j) x≤l*bestRatio S c x := by
  apply bestRatio_le (mul_nonneg hl (bestRatio_nonneg S c x)); intro z hz
  rw [stepRatio_scale]; exact mul_le_mul_of_nonneg_left (bestRatio_ge hz) hl

private lemma selected_min {n T : ℕ} {S : Finset (Vertex n)} {c : Fin n → ℝ} {x : ℕ → Vertex n}
    (h : ∀ i<T, RealUniqueStep S c (x i) (x (i+1))) :
    ∃ r : ℝ, bestRatio S c (x T)<r ∧ ∀ i<T, r≤stepRatio c (x i) (x (i+1)) := by
  cases T with
  | zero => exact ⟨bestRatio S c (x 0)+1,by linarith,by simp⟩
  | succ t =>
    have decrease : ∀ j≤t, ∀ i≤j, stepRatio c (x j) (x (j+1))≤stepRatio c (x i) (x (i+1)) := by
      intro j
      induction j with
      | zero => intro _ i hi; rw [show i=0 by omega]
      | succ j ih =>
        intro hj i hi
        rcases lt_or_eq_of_le hi with hlt|rfl
        · have next := h (j+1) (by omega)
          exact ((bestRatio_ge next.1).trans (bestRatio_drop_of_unique (h j (by omega))).le).trans (ih (by omega) i (by omega))
        · rfl
    exact ⟨_,bestRatio_drop_of_unique (h t (by omega)),fun i hi => decrease t le_rfl i (by omega)⟩

/-- A nonempty open scaling interval separates both continuation caps; discard
only the finitely many exact ties between prices inside the two prefixes. -/
private lemma scale_interval {T V : ℕ} (p q : ℕ → ℝ) {a A b B : ℝ}
    (ha:0≤a) (hb:0≤b) (hA:a<A) (hB:b<B)
    (ap:∀ i<T, A≤p i) (bq:∀ j<V, B≤q j) :
    ∃ l>0, (∀ j<V, a<l*q j) ∧ (∀ i<T, l*b<p i) ∧ ∀ i<T, ∀ j<V, p i≠l*q j := by
  have pa : 0<A := ha.trans_lt hA
  have pb : 0<B := hb.trans_lt hB
  let mid := (b+B)/2
  have dm : 0<mid := by dsimp [mid]; linarith
  have dmB : mid<B := by dsimp [mid]; linarith
  have ends : a/B<A/mid := (div_lt_div_of_pos_right hA pb).trans
    ((div_lt_div_iff₀ pb dm).mpr (mul_lt_mul_of_pos_left dmB pa))
  let bad : Set ℝ := Set.range (fun ij : Fin T × Fin V => p ij.1.val/q ij.2.val)
  have big : (Set.Ioo (a/B) (A/mid)).Infinite := Set.Ioo_infinite ends
  have fin : bad.Finite := Set.finite_range _
  obtain ⟨l,hl,hno⟩ := (big.sdiff fin).nonempty
  have pos : 0<l := (div_nonneg ha pb.le).trans_lt hl.1
  refine ⟨l,pos,?_,?_,?_⟩
  · intro j hj
    exact ((div_lt_iff₀ pb).mp hl.1).trans_le (mul_le_mul_of_nonneg_left (bq j hj) pos.le)
  · intro i hi
    have hb' : b≤mid := by dsimp [mid]; linarith
    exact ((mul_le_mul_of_nonneg_left hb' pos.le).trans_lt ((lt_div_iff₀ dm).mp hl.2)).trans_le (ap i hi)
  · intro i hi j hj eq
    apply hno
    exact ⟨(⟨i,hi⟩,⟨j,hj⟩),(div_eq_iff (pb.trans_le (bq j hj)).ne').mpr eq⟩

private lemma in_prod {n m} {S : Finset (Vertex n)} {U : Finset (Vertex m)} {x y}
    (hx : x∈S) (hy : y∈U) : Fin.append x y ∈ prodSet S U :=
  mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

private lemma value_gap_bound {n S c} {x z : Vertex n} (hz:z∈S) {r:ℝ} (hr:bestRatio S c x≤r) :
    value c z-value c x≤r*hamming x z := by
  rw [← stepRatio_mul c x z]
  exact mul_le_mul_of_nonneg_right ((bestRatio_ge hz).trans hr) (by positivity)

private lemma value_gap_lt {n S c} {x z : Vertex n} (hz:z∈S) (he:z≠x) {r:ℝ} (hr:bestRatio S c x<r) :
    value c z-value c x<r*hamming x z := by
  rw [← stepRatio_mul c x z]
  exact mul_lt_mul_of_pos_right ((bestRatio_ge hz).trans_lt hr) (dist_pos (Ne.symm he))

private lemma join_ratio_lt {n m} (c : Fin n → ℝ) (d : Fin m → ℝ) (x u : Vertex n) (y v : Vertex m)
    (ne:Fin.append u v≠Fin.append x y) (r:ℝ)
    (lt : (value c u-value c x)+(value d v-value d y)<r*((hamming x u:ℝ)+hamming y v)) :
    stepRatio (Fin.append c d) (Fin.append x y) (Fin.append u v)<r := by
  have p := dist_pos (Ne.symm ne)
  unfold stepRatio
  apply (div_lt_iff₀ p).mpr
  simp only [join_dist,join_value,Nat.cast_add]
  linarith only [lt]

private lemma left_unique {n m} {S : Finset (Vertex n)} {U : Finset (Vertex m)} {c d x x' y}
    (hs : RealUniqueStep S c x x') (hy : y∈U) (ub : bestRatio U d y < stepRatio c x x') :
    RealUniqueStep (prodSet S U) (Fin.append c d) (Fin.append x y) (Fin.append x' y) := by
  have eq : stepRatio (Fin.append c d) (Fin.append x y) (Fin.append x' y) = stepRatio c x x' := by
    simp only [stepRatio,join_value,join_dist,Nat.cast_add,add_sub_add_right_eq_sub]
    simp [hamming]
  refine ⟨in_prod hs.1 hy,eq ▸ hs.2.1,?_⟩
  intro w hw hwx hwy
  rw [eq]
  obtain ⟨⟨u,v⟩,hm,rfl⟩ := mem_image.mp hw
  obtain ⟨hu,hv⟩ := mem_product.mp hm
  apply join_ratio_lt c d x u y v hwx
  by_cases e : v=y
  · subst v
    have ex : u≠x := fun h => hwx (congrArg (fun z => Fin.append z y) h)
    have ex' : u≠x' := fun h => hwy (congrArg (fun z => Fin.append z y) h)
    have lt := mul_lt_mul_of_pos_right (hs.2.2 u hu ex ex') (dist_pos (Ne.symm ex))
    rw [stepRatio_mul] at lt
    simpa [hamming] using lt
  · have l := value_gap_bound hu hs.best_eq.le
    have r := value_gap_lt hv e ub
    rw [mul_add]; exact add_lt_add_of_le_of_lt l r

private lemma right_unique {n m} {S : Finset (Vertex n)} {U : Finset (Vertex m)} {c d x y y'}
    (hs : RealUniqueStep U d y y') (hx : x∈S) (ub : bestRatio S c x < stepRatio d y y') :
    RealUniqueStep (prodSet S U) (Fin.append c d) (Fin.append x y) (Fin.append x y') := by
  have eq : stepRatio (Fin.append c d) (Fin.append x y) (Fin.append x y') = stepRatio d y y' := by
    simp only [stepRatio,join_value,join_dist,Nat.cast_add,add_sub_add_left_eq_sub]
    simp [hamming]
  refine ⟨in_prod hx hs.1,eq ▸ hs.2.1,?_⟩
  intro w hw hwx hwy
  rw [eq]
  obtain ⟨⟨u,v⟩,hm,rfl⟩ := mem_image.mp hw
  obtain ⟨hu,hv⟩ := mem_product.mp hm
  apply join_ratio_lt c d x u y v hwx
  by_cases e : u=x
  · subst u
    have ey : v≠y := fun h => hwx (congrArg (Fin.append x) h)
    have ey' : v≠y' := fun h => hwy (congrArg (Fin.append x) h)
    have lt := mul_lt_mul_of_pos_right (hs.2.2 v hv ey ey') (dist_pos (Ne.symm ey))
    rw [stepRatio_mul] at lt
    simpa [hamming] using lt
  · have l := value_gap_lt hu e ub
    have r := value_gap_bound hv hs.best_eq.le
    rw [mul_add]; exact add_lt_add_of_lt_of_le l r

/-- An actual product trace, recording which prescribed factor index advances
at every step. The endpoint need not be optimal (it is a prefix). -/
inductive UniqueMerge {n m} (S : Finset (Vertex n)) (U : Finset (Vertex m))
    (c : Fin n → ℝ) (d : Fin m → ℝ) (x : ℕ → Vertex n) (y : ℕ → Vertex m) :
    ℕ × ℕ → ℕ × ℕ → ℕ → Prop
  | done {i j} (mem:Fin.append (x i) (y j)∈prodSet S U) : UniqueMerge S U c d x y (i,j) (i,j) 0
  | left {i j e f k}
      (step : RealUniqueStep (prodSet S U) (Fin.append c d) (Fin.append (x i) (y j)) (Fin.append (x (i+1)) (y j)))
      (tail : UniqueMerge S U c d x y (i+1,j) (e,f) k) : UniqueMerge S U c d x y (i,j) (e,f) (k+1)
  | right {i j e f k}
      (step : RealUniqueStep (prodSet S U) (Fin.append c d) (Fin.append (x i) (y j)) (Fin.append (x i) (y (j+1))))
      (tail : UniqueMerge S U c d x y (i,j+1) (e,f) k) : UniqueMerge S U c d x y (i,j) (e,f) (k+1)

lemma UniqueMerge.to_prefix {n m S U c d} {x : ℕ → Vertex n} {y : ℕ → Vertex m} {a b k}
    (h : UniqueMerge S U c d x y a b k) : ∃ w : ℕ → Vertex (n+m),
    w 0=Fin.append (x a.1) (y a.2) ∧ w k=Fin.append (x b.1) (y b.2) ∧
    ∀ i<k, RealUniqueStep (prodSet S U) (Fin.append c d) (w i) (w (i+1)) := by
  induction h with
  | done => exact ⟨fun _ => _,rfl,rfl,by simp⟩
  | @left i j e f k step _ ih =>
    obtain ⟨w,h0,he,hs⟩ := ih
    let v : ℕ → Vertex (n+m) := fun t => match t with | 0 => Fin.append (x i) (y j) | l+1 => w l
    refine ⟨v,rfl,he,?_⟩
    intro t ht; cases t with
    | zero => simpa [v,h0] using step
    | succ t => exact hs t (by omega)
  | @right i j e f k step _ ih =>
    obtain ⟨w,h0,he,hs⟩ := ih
    let v : ℕ → Vertex (n+m) := fun t => match t with | 0 => Fin.append (x i) (y j) | l+1 => w l
    refine ⟨v,rfl,he,?_⟩
    intro t ht; cases t with
    | zero => simpa [v,h0] using step
    | succ t => exact hs t (by omega)

private lemma merge_strict {n m T V : ℕ} {S : Finset (Vertex n)} {U : Finset (Vertex m)}
    {c : Fin n → ℝ} {d : Fin m → ℝ} {x : ℕ → Vertex n} {y : ℕ → Vertex m}
    (memx : ∀ i≤T, x i∈S) (memy : ∀ j≤V, y j∈U)
    (xs : ∀ i<T, RealUniqueStep S c (x i) (x (i+1))) (ys : ∀ j<V, RealUniqueStep U d (y j) (y (j+1)))
    (afterx : ∀ j<V, bestRatio S c (x T)<stepRatio d (y j) (y (j+1)))
    (aftery : ∀ i<T, bestRatio U d (y V)<stepRatio c (x i) (x (i+1)))
    (cross : ∀ i<T, ∀ j<V, stepRatio c (x i) (x (i+1))≠stepRatio d (y j) (y (j+1))) :
    ∀ k i j, i≤T → j≤V → T-i+(V-j)=k → UniqueMerge S U c d x y (i,j) (T,V) k := by
  intro k
  induction k with
  | zero =>
    intro i j hi hj eq
    obtain rfl : i=T := by omega
    obtain rfl : j=V := by omega
    exact .done (in_prod (memx i hi) (memy j hj))
  | succ k ih =>
    intro i j hi hj eq
    by_cases hix:i<T
    · by_cases hjy:j<V
      · rcases lt_or_gt_of_ne (cross i hix j hjy) with lt|lt
        · exact .right (right_unique (ys j hjy) (memx i hi) ((xs i hix).best_eq ▸ lt))
            (ih i (j+1) hi (by omega) (by omega))
        · exact .left (left_unique (xs i hix) (memy j hj) ((ys j hjy).best_eq ▸ lt))
            (ih (i+1) j (by omega) hj (by omega))
      · have ej : j=V := by omega
        exact .left (left_unique (xs i hix) (memy j hj) (ej ▸ aftery i hix))
          (ih (i+1) j (by omega) hj (by omega))
    · have ei : i=T := by omega
      have hjy : j<V := by omega
      exact .right (right_unique (ys j hjy) (memx i hi) (ei ▸ afterx j hjy))
        (ih i (j+1) hi (by omega) (by omega))

/-- Proposition 2.1 (unique part). Rescale the right cost by a positive real
factor. The first `T+V` product moves consume both prescribed prefixes, even
when they are empty or neither endpoint is optimal. Every such move is unique. -/
theorem unique_product_prefix {n m T V : ℕ} {S : Finset (Vertex n)} {U : Finset (Vertex m)}
    {c : Fin n → ℝ} {d : Fin m → ℝ} {x : ℕ → Vertex n} {y : ℕ → Vertex m}
    (memx : ∀ i≤T, x i∈S) (memy : ∀ j≤V, y j∈U)
    (xs : ∀ i<T, RealUniqueStep S c (x i) (x (i+1))) (ys : ∀ j<V, RealUniqueStep U d (y j) (y (j+1))) :
    ∃ l>0, UniqueMerge S U c (fun j => l*d j) x y (0,0) (T,V) (T+V) := by
  obtain ⟨A,hA,hp⟩ := selected_min xs
  obtain ⟨B,hB,hq⟩ := selected_min ys
  obtain ⟨l,pos,ax,ay,cross⟩ := scale_interval _ _ (bestRatio_nonneg S c (x T)) (bestRatio_nonneg U d (y V)) hA hB hp hq
  refine ⟨l,pos,merge_strict memx memy xs (fun j hj => (ys j hj).scale pos) ?_ ?_ ?_ (T+V) 0 0 (by omega) (by omega) (by simp)⟩
  · intro j hj; simpa only [stepRatio_scale] using ax j hj
  · intro i hi; exact (scaled_best_le U d (y V) pos.le).trans_lt (ay i hi)
  · intro i hi j hj; simpa only [stepRatio_scale] using cross i hi j hj

private lemma step_of_best_positive {n S c} {x y : Vertex n} (mem:y∈S)
    (eq:bestRatio S c x=stepRatio c x y) (pos:0<stepRatio c x y) : RealStep S c x y := by
  have ne : x≠y := by intro e; subst y; simpa using pos
  have dd := dist_pos ne
  refine ⟨mem,?_,?_⟩
  · rw [←sub_pos,←stepRatio_mul]; exact mul_pos pos dd
  · intro z hz
    have bound := mul_le_mul_of_nonneg_right (value_gap_bound hz eq.le) dd.le
    rw [←stepRatio_mul c x y, mul_right_comm (stepRatio c x y)]
    exact bound

lemma RealUniqueStep.to_step {n S c} {x y : Vertex n} (h : RealUniqueStep S c x y) : RealStep S c x y :=
  step_of_best_positive h.1 h.best_eq h.2.1

/-- A feasible starting point admits a complete ordinary MRA run. Induct on
the number of points with strictly larger objective, not on tie choices. -/
lemma exists_terminal_walk {n : ℕ} (S : Finset (Vertex n)) (c : Fin n → ℝ) (x : Vertex n) (hx:x∈S) :
    ∃ z t, Walk S c x z t := by
  classical
  let above (x : Vertex n) := S.filter (fun z => value c x < value c z)
  suffices h : ∀ k (x : Vertex n), x∈S → (above x).card=k → ∃ z t, Walk S c x z t by
    exact h _ x hx rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x hx card
    by_cases opt : ∀ w∈S, value c w≤value c x
    · exact ⟨x,0,.stop hx opt⟩
    push Not at opt
    obtain ⟨w,hw,imp⟩ := opt
    have ne : x≠w := fun e => imp.ne (congrArg (value c) e)
    have wpos : 0<stepRatio c x w := div_pos (sub_pos.mpr imp) (dist_pos ne)
    have pos := wpos.trans_le (bestRatio_ge hw)
    have exists_best : ∃ y∈insert x S, bestRatio S c x=stepRatio c x y :=
      exists_mem_eq_sup' (insert_nonempty _ _) _
    obtain ⟨y,mem,eq⟩ := exists_best
    have yp : 0<stepRatio c x y := eq ▸ pos
    have hy : y∈S := by
      rcases mem_insert.mp mem with rfl|hs
      · simpa using yp
      · exact hs
    have step := step_of_best_positive hy eq yp
    have ss : above y ⊂ above x := by
      rw [ssubset_iff_subset_ne]
      constructor
      · intro w hw
        obtain ⟨mem,cmp⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨mem,step.2.1.trans cmp⟩
      · intro eq
        have e : y∈above x := mem_filter.mpr ⟨hy,step.2.1⟩
        rw [←eq] at e
        exact (lt_irrefl _ (mem_filter.mp e).2)
    obtain ⟨z,t,tail⟩ := ih _ (card ▸ card_lt_card ss) y hy rfl
    exact ⟨z,t+1,.move hx step tail⟩

private lemma Walk.prepend_prefix {n T V} {S : Finset (Vertex n)} {c : Fin n → ℝ}
    (x : ℕ → Vertex n) (hx:x 0∈S) (steps:∀ i<T, RealStep S c (x i) (x (i+1)))
    {z} (tail:Walk S c (x T) z V) : Walk S c (x 0) z (T+V) := by
  induction T generalizing x with
  | zero => simpa using tail
  | succ T ih =>
    have first := steps 0 (by omega)
    simpa only [Nat.succ_add] using Walk.move hx first
      (ih (fun i => x (i+1)) first.1 (fun i hi => steps (i+1) (by omega)) tail)

/-- The ordinary part of Proposition 2.1 allows nonterminal factor prefixes.
Extend each, merge complete runs at the literal costs, and retain `T+V` moves.
Unlike `unique_product_prefix`, this claim does not prescribe which factor
indices have been consumed when the product prefix ends. -/
theorem product_prefix {n m T V : ℕ} {S : Finset (Vertex n)} {U : Finset (Vertex m)}
    {c : Fin n → ℝ} {d : Fin m → ℝ} {x : ℕ → Vertex n} {y : ℕ → Vertex m}
    (hx:x 0∈S) (hy:y 0∈U)
    (xs:∀ i<T, RealStep S c (x i) (x (i+1))) (ys:∀ j<V, RealStep U d (y j) (y (j+1))) :
    ∃ w : ℕ → Vertex (n+m), w 0=Fin.append (x 0) (y 0) ∧ w 0∈prodSet S U ∧
      ∀ i<T+V, RealStep (prodSet S U) (Fin.append c d) (w i) (w (i+1)) := by
  have ht : x T∈S := by cases T with | zero => exact hx | succ T => exact (xs T (by omega)).1
  have hv : y V∈U := by cases V with | zero => exact hy | succ V => exact (ys V (by omega)).1
  obtain ⟨z,s,p⟩ := exists_terminal_walk S c (x T) ht
  obtain ⟨w,t,q⟩ := exists_terminal_walk U d (y V) hv
  obtain ⟨r,h0,_,hm,hs,_⟩ := (product_walk (p.prepend_prefix x hx xs) (q.prepend_prefix y hy ys)).to_run
  exact ⟨r,h0,hm,fun i hi => hs i (by omega)⟩

end Lemmata.MaximumRatioAugmentation
