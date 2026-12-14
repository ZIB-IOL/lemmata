module

public import Lemmata.MaximumRatioAugmentation.Results

@[expose] public section

/-! A Cartesian product of two prescribed ordinary real MRA walks admits a merge
of their lengths. No separation of ties or rescaling of the factor costs. -/
namespace Lemmata.MaximumRatioAugmentation
open Finset

/-- A finite list of legal steps, including feasibility and optimality at the end. -/
inductive Walk {n} (S : Finset (Vertex n)) (c : Fin n → ℝ) : Vertex n → Vertex n → ℕ → Prop
  | stop {x} (mem : x∈S) (optimal : ∀ z∈S, value c z≤value c x) : Walk S c x x 0
  | move {x y z t} (mem : x∈S) (step : RealStep S c x y) (tail : Walk S c y z t) : Walk S c x z (t+1)

lemma Walk.of_run {n} {S : Finset (Vertex n)} {c : Fin n → ℝ} (x : ℕ → Vertex n) (T : ℕ)
    (mem : x 0∈S) (hs : ∀ i<T, RealStep S c (x i) (x (i+1))) (endpt : ∀ z∈S, value c z≤value c (x T)) :
    Walk S c (x 0) (x T) T := by
  induction T generalizing x with
  | zero => exact .stop mem endpt
  | succ T ih => exact .move mem (hs 0 (by omega)) (ih (fun i => x (i+1)) (hs 0 (by omega)).1 (fun i hi => hs (i+1) (by omega)) endpt)

lemma Walk.to_run {n} {S : Finset (Vertex n)} {c : Fin n → ℝ} {a z T} (h : Walk S c a z T) :
    ∃ x : ℕ → Vertex n, x 0=a ∧ x T=z ∧ x 0∈S ∧ (∀ i<T, RealStep S c (x i) (x (i+1))) ∧ (∀ w∈S, value c w≤value c (x T)) := by
  induction h with
  | stop hm ho => exact ⟨fun _ => _,rfl,rfl,hm,by simp,ho⟩
  | @move x y z t hm hs tail ih =>
    obtain ⟨p,h0,hz,_,ps,po⟩ := ih
    let f : ℕ → Vertex _ := fun i => match i with | 0 => x | j+1 => p j
    refine ⟨f,rfl,hz,hm,?_,po⟩
    intro i hi; cases i with
    | zero => simpa [f,h0] using hs
    | succ i => exact ps i (by omega)

def prodSet {n m} (S : Finset (Vertex n)) (U : Finset (Vertex m)) : Finset (Vertex (n+m)) :=
  (S ×ˢ U).image (fun p => Fin.append p.1 p.2)
private lemma join_mem {n m} {S : Finset (Vertex n)} {U : Finset (Vertex m)} {a b} (ha:a∈S) (hb:b∈U) :
    Fin.append a b∈prodSet S U := mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩
@[simp] lemma join_value {n m} (c : Fin n → ℝ) (d : Fin m → ℝ) (a b) : value (Fin.append c d) (Fin.append a b)=value c a+value d b := by simp [value,Fin.sum_univ_add]
@[simp] lemma join_dist {n m} (a x : Vertex n) (b y : Vertex m) : hamming (Fin.append a b) (Fin.append x y)=hamming a x+hamming b y := by simp [hamming,Fin.sum_univ_add]

private def Bound {n} (S : Finset (Vertex n)) (c : Fin n → ℝ) (x : Vertex n) (r : ℝ) :=
  ∀ y∈S, value c y-value c x≤r*hamming x y
private noncomputable def price {n} (c : Fin n → ℝ) (x y : Vertex n) := (value c y-value c x)/(hamming x y : ℝ)
private lemma price_data {n} {S : Finset (Vertex n)} {c x y} (hs:RealStep S c x y) :
    0<price c x y ∧ value c y-value c x=price c x y*hamming x y ∧ Bound S c x (price c x y) := by
  have hd : (0:ℝ)<hamming x y := by exact_mod_cast hamming_pos (fun e => hs.2.1.ne (congrArg (value c) e))
  refine ⟨div_pos (sub_pos.mpr hs.2.1) hd,(div_mul_cancel₀ _ hd.ne').symm,?_⟩
  intro z hz; unfold price; rw [div_mul_eq_mul_div,le_div_iff₀ hd]; exact hs.2.2 z hz
private lemma Bound.mono {n} {S : Finset (Vertex n)} {c x r s} (h : Bound S c x r) (le:r≤s) : Bound S c x s :=
  fun y hy => (h y hy).trans (mul_le_mul_of_nonneg_right le (by positivity))
private lemma opt_bound {n} {S : Finset (Vertex n)} {c x r} (h : ∀ z∈S,value c z≤value c x) (hr:0≤r) : Bound S c x r :=
  fun z hz => (sub_nonpos.mpr (h z hz)).trans (mul_nonneg hr (by positivity))
private lemma join_step {n m} {S : Finset (Vertex n)} {U : Finset (Vertex m)} {c d a b a' b' r}
    (ha:a'∈S) (hb:b'∈U) (A:Bound S c a r) (B:Bound U d b r)
    (gainpos:0<(value c a'-value c a)+(value d b'-value d b))
    (eq:(value c a'-value c a)+(value d b'-value d b)=r*((hamming a a':ℝ)+hamming b b')) :
    RealStep (prodSet S U) (Fin.append c d) (Fin.append a b) (Fin.append a' b') := by
  refine ⟨join_mem ha hb,by simp; linarith,?_⟩
  intro w hw; obtain ⟨⟨z,v⟩,hm,rfl⟩ := mem_image.mp hw; obtain ⟨hz,hv⟩ := mem_product.mp hm
  simp only [join_dist,join_value,Nat.cast_add]
  have allbound := add_le_add (A z hz) (B v hv)
  have hh : value c z+value d v-(value c a+value d b) ≤ r*((hamming a z:ℝ)+hamming b v) := by linarith only [allbound, mul_add r (hamming a z:ℝ) (hamming b v:ℝ)]
  have he : value c a'+value d b'-(value c a+value d b)=r*((hamming a a':ℝ)+hamming b b') := by linarith only [eq]
  rw [he]; simpa only [mul_assoc,mul_comm ((hamming a z:ℝ)+hamming b v)] using mul_le_mul_of_nonneg_right hh (show 0≤(hamming a a':ℝ)+hamming b b' by positivity)
private lemma leftStep {n m} {S : Finset (Vertex n)} {U : Finset (Vertex m)} {c d a b a'}
    (hs : RealStep S c a a') (hb:b∈U) (ub:Bound U d b (price c a a')) : RealStep (prodSet S U) (Fin.append c d) (Fin.append a b) (Fin.append a' b) := by
  obtain ⟨_,eq,bd⟩ := price_data hs
  exact join_step hs.1 hb bd ub (by linarith [hs.2.1]) (by simpa [hamming] using eq)
private lemma rightStep {n m} {S : Finset (Vertex n)} {U : Finset (Vertex m)} {c d a b b'}
    (hs : RealStep U d b b') (ha:a∈S) (ub:Bound S c a (price d b b')) : RealStep (prodSet S U) (Fin.append c d) (Fin.append a b) (Fin.append a b') := by
  obtain ⟨_,eq,bd⟩ := price_data hs
  exact join_step ha hs.1 ub bd (by linarith [hs.2.1]) (by simpa [hamming] using eq)

/-- `lem:productsN`: interleave positive maximizing moves; after one factor
terminates its possible gains are nonpositive. -/
theorem product_walk {n m} {S : Finset (Vertex n)} {U : Finset (Vertex m)} {c d a z b w T V}
    (p : Walk S c a z T) (q : Walk U d b w V) :
    Walk (prodSet S U) (Fin.append c d) (Fin.append a b) (Fin.append z w) (T+V) := by
  induction p generalizing b w V with
  | stop ha oa =>
    induction q with
    | stop hb ob =>
      apply Walk.stop (join_mem ha hb); intro v hv; obtain ⟨⟨x,y⟩,hm,rfl⟩ := mem_image.mp hv
      simpa using add_le_add (oa x (mem_product.mp hm).1) (ob y (mem_product.mp hm).2)
    | move hb hs _ ih => simpa only [Nat.zero_add] using Walk.move (join_mem ha hb) (rightStep hs ha (opt_bound oa (price_data hs).1.le)) (by simpa only [Nat.zero_add] using ih)
  | @move a a' z t ha hs tail ih =>
    induction q with
    | stop hb ob => exact .move (join_mem ha hb) (leftStep hs hb (opt_bound ob (price_data hs).1.le)) (ih (.stop hb ob))
    | @move b b' w v hb ht tailb ihb =>
      by_cases le : price d b b' ≤ price c a a'
      · simpa only [Nat.succ_add] using Walk.move (join_mem ha hb) (leftStep hs hb ((price_data ht).2.2.mono le)) (ih (.move hb ht tailb))
      · exact .move (join_mem ha hb) (rightStep ht ha ((price_data hs).2.2.mono (le_of_not_ge le))) ihb

def lengths (n : ℕ) : Set ℕ := {T | ∃ (S : Finset (Vertex n)) (c : Fin n → ℝ) (a z : Vertex n), Walk S c a z T}
noncomputable def maxLength (n : ℕ) := sSup (lengths n)
lemma lengths_bdd (n) : BddAbove (lengths n) := by
  refine ⟨2^n,?_⟩; rintro T ⟨_,_,_,_,p⟩; obtain ⟨_,_,_,_,hs,_⟩ := p.to_run; have := run_cardinality hs; omega
lemma lengths_nonempty (n) : (lengths n).Nonempty := by
  let x : Vertex n := fun _ => false
  exact ⟨0,{x},0,x,x,.stop (by simp) (by simp)⟩
lemma maxLength_zero : maxLength 0=0 := by
  obtain ⟨_,_,_,_,p⟩ := Nat.sSup_mem (lengths_nonempty 0) (lengths_bdd 0)
  obtain ⟨_,_,_,_,hs,_⟩ := p.to_run; have hh := run_cardinality hs
  change maxLength 0+1≤2^0 at hh; omega

theorem maxLength_superadditive (n m) : maxLength n+maxLength m≤maxLength (n+m) := by
  obtain ⟨S,c,a,z,p⟩ := Nat.sSup_mem (lengths_nonempty n) (lengths_bdd n)
  obtain ⟨U,d,b,w,q⟩ := Nat.sSup_mem (lengths_nonempty m) (lengths_bdd m)
  exact le_csSup (lengths_bdd _) ⟨_,_,_,_,product_walk p q⟩
end Lemmata.MaximumRatioAugmentation
