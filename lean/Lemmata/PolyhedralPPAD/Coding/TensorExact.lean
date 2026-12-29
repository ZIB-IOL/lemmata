module

public import Lemmata.PolyhedralPPAD.Coding.Tensor

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Exact max-fractional distance of finite tensor products

Section 3.2, `thm:tensor`. We take the best constants in the binary inequalities
of `Tensor`, then split one coordinate at a time from a dependent product of sites.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Coding

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The manuscript hypotheses for one tensor factor, including the exclusion in `eq:mfd`. -/
structure TensorFactor {A : Type*} [Fintype A] (μ : A → ℝ) (Q : Set (Fam A F)) : Prop where
  pos : ∀ a, 0 < μ a
  total : ∑ a, μ a = 1
  diff : DiffClosed Q
  scalar : ScalarClosed Q
  nontrivial : Q ≠ {word 0}

section TwoSiteTypes

variable {A B : Type*} [Fintype A] [Fintype B] {μ : A → ℝ} {ν : B → ℝ}
  {Q : Set (Fam A F)} {R : Set (Fam B F)}

/-- A nonzero family has a site with positive probability of a nonzero symbol. -/
theorem TensorFactor.witness (h : TensorFactor μ Q) : ∃ p ∈ Q, ∃ a, 0 < dz (p a) := by
  by_contra! hzero
  apply h.nontrivial
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨h.diff.zero, fun p hp => ?_⟩
  funext a x
  have ha := h.diff.fam p hp a
  have hz : p a 0 = 1 := le_antisymm (ha.le_one 0) (sub_nonpos.mp (hzero p hp a))
  by_cases hx : x = 0
  · simp [word, hx, hz]
  · have hs : ∑ y ∈ univ.erase 0, p a y = 0 := by
      rw [sum_erase_eq_sub (mem_univ _), ha.2, hz, sub_self]
    have he := (sum_eq_zero_iff_of_nonneg (fun y _ => ha.1 y)).mp hs x (by simp [hx])
    simp [word, hx, he]

private lemma TensorFactor.mean_nonneg (h : TensorFactor μ Q) {p : Fam A F} (hp : p ∈ Q) :
    0 ≤ avg μ (fun a => dz (p a)) :=
  sum_nonneg fun a _ => mul_nonneg (h.pos a).le (sub_nonneg.mpr ((h.diff.fam p hp a).le_one 0))

/-- The minimum site mass is admissible, and a nonzero site bounds every constant above.
Taking the supremum preserves all the site inequalities. -/
theorem TensorFactor.best (h : TensorFactor μ Q) :
    0 < mfd μ Q ∧ IsGreatest {d | DistConst μ Q d} (mfd μ Q) := by
  obtain ⟨p, hp, a, ha⟩ := h.witness
  have hb : BddAbove {d | DistConst μ Q d} :=
    ⟨avg μ (fun j => dz (p j)) / dz (p a), fun _ hd => (le_div_iff₀ ha).mpr (hd p hp a)⟩
  obtain ⟨b, _, hmin⟩ := exists_min_image univ μ ⟨a, mem_univ a⟩
  have hmin' : DistConst μ Q (μ b) := by
    intro q hq i
    have hz (j) : 0 ≤ dz (q j) := sub_nonneg.mpr ((h.diff.fam q hq j).le_one 0)
    exact (mul_le_mul_of_nonneg_right (hmin i (mem_univ i)) (hz i)).trans
      (single_le_sum (f := fun j => μ j * dz (q j))
        (fun j _ => mul_nonneg (h.pos j).le (hz j)) (mem_univ i))
  refine ⟨(h.pos b).trans_le (le_csSup hb hmin'), ?_, fun _ hd => le_csSup hb hd⟩
  intro q hq i
  have hi : 0 ≤ dz (q i) := sub_nonneg.mpr ((h.diff.fam q hq i).le_one 0)
  rcases hi.eq_or_lt with hz | hz
  · rw [← hz, mul_zero]
    exact h.mean_nonneg hq
  · exact (le_div_iff₀ hz).mp (csSup_le ⟨_, hmin'⟩ fun _ hd =>
      (le_div_iff₀ hz).mpr (hd q hq i))

-- Absorb one family of ratio tests, also when the other mean vanishes.
private lemma TensorFactor.bound_scaled (h : TensorFactor μ Q) {d c : ℝ} (hc : 0 ≤ c)
    (ht : ∀ p ∈ Q, ∀ i, d * dz (p i) ≤ avg μ (fun j => dz (p j)) * c) :
    d ≤ mfd μ Q * c := by
  rcases hc.eq_or_lt with rfl | hc
  · obtain ⟨p, hp, i, hi⟩ := h.witness
    apply le_of_mul_le_mul_right _ hi
    simpa only [mul_zero, zero_mul] using ht p hp i
  · apply (div_le_iff₀ hc).mp
    apply h.best.2.2
    intro p hp i
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hc).mpr (ht p hp i)

/-- The binary product retains full support, normalization, both closures and
nontriviality. The witness is the product of two nonzero families. -/
theorem TensorFactor.prod (h : TensorFactor μ Q) (k : TensorFactor ν R) :
    TensorFactor (pmeas μ ν) (tensor Q R) := by
  obtain ⟨p, hp, a, ha⟩ := h.witness
  obtain ⟨q, hq, b, hb⟩ := k.witness
  let : Nonempty A := ⟨a⟩
  refine ⟨fun x => mul_pos (h.pos x.1) (k.pos x.2), ?_, tensor_diffClosed h.diff k.diff,
    tensor_scalarClosed h.scalar k.scalar, ?_⟩
  · simp only [pmeas, Fintype.sum_prod_type, ← mul_sum, k.total, mul_one, h.total]
  · intro he
    have hm := famProd_mem_tensor h.diff.convex k.diff.convex h.scalar k.scalar hp hq
      (h.diff.fam p hp) (k.diff.fam q hq)
    have hz : 0 < dz (famProd p q (a, b)) := by
      rw [famProd, dz_famProd _ _ (h.diff.fam p hp a) (k.diff.fam q hq b)]
      exact mul_pos ha hb
    rw [he, Set.mem_singleton_iff] at hm
    simp [hm, dz, word] at hz

/-- Binary numerical equality in `thm:tensor`. Each use of `bound_scaled` takes the
best constant for one factor without assuming the infimum is attained. -/
theorem tensor_mfd (h : TensorFactor μ Q) (k : TensorFactor ν R) :
    mfd (pmeas μ ν) (tensor Q R) = mfd μ Q * mfd ν R := by
  apply IsGreatest.csSup_eq
  refine ⟨tensor_distConst (fun a => (h.pos a).le) k.best.1.le h.best.2.1 k.best.2.1, ?_⟩
  intro d hd
  apply h.bound_scaled k.best.1.le
  intro p hp a
  rw [mul_comm _ (mfd ν R)]
  apply k.bound_scaled (h.mean_nonneg hp)
  intro q hq b
  rw [mul_assoc, mul_comm _ (avg μ _)]
  exact tensor_sharp h.diff.convex k.diff.convex h.scalar k.scalar hd hp hq
    (h.diff.fam p hp) (k.diff.fam q hq) a b

-- Reindex the sites by a bijection which matches both the masses and the families.
private theorem TensorFactor.reindex (h : TensorFactor ν R) (e : A ≃ B)
    (hμ : ∀ a, μ a = ν (e a))
    (hQ : ∀ p : Fam B F, (fun a => p (e a)) ∈ Q ↔ p ∈ R) :
    TensorFactor μ Q ∧ mfd μ Q = mfd ν R := by
  have mem (p : Fam A F) : p ∈ Q ↔ (fun b => p (e.symm b)) ∈ R := by
    simpa only [e.symm_apply_apply] using hQ (fun b => p (e.symm b))
  have havg (p : Fam B F) :
      avg μ (fun a => dz (p (e a))) = avg ν (fun b => dz (p b)) :=
    Fintype.sum_equiv e _ _ fun a => by rw [hμ]
  constructor
  · refine ⟨fun a => (hμ a).symm ▸ h.pos (e a), (Fintype.sum_equiv e μ ν hμ).trans h.total,
      ⟨?_, ?_, (mem _).mpr h.diff.zero, ?_⟩, ?_, ?_⟩
    · intro p hp a
      simpa only [e.symm_apply_apply] using h.diff.fam _ ((mem p).mp hp) (e a)
    · intro p hp q hq s t hs ht hst
      exact (mem _).mpr (h.diff.convex ((mem p).mp hp) ((mem q).mp hq) hs ht hst)
    · intro p hp q hq
      exact (mem _).mpr (h.diff.sub _ ((mem p).mp hp) _ ((mem q).mp hq))
    · intro p hp c
      exact (mem _).mpr (h.scalar _ ((mem p).mp hp) c)
    · obtain ⟨p, hp, b, hb⟩ := h.witness
      intro he
      have hz := (hQ p).mpr hp
      rw [he, Set.mem_singleton_iff] at hz
      have hz' := congrFun hz (e.symm b)
      simp only [e.apply_symm_apply] at hz'
      simp [hz', dz, word] at hb
  · unfold mfd
    congr 1
    ext d
    constructor
    · intro hd p hp b
      rw [← havg p]
      simpa only [e.apply_symm_apply] using hd _ ((hQ p).mpr hp) (e.symm b)
    · intro hd p hp a
      have hi := hd _ ((mem p).mp hp) (e a)
      rw [← havg] at hi
      simpa only [e.symm_apply_apply] using hi

end TwoSiteTypes

section Finite

variable {J : Type*} [DecidableEq J] {I : J → Type*}

/-- Site families on the dependent product, tested on every coordinate fibre.
With no axes, the single site still carries a probability law. -/
def tensorPi (Q : ∀ j, Set (Fam (I j) F)) : Set (Fam (∀ j, I j) F) :=
  {p | (∀ x, IsProb (p x)) ∧ ∀ j x, (fun a => p (Function.update x j a)) ∈ Q j}

/-- When the index type is nonempty, the fibre constraints imply that every site law
is a probability law. -/
theorem tensorPi_mem_iff [Nonempty J] {Q : ∀ j, Set (Fam (I j) F)}
    (h : ∀ j, DiffClosed (Q j)) (p : Fam (∀ j, I j) F) :
    p ∈ tensorPi Q ↔ ∀ j x, (fun a => p (Function.update x j a)) ∈ Q j := by
  obtain ⟨j⟩ := ‹Nonempty J›
  refine ⟨fun hp => hp.2, fun hp => ⟨fun x => ?_, hp⟩⟩
  simpa only [Function.update_eq_self] using (h j).fam _ (hp j x) (x j)

omit [Field F] [DecidableEq F] in
/-- Splitting off one axis gives exactly the binary tensor, in both directions. -/
private theorem tensorPi_split (Q : ∀ j, Set (Fam (I j) F)) (j : J) (a₀ : I j)
    (p : Fam (I j × (∀ k : {k // k ≠ j}, I k)) F) :
    (fun x => p (Equiv.piSplitAt j I x)) ∈ tensorPi Q ↔
      p ∈ tensor (Q j) (tensorPi (fun k : {k // k ≠ j} => Q k)) := by
  let e := Equiv.piSplitAt j I
  have head (x : ∀ k, I k) (a : I j) :
      e (Function.update x j a) = (a, (e x).2) := by
    refine Prod.ext (Function.update_self _ _ _) ?_
    funext k
    exact Function.update_of_ne k.property _ _
  have tail (x : ∀ k, I k) (k : J) (hk : k ≠ j) (b : I k) :
      e (Function.update x k b) = ((e x).1, Function.update (e x).2 ⟨k, hk⟩ b) := by
    refine Prod.ext (Function.update_of_ne hk.symm _ _) ?_
    funext l
    change Function.update x k b l.val = Function.update (e x).2 ⟨k, hk⟩ b l
    by_cases hl : l = ⟨k, hk⟩
    · subst l
      simp only [Function.update_self]
    · rw [Function.update_of_ne hl]
      exact Function.update_of_ne (fun he => hl (Subtype.ext he)) _ _
  change (fun x => p (e x)) ∈ tensorPi Q ↔ _
  constructor
  · rintro ⟨hprob, hf⟩
    constructor
    · intro y
      simpa only [head, e.apply_symm_apply] using hf j (e.symm (a₀, y))
    · intro a
      refine ⟨fun y => ?_, fun k y => ?_⟩
      · simpa only [e.apply_symm_apply] using hprob (e.symm (a, y))
      · simpa only [tail _ k k.property, e.apply_symm_apply] using hf k (e.symm (a, y))
  · rintro ⟨hl, hr⟩
    refine ⟨fun x => (hr (e x).1).1 (e x).2, fun k x => ?_⟩
    by_cases hk : k = j
    · subst k
      simpa only [head] using hl (e x).2
    · simpa only [tail _ k hk] using (hr (e x).1).2 ⟨k, hk⟩ (e x).2

variable [Fintype J]

/-- Product measure on a finite dependent product of site sets. -/
def pmeasPi (μ : ∀ j, I j → ℝ) (x : ∀ j, I j) : ℝ := ∏ j, μ j (x j)

variable [∀ j, Fintype (I j)] {μ : ∀ j, I j → ℝ} {Q : ∀ j, Set (Fam (I j) F)}

-- The empty product is the full probability simplex on a single site.
private theorem tensorPi_empty [IsEmpty J] :
    TensorFactor (pmeasPi μ) (tensorPi Q) ∧ mfd (pmeasPi μ) (tensorPi Q) = 1 := by
  let : Unique (∀ j, I j) := Pi.uniqueOfIsEmpty I
  have mass (x : ∀ j, I j) : pmeasPi μ x = 1 := Fintype.prod_empty _
  have mem (p : Fam (∀ j, I j) F) : p ∈ tensorPi Q ↔ ∀ x, IsProb (p x) :=
    ⟨fun hp => hp.1, fun hp => ⟨hp, fun j => isEmptyElim j⟩⟩
  have point (c : F) : word (fun _ => c) ∈ tensorPi Q := by
    refine (mem _).mpr fun x => ⟨fun a => ?_, by simp [word]⟩
    simp only [word]
    split_ifs <;> norm_num
  have h : TensorFactor (pmeasPi μ) (tensorPi Q) := by
    refine ⟨fun x => by rw [mass]; exact zero_lt_one, by rw [Fintype.sum_unique, mass],
      ⟨fun _ hp => hp.1, ?_, point 0, ?_⟩, ?_, ?_⟩
    · intro p hp q hq s t hs ht hst
      refine (mem _).mpr fun x => ⟨fun a => ?_, ?_⟩
      · exact add_nonneg (mul_nonneg hs ((hp.1 x).1 a)) (mul_nonneg ht ((hq.1 x).1 a))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
          (hp.1 x).2, (hq.1 x).2, mul_one, hst]
    · intro p hp q hq
      exact (mem _).mpr fun x => isProb_lawSub (hp.1 x) (hq.1 x)
    · intro p hp c
      refine (mem _).mpr fun x => ⟨fun a => sum_nonneg fun y _ => ?_, ?_⟩
      · split_ifs
        · exact (hp.1 x).1 _
        · exact le_rfl
      · unfold famScale lawScale
        rw [sum_comm]
        simp [(hp.1 x).2]
    · intro he
      have hw := point 1
      rw [he, Set.mem_singleton_iff] at hw
      have hx := congrFun (congrFun hw default) 0
      simp [word] at hx
  refine ⟨h, IsGreatest.csSup_eq ⟨?_, ?_⟩⟩
  · intro p _ x
    rw [avg, Fintype.sum_unique, mass, Subsingleton.elim x default]
  · intro d hd
    simpa [avg, Fintype.sum_unique, mass, dz, word] using hd _ (point 1) default

/-- The finite tensor retains all factor hypotheses and its distance is the
product of the factor distances. The induction removes an arbitrary axis. -/
theorem tensorPi_exact {J : Type*} [DecidableEq J] [Fintype J] {I : J → Type*}
    [∀ j, Fintype (I j)] {μ : ∀ j, I j → ℝ} {Q : ∀ j, Set (Fam (I j) F)}
    (h : ∀ j, TensorFactor (μ j) (Q j)) :
    TensorFactor (pmeasPi μ) (tensorPi Q) ∧
      mfd (pmeasPi μ) (tensorPi Q) = ∏ j, mfd (μ j) (Q j) := by
  cases isEmpty_or_nonempty J with
  | inl _ =>
    rw [Fintype.prod_empty]
    exact tensorPi_empty
  | inr hn =>
    obtain ⟨j⟩ := hn
    obtain ⟨_, _, a, _⟩ := (h j).witness
    let K := {k : J // k ≠ j}
    let μ' := fun k : K => μ k
    let Q' := fun k : K => Q k
    obtain ⟨ht, ht'⟩ := tensorPi_exact (I := fun k : K => I k)
      (μ := μ') (Q := Q') (fun k => h k)
    have hμ (x : ∀ k, I k) :
        pmeasPi μ x = pmeas (μ j) (pmeasPi μ') (Equiv.piSplitAt j I x) :=
      Fintype.prod_eq_mul_prod_subtype_ne (fun k => μ k (x k)) j
    obtain ⟨hf, hf'⟩ := ((h j).prod ht).reindex (Equiv.piSplitAt j I) hμ
      (tensorPi_split Q j a)
    refine ⟨hf, hf'.trans ?_⟩
    rw [tensor_mfd (h j) ht, ht']
    exact (Fintype.prod_eq_mul_prod_subtype_ne (fun k => mfd (μ k) (Q k)) j).symm
termination_by Fintype.card J
decreasing_by exact Fintype.card_subtype_lt (x := j) (fun hj => hj rfl)

/-- `thm:tensor`, for any finite index type and possibly different site sets,
site measures and sets of families at each coordinate. -/
theorem tensorPi_mfd (h : ∀ j, TensorFactor (μ j) (Q j)) :
    mfd (pmeasPi μ) (tensorPi Q) = ∏ j, mfd (μ j) (Q j) :=
  (tensorPi_exact h).2

end Finite

end Lemmata.PolyhedralPPAD.Coding
