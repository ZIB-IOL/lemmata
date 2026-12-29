module

public import Lemmata.PolyhedralPPAD.Logical.Uniform

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# A common denominator of the compiled programs, uniform in `m`

The replication factor `K` is
polynomial if all coefficients of the field program have a common denominator that does not
depend on `m`.

* `QD d q`: `q · d` is an integer.
* `Aff.DenDvd A d`, `Prog.DenDvd P d`: every coefficient (`pt`, `av`, `sc`, `cst`) of an
  affine map, of a program, is in `(1/d)ℤ`.
* `shapeDen`: a common denominator of a form, read off its shape and its constant average.
* `progDen N e`: the product of the `shapeDen` of the instructions and outputs of `prog3 N e`
  at `m = 1`. **`prog3_den`**: for every `m > 0`, `prog3 (m := m) N e` has common denominator
  `progDen N e`. This uses `compile3_shape`, `compile3_cAvg` and `compile3_CC`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Logical

/-- `q · d` is an integer. -/
def QD (d : ℕ) (q : ℚ) : Prop := ∃ z : ℤ, q * d = z

namespace QD

lemma of_den_dvd {d : ℕ} {q : ℚ} (h : q.den ∣ d) : QD d q := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨q.num * t, ?_⟩
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

lemma den_dvd {d : ℕ} {q : ℚ} (h : QD d q) (hd : 0 < d) : q.den ∣ d := by
  obtain ⟨z, hz⟩ := h
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hq : q = (z : ℚ) / (d : ℤ) := by rw [← hz]; push_cast; field_simp
  have := Rat.den_dvd z d
  rw [Rat.divInt_eq_div] at this
  rw [hq]
  exact_mod_cast this

lemma int (d : ℕ) (z : ℤ) : QD d z := ⟨z * d, by push_cast; ring⟩

lemma zero (d : ℕ) : QD d 0 := ⟨0, by simp⟩

lemma add {d : ℕ} {a b : ℚ} (ha : QD d a) (hb : QD d b) : QD d (a + b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  exact ⟨x + y, by push_cast; rw [← hx, ← hy]; ring⟩

lemma neg {d : ℕ} {a : ℚ} (ha : QD d a) : QD d (-a) := by
  obtain ⟨x, hx⟩ := ha
  exact ⟨-x, by push_cast; rw [← hx]; ring⟩

lemma sub {d : ℕ} {a b : ℚ} (ha : QD d a) (hb : QD d b) : QD d (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

lemma mul {d d' : ℕ} {a b : ℚ} (ha : QD d a) (hb : QD d' b) : QD (d * d') (a * b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  exact ⟨x * y, by push_cast; rw [← hx, ← hy]; ring⟩

lemma mul_int {d : ℕ} {a : ℚ} (ha : QD d a) (z : ℤ) : QD d (z * a) := by
  simpa using (int 1 z).mul ha

lemma dvd {d d' : ℕ} {a : ℚ} (ha : QD d a) (h : d ∣ d') : QD d' a := by
  obtain ⟨t, rfl⟩ := h
  obtain ⟨x, hx⟩ := ha
  exact ⟨x * t, by push_cast; rw [← hx]; ring⟩

/-- Multiplying by `k` removes a factor `k` from the denominator. -/
lemma natMul {d k : ℕ} {a : ℚ} (ha : QD (d * k) a) : QD d (k * a) := by
  obtain ⟨x, hx⟩ := ha
  exact ⟨x, by rw [← hx]; push_cast; ring⟩

/-- Dividing by `k` adds a factor `k` to the denominator. -/
lemma natInv {d k : ℕ} {a : ℚ} (ha : QD d a) (hk : 0 < k) : QD (d * k) ((k : ℚ)⁻¹ * a) := by
  obtain ⟨x, hx⟩ := ha
  have : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  exact ⟨x, by rw [← hx]; push_cast; field_simp⟩

lemma sum {ι : Type*} (s : Finset ι) {d : ℕ} {f : ι → ℚ} (h : ∀ i ∈ s, QD d (f i)) :
    QD d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero d
  | insert j s hj ih =>
    rw [sum_insert hj]
    exact (h j (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

end QD

variable {m nIn nSc : ℕ}

/-- Every coefficient of `A` is in `(1/d)ℤ`. -/
def Aff.DenDvd {N : ℕ} (A : Aff m N nSc) (d : ℕ) : Prop :=
  (∀ s, QD d (A.pt s) ∧ QD d (A.av s)) ∧ (∀ k, QD d (A.sc k)) ∧ ∀ i, QD d (A.cst i)

lemma Aff.DenDvd.dvd {N : ℕ} {A : Aff m N nSc} {d d' : ℕ} (h : A.DenDvd d) (hd : d ∣ d') :
    A.DenDvd d' :=
  ⟨fun s => ⟨(h.1 s).1.dvd hd, (h.1 s).2.dvd hd⟩, fun k => (h.2.1 k).dvd hd,
    fun i => (h.2.2 i).dvd hd⟩

/-- Every coefficient of `P` is in `(1/d)ℤ`. -/
def Prog.DenDvd {nOut : ℕ} (P : Prog m nIn nSc nOut) (d : ℕ) : Prop :=
  (∀ j, (P.inp j).DenDvd d) ∧ ∀ k, (P.out k).DenDvd d

/-- A common denominator of a form on `n` slots with shape `A` and constant `c`. -/
def shapeDen (A : Shape nSc) (c : ℚ) (n : ℕ) : ℕ :=
  ((range n).lcm fun s => Nat.lcm (A.1 s).den (A.2.1 s).den) *
    (univ.lcm fun k => (A.2.2 k).den) * c.den

lemma shapeDen_pos (A : Shape nSc) (c : ℚ) (n : ℕ) : 0 < shapeDen A c n := by
  unfold shapeDen
  refine Nat.mul_pos (Nat.mul_pos ?_ ?_) c.den_pos
  · refine Nat.pos_of_ne_zero fun h => ?_
    rw [Finset.lcm_eq_zero_iff] at h
    obtain ⟨s, -, hs⟩ := h
    exact (Nat.lcm_ne_zero (A.1 s).den_nz (A.2.1 s).den_nz) hs
  · refine Nat.pos_of_ne_zero fun h => ?_
    rw [Finset.lcm_eq_zero_iff] at h
    obtain ⟨k, -, hk⟩ := h
    exact (A.2.2 k).den_nz hk

lemma Form.cst_eq_cAvg (hm : 0 < m) {F : Form m nSc} (hF : F.CC) (i : Fin m) :
    F.cst i = F.cAvg := by
  have : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold Form.cAvg
  rw [sum_congr rfl fun j _ => hF j i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem toAff_den (hm : 0 < m) {F : Form m nSc} (hF : F.CC) (n : ℕ) :
    (F.toAff n).DenDvd (shapeDen F.shape F.cAvg n) := by
  unfold shapeDen
  refine ⟨fun s => ⟨?_, ?_⟩, fun k => ?_, fun i => ?_⟩
  · refine QD.of_den_dvd ?_
    refine ((Nat.dvd_lcm_left _ (F.av s).den).trans ?_).trans
      ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
    exact Finset.dvd_lcm (s := range n) (f := fun s => Nat.lcm (F.pt s).den (F.av s).den)
      (mem_range.2 s.isLt)
  · refine QD.of_den_dvd ?_
    refine ((Nat.dvd_lcm_right (F.pt s).den _).trans ?_).trans
      ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
    exact Finset.dvd_lcm (s := range n) (f := fun s => Nat.lcm (F.pt s).den (F.av s).den)
      (mem_range.2 s.isLt)
  · refine QD.of_den_dvd ?_
    exact (Finset.dvd_lcm (s := univ) (f := fun k => (F.sc k).den) (mem_univ k)).trans
      ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
  · refine QD.of_den_dvd ?_
    show (F.cst i).den ∣ _
    rw [Form.cst_eq_cAvg hm hF i]
    exact dvd_mul_left _ _

/-- The product of the denominators of a program's instructions and outputs. -/
noncomputable def listDen (ins : List (Form m nSc)) (outs : Fin 3 → Form m nSc) : ℕ :=
  (∏ j : Fin ins.length, shapeDen (ins.get j).shape (ins.get j).cAvg (nIn + j)) *
    ∏ k, shapeDen (outs k).shape (outs k).cAvg (nIn + ins.length)

lemma prod_get_map {α α' β : Type} (f : α → β) (f' : α' → β) (g : β → ℕ → ℕ) (l : List α)
    (l' : List α') (h : l.map f = l'.map f') :
    ∏ j : Fin l.length, g (f (l.get j)) j.val = ∏ j : Fin l'.length, g (f' (l'.get j)) j.val := by
  have hl : l.length = l'.length := by simpa using congrArg List.length h
  have key : ∀ j : Fin l.length, f (l.get j) = f' (l'.get (Fin.cast hl j)) := by
    intro j
    have hj' : j.val < l'.length := by rw [← hl]; exact j.isLt
    have := congrArg (fun x => x[j.val]?) h
    simp only [List.getElem?_map, List.getElem?_eq_getElem j.isLt,
      List.getElem?_eq_getElem hj', Option.map_some, Option.some.injEq] at this
    exact this
  rw [← Equiv.prod_comp (finCongr hl).symm]
  refine prod_congr rfl fun j _ => ?_
  rw [key]; rfl

/-- **The common denominator of `prog3 N e`**, computed at `m = 1`. -/
noncomputable def progDen (N : ℕ) (e : Fin 3 → Calc nIn nSc) : ℕ :=
  listDen (nIn := nIn) (compile3 (m := 1) N e).1 (compile3 (m := 1) N e).2

lemma listDen_pos (ins : List (Form m nSc)) (outs : Fin 3 → Form m nSc) :
    0 < listDen (nIn := nIn) ins outs := by
  unfold listDen
  exact Nat.mul_pos (prod_pos fun j _ => shapeDen_pos _ _ _)
    (prod_pos fun k _ => shapeDen_pos _ _ _)

lemma progDen_pos (N : ℕ) (e : Fin 3 → Calc nIn nSc) : 0 < progDen N e := listDen_pos _ _

/-- The denominator product does not depend on `m > 0`. -/
lemma listDen_uniform (N : ℕ) (e : Fin 3 → Calc nIn nSc) {m m' : ℕ} (hm : 0 < m)
    (hm' : 0 < m') :
    listDen (nIn := nIn) (compile3 (m := m) N e).1 (compile3 (m := m) N e).2 =
      listDen (nIn := nIn) (compile3 (m := m') N e).1 (compile3 (m := m') N e).2 := by
  obtain ⟨hs, ho⟩ := compile3_shape (nIn := nIn) N e (m := m) (m' := m')
  obtain ⟨hc, hco⟩ := compile3_cAvg (nIn := nIn) N e hm hm'
  have hl : (compile3 (m := m) N e).1.length = (compile3 (m := m') N e).1.length := by
    simpa using congrArg List.length hs
  have hsc : (compile3 (m := m) N e).1.map (fun F => (F.shape, F.cAvg)) =
      (compile3 (m := m') N e).1.map (fun F => (F.shape, F.cAvg)) := by
    apply List.ext_getElem (by simp [hl])
    intro j h1 h2
    simp only [List.getElem_map]
    have h1' : j < (compile3 (m := m) N e).1.length := by simpa using h1
    have h2' : j < (compile3 (m := m') N e).1.length := by simpa using h2
    have a := congrArg (fun x => x[j]?) hs
    have b := congrArg (fun x => x[j]?) hc
    simp only [List.getElem?_map, List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2',
      Option.map_some, Option.some.injEq] at a b
    rw [a, b]
  unfold listDen
  congr 1
  · exact prod_get_map (fun F : Form m nSc => (F.shape, F.cAvg))
      (fun F : Form m' nSc => (F.shape, F.cAvg))
      (fun (p : Shape nSc × ℚ) (j : ℕ) => shapeDen p.1 p.2 (nIn + j)) _ _ hsc
  · refine prod_congr rfl fun k _ => ?_
    rw [ho k, hco k, hl]

/-- **Uniform common denominator.** For every `m > 0`, every coefficient of
`prog3 (m := m) N e` lies in `(1 / progDen N e) ℤ`. -/
theorem prog3_den (N : ℕ) (e : Fin 3 → Calc nIn nSc) (hm : 0 < m) :
    (prog3 (m := m) N e).DenDvd (progDen N e) := by
  obtain ⟨cc, cco⟩ := compile3_CC (m := m) (nIn := nIn) N e
  have hU : progDen N e =
      listDen (nIn := nIn) (compile3 (m := m) N e).1 (compile3 (m := m) N e).2 :=
    listDen_uniform N e one_pos hm
  rw [hU]
  refine ⟨fun j => ?_, fun k => ?_⟩
  · refine (toAff_den hm (cc _ (List.get_mem _ _)) _).dvd ?_
    unfold listDen
    exact (dvd_prod_of_mem
      (fun j : Fin (compile3 (m := m) N e).1.length =>
        shapeDen ((compile3 (m := m) N e).1.get j).shape
          ((compile3 (m := m) N e).1.get j).cAvg (nIn + j)) (mem_univ j)).trans
      (dvd_mul_right _ _)
  · refine (toAff_den hm (cco k) _).dvd ?_
    unfold listDen
    exact (dvd_prod_of_mem
      (fun k => shapeDen ((compile3 (m := m) N e).2 k).shape
        ((compile3 (m := m) N e).2 k).cAvg (nIn + (compile3 (m := m) N e).1.length))
      (mem_univ k)).trans (dvd_mul_left _ _)

end Lemmata.PolyhedralPPAD.Logical
