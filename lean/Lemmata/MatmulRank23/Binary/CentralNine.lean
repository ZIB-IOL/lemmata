module

public import Lemmata.MatmulRank23.Binary.Tiny

@[expose] public section

/-!
# Bounding the support of the central pencil

Split the punctured code over the two wings and their intersection. Matching the readings on
the intersection shows that each tip needs at least two positions.
-/

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {x y : Fin 2 → I → F₂}
    {b n : ShortIndex → I → F₂} {l : Axis → I → F₂} {q : I → F₂}

def centre (x : Fin 2 → I → F₂) := univ.filter fun i => ∃ j, x j i ≠ 0

def wing (x : Fin 2 → I → F₂) (r : Fin 2) := univ.filter fun i =>
  x r i ≠ 0 ∧ ∀ j, j ≠ r → x j i = 0

def joint (x : Fin 2 → I → F₂) := univ.filter fun i => ∀ j, x j i ≠ 0

def tip (x y : Fin 2 → I → F₂) (r : Fin 2) := univ.filter fun i => i ∉ centre x ∧ y r i ≠ 0

def body (b : ShortIndex → I → F₂) (q : I → F₂) : Code F₂ I :=
  rows b ⊔ Submodule.span F₂ {q}

def reading (w : I → F₂) (l : Axis → I → F₂) : (I → F₂) →ₗ[F₂] Vec where
  toFun z j := (w*z) ⬝ᵥ l j
  map_add' := by intros; ext; simp [mul_add,add_dotProduct]
  map_smul' := by intros; ext; simp [smul_dotProduct]

structure Central (x y : Fin 2 → I → F₂) (b : ShortIndex → I → F₂)
    (l : Axis → I → F₂) (n : ShortIndex → I → F₂) (q : I → F₂) : Prop where
  size : Fintype.card I = 13
  hits : ∀ i, i ∉ centre x → ∃! r, y r i ≠ 0
  side_zero : ∀ r i, i ∈ wing x r → ∀ j, j ≠ r → y j i = 0
  limit : ∀ r, (wing x r).card + (tip x y r).card ≤ 5
  nonzero : q ≠ 0
  first : ∀ r j p, (x r * b p) ⬝ᵥ l j = if (r,j) = p then 1 else 0
  last : ∀ r j p, (y r * b p) ⬝ᵥ n (r,j) = if (r,j) = p then 1 else 0
  quiet : ∀ r t p, (x r * b t) ⬝ᵥ n p = 0
  silent : ∀ r t (p : ShortIndex), r ≠ p.1 → (y r * b t) ⬝ᵥ n p = 0
  qx : ∀ r j, (x r * q) ⬝ᵥ l j = 0
  qy : ∀ r j, (y r * q) ⬝ᵥ l j = 0
  rx : ∀ r p, (x r * q) ⬝ᵥ n p = 0
  ry : ∀ r p, (y r * q) ⬝ᵥ n p = 0

/-- Two positions selected by `q` differ as evaluation forms on the four tests. -/
def Diverse (x y : Fin 2 → I → F₂) (q : I → F₂) :=
  ¬ ∀ i ∈ support q, ∀ j ∈ support q, ∀ r, x r i = x r j ∧ y r i = y r j

omit [Fintype I] [DecidableEq I] in
theorem body_cases {w} (h : w ∈ body b q) :
    ∃ z ∈ rows b, ∃ t : F₂, w = z + t • q := by
  obtain ⟨z,hz,v,hv,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hv
  exact ⟨z,hz,t,rfl⟩

namespace Central

variable (h : Central x y b l n q)
include h

theorem dual (p t : ShortIndex) :
    (x p.1 * l p.2) ⬝ᵥ b t = if p = t then 1 else 0 := by
  simpa [dotProduct,mul_right_comm] using h.first p.1 p.2 t

theorem body_dim : finrank F₂ (body b q) = 7 := by
  have he (p : ShortIndex) : ∀ z ∈ Submodule.span F₂ {q}, (x p.1 * l p.2) ⬝ᵥ z = 0 := by
    intro z hz
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [dotProduct_smul,show (x p.1 * l p.2) ⬝ᵥ q = 0 by
      simpa [dotProduct,mul_right_comm] using h.qx p.1 p.2,smul_zero]
  rw [body,dual_extra h.dual he,finrank_span_singleton h.nonzero]
  simp [ShortIndex,Axis]

theorem six : finrank F₂ (perp (rows n)) = 7 := by
  have hd (p t : ShortIndex) :
      (y p.1 * b p) ⬝ᵥ n t = if p = t then 1 else 0 := by
    by_cases he : p.1 = t.1
    · obtain ⟨r,j⟩ := t
      change p.1 = r at he
      subst r
      simp only [h.last,eq_comm]
    rw [h.silent _ _ _ he,ite_eq_right (mt (congrArg Prod.fst) he)]
  have he := perp_dim (rows n)
  rw [dual_dim hd,h.size] at he
  simp [ShortIndex,Axis] at he
  omega

theorem body_kernel {w} (hw : w ∈ body b q)
    (hz : ∀ r j, (x r * w) ⬝ᵥ l j = 0) : w = 0 ∨ w = q := by
  obtain ⟨z,hz',t,rfl⟩ := body_cases hw
  have he : z = 0 := by
    apply dual_zero h.dual hz'
    intro p
    have hh := hz p.1 p.2
    rw [mul_add,mul_smul_comm,add_dotProduct,smul_dotProduct,h.qx,smul_zero,add_zero] at hh
    simpa [dotProduct,mul_right_comm] using hh
  rcases bits t with ht|ht <;> simp [ht,he]

theorem body_orth {w} (hw : w ∈ body b q) (r) : x r * w ∈ perp (rows n) := by
  obtain ⟨z,hz,t,rfl⟩ := body_cases hw
  obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hz
  rw [mem_perp]
  intro u hu
  rw [dotProduct_comm]
  apply dot_zero_rows _ hu
  intro p
  simp [mul_add,Finset.mul_sum,add_dotProduct,sum_dotProduct,smul_dotProduct,h.quiet,h.rx]

theorem body_read {w} (hw : w ∈ body b q) (r j) :
    (x r * w) ⬝ᵥ l j = (y r * w) ⬝ᵥ n (r,j) := by
  obtain ⟨z,hz,t,rfl⟩ := body_cases hw
  obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hz
  simp [mul_add,Finset.mul_sum,add_dotProduct,sum_dotProduct,smul_dotProduct,h.first,h.last,h.qx,h.ry]

theorem body_off {w} (hw : w ∈ body b q) (r t : Fin 2) (hr : r ≠ t) (j) :
    (y r * w) ⬝ᵥ n (t,j) = 0 := by
  obtain ⟨z,hz,u,rfl⟩ := body_cases hw
  obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hz
  have he (p) := h.silent r p (t,j) hr
  simp [mul_add,Finset.mul_sum,add_dotProduct,sum_dotProduct,smul_dotProduct,he,h.ry]

theorem centre_lower : 6 ≤ width (body b q) (centre x) := by
  have he : shorten (body b q) (centre x) ≤ Submodule.span F₂ {q} := by
    intro w hw
    obtain ⟨hw,hz⟩ := mem_shorten.mp hw
    have hh (r) : x r * w = 0 := by
      funext i
      by_cases hi : x r i = 0
      · simp [hi]
      simp [hz i (mem_filter.mpr ⟨mem_univ _,r,hi⟩)]
    rcases h.body_kernel hw (by simp [hh]) with rfl|rfl
    · exact zero_mem _
    exact Submodule.subset_span (by simp)
  have := Submodule.finrank_mono he
  rw [finrank_span_singleton h.nonzero] at this
  have hh : width (body b q) (centre x) + finrank F₂ (shorten (body b q) (centre x)) = 7 :=
    (map_dim _ _).trans h.body_dim
  omega

omit h [DecidableEq I] in
theorem centre_cover (x : Fin 2 → I → F₂) : Covers (onSet x (centre x)) := fun i => (mem_filter.mp i.property).2

theorem centre_le : rows (onSet x (centre x)) * puncture (body b q) (centre x) ≤
    puncture (perp (rows n)) (centre x) := by
  apply mul_rows_le
  rintro r _ ⟨w,hw,rfl⟩
  exact ⟨_,h.body_orth hw r,rfl⟩

theorem tail_orth (r) : y r * q ∈ perp (rows n) := by
  rw [mem_perp]
  exact fun _ hu => (dotProduct_comm _ _).trans (dot_zero_rows (h.ry r) hu)

theorem visible (hv : Diverse x y q) : ∃ i ∈ centre x, q i ≠ 0 := by
  by_contra! hz
  have hd : finrank F₂ (shorten (perp (rows n)) (centre x)) ≤ 1 := by
    have hh : width (perp (rows n)) (centre x) + finrank F₂ (shorten (perp (rows n)) (centre x)) = 7 :=
      (map_dim _ _).trans h.six
    have hl := h.centre_lower.trans (((centre_cover x).product _).trans (Submodule.finrank_mono h.centre_le))
    unfold width at *
    omega
  have he (r) : y r * q ∈ shorten (perp (rows n)) (centre x) :=
    mem_shorten.mpr ⟨h.tail_orth r,fun i hi => by simp [hz i hi]⟩
  have hn (i) (hi : i ∈ support q) : i ∉ centre x := fun hc => mem_support.mp hi (hz i hc)
  have hc (i) (hi : i ∈ support q) (r) : x r i = 0 :=
    not_not.mp fun ht => hn i hi (mem_filter.mpr ⟨mem_univ _,r,ht⟩)
  have hm (i) (hi : i ∈ support q) : ∃ w ∈ shorten (perp (rows n)) (centre x), w i ≠ 0 := by
    obtain ⟨r,hr,_⟩ := h.hits i (hn i hi)
    exact ⟨_,he r,mul_ne_zero hr (mem_support.mp hi)⟩
  apply hv
  intro i hi j hj r
  refine ⟨(hc i hi r).trans (hc j hj r).symm,?_⟩
  simpa [(bits _).resolve_left (mem_support.mp hi),(bits _).resolve_left (mem_support.mp hj)] using
    constant_entry hd (hm i hi) (hm j hj) (he r)

theorem body_full (hv : Diverse x y q) :
    width (body b q) (centre x) = 7 := by
  rw [width_exact,h.body_dim]
  intro w hw hz
  have hh (r) : x r * w = 0 := by
    funext i
    by_cases hi : x r i = 0
    · simp [hi]
    simp [hz i (mem_filter.mpr ⟨mem_univ _,r,hi⟩)]
  obtain ⟨i,hi,hn⟩ := h.visible hv
  exact (h.body_kernel hw (by simp [hh])).resolve_right fun he => hn (he ▸ hz i hi)

theorem centre_equal (hv : Diverse x y q) :
    rows (onSet x (centre x)) * puncture (body b q) (centre x) =
      puncture (body b q) (centre x) := by
  apply (centre_cover x).equal
  exact (Submodule.finrank_mono h.centre_le).trans ((width_le _ _).trans
    (h.six.trans (h.body_full hv).symm).le)

theorem coincide (hv : Diverse x y q) :
    puncture (body b q) (centre x) = puncture (perp (rows n)) (centre x) := by
  have hh := h.centre_le
  rw [h.centre_equal hv] at hh
  exact Submodule.eq_of_le_of_finrank_le hh ((width_le _ _).trans (h.six.trans (h.body_full hv).symm).le)

theorem local_mul (hv : Diverse x y q) (r) {w} (hw : w ∈ body b q) :
    ∃ z ∈ body b q, ∀ i ∈ centre x, z i = x r i * w i := by
  have he : restrict F₂ (centre x) (x r * w) ∈ puncture (body b q) (centre x) := by
    rw [h.coincide hv]; exact ⟨_,h.body_orth hw r,rfl⟩
  obtain ⟨z,hz,he⟩ := mem_puncture.mp he
  exact ⟨z,hz,fun i hi => he ⟨i,hi⟩⟩

theorem many (hv : Diverse x y q)
    (hs : ∀ i ∈ support q, ∀ j ∈ support q, ∀ r, x r i = x r j) : False := by
  obtain ⟨k,hk,hk'⟩ := h.visible hv
  obtain ⟨t,ht⟩ := (mem_filter.mp hk).2
  have ha (r i) (hi : q i ≠ 0) : x r i = x r k := hs i (mem_support.mpr hi) k (mem_support.mpr hk') r
  have hu (i) (hi : q i ≠ 0) : i ∈ centre x :=
    mem_filter.mpr ⟨mem_univ _,t,(ha t i hi).trans_ne ht⟩
  apply hv
  intro i hi j hj r
  refine ⟨hs i hi j hj r,?_⟩
  have hh : restrict F₂ (centre x) (y r * q) ∈ puncture (body b q) (centre x) := by
    rw [h.coincide hv]; exact ⟨_,h.tail_orth r,rfl⟩
  obtain ⟨w,hw,he⟩ := mem_puncture.mp hh
  have hp (s) : x s * w = x s k • (y r * q) := by
    funext a
    by_cases hq : q a = 0
    · by_cases ht : x s a = 0
      · simp [ht,hq]
      have he' : w a = y r a * q a := he ⟨a,mem_filter.mpr ⟨mem_univ _,s,ht⟩⟩
      simp [he',hq]
    exact congrArg₂ (· * ·) (ha _ a hq) (show w a = y r a * q a from he ⟨a,hu a hq⟩)
  have he' (a) (ha : a ∈ support q) : w a = y r a := by
    have hu' : w a = y r a * q a := he ⟨a,hu a (mem_support.mp ha)⟩
    rwa [(bits _).resolve_left (mem_support.mp ha),mul_one] at hu'
  rw [← he' i hi,← he' j hj]
  rcases h.body_kernel hw (by simp [hp,smul_dotProduct,h.qy]) with hw'|hw'
  · rw [hw']; rfl
  rw [hw',(bits _).resolve_left (mem_support.mp hi),(bits _).resolve_left (mem_support.mp hj)]

theorem outer_zero (hv : Diverse x y q) {w} (hw : w ∈ perp (rows n)) (i) (hi : i ∉ centre x) :
    w i = 0 := by
  have he : rows x * body b q ≤ perp (rows n) := mul_rows_le fun r _ hz => h.body_orth hz r
  have hd : finrank F₂ (rows x * body b q) ≥ 7 :=
    (h.body_full hv).ge.trans (((centre_cover x).product _).trans
      ((Submodule.finrank_mono (puncture_product x _ _)).trans (width_le _ _)))
  rw [← Submodule.eq_of_le_of_finrank_le he (h.six.le.trans hd)] at hw
  have hz : ∀ r, x r i = 0 := fun r => not_not.mp fun ht => hi (mem_filter.mpr ⟨mem_univ _,r,ht⟩)
  have hl : rows x * body b q ≤ LinearMap.ker (LinearMap.proj i) := by
    apply mul_rows_le
    intro r z _
    exact LinearMap.mem_ker.mpr (show x r i * z i = 0 by rw [hz,zero_mul])
  exact hl hw

omit h [DecidableEq I] in
theorem same_group {i : I} (r) (hi : i ∈ wing x r) (s) :
    x s i = if s = r then 1 else 0 := by
  obtain ⟨_,hr,he⟩ := mem_filter.mp hi
  split
  · subst s; exact (bits _).resolve_left hr
  exact he s (by assumption)

omit h [DecidableEq I] in
theorem joint_one {i : I} (hi : i ∈ joint x) (s) : x s i = 1 :=
  (bits _).resolve_left ((mem_filter.mp hi).2 s)

omit h [DecidableEq I] in
theorem wing_centre (x : Fin 2 → I → F₂) (r) : wing x r ⊆ centre x :=
  fun _ hi => mem_filter.mpr ⟨mem_univ _,r,(mem_filter.mp hi).2.1⟩

omit h [DecidableEq I] in
theorem joint_centre (x : Fin 2 → I → F₂) : joint x ⊆ centre x :=
  fun _ hi => mem_filter.mpr ⟨mem_univ _,0,(mem_filter.mp hi).2 0⟩

end Central

def partAt (M : Code F₂ I) (x : Fin 2 → I → F₂) (s : Finset I) := shorten M (centre x \ s)

namespace Central

variable (h : Central x y b l n q) (hv : Diverse x y q)
include h hv

theorem filter_bit {w} (hw : w ∈ body b q) (r) (k : F₂) :
    ∃ z ∈ body b q, ∀ i ∈ centre x, z i = if x r i = k then w i else 0 := by
  obtain ⟨z,hz,he⟩ := h.local_mul hv r hw
  rcases bits k with hk|hk
  · refine ⟨w+z,Submodule.add_mem _ hw hz,fun i hi => ?_⟩
    rcases bits (x r i) with ht|ht <;> simp [he i hi,ht,hk,CharTwo.add_self_eq_zero]
  refine ⟨z,hz,fun i hi => ?_⟩
  rcases bits (x r i) with ht|ht <;> simp [he i hi,ht,hk]

theorem local_dim {s : Finset I} {k : Pair} (hs : s ⊆ centre x)
    (he : ∀ i, i ∈ s ↔ ∀ r, x r i = k r) :
    width (body b q) s ≤ finrank F₂ (partAt (body b q) x s) := by
  refine le_trans (Submodule.finrank_mono ?_) (width_le (partAt (body b q) x s) s)
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨u,hu,hu'⟩ := h.filter_bit hv hw 0 (k 0)
  obtain ⟨v,hv,hv'⟩ := h.filter_bit hv hu 1 (k 1)
  refine ⟨v,mem_shorten.mpr ⟨hv,?_⟩,?_⟩
  · intro i hi
    obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
    rw [hv' i hi,hu' i hi]
    split_ifs with h1 h0
    · exact (hj ((he i).mpr (by intro r; fin_cases r <;> assumption))).elim
    all_goals rfl
  funext i
  have hh := (he i).mp i.property
  exact (hv' i (hs i.property)).trans (by rw [hu' i (hs i.property),hh,hh];simp;rfl)

theorem part_kernel {s : Finset I} (he : ∀ i ∈ s, ∀ j ∈ s, ∀ r, x r i = x r j)
    {w} (hw : w ∈ partAt (body b q) x s)
    (hz : ∀ r j, (x r * w) ⬝ᵥ l j = 0) : w = 0 := by
  obtain ⟨hw,hf⟩ := mem_shorten.mp hw
  apply (h.body_kernel hw hz).resolve_right
  rintro rfl
  have hs : support w ⊆ s := by
    intro i hi
    have hc : i ∈ centre x := by
      by_contra ht
      obtain ⟨r,hr,_⟩ := h.hits i ht
      exact mul_ne_zero hr (mem_support.mp hi) (h.outer_zero hv (h.tail_orth r) i ht)
    exact not_not.mp fun ht => mem_support.mp hi (hf i (mem_sdiff.mpr ⟨hc,ht⟩))
  exact h.many hv fun _ hi _ hj => he _ (hs hi) _ (hs hj)

omit h hv in
theorem part_x {s : Finset I} {r : Fin 2} {c : F₂} (he : ∀ i ∈ s, x r i = c)
    {w} (hw : w ∈ partAt (body b q) x s) (i) (hi : i ∈ centre x) :
    (x r * w) i = c * w i := by
  by_cases ht : i ∈ s
  · simp [he i ht]
  simp [(mem_shorten.mp hw).2 i (mem_sdiff.mpr ⟨hi,ht⟩)]

omit h hv in
theorem part_mult {s : Finset I} {r : Fin 2} {c : F₂} (he : ∀ i ∈ s, x r i = c)
    {w} (hw : w ∈ partAt (body b q) x s) : x r * w = c • mask (centre x) w := by
  funext i
  by_cases hi : i ∈ centre x
  · simpa [mask,hi] using part_x he hw i hi
  have hh : x r i = 0 := not_not.mp fun ht => hi (mem_filter.mpr ⟨mem_univ _,r,ht⟩)
  simp [mask,hi,hh]

theorem read_inj {s : Finset I} {k : Pair} (he : ∀ i ∈ s, ∀ t, x t i = k t)
    {r} (hr : k r = 1) {w} (hw : w ∈ partAt (body b q) x s)
    (hz : ∀ j, (x r * w) ⬝ᵥ l j = 0) : w = 0 := by
  have hh (t) := part_mult (fun i hi => he i hi t) hw
  apply h.part_kernel hv (s := s) (fun i hi j hj t => (he i hi t).trans (he j hj t).symm) hw
  intro t j
  rw [hh r,hr,one_smul] at hz
  rw [hh,smul_dotProduct,hz,smul_zero]

omit h hv [DecidableEq I] in
theorem wing_pattern (x : Fin 2 → I → F₂) (r) (i) :
    i ∈ wing x r ↔ ∀ t, x t i = if t = r then 1 else 0 := by
  refine ⟨fun h => same_group r h, fun h => mem_filter.mpr ⟨mem_univ _,?_,?_⟩⟩
  · simp [h]
  intro j hj
  simp [h,hj]

omit h hv [DecidableEq I] in
theorem joint_pattern (x : Fin 2 → I → F₂) (i) :
    i ∈ joint x ↔ ∀ t, x t i = 1 :=
  ⟨joint_one,fun h => mem_filter.mpr ⟨mem_univ _,fun j => (h j).trans_ne one_ne_zero⟩⟩

theorem wing_inj (r) {w} (hw : w ∈ partAt (body b q) x (wing x r))
    (hz : ∀ j, (x r * w) ⬝ᵥ l j = 0) : w = 0 :=
  h.read_inj hv (k := fun t => if t = r then 1 else 0) (fun i hi => same_group r hi)
    (by simp) hw hz

theorem joint_inj (r) {w} (hw : w ∈ partAt (body b q) x (joint x))
    (hz : ∀ j, (x r * w) ⬝ᵥ l j = 0) : w = 0 :=
  h.read_inj hv (k := fun _ => 1) (fun _ hi => joint_one hi) rfl hw hz

theorem joint_rank (r) :
    finrank F₂ ((partAt (body b q) x (joint x)).map (reading (x r) l)) =
      finrank F₂ (partAt (body b q) x (joint x)) := by
  have hz : partAt (body b q) x (joint x) ⊓ LinearMap.ker (reading (x r) l) = ⊥ := by
    rw [← disjoint_iff,Submodule.disjoint_def]
    exact fun _ hw he => h.joint_inj hv r hw (fun j => congrFun (LinearMap.mem_ker.mp he) j)
  have he := map_dim (partAt (body b q) x (joint x)) (reading (x r) l)
  rwa [hz,finrank_bot,add_zero] at he

theorem joint_upper : finrank F₂ (partAt (body b q) x (joint x)) ≤ 3 := by
  rw [← h.joint_rank hv 0]
  exact ((Submodule.finrank_le _).trans (by simp [Vec]))

theorem wing_small (r) :
    finrank F₂ (partAt (body b q) x (wing x r)) ≤ 2 := by
  let C := partAt (body b q) x (wing x r)
  let f : Fin 2 → I → F₂ := ![x r,y r]
  let s := wing x r ∪ tip x y r
  have hd : 2 * finrank F₂ C ≤ finrank F₂ (rows f * C) := by
    apply double_injective
    intro w hw z hz he
    change x r * w = y r * z at he
    have hh : z = 0 := by
      apply h.wing_inj hv r hz
      intro j
      rw [h.body_read hz.1,← he,dotProduct_comm]
      exact h.body_orth hw.1 _ _ (row_mem n _)
    subst z
    exact ⟨h.wing_inj hv r hw (by simp [he]),rfl⟩
  have hu : finrank F₂ (rows f * C) ≤ s.card := by
    refine le_trans (width_exact (s := s) ?_).ge (width_le_card _ _)
    intro w hw hz
    funext i
    by_cases hi : i ∈ s
    · exact hz i hi
    have hl : rows f * C ≤ LinearMap.ker (LinearMap.proj i) := by
      apply mul_rows_le
      intro j z hj
      apply LinearMap.mem_ker.mpr
      change f j i * z i = 0
      by_cases hc : i ∈ centre x
      · exact mul_eq_zero_of_right _ ((mem_shorten.mp hj).2 i
          (mem_sdiff.mpr ⟨hc,fun ht => hi (mem_union_left _ ht)⟩))
      apply mul_eq_zero_of_left
      fin_cases j
      · exact not_not.mp fun ht => hc (mem_filter.mpr ⟨mem_univ _,r,ht⟩)
      exact not_not.mp fun ht => hi (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hc,ht⟩))
    exact hl hw
  have := hd.trans (hu.trans ((card_union_le _ _).trans (h.limit r)))
  change finrank F₂ C ≤ 2
  omega

theorem wing_width (r) : width (body b q) (wing x r) ≤ 2 :=
  (h.local_dim hv (k := fun t => if t = r then 1 else 0)
    (wing_centre x r) (wing_pattern x r)).trans (h.wing_small hv r)

omit h hv in
theorem partition_centre (x : Fin 2 → I → F₂) :
    centre x ⊆ wing x 0 ∪ wing x 1 ∪ joint x := by
  intro i hi
  obtain ⟨_,r,hr⟩ := mem_filter.mp hi
  by_cases hh : ∀ t, t ≠ r → x t i = 0
  · have he : i ∈ wing x r := mem_filter.mpr ⟨mem_univ _,hr,hh⟩
    fin_cases r
    · exact mem_union_left _ (mem_union_left _ he)
    exact mem_union_left _ (mem_union_right _ he)
  push Not at hh
  obtain ⟨t,ht,ht'⟩ := hh
  apply mem_union_right
  apply mem_filter.mpr
  refine ⟨mem_univ _,fun j => ?_⟩
  rcases show j = r ∨ j = t by omega with rfl|rfl <;> assumption

theorem exact_pieces :
    (∀ r, finrank F₂ (partAt (body b q) x (wing x r)) = 2) ∧
    finrank F₂ (partAt (body b q) x (joint x)) = 3 := by
  have hu := (width_mono (body b q) (partition_centre x)).trans (width_union _ _ _)
  rw [h.body_full hv] at hu
  have hh := width_union (body b q) (wing x 0) (wing x 1)
  have := h.local_dim hv (k := fun _ => 1) (joint_centre x) (joint_pattern x)
  have he (r) := h.local_dim hv (k := fun t => if t = r then 1 else 0)
    (wing_centre x r) (wing_pattern x r)
  have := h.joint_upper hv
  have := he 0
  have := he 1
  have := h.wing_small hv 0
  have := h.wing_small hv 1
  exact ⟨by intro r; rcases show r = 0 ∨ r = 1 by omega with rfl|rfl <;> omega,by omega⟩

theorem match_joint (r) (z : Vec) : ∃ w ∈ partAt (body b q) x (joint x),
    ∀ j, (x r * w) ⬝ᵥ l j = z j := by
  have he : (partAt (body b q) x (joint x)).map (reading (x r) l) = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [h.joint_rank hv,(h.exact_pieces hv).2]
    simp [Vec]
  obtain ⟨w,hw,hh⟩ := (show z ∈ (partAt (body b q) x (joint x)).map (reading (x r) l)
    by rw [he];trivial)
  exact ⟨w,hw,fun j => congrFun hh j⟩

omit hv in
theorem same_tail (r) {w v} (hw : w ∈ body b q) (hv' : v ∈ body b q)
    (he : ∀ j, (x r * w) ⬝ᵥ l j = (x r * v) ⬝ᵥ l j) :
    y r * w + y r * v ∈ perp (rows n) := by
  rw [mem_perp]
  intro z hz
  rw [dotProduct_comm]
  apply dot_zero_rows _ hz
  rintro ⟨t,j⟩
  rw [add_dotProduct]
  by_cases ht : r = t
  · subst t
    rw [← h.body_read hw,← h.body_read hv',he,CharTwo.add_self_eq_zero]
  rw [h.body_off hw r t ht,h.body_off hv' r t ht,add_zero]

theorem stable_centre (r) {w} (hw : w ∈ perp (rows n)) : x r * w ∈ perp (rows n) := by
  have he : restrict F₂ (centre x) w ∈ puncture (body b q) (centre x) := by
    rw [h.coincide hv]; exact ⟨_,hw,rfl⟩
  obtain ⟨v,hv,he⟩ := mem_puncture.mp he
  have hh : x r * w = x r * v := by
    funext i
    by_cases hi : x r i = 0
    · simp [hi]
    rw [Pi.mul_apply,Pi.mul_apply,he ⟨i,mem_filter.mpr ⟨mem_univ _,r,hi⟩⟩]
    rfl
  rw [hh]
  exact h.body_orth hv r

theorem tip_detect (r) {w} (hw : w ∈ partAt (body b q) x (wing x r))
    (hz : ∀ i ∈ tip x y r, w i = 0) : w = 0 := by
  obtain ⟨v,hv',he⟩ := h.match_joint hv r (reading (x r) l w)
  have hh := h.same_tail r hw.1 hv'.1 (fun j => (he j).symm)
  obtain ⟨t,ht⟩ : ∃ t : Fin 2, t ≠ r := by fin_cases r <;> decide
  have eq : x t * (y r * w + y r * v) = y r * v := by
    funext i
    by_cases hi : i ∈ centre x
    · by_cases hj : i ∈ joint x
      · have ho : i ∉ wing x r := fun hk => (mem_filter.mp hj).2 t ((mem_filter.mp hk).2.2 t ht)
        simp [joint_one hj t,(mem_shorten.mp hw).2 i (mem_sdiff.mpr ⟨hi,ho⟩)]
      have hzv := (mem_shorten.mp hv').2 i (mem_sdiff.mpr ⟨hi,hj⟩)
      by_cases hk : i ∈ wing x r
      · simp [(mem_filter.mp hk).2.2 t ht,hzv]
      simp [(mem_shorten.mp hw).2 i (mem_sdiff.mpr ⟨hi,hk⟩),hzv]
    have he := h.outer_zero hv hh i hi
    have hz' : y r i * w i = 0 := by
      by_cases ht : y r i = 0
      · simp [ht]
      rw [hz i (mem_filter.mpr ⟨mem_univ _,hi,ht⟩),mul_zero]
    rw [Pi.mul_apply,he,mul_zero]
    simpa [hz'] using he.symm
  have hk := h.stable_centre hv t hh
  rw [eq] at hk
  apply h.wing_inj hv r hw
  intro j
  rw [← show (x r * v) ⬝ᵥ l j = (x r * w) ⬝ᵥ l j from he j,h.body_read hv'.1,dotProduct_comm]
  exact hk _ (row_mem _ _)

theorem tip_lower (r) : 2 ≤ (tip x y r).card := by
  rw [← (h.exact_pieces hv).1 r,← width_exact (fun _ => h.tip_detect hv r)]
  exact width_le_card _ _

theorem nine : (centre x).card ≤ 9 := by
  have hd : Disjoint (tip x y 0) (tip x y 1) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨_,hc,he⟩ := mem_filter.mp hi
    have hu := h.hits i hc
    exact zero_ne_one (hu.unique he (mem_filter.mp hj).2.2)
  have he : tip x y 0 ∪ tip x y 1 ⊆ (centre x)ᶜ := by
    intro i hi
    rcases mem_union.mp hi with hi|hi <;> exact mem_compl.mpr (mem_filter.mp hi).2.1
  have := card_le_card he
  rw [card_union_of_disjoint hd,card_compl,h.size] at this
  have := h.tip_lower hv 0
  have := h.tip_lower hv 1
  omega

end Central

end Lemmata.MatmulRank23.Binary.Code
