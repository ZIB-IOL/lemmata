module

public import Lemmata.MatmulRank23.Binary.TightTriple
public import Lemmata.MatmulRank23.Binary.SeparationRows
public import Lemmata.MatmulRank23.Binary.SlotEquality
public import Lemmata.MatmulRank23.Binary.Independence

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {s : Finset I}

def transverse (b : PlaneRows F₂ I) (q : Axis → I → F₂) (i : Axis) :=
  Sum.elim (probe b (normal i)) q

def Aligned (b : PlaneRows F₂ I) (q : Axis → I → F₂) (i : Axis) (j : I) :=
  ∀ r, transverse b q i r j = 0

def Tight (b : PlaneRows F₂ I) (q : Axis → I → F₂) (i : Axis) (w : I → F₂) :=
  ∀ j, w j ≠ 0 → Aligned b q i j

omit [DecidableEq I] in
theorem Slice.transverse {i : Axis} {f : Vec} (h : Slice a b n q) (r) :
    shade a (simpleLabel (dir i) f) * Code.transverse b q i r ∈ perp (rows n) := by
  let w := shade a (simpleLabel (dir i) f)
  have hw : w ∈ plane a := shade_range ▸ LinearMap.mem_range_self _ _
  cases r with
  | inr j => exact h.orthogonal (Submodule.mul_mem_mul hw (row_mem q j))
  | inl j =>
    intro x hx
    change x ⬝ᵥ (w * probe b (normal i) j) = 0
    rw [dotProduct_comm]
    apply dot_zero_rows _ hx
    rintro ⟨k,l⟩
    rw [probe,Finset.mul_sum,sum_dotProduct]
    simp only [mul_smul_comm,smul_dotProduct,h.paint_apply hw]
    by_cases hj : j = l
    · have hh := unit_dir i i
      simp only [w,h.paint_shade,ite_eq_left hj,simpleLabel,smul_eq_mul,← mul_assoc,← Finset.sum_mul]
      change (normal i ⬝ᵥ dir i) * f k = 0
      rw [hh,ite_eq_left rfl,zero_mul]
    simp [hj]

theorem relation_unique (hc : s.card ≤ 10) (hn : 9 ≤ width (rows n) s)
    {x y : I → F₂} (hx : x ∈ perp (rows n)) (hy : y ∈ perp (rows n))
    (hs : SupportedOn s x) (ht : SupportedOn s y) (hx' : x ≠ 0) (hy' : y ≠ 0) : x = y := by
  have he := perp_dim (puncture (rows n) s)
  rw [Fintype.card_coe] at he
  have hh : finrank F₂ (perp (puncture (rows n) s)) ≤ 1 := by unfold width at hn; omega
  have hr (z : I → F₂) (hz : z ∈ perp (rows n)) (hs : SupportedOn s z) :
      restrict F₂ s z ∈ perp (puncture (rows n) s) := by
    rintro _ ⟨t,htt,rfl⟩
    change restrict F₂ s t ⬝ᵥ restrict F₂ s z = 0
    rw [restricted_dot,sum_subset (subset_univ _) (by intro i _ hi; simp [hs i hi])]
    exact hz t htt
  have hne (z : I → F₂) (hs : SupportedOn s z) (hz : z ≠ 0) : restrict F₂ s z ≠ 0 := by
    intro he
    apply hz
    funext j
    by_cases hj : j ∈ s
    · exact congrFun he ⟨j,hj⟩
    exact hs j hj
  have h := unique_word hh (hr _ hx hs) (hr _ hy ht) (hne _ hs hx') (hne _ ht hy')
  funext j
  by_cases hj : j ∈ s
  · exact congrFun h ⟨j,hj⟩
  rw [hs _ hj,ht _ hj]

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {s : Finset I}
    {i k : Axis} {x y : I → F₂}

omit [Fintype I] [DecidableEq I] in
theorem trans_input (hik : i ≠ k) {j l : I}
    (h1 : ∀ r, transverse b q i r j = transverse b q i r l)
    (h2 : ∀ r, transverse b q k r j = transverse b q k r l) :
    ∀ r, inputs b q r j = inputs b q r l := by
  rintro (⟨r,t⟩|t)
  · have hh : ∀ i k, i ≠ k → ∀ u v : Pair, (normal i ⬝ᵥ u) = (normal i ⬝ᵥ v) →
        (normal k ⬝ᵥ u) = (normal k ⬝ᵥ v) → u = v := by decide
    have he (r j) : transverse b q r (.inl t) j = normal r ⬝ᵥ (fun s => b s t j) := by
      simp [transverse,probe,dotProduct]
    exact congrFun (hh i k hik _ _ ((he i j).symm.trans ((h1 _).trans (he i l)))
      ((he k j).symm.trans ((h2 _).trans (he k l)))) r
  · exact h1 (.inr t)

def Defect (b : PlaneRows F₂ I) (q : Axis → I → F₂) (i : Axis) (x z : I → F₂) : Prop :=
  (∃ r, x * Code.transverse b q i r = z) ∧ ∀ r, x * Code.transverse b q i r = 0 ∨ x * Code.transverse b q i r = z

omit [Fintype I] [DecidableEq I] in
theorem Defect.equal {z : I → F₂} (h : Defect b q i x z) {j l : I}
    (hj : z j ≠ 0) (hl : z l ≠ 0) : ∀ r, transverse b q i r j = transverse b q i r l := by
  obtain ⟨r,hr⟩ := h.1
  have he (j) (hj : z j ≠ 0) : x j = 1 := (bits _).resolve_left fun hz =>
    hj (by rw [← hr,Pi.mul_apply,hz,zero_mul])
  intro t
  rcases h.2 t with ht|ht
  · have hh := congrFun ht j
    have hh' := congrFun ht l
    simp [he _ hj,he _ hl] at hh hh'
    exact hh.trans hh'.symm
  have hh := congrFun ht j
  have hh' := congrFun ht l
  simp [he _ hj,he _ hl,(bits _).resolve_left hj,(bits _).resolve_left hl] at hh hh'
  exact hh.trans hh'.symm

theorem Slice.defect {f : Vec} (h : Slice a b n q)
    (hc : s.card ≤ 10) (hn : 9 ≤ width (rows n) s)
    (he : x = shade a (simpleLabel (dir i) f)) (hs : SupportedOn s x)
    {z} (hz : z ∈ perp (rows n)) (ht : SupportedOn s z) (hz' : z ≠ 0)
    (hx : ¬Tight b q i x) : Defect b q i x z := by
  have hh (r) : x * Code.transverse b q i r = 0 ∨ x * Code.transverse b q i r = z := by
    refine or_iff_not_imp_left.mpr fun hne => relation_unique hc hn ?_ hz ?_ ht hne hz'
    · rw [he]; exact h.transverse _
    · exact fun j hj => mul_eq_zero_of_left (hs j hj) _
  refine ⟨?_,hh⟩
  unfold Tight Aligned at hx
  push Not at hx
  obtain ⟨j,hj,r,hr⟩ := hx
  exact ⟨r,(hh r).resolve_left fun he => mul_ne_zero hj hr (congrFun he j)⟩

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}

theorem Oriented.constant_relation (h : Oriented d a b c) {z : Word}
    (hz : z ∈ perp (rows (table d c))) (he : ∀ i j, z i ≠ 0 → z j ≠ 0 → b i = b j) :
    z = 0 := by
  by_contra hn
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hn
  have hh (j k) : ∑ i, z i * b i j * c i k = 0 := by
    calc
      _ = (c · k) ⬝ᵥ z * b l j := by
        rw [dotProduct,Finset.sum_mul]
        apply sum_congr rfl
        intro i _
        by_cases hi : z i = 0
        · simp [hi]
        rw [he i l hi hl]
        ring
      _ = 0 := by
        obtain ⟨v,rfl⟩ := (axes d).surjective k
        exact mul_eq_zero_of_left (mem_perp.mp hz _ (row_mem _ v)) _
  cases d
  · exact hn (h.reverse.minimal.no_relation z (by rw [h.reverse.live_all];exact subset_univ _) hh)
  · apply hn
    apply h.direct.minimal.no_relation _ (by rw [h.direct.live_all];exact subset_univ _)
    intro k j
    simpa [mul_right_comm] using hh j k

theorem Oriented.one_defect (h : Oriented d a b c) (hp : u p = 1)
    (hc : s.card ≤ 10) (hn : 9 ≤ width (rows (table d c)) s)
    {i k : Axis} (hik : i ≠ k) {f g : Vec}
    {x y : Word} (hx : x = shade (projected d a u p) (simpleLabel (dir i) f))
    (hy : y = shade (projected d a u p) (simpleLabel (dir k) g))
    (hs : SupportedOn s x) (ht : SupportedOn s y) :
    Tight (shortSide d b p) (lost d b u) i x ∨ Tight (shortSide d b p) (lost d b u) k y := by
  by_contra! hh
  have h1 := hh.1
  unfold Tight Aligned at h1
  push Not at h1
  obtain ⟨l,hl,r,hr⟩ := h1
  let z := x * transverse (shortSide d b p) (lost d b u) i r
  have hz : z ∈ perp (rows (table d c)) := by unfold z;rw [hx];exact (h.slice hp).transverse r
  have hz' : z ≠ 0 := fun he => mul_ne_zero hl hr (congrFun he l)
  have hz'' : SupportedOn s z := fun j hj => mul_eq_zero_of_left (hs j hj) _
  have hx' := (h.slice hp).defect hc hn hx hs hz hz'' hz' hh.1
  have hy' := (h.slice hp).defect hc hn hy ht hz hz'' hz' hh.2
  exact hz' (h.constant_relation hz fun _ _ hj hl =>
    input_eq hp _ _ (trans_input hik (hx'.equal hj hl) (hy'.equal hj hl)))

end Lemmata.MatmulRank23.Binary
