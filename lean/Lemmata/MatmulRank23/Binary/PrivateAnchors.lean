module

public import Lemmata.MatmulRank23.Binary.NineCrossing

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}
variable {a b : PlaneRows F₂ I} {s o : Finset I} {v : Pair} {l : Vec} {p : Axis}
variable {x : Vec}

theorem Pivot.private_rect (hp : Pivot z q n) (hs : s ⊆ group q x)
    (hw : 3 ≤ width (rows n) s) (hm : ∀ w ∈ rows n, mask s w ∈ rows n) :
    width (rows n) s ≤ 3 ∧ ∀ l i, i ∉ s → rectangle n l x i = 0 := by
  let f := fun i => rectangle n (Pi.single i 1) x
  let C := shorten (rows n) sᶜ
  have he : C ≤ rows f := by
    intro w hw
    obtain ⟨hm,hz⟩ := mem_shorten.mp hw
    rw [hp.reconstruct (x := x) hm (fun j hj => hz _ (mem_compl.mpr (mt (@hs j) hj)))]
    exact rectangle_in _ _
  have hh : puncture (rows n) s ≤ puncture C s := by
    rintro _ ⟨w,hw,rfl⟩
    refine ⟨mask s w,mem_shorten.mpr ⟨hm _ hw,fun i hi =>
      by simp [mask,mem_compl.mp hi]⟩,?_⟩
    funext j
    exact ite_eq_left j.property
  have ha : finrank F₂ (rows f) ≤ 3 := rows_card f
  have hc : width (rows n) s ≤ finrank F₂ C := (Submodule.finrank_mono hh).trans (width_le C s)
  have ht := Submodule.eq_of_le_of_finrank_le he (ha.trans (hw.trans hc))
  refine ⟨hc.trans ((Submodule.finrank_mono he).trans ha),fun l i hi => ?_⟩
  have hv : rectangle n l x ∈ C := by rw [ht]; exact rectangle_in _ _
  exact (mem_shorten.mp hv).2 i (mem_compl.mpr hi)

theorem private_varies {w : I → F₂} (hc : Covers q) (hw : w ∈ D)
    (hs : support w ⊆ group q x) (he : rows q * D = perp (rows n))
    (hm : ¬∀ u ∈ rows n, mask (support w) u ∈ rows n) :
    ∃ e ∈ D, ∃ i ∈ support w, ∃ j ∈ support w, e i ≠ e j := by
  by_contra! hh
  apply hm
  intro u hu
  rw [← perp_perp (rows n),← he]
  suffices rows q * D ≤ perp (Submodule.span F₂ {mask (support w) u}) by
    intro v hv
    exact (dotProduct_comm _ _).trans (this hv _ (Submodule.subset_span (by simp)))
  apply mul_rows_le
  intro k v hv
  rw [mem_perp]
  intro y hy
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [smul_dotProduct]
  suffices mask (support w) u ⬝ᵥ (q k * v) = 0 by rw [this,smul_zero]
  by_cases hn : w = 0
  · simp [hn,support,mask,dotProduct]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hi := mem_support.mpr hi
  have h1 := mem_perp.mp (he ▸ (Submodule.mul_mem_mul (row_mem q k) hw : q k * w ∈ rows q * D) :
    q k * w ∈ perp (rows n)) u hu
  rw [← show v i * (u ⬝ᵥ (q k * w)) = 0 by rw [h1,mul_zero],dotProduct,dotProduct,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases hj : j ∈ support w
  · simp only [mask,ite_eq_left hj,Pi.mul_apply,hh _ hv _ hj _ hi,(bits _).resolve_left (mem_support.mp hj)]
    ring
  simp [mask,hj,show w j = 0 by simpa using hj]

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}
variable {a b : PlaneRows F₂ I} {s o : Finset I} {v : Pair} {l : Vec} {p : Axis}
variable {x : Vec} {w : I → F₂}

theorem perp_local_le (N : Code F₂ I) (s : Finset I) :
    s.card ≤ width N s + width (perp N) s := by
  have hh : perp (puncture N s) ≤ puncture (perp N) s := by
    intro w hw
    let u : I → F₂ := fun i => if hi : i ∈ s then w ⟨i,hi⟩ else 0
    have hu : restrict F₂ s u = w := by funext j; simp [restrict,u]
    refine ⟨u,?_,hu⟩
    intro v hv
    have he := mem_perp.mp hw _ (show restrict F₂ s v ∈ puncture N s from ⟨_,hv,rfl⟩)
    rw [← hu,restricted_dot,sum_subset (subset_univ s) (by intro i _ hi; simp [u,hi])] at he
    exact he
  have ht := perp_dim (puncture N s)
  rw [Fintype.card_coe] at ht
  exact ht.ge.trans (by rw [add_comm]; exact Nat.add_le_add_left (Submodule.finrank_mono hh) _)

theorem private_five (hp : Pivot z q n) (hc : Covers q) (hw : w ∈ D)
    (hs : support w ⊆ group q x) (he : rows q * D = perp (rows n))
    (hf : (support w).card = 5) :
    ∃ e ∈ D, ∃ i ∈ support w, ∃ j ∈ support w, e i ≠ e j := by
  by_contra hn
  have hm : ∀ u ∈ rows n, mask (support w) u ∈ rows n :=
    not_not.mp fun ht => hn (private_varies hc hw hs he ht)
  push Not at hn
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (support w).card by omega)
  let t := support w
  have hh : width (perp (rows n)) t ≤ 1 := by
    refine le_trans (width_contract _ (s := {i}) ?_) (by simpa using width_le_card (perp (rows n)) {i})
    intro u hu hi' j hj
    let L : (I → F₂) →ₗ[F₂] F₂ := ((LinearMap.proj (φ := fun _ : I => F₂)) j : (I → F₂) →ₗ[F₂] F₂) - ((LinearMap.proj (φ := fun _ : I => F₂)) i : (I → F₂) →ₗ[F₂] F₂)
    have heq : rows q * D ≤ LinearMap.ker L := by
      apply mul_rows_le
      intro k v hv
      have hq : q k j = q k i := congrFun ((mem_group.mp (hs hj)).trans (mem_group.mp (hs hi)).symm) k
      exact sub_eq_zero.mpr (congrArg₂ (· * ·) hq (hn _ hv j hj i hi))
    rw [← he] at hu
    exact (sub_eq_zero.mp (show u j - u i = 0 from heq hu)).trans (hi' i (mem_singleton_self _))
  have hl := perp_local_le (rows n) t
  change t.card = 5 at hf
  have := (hp.private_rect hs (by change 3 ≤ width (rows n) t;omega) hm).1
  unfold t at *
  omega

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}
variable {a b : PlaneRows F₂ I} {s o : Finset I} {v : Pair} {l : Vec} {p : Axis}
variable {w y : I → F₂}

def Varies (e w : I → F₂) := ∃ i ∈ support w, ∃ j ∈ support w, e i ≠ e j

theorem Varies.plus {e f : I → F₂} (he : Varies e w) (hf : ¬Varies f w) : Varies (e+f) w := by
  obtain ⟨i,hi,j,hj,hij⟩ := he
  have hh : f i = f j := not_not.mp fun ht => hf ⟨i,hi,j,hj,ht⟩
  exact ⟨i,hi,j,hj,by simpa [hh] using hij⟩

theorem Varies.bits_on {e : I → F₂} (he : Varies e w) :
    (∃ i ∈ support w, e i ≠ 0) ∧ (∃ i ∈ support w, e i = 0) := by
  obtain ⟨i,hi,j,hj,hij⟩ := he
  rcases bits (e i) with h|h
  · exact ⟨⟨j,hj,h ▸ Ne.symm hij⟩,i,hi,h⟩
  exact ⟨⟨i,hi,h ▸ one_ne_zero⟩,j,hj,(bits _).resolve_right (fun hj => hij (h.trans hj.symm))⟩

theorem varies_both (h : ∃ e ∈ D, Varies e w) (h' : ∃ e ∈ D, Varies e y) :
    ∃ e ∈ D, Varies e w ∧ Varies e y := by
  obtain ⟨e,he,he'⟩ := h
  obtain ⟨f,hf,hf'⟩ := h'
  by_cases hh : Varies e y
  · exact ⟨_,he,he',hh⟩
  by_cases ht : Varies f w
  · exact ⟨_,hf,ht,hf'⟩
  exact ⟨_,D.add_mem he hf,he'.plus ht,by rw [add_comm]; exact hf'.plus hh⟩

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}
variable {a b : PlaneRows F₂ I} {s o : Finset I} {v : Pair} {l : Vec} {p : Axis}
variable {w y e : I → F₂} {X Y : Vec}

theorem anchor_cost (hw : w ∈ D) (hy : y ∈ D) (he : e ∈ D)
    (hc : Covers q) (h1 : support w ⊆ group q X) (h2 : support y ⊆ group q Y) (hne : X ≠ Y)
    (h3 : Varies e w) (h4 : Varies e y) (hd : finrank F₂ (rows q * D) = 4) :
    width (rows q) (support e) ≤ 2 := by
  obtain ⟨i,hi,hi'⟩ := h3.bits_on.2
  obtain ⟨j,hj,hj'⟩ := h4.bits_on.2
  let R := rows q * D
  have hm {x : Vec} {v} (h : v ∈ D) (hs : support v ⊆ group q x)
      (k) (hk : k ∈ support v) : v ∈ R := by
    obtain ⟨r,hr⟩ := hc k
    have hh := constant_product (q := q) (x := x) (w := v)
      (fun i hn => not_not.mp fun ht => hn (hs (mem_support.mpr ht))) r
    rw [← congrFun (mem_group.mp (hs hk)) r] at hh
    change q r * v = q r k • v at hh
    rw [(bits _).resolve_left hr,one_smul] at hh
    exact hh ▸ (Submodule.mul_mem_mul (row_mem q r) h : q r * v ∈ R)
  have hiw := (bits _).resolve_left (mem_support.mp hi)
  have hjy := (bits _).resolve_left (mem_support.mp hj)
  have hiy : y i = 0 := not_not.mp fun ht => hne
    ((mem_group.mp (h1 hi)).symm.trans (mem_group.mp (h2 (mem_support.mpr ht))))
  have hjw : w j = 0 := not_not.mp fun ht => hne
    ((mem_group.mp (h1 (mem_support.mpr ht))).symm.trans (mem_group.mp (h2 hj)))
  let f : Fin 2 → I → F₂ := ![w,y]
  let g : Fin 2 → I → F₂ := ![Pi.single i 1,Pi.single j 1]
  have hg (a b) : g a ⬝ᵥ f b = if a = b then 1 else 0 := by
    fin_cases a <;> fin_cases b <;> simp [g,f,hiw,hjy,hiy,hjw]
  let C := spread (rows q) e
  have hh (a) : ∀ v ∈ C, g a ⬝ᵥ v = 0 := by
    rintro _ ⟨v,hv,rfl⟩
    change g a ⬝ᵥ (e * v) = 0
    fin_cases a <;> simp [g,hi',hj']
  have hu : rows f ⊔ C ≤ R := by
    refine sup_le (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨a,rfl⟩
      fin_cases a
      · exact hm hw h1 i hi
      exact hm hy h2 j hj
    rintro _ ⟨v,hv,rfl⟩
    change e * v ∈ R
    rw [mul_comm];exact Submodule.mul_mem_mul hv he
  have ht := Submodule.finrank_mono hu
  rw [dual_extra hg hh,Fintype.card_fin] at ht
  have hl : puncture (rows q) (support e) ≤ puncture C (support e) := by
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨e * v,⟨v,hv,rfl⟩,funext fun k => ?_⟩
    change e k.val * v k.val = v k.val
    rw [(bits _).resolve_left (mem_support.mp k.property),one_mul]
  change finrank F₂ R = 4 at hd
  exact (Submodule.finrank_mono hl).trans ((width_le C _).trans (by omega))

end Lemmata.MatmulRank23.Binary.Code
