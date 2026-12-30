module

public import Lemmata.MatmulRank23.Binary.DisjointTriple

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space} {v W : Positions}


theorem Oriented.ruling_width (h : Oriented d a b c) (hp : u p = 1)
    (hx : x ∈ rulingSpace d u) (hn : x ≠ 0) :
    width (plane (projected d a u p)) (active b x) + 3 = (rowsOn a (active b x)).rank := by
  obtain ⟨v,rfl⟩ := hx
  have hv : v ≠ 0 := fun he => hn (by rw [he,map_zero])
  have hh := testing_dim a (active b (lineMap d u v)) (block d (lineMap d u v))
  have hl : Adjacent d b a := by simpa using h.link.reverse
  rw [inf_eq_right.mpr (hl _), h.plane_testing hp hv] at hh
  have hd := block_dim d (lineMap d u v)
  have hu : u ≠ 0 := fun e => one_ne_zero (hp.symm.trans (congrFun e p))
  rw [line_rank _ hu hv] at hd
  have := K_dim a (active b (lineMap d u v))
  unfold width dim at *
  omega

theorem Oriented.ruling_weight (h : Oriented d a b c) (hp : u p = 1)
    (hm : Globally Middle) (hx : x ∈ rulingSpace d u) (hn : x ≠ 0) :
    let k := width (plane (projected d a u p)) (active b x)
    (1 ≤ k → 5 ≤ weight b x) ∧ (2 ≤ k → 7 ≤ weight b x) ∧ (3 ≤ k → 8 ≤ weight b x) := by
  intro k
  have hu : u ≠ 0 := fun e => one_ne_zero (hp.symm.trans (congrFun e p))
  have hr := Ruling.one (R := rulingSpace d u) ⟨d,u,hu,rfl⟩ hx hn
  by_cases hh : weight b x ≤ 7
  · have hl := h.ruling_width hp hx hn
    have hu : 2 * (rowsOn a (active b x)).rank ≤ weight b x + 3 := by
      cases d
      · exact (h.reverse.rotate.seven_table (hm h.reverse.rotate.rotate) (hm h.reverse) hr hh).2
      exact (h.direct.rotate.rotate.seven_table (hm h.direct) (hm h.direct.rotate) hr hh).1
    unfold k; omega
  omega


end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {T : Space} {r t : Test}

namespace CleanPair
variable (h : CleanPair d a b c u p T s r t)
include h

theorem swap : CleanPair d a b c u p T s t r :=
  ⟨h.basic,h.second,h.first,h.right,h.left,h.apart.symm⟩

theorem extra :
    width (plane (projected d a u p)) (active b r ∩ sᶜ) + 1 ≤
    width (plane (projected d a u p)) (active b r) := by
  let D := plane (projected d a u p)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (active b r ∩ s).card by rw [h.left];decide)
  obtain ⟨ha,hs⟩ := mem_inter.mp hj
  obtain ⟨w,hw⟩ := h.basic.cover ⟨j,hs⟩
  let y := encode a w
  have hm : y ∈ shorten D (active b r ∩ sᶜ) := by
    refine mem_shorten.mpr ⟨?_,fun i hi => ?_⟩
    · unfold D
      rw [← h.basic.scheme.plane_code h.basic.pivot h.basic.unit]
      exact ⟨w,h.basic.inside w.property,rfl⟩
    exact not_not.mp fun hn => mem_compl.mp (mem_inter.mp hi).2
      (h.basic.on_subset w.property (mem_filter.mpr ⟨mem_univ _,hn⟩))
  have hl : j ∈ active b r \ (active b r ∩ sᶜ) :=
    mem_sdiff.mpr ⟨ha,fun hi => mem_compl.mp (mem_inter.mp hi).2 hs⟩
  conv_rhs => rw [width_gain (s := active b r ∩ sᶜ) _ inter_subset_left]
  apply Nat.add_le_add_left
  apply Nat.one_le_iff_ne_zero.mpr
  intro he
  have hh : Code.restrict F₂ (active b r \ (active b r ∩ sᶜ)) y ∈
      puncture (shorten D (active b r ∩ sᶜ)) (active b r \ (active b r ∩ sᶜ)) := ⟨_,hm,rfl⟩
  rw [Submodule.finrank_eq_zero.mp he,Submodule.mem_bot] at hh
  exact hw (congrFun hh ⟨_,hl⟩)

theorem half_weight :
    let k := width (plane (projected d a u p)) (active b r ∩ sᶜ)
    5 ≤ weight b r ∧ (1 ≤ k → 7 ≤ weight b r) ∧ (2 ≤ k → 8 ≤ weight b r) := by
  intro k
  have hn : r ≠ 0 := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (active b r ∩ s).card by rw [h.left];decide)
    intro he
    simpa [he,active,eval] using (mem_inter.mp hi).1
  obtain ⟨h1,h2,h3⟩ := h.basic.scheme.ruling_weight h.basic.pivot (h.basic.middle rfl) h.first hn
  have he := h.extra
  unfold k;omega

variable {x : Test} (hx : x ∈ rulingSpace d u) (he : active b x = sᶜ)
include hx he

theorem toggle : CleanPair d a b c u p T s (r+x) t := by
  have hh : active b (r+x) ∩ s = active b r ∩ s := by
    ext i
    by_cases hi : i ∈ s
    · have h0 : eval (b i) x = 0 := not_not.mp fun hn =>
        mem_compl.mp (he ▸ (mem_filter.mpr ⟨mem_univ _,hn⟩ : i ∈ active b x)) hi
      simp [active,eval_add,h0]
    simp [hi]
  exact ⟨h.basic,(rulingSpace d u).add_mem h.first hx,h.second,by rw [hh,h.left],h.right,
    by rw [hh];exact h.apart⟩

theorem parts :
    width (plane (projected d a u p)) (active b r ∩ sᶜ) +
    width (plane (projected d a u p)) (active b (r+x) ∩ sᶜ) ≤ 2 := by
  have hu : active b r ∪ active b x = (active b r ∩ s) ∪ sᶜ := by
    rw [he]; ext; simp; tauto
  have hl := active_weight b r x
  rw [hu,card_union_of_disjoint (disjoint_left.mpr fun i hi hj =>
    mem_compl.mp hj (mem_inter.mp hi).2), h.left,show weight b x = sᶜ.card by unfold weight;rw [he],
    card_compl,Fintype.card_fin,h.basic.size] at hl
  have h1 := h.half_weight
  have h2 := (h.toggle hx he).half_weight
  have h3 := h.basic.plane.1
  have h4 := width_mono (plane (projected d a u p)) (inter_subset_right (s₁ := active b r) (s₂ := sᶜ))
  have h5 := width_mono (plane (projected d a u p)) (inter_subset_right (s₁ := active b (r+x)) (s₂ := sᶜ))
  dsimp only at h1 h2
  omega

end CleanPair

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

theorem Code.mask_of_width {D : Code F₂ (Fin 22)} {s t : Positions}
    (hu : width D s + width D t ≤ width D (s ∪ t)) {w} (hw : w ∈ D) :
    ∃ z ∈ D, (∀ i ∈ s, z i = w i) ∧ (∀ i ∈ t, z i = 0) := by
  have hh : shorten D s ⊓ shorten D t = shorten D (s ∪ t) := by
    ext x; rw [Submodule.mem_inf,mem_shorten,mem_shorten,mem_shorten]; simp only [mem_union,or_imp,forall_and];tauto
  have he : shorten D s ⊔ shorten D t = D := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le inf_le_left inf_le_left)
    have hd := Submodule.finrank_sup_add_finrank_inf_eq (shorten D s) (shorten D t)
    rw [hh] at hd
    have hm (r : Positions) : width D r + finrank F₂ (shorten D r) = finrank F₂ D := map_dim D _
    have := hm s;have := hm t;have := hm (s ∪ t)
    omega
  rw [← he] at hw
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hw
  exact ⟨y,hy.1,fun i hi => by rw [Pi.add_apply,(mem_shorten.mp hx).2 i hi,zero_add],(mem_shorten.mp hy).2⟩

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {T : Space} {r t : Test}

namespace CleanPair
variable (h : CleanPair d a b c u p T s r t)
include h
variable {x : Test} (hx : x ∈ rulingSpace d u) (he : active b x = sᶜ)
include hx he

theorem mask_lift {w : Word} (hw : w ∈ plane (projected d a u p)) :
    ∃ z ∈ plane (projected d a u p), ∀ i ∈ sᶜ, z i = encode b r i * w i := by
  have hh : active b r ∩ sᶜ ∪ active b (r+x) ∩ sᶜ = sᶜ := by
    ext i
    by_cases hi : i ∈ sᶜ
    · have h1 := (bits _).resolve_left (mem_filter.mp (show i ∈ active b x by rwa [he])).2
      rcases bits (eval (b i) r) with h2|h2 <;> simp [active,hi,eval_add,h1,h2]
    simp [hi]
  have hl := h.basic.scheme.width_two h.basic.pivot
    (s := sᶜ) (by rw [card_compl,Fintype.card_fin,h.basic.size])
  rw [← hh] at hl
  obtain ⟨z,hz,h1,h2⟩ := Code.mask_of_width ((h.parts hx he).trans hl) hw
  refine ⟨z,hz,fun i hi => ?_⟩
  rcases bits (eval (b i) r) with hr|hr
  · have h3 := (bits _).resolve_left (mem_filter.mp (show i ∈ active b x by rwa [he])).2
    rw [h2 i (mem_inter.mpr ⟨by simp [active,eval_add,hr,h3],hi⟩)]
    simp [encode,hr]
  rw [h1 i (mem_inter.mpr ⟨by simp [active,hr],hi⟩)]
  simp [encode,hr]

theorem localized {w : Word} (hw : w ∈ plane (projected d a u p)) :
    mask (active b r ∩ s) w ∈ perp (rows (table d c)) := by
  obtain ⟨z,hz,hz'⟩ := h.mask_lift hx he hw
  have ht : mask (active b r ∩ s) w = w * encode b r + z * encode b x := by
    funext i
    by_cases hi : i ∈ s
    · have h0 : eval (b i) x = 0 := not_not.mp fun hn =>
        mem_compl.mp (he ▸ (mem_filter.mpr ⟨mem_univ _,hn⟩ : i ∈ active b x)) hi
      rcases bits (eval (b i) r) with hv|hv <;> simp [mask,active,hi,h0,hv,encode]
    have h1 := (bits _).resolve_left (mem_filter.mp (show i ∈ active b x by rw [he];exact mem_compl.mpr hi)).2
    simp [mask,hi,hz' i (mem_compl.mpr hi),encode,h1,mul_comm,CharTwo.add_self_eq_zero]
  rw [ht]
  have ho := (h.basic.scheme.slice h.basic.pivot).orthogonal
  apply Submodule.add_mem
  · apply ho
    apply Submodule.mul_mem_mul hw
    rw [← line_code];exact ⟨_,h.first,rfl⟩
  apply ho
  apply Submodule.mul_mem_mul hz
  rw [← line_code];exact ⟨_,hx,rfl⟩

end CleanPair

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {T : Space} {r t : Test}

namespace CleanPair
variable (h : CleanPair d a b c u p T s r t)
include h
variable {x : Test} (hx : x ∈ rulingSpace d u) (he : active b x = sᶜ)
include hx he

theorem basis_le {B : Space} (hr : r ∈ B) (ht : t ∈ B) (h0 : x ∈ B) :
    rulingSpace d u ≤ B := by
  let R := rulingSpace d u
  let J := R ⊓ B
  have hh : 3 ≤ dim J := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (active b r ∩ s).card by rw [h.left];decide)
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (active b t ∩ s).card by rw [h.right];decide)
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (active b x).card by rw [he,card_compl,Fintype.card_fin,h.basic.size];decide)
    have h1 := (mem_filter.mp (mem_inter.mp hi).1).2
    have h2 := (mem_filter.mp (mem_inter.mp hj).1).2
    have h3 := (mem_filter.mp hk).2
    have h4 : eval (b i) t = 0 := not_not.mp fun hn =>
      disjoint_left.mp h.apart hi (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hn⟩,(mem_inter.mp hi).2⟩)
    have h5 (l) (hl : l ∈ s) : eval (b l) x = 0 := not_not.mp fun hn =>
      mem_compl.mp (he ▸ (mem_filter.mpr ⟨mem_univ _,hn⟩ : l ∈ active b x)) hl
    apply three_dim (T := J) (B := K b {i}) (x := t) (y := x) (z := r) ⟨h.second,ht⟩ ⟨hx,h0⟩ ⟨h.first,hr⟩
    · intro e; simp [e,eval] at h2
    · intro e; simp [e,eval] at h3
    · intro e; exact h2 (e.symm ▸ h5 j (mem_inter.mp hj).2)
    · exact mem_K.mpr (by simpa using h4)
    · exact mem_K.mpr (by simpa using h5 i (mem_inter.mp hi).2)
    exact fun h => h1 (mem_K.mp h _ (mem_singleton_self _))
  have hd : dim R = 3 := Ruling.dimension ⟨_,_,h.basic.unit,rfl⟩
  have hh' : J = R := Submodule.eq_of_le_of_finrank_le inf_le_left (hd.le.trans hh)
  exact (inf_eq_left.mp hh')

theorem detects {i j : Fin 22}
    (h1 : eval (b i) r = eval (b j) r) (h2 : eval (b i) t = eval (b j) t)
    (h3 : eval (b i) x = eval (b j) x) :
    point (lost d b u) i = point (lost d b u) j := by
  let e (k : Fin 22) : Word →ₗ[F₂] F₂ := LinearMap.proj k
  let B : Space := LinearMap.ker ((e i - e j).comp (encode b))
  have hh (y) : y ∈ B ↔ eval (b i) y = eval (b j) y := by
    change eval (b i) y - eval (b j) y = 0 ↔ _
    exact sub_eq_zero
  have hl := h.basis_le hx he ((hh _).mpr h1) ((hh _).mpr h2) ((hh _).mpr h3)
  funext k
  have hm := row_mem (lost d b u) k
  rw [← line_code] at hm
  obtain ⟨y,hy,hz⟩ := hm
  change lost d b u k i = lost d b u k j
  rw [← hz]; exact (hh _).mp (hl hy)

theorem support_exact : movingSet d b u = sᶜ ∪ (active b r ∩ s) ∪ (active b t ∩ s) := by
  rw [moving_eq,← he]
  ext i
  have hh (y) : i ∈ active b y ↔ eval (b i) y ≠ 0 := by simp [active]
  by_cases hi : i ∈ s
  · have hn : i ∉ active b x := by rw [he];simp [hi]
    simp only [mem_compl,mem_silent,mem_union,mem_inter,hi,and_true,hn,false_or,hh]
    refine ⟨fun h0 => by
      by_contra! h1
      have hl := h.basis_le hx he (B := K b {i}) (mem_K.mpr (by simpa using h1.1))
        (mem_K.mpr (by simpa using h1.2)) (mem_K.mpr (by simpa [hh] using hn))
      exact h0 (fun y hy => mem_K.mp (hl hy) i (mem_singleton_self _)),
      fun h1 h0 => h1.elim (fun h2 => h2 (h0 _ h.first)) (fun h2 => h2 (h0 _ h.second))⟩
  have ha : i ∈ active b x := by rw [he];simp [hi]
  exact iff_of_true (mem_compl.mpr (fun hn => (hh _).mp ha (mem_silent.mp hn _ hx)))
    (mem_union_left _ (mem_union_left _ ha))

end CleanPair

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {T : Space} {r t : Test}

namespace CleanPair
variable (h : CleanPair d a b c u p T s r t)
include h
variable {x : Test} (hx : x ∈ rulingSpace d u) (he : active b x = sᶜ)
include hx he

theorem size_moving : (movingSet d b u).card = 14 := by
  rw [h.support_exact hx he,card_union_of_disjoint,card_union_of_disjoint,
    card_compl,Fintype.card_fin,h.basic.size,h.left,h.right]
  · exact disjoint_left.mpr fun i hi hj => mem_compl.mp hi (mem_inter.mp hj).2
  exact disjoint_left.mpr fun i hi hj => (mem_union.mp hi).elim
    (fun h => mem_compl.mp h (mem_inter.mp hj).2) (fun hl => disjoint_left.mp h.apart hl hj)

theorem same {i j : Fin 22} (hi : i ∈ active b r ∩ s) (hj : j ∈ active b r ∩ s) :
    point (lost d b u) i = point (lost d b u) j := by
  have hh (k) (hk : k ∈ active b r ∩ s) :
      eval (b k) r = 1 ∧ eval (b k) t = 0 ∧ eval (b k) x = 0 :=
    ⟨(bits _).resolve_left (mem_filter.mp (mem_inter.mp hk).1).2,
     not_not.mp fun hn => disjoint_left.mp h.apart hk
       (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hn⟩,(mem_inter.mp hk).2⟩),
     not_not.mp fun hn => mem_compl.mp (he ▸ (mem_filter.mpr ⟨mem_univ _,hn⟩ : k ∈ active b x))
       (mem_inter.mp hk).2⟩
  have h1 := hh i hi;have h2 := hh j hj
  exact h.detects hx he (h1.1.trans h2.1.symm) (h1.2.1.trans h2.2.1.symm) (h1.2.2.trans h2.2.2.symm)

theorem rank_one : width (plane (projected d a u p)) (active b r ∩ s) ≤ 1 := by
  let W := active b r ∩ s
  let n := table d c
  have hl : width (plane (projected d a u p)) W + width (rows n) W ≤ W.card := by
    apply width_orthogonal
    intro w hw y hy
    have hh := mem_perp.mp (h.localized hx he hw) _ hy
    simp only [dotProduct,mask,mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter] at hh; exact hh
  have hm : Globally (fun a => PhysicalBound a (22-(movingSet d b u).card)) := by
    rw [h.size_moving hx he]; exact middle_physical (h.basic.middle rfl)
  have hc : Covers n := fun i => h.basic.scheme.table_cover univ ⟨i,mem_univ _⟩
  have ht : W ⊆ movingSet d b u := by rw [h.support_exact hx he];exact subset_union_right.trans subset_union_left
  have hh : 2 ≤ width (rows n) W := by
    by_contra! hle
    have hu : W.card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      have hd := h.basic.scheme.exterior_unique h.basic.unit hm rfl (point (lost d b u) j)
      exact congrArg Subtype.val (hd ⟨i,ht hi⟩ (mem_group.mpr (h.same hx he hi hj))
        ⟨j,ht hj⟩ (mem_group.mpr rfl) (narrow_constant hc (by omega) hi hj))
    have : W.card = 3 := h.left
    omega
  change _ ≤ W.card at hl
  have : W.card = 3 := h.left
  unfold W at *;omega

theorem wide : width (plane (projected d a u p)) (movingSet d b u) = 4 := by
  let D := plane (projected d a u p)
  have h1 := h.rank_one hx he
  have h2 := h.swap.rank_one hx he
  have h3 := h.basic.plane.1
  have h4 := h.basic.scheme.width_floor h.basic.pivot
    (h.basic.scheme.global (middle_eleven (h.basic.middle rfl))) (s := movingSet d b u)
    (by rw [h.size_moving hx he];decide)
  rw [h.support_exact hx he] at h4 ⊢
  have := width_union D sᶜ (active b r ∩ s)
  have := width_union D (sᶜ ∪ (active b r ∩ s)) (active b t ∩ s)
  unfold D at *;omega

end CleanPair

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {T : Space} {r t : Test}

namespace CleanPair
variable (h : CleanPair d a b c u p T s r t)
include h
variable {x : Test} (hx : x ∈ rulingSpace d u) (he : active b x = sᶜ)
include hx he

theorem stable_outer :
    Stable (onSet (lost d b u) sᶜ) (puncture (plane (projected d a u p)) sᶜ) := by
  let D := puncture (plane (projected d a u p)) sᶜ
  intro i w hw
  let e : Test →ₗ[F₂] (↥(sᶜ) → F₂) := (Code.restrict F₂ sᶜ).comp (encode b)
  let B : Space := D.comap ((LinearMap.mulRight F₂ w).comp e)
  have hh {r t} (hh : CleanPair d a b c u p T s r t) : r ∈ B := by
    obtain ⟨y,hy,rfl⟩ := hw
    obtain ⟨z,hz,hz'⟩ := hh.mask_lift hx he hy
    exact ⟨_,hz,funext fun j => hz' _ j.property⟩
  have ha : x ∈ B := by
    change e x * w ∈ D
    have hu : e x = 1 := funext fun i =>
      (bits _).resolve_left (mem_filter.mp (show i.val ∈ active b x by rw [he];exact i.property)).2
    rw [hu,one_mul]; exact hw
  have hm := row_mem (lost d b u) i
  rw [← line_code] at hm
  obtain ⟨z,hz,hz'⟩ := hm
  change Code.restrict F₂ sᶜ (lost d b u i) * w ∈ D
  rw [← hz']
  exact h.basis_le hx he (hh h) (hh h.swap) ha hz

theorem outer_data :
    let D := puncture (plane (projected d a u p)) sᶜ
    let q := onSet (lost d b u) sᶜ
    let n := onSet (table d c) sᶜ
    finrank F₂ D = 2 ∧ D ≤ perp (rows n) ∧ (∀ y, DistinctOn n (group q y)) ∧
      ∀ y, (group q y).card ≤ 4 := by
  intro D q n
  have hc : sᶜ.card = 8 := by rw [card_compl,Fintype.card_fin,h.basic.size]
  have hs : sᶜ ⊆ movingSet d b u := by rw [h.support_exact hx he];exact subset_union_left.trans subset_union_left
  have hm : Globally (fun a => PhysicalBound a (22-(movingSet d b u).card)) := by
    rw [h.size_moving hx he]; exact middle_physical (h.basic.middle rfl)
  let f : ↥(sᶜ) → movingSet d b u := fun i => ⟨i.val,hs i.property⟩
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun z : movingSet d b u => z.val) he)
  refine ⟨le_antisymm h.basic.plane.1 (h.basic.scheme.width_two h.basic.pivot hc.ge),?_,?_,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    rw [mem_perp]
    intro y hy
    unfold n at hy
    rw [rows_onSet] at hy
    obtain ⟨v,hv,rfl⟩ := hy
    have hx' : encode b x ∈ rows (lost d b u) := by rw [← line_code];exact ⟨_,hx,rfl⟩
    have hh := mem_perp.mp ((h.basic.scheme.slice h.basic.pivot).orthogonal
      (Submodule.mul_mem_mul hw hx')) _ hv
    rw [restricted_dot]
    change v ⬝ᵥ (w * encode b x) = 0 at hh
    rw [dotProduct,← sum_subset (subset_univ sᶜ) (by
      intro i _ hi
      have hh : encode b x i = 0 := not_not.mp fun hn =>
        hi (he ▸ (mem_filter.mpr ⟨mem_univ _,hn⟩ : i ∈ active b x))
      simp [hh])] at hh
    refine Eq.trans (sum_congr rfl fun i hi => ?_) hh
    have hl : encode b x i = 1 := (bits _).resolve_left
      (mem_filter.mp (show i ∈ active b x by rwa [he])).2
    rw [Pi.mul_apply,hl,mul_one]
  · intro y i hi j hj hh
    exact hf (h.basic.scheme.exterior_unique h.basic.unit hm rfl y (f i) (mem_group.mpr (show point q i = y from mem_group.mp hi))
      (f j) (mem_group.mpr (show point q j = y from mem_group.mp hj)) hh)
  intro y
  have hb : PencilBound b 10 := h.basic.scheme.cycle.cycle.global fun H =>
    (H.middle_local (h.basic.middle rfl H.rotate) (h.basic.middle rfl H.rotate.rotate)).2
  have hl := hb.group_size h.basic.unit (ruling_exterior d u b) y
  rw [← moving_eq,h.size_moving hx he] at hl
  have hs' : (group q y).image f ⊆ group (onSet (lost d b u) (movingSet d b u)) y := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_group.mpr (show point q j = y from mem_group.mp hj)
  have := card_le_card hs'
  rw [card_image_of_injective _ hf] at this
  omega

end CleanPair

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}

theorem Stable.two_points (h : Stable q D)
    (hd : finrank F₂ D = 2) (ho : D ≤ perp (rows n)) (hc : Covers n)
    (he : ∀ x, DistinctOn n (group q x)) (hs : ∀ x, (group q x).card ≤ 4) :
    ∃ i ∈ occupied D, ∃ j ∈ occupied D, point q i ≠ point q j := by
  obtain ⟨x,y,hxy⟩ := duo_exists hd
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy.one
  have ha : i ∈ occupied D := mem_occupied.mpr ⟨_,hxy.left,hi⟩
  refine ⟨i,ha,?_⟩
  by_contra! hh
  have hu : occupied D ⊆ group q (point q i) := fun j hj => mem_group.mpr (hh j hj).symm
  have hm {w} (hw : w ∈ D) (hne : w ≠ 0) : 3 ≤ (support w).card := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
    exact (h.mask_big ho hc he hw hj).trans (card_le_card (by rw [mask_support];exact inter_subset_left))
  have hl : support x ∪ support y ⊆ occupied D := union_subset
    (fun j hj => mem_occupied.mpr ⟨_,hxy.left,mem_support.mp hj⟩)
    (fun j hj => mem_occupied.mpr ⟨_,hxy.right,mem_support.mp hj⟩)
  have := (card_le_card (hl.trans hu)).trans (hs _)
  have := hm hxy.left hxy.one
  have := hm hxy.right hxy.other
  have := hm hxy.next.right hxy.next.other
  have := support_union_weight x y
  omega

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {T : Space} {r t : Test}

namespace CleanPair
variable (h : CleanPair d a b c u p T s r t)
include h
variable {x : Test} (hx : x ∈ rulingSpace d u) (he : active b x = sᶜ)
include hx he

omit hx he in
theorem long_half {U V : Positions} (hu : U ⊆ sᶜ) (hv : V ⊆ sᶜ)
    (hu' : 4 ≤ U.card) (hv' : 3 ≤ V.card)
    (hu0 : Disjoint U (active b r))
    (hv0 : V ⊆ active b r ∨ Disjoint V (active b r))
    (hi : ∃ w ∈ plane (projected d a u p), ∃ i ∈ V, w i ≠ 0)
    (hd : Disjoint U V) :
    active b r ∩ sᶜ = sᶜ \ U := by
  have ha := h.half_weight
  dsimp only at ha
  have hh : weight b r = 3 + (active b r ∩ sᶜ).card := by
    have := card_sdiff_add_card_inter (active b r) s
    rw [h.left,sdiff_eq_inter_compl,add_comm] at this; exact this.symm
  have he' : sᶜ.card = 8 := by rw [card_compl,Fintype.card_fin,h.basic.size]
  have hs : active b r ∩ sᶜ ⊆ sᶜ \ U := fun i hi => mem_sdiff.mpr
    ⟨(mem_inter.mp hi).2,fun hj => disjoint_left.mp hu0 hj (mem_inter.mp hi).1⟩
  have hl : V ⊆ active b r := by
    rcases hv0 with hl|hl
    · exact hl
    have hs' : active b r ∩ sᶜ ⊆ sᶜ \ (U ∪ V) := fun i hi => mem_sdiff.mpr
      ⟨(mem_inter.mp hi).2,fun hj => (mem_union.mp hj).elim
        (fun h => disjoint_left.mp hu0 h (mem_inter.mp hi).1) (fun h => disjoint_left.mp hl h (mem_inter.mp hi).1)⟩
    have := card_le_card hs'
    rw [card_sdiff_of_subset (union_subset hu hv),card_union_of_disjoint hd] at this; omega
  obtain ⟨w,hw,i,hj,hn⟩ := hi
  have hu'' : 1 ≤ width (plane (projected d a u p)) (active b r ∩ sᶜ) := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro hz
    have hm : Code.restrict F₂ (active b r ∩ sᶜ) w ∈
        puncture (plane (projected d a u p)) (active b r ∩ sᶜ) := ⟨_,hw,rfl⟩
    rw [Submodule.finrank_eq_zero.mp hz,Submodule.mem_bot] at hm
    exact hn (congrFun hm ⟨i,mem_inter.mpr ⟨hl hj,hv hj⟩⟩)
  apply eq_of_subset_of_card_le hs
  rw [card_sdiff_of_subset hu];omega

theorem choose_half {U V : Positions} (hu : U ⊆ sᶜ) (hv : V ⊆ sᶜ)
    (hu' : 4 ≤ U.card) (hv' : 3 ≤ V.card)
    (hu0 : ∀ y ∈ rulingSpace d u, ∀ i ∈ U, ∀ j ∈ U, eval (b i) y = eval (b j) y)
    (hv0 : ∀ y ∈ rulingSpace d u, ∀ i ∈ V, ∀ j ∈ V, eval (b i) y = eval (b j) y)
    (hi : ∃ w ∈ plane (projected d a u p), ∃ i ∈ V, w i ≠ 0)
    (hd : Disjoint U V) :
    ∃ r' ∈ rulingSpace d u, active b r' ∩ s = active b r ∩ s ∧ active b r' ∩ sᶜ = sᶜ \ U := by
  have hh {r' : Test} (H : CleanPair d a b c u p T s r' t) (hn : ∃ i ∈ U, eval (b i) r' = 0) :
      active b r' ∩ sᶜ = sᶜ \ U := by
    obtain ⟨i,hi',he'⟩ := hn
    apply H.long_half hu hv hu' hv' _ _ hi hd
    · exact disjoint_left.mpr fun j hj hk => (mem_filter.mp hk).2 ((hu0 _ H.first j hj i hi').trans he')
    by_cases h0 : Disjoint V (active b r')
    · exact .inr h0
    obtain ⟨j,hj,hk⟩ := not_disjoint_iff.mp h0
    exact .inl fun k h => mem_filter.mpr ⟨mem_univ _,(hv0 _ H.first k h j hj).trans_ne (mem_filter.mp hk).2⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < U.card by omega)
  rcases bits (eval (b i) r) with h0|h1
  · exact ⟨_,h.first,rfl,hh h ⟨_,hi,h0⟩⟩
  have h2 := (bits _).resolve_left (mem_filter.mp (show i ∈ active b x by rw [he];exact hu hi)).2
  have H := h.toggle hx he
  refine ⟨_,H.first,?_,hh H ⟨_,hi,by rw [eval_add,h1,h2,CharTwo.add_self_eq_zero]⟩⟩
  ext j
  by_cases hj : j ∈ s
  · have h0 : eval (b j) x = 0 := not_not.mp fun hn =>
      mem_compl.mp (he ▸ (mem_filter.mpr ⟨mem_univ _,hn⟩ : j ∈ active b x)) hj
    simp [active,eval_add,h0]
  simp [hj]

end CleanPair

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {T : Space} {r t : Test}

namespace CleanPair
variable (h : CleanPair d a b c u p T s r t)
include h
variable {x : Test} (hx : x ∈ rulingSpace d u) (he : active b x = sᶜ)
include hx he

theorem triples : Triangles (onSet (lost d b u) sᶜ) (puncture (plane (projected d a u p)) sᶜ) := by
  let D := puncture (plane (projected d a u p)) sᶜ
  let q := onSet (lost d b u) sᶜ
  let n := onSet (table d c) sᶜ
  obtain ⟨hl,ho,hd,hs⟩ := h.outer_data hx he
  have hc : Covers n := h.basic.scheme.table_cover _
  have H := h.stable_outer hx he
  apply H.triangles ho hc hd
  intro l
  by_contra! hh
  obtain ⟨j,hj,k,hk,hjk⟩ := H.two_points hl ho hc hd hs
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ occupied D, l ≠ point q i := by
    by_cases hj' : l = point q j
    · exact ⟨_,hk,hj' ▸ hjk⟩
    exact ⟨_,hj,hj'⟩
  let U := (group q l).image Subtype.val
  let V := (group q (point q i)).image Subtype.val
  have sub (l) : (group q l).image Subtype.val ⊆ sᶜ := by
    intro j hj
    obtain ⟨k,_,rfl⟩ := mem_image.mp hj
    exact k.property
  have eq (l) (y) (hy : y ∈ rulingSpace d u) (j) (hj : j ∈ (group q l).image Subtype.val)
      (k) (hk : k ∈ (group q l).image Subtype.val) : eval (b j) y = eval (b k) y := by
    obtain ⟨j,hjj,rfl⟩ := mem_image.mp hj
    obtain ⟨k,hkk,rfl⟩ := mem_image.mp hk
    exact ruling_constant hy (show point q j = point q k from (mem_group.mp hjj).trans (mem_group.mp hkk).symm)
  have hu : 4 ≤ U.card := by rwa [show U = _ from rfl,card_image_of_injective _ Subtype.val_injective]
  obtain ⟨w,hw,hwi⟩ := mem_occupied.mp hi
  have hv : 3 ≤ V.card := by
    rw [show V = _ from rfl,card_image_of_injective _ Subtype.val_injective]
    exact (H.mask_big ho hc hd hw hwi).trans (card_le_card (by rw [mask_support];exact inter_subset_right))
  have hiw : ∃ w ∈ plane (projected d a u p), ∃ i ∈ V, w i ≠ 0 := by
    obtain ⟨w,hw,rfl⟩ := hw
    exact ⟨_,hw,_,mem_image_of_mem Subtype.val (mem_group.mpr rfl : i ∈ group q (point q i)),hwi⟩
  have hap : Disjoint U V := by
    apply disjoint_left.mpr
    intro j hj hk
    obtain ⟨j,hjj,rfl⟩ := mem_image.mp hj
    obtain ⟨k,hk,hkj⟩ := mem_image.mp hk
    have e : k = j := Subtype.ext hkj
    subst k
    exact hi' ((mem_group.mp hjj).symm.trans (mem_group.mp hk))
  obtain ⟨r',hr,hr',hr0⟩ := h.choose_half hx he (sub _) (sub _) hu hv (eq _) (eq _) hiw hap
  obtain ⟨t',ht,ht',ht0⟩ := h.swap.choose_half hx he (sub _) (sub _) hu hv (eq _) (eq _) hiw hap
  have heq : active b (r'+t') = (active b r ∩ s) ∪ (active b t ∩ s) := by
    rw [← hr',← ht']
    ext i
    by_cases hi : i ∈ s
    · have h0 : ¬ (eval (b i) r' ≠ 0 ∧ eval (b i) t' ≠ 0) := fun hn =>
        disjoint_left.mp h.apart (by rw [← hr'];exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hn.1⟩,hi⟩)
          (by rw [← ht'];exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hn.2⟩,hi⟩)
      simp only [active,mem_filter,mem_union,mem_inter,mem_univ,hi,true_and,and_true,eval_add]
      generalize eval (b i) r' = e, eval (b i) t' = f at *
      exact (show ∀ e f : F₂, ¬ (e ≠ 0 ∧ f ≠ 0) → (e+f ≠ 0 ↔ e ≠ 0 ∨ f ≠ 0) by decide) e f h0
    have hh : i ∈ active b r' ∩ sᶜ ↔ i ∈ active b t' ∩ sᶜ := by rw [hr0,ht0]
    simp [active,hi,eval_add] at hh ⊢
    exact CharTwo.add_eq_zero.mpr ((show ∀ e f : F₂, (e ≠ 0 ↔ f ≠ 0) → e = f by decide) _ _ hh)
  have hw : weight b (r'+t') = 6 := by rw [weight,heq,card_union_of_disjoint h.apart,h.left,h.right]
  have hn := six_ne_zero _ _ hw
  have hb : EvenDyads b 8 := h.basic.scheme.cycle.cycle.global fun H =>
    (H.middle_local (h.basic.middle rfl H.rotate) (h.basic.middle rfl H.rotate.rotate)).1
  have := hb _ (Ruling.one (R := rulingSpace d u) ⟨d,u,h.basic.unit,rfl⟩
    ((rulingSpace d u).add_mem hr ht) hn) (by omega)
  omega

end CleanPair

end Lemmata.MatmulRank23.Binary
