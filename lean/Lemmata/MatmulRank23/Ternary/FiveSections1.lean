module

public import Lemmata.MatmulRank23.Ternary.AtomFrame

/-!
# Directions through a weight-five test (1 of 4)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z : M F₃}
    {S T H : Family F₃} {P Q L : Lines F₃} {p x z q y r : V F₃}
    {s t w u v D E F G : Set I} {i j k l e : I}

namespace AtCaps

theorem twelve_rows (h : AtCaps I) (hf : Formula a b c)
    (hu : Uniform I 5) (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 2)
    (hl : S ≤ byRows P) (hd : 3 ≤ finrank F₃ S) (hs : active a S ⊆ s) :
    12 ≤ s.ncard :=
  h.heavy_twelve hf.flip hn hp (flip_subset hl) (by rwa [turn_dim])
    (by rwa [flip_active]) (fun _ _ h0 => (hu.any_five hf.flip h0).1)

theorem side_cap (h : AtCaps I) (hf : Formula a b c) (hu : Uniform I 5)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 1) (ha : byRows P ≤ hull a s)
    (ht : 11 ≤ s.ncard) : 7 ≤ width a s := by
  by_contra! hsmall
  have hh : perp (hull a s) ≤ byCols (normal P) := by
    rw [← perp_rows];exact perp_anti ha
  have := dim_perp_hull a s
  have := h.heavy_twelve hf hn (plane_normal hp) hh (by omega)
    (perp_scope _ _) (fun _ _ h0 => (hu.any_five hf h0).1)
  have := ncard_parts s;omega

theorem third_cap (h : AtCaps I) (hf : Formula a b c) (hu : Uniform I 5)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 1) (ha : byCols P ≤ hull a s)
    (ht : 11 ≤ s.ncard) : 7 ≤ width a s := by
  by_contra! hsmall
  have := dim_perp_hull a s
  have := h.twelve_rows hf hu hn (plane_normal hp) (perp_hull_le_rows ha)
    (by omega) (perp_scope _ _)
  have := ncard_parts s;omega

theorem ruling (h : AtCaps I) (hf : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 1) (ha : active a (byCols P) ⊆ s) : 15 ≤ s.ncard := by
  have hl : hull a sᶜ ≤ byRows (normal P) := by
    rw [← perp_cols];exact hull_le.mpr fun _ hi => inactive.mp fun hx => hi (ha hx)
  have := h.physical hf (plane_normal hp) hl
  have := Near.twenty_two hf
  have := ncard_parts s;omega

theorem ruling' (h : AtCaps I) (hf : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 1) (ha : active a (byRows P) ⊆ s) : 15 ≤ s.ncard := by
  apply h.ruling hf.flip hn hp
  rwa [← turn_rows,flip_active]

end AtCaps

namespace FiveSwap

section

variable {α β γ δ : F₃}

/-- Replace the third of three dependent labels by the remaining point on the
projective line. -/
def fourth (a : I → M F₃) (i j k : I) (α β : F₃) : I → M F₃ :=
  fun l => if l = k then α • a i - β • a j else a l

def adjust (c : I → M F₃) (i j k : I) (u v : F₃) : I → M F₃ :=
  fun l => if l = i then c i - u • c k else if l = j then c j - v • c k
    else if l = k then -c k else c l

/-- Exchange in the symmetric square on a ternary projective line. -/
theorem move (h : Formula a b c) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ha : a k = α • a i + β • a j) (hb : b k = γ • b i + δ • b j) :
    Formula (fourth a i j k α β) (fourth b i j k γ δ) (adjust c i j k (α*γ) (β*δ)) := by
  intro X Y Z
  let f := fun l => trace (a l * X) * trace (b l * Y) * trace (c l * Z)
  let d := fun l u => u * trace (a l * X) * trace (b l * Y) * trace (c k * Z)
  let r := d i (α*γ)
  let s := d j (β*δ)
  rw [h]
  refine Eq.trans (b := ∑ l, (f l - (if l = i then r else 0) -
    (if l = j then s else 0) + (if l = k then r+s else 0))) ?_ ?_
  · simp [sum_add_distrib,sum_sub_distrib,f]
  refine sum_congr rfl fun l _ => ?_
  by_cases hi : l = i
  · subst l
    simp [fourth,adjust,hij,hik,f,r,d,Matrix.sub_mul];ring
  by_cases hj : l = j
  · subst l
    simp [fourth,adjust,hij.symm,hjk,f,s,d,Matrix.sub_mul];ring
  by_cases hk : l = k
  · subst l
    simp only [fourth,adjust,ite_eq_right hik.symm,ite_eq_right hjk.symm,ite_true,f,r,s,d,
      ha,hb,Matrix.add_mul,Matrix.neg_mul,Matrix.sub_mul,Matrix.smul_mul,trace_smul,
      trace_add,trace_sub,trace_neg,smul_eq_mul]
    have ht : (2 : F₃) = -1 := by decide
    ring_nf
    rw [ht];ring
  simp [hi,hj,hk,fourth,adjust,f]

end

def Distinct (a : I → M F₃) (t : Set I) :=
   ∀ ⦃i⦄, i ∈ t → ∀ ⦃j⦄, j ∈ t → i ≠ j → Apart F₃ (a i) (a j)

omit [Fintype I] in
theorem coefficients (hd : Distinct a t) (ha : width a t ≤ 2)
    (hi : i ∈ t) (hj : j ∈ t) (hk : k ∈ t)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ α β : F₃, α ≠ 0 ∧ β ≠ 0 ∧ a k = α • a i + β • a j := by
  have hh := hd hi hj hij
  have hl : F₃ ∙ a i ⊔ F₃ ∙ a j ≤ hull a t :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr (mem_hull _ hi))
      ((span_singleton_le_iff_mem _ _).mpr (mem_hull _ hj))
  have he := Submodule.eq_of_le_of_finrank_le hl (ha.trans hh.dim.ge)
  obtain ⟨x,hx,y,hy,he'⟩ := mem_sup.mp (he.ge (mem_hull a hk))
  obtain ⟨α,rfl⟩ := mem_span_singleton.mp hx
  obtain ⟨β,rfl⟩ := mem_span_singleton.mp hy
  refine ⟨α,β,?_,?_,he'.symm⟩
  · intro hn
    apply (hd hj hk hjk).2
    rw [← he',hn,zero_smul,zero_add]
    exact smul_mem _ _ (mem_span_singleton_self _)
  · intro hn
    apply (hd hi hk hik).2
    rw [← he',hn,zero_smul,add_zero]
    exact smul_mem _ _ (mem_span_singleton_self _)

omit [Fintype I] in
theorem vanish (h₁ : i ∈ active a S) (h₂ : j ∈ cell a S i) (h₃ : k ∈ cell a S i)
    {α β : F₃} (hn : α ≠ 0) (hm : β ≠ 0)
    (he : a k = α • a i + β • a j) : k ∉ active (fourth a i j k α β) S := by
  rintro ⟨X,hx,hX⟩
  change trace (fourth a i j k α β k * X) ≠ 0 at hX
  simp only [fourth,ite_true,Matrix.sub_mul,Matrix.smul_mul,trace_smul,trace_sub,
    smul_eq_mul] at hX
  by_cases hi : i ∈ seen a X
  · have hj : trace (a j * X) ≠ 0 := cell_seen hx hi h₂
    have hk : trace (a k * X) ≠ 0 := cell_seen hx hi h₃
    rw [he,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,trace_add,trace_smul,trace_smul,
      smul_eq_mul,smul_eq_mul] at hk
    have hd : ∀ u v : F₃, u ≠ 0 → v ≠ 0 → u + v ≠ 0 → u-v = 0 := by decide
    exact hX (hd _ _ (mul_ne_zero hn hi) (mul_ne_zero hm hj) hk)
  have hj : j ∉ seen a X := fun hh =>
    hi (cell_seen hx hh ((cell_eq h₂).le (in_cell h₁)))
  exact hX (by rw [not_not.mp hi,not_not.mp hj,mul_zero,mul_zero,sub_zero])

omit [Fintype I] in
theorem related (ht : t ⊆ cell a S l) (hi : i ∈ t) (hj : j ∈ t) :
    j ∈ cell a S i := (cell_eq (ht hi)).le (ht hj)

theorem second (hl : LeastSupport a S) (h : Formula a b c) (ht : t ⊆ cell a S l) :
    Distinct b t := fun _ hi _ hj hne => (hl.apart h (ht hi).1 (related ht hi hj) hne).symm

theorem first (hl : LeastSupport a S) (h : Formula a b c) (ht : t ⊆ cell a S l)
    (ht' : t.ncard = 3) (hb : width b t = 2) : Distinct a t := by
  intro i hi j hj hij
  have hn : a j ≠ 0 := by
    intro he
    obtain ⟨X,_,hx⟩ := (ht hj).1
    exact hx (by rw [he,Matrix.zero_mul,trace_zero])
  refine ⟨?_,?_⟩
  · intro he
    obtain ⟨X,_,hx⟩ := (ht hi).1
    exact hx (by rw [he,Matrix.zero_mul,trace_zero])
  rintro h'
  obtain ⟨d,hd⟩ := mem_span_singleton.mp h'
  have hd0 : d ≠ 0 := fun h => hn (by rw [← hd,h,zero_smul])
  obtain ⟨k,hk,hik,hjk⟩ : ∃ k ∈ t, i ≠ k ∧ j ≠ k := by
    by_contra! hsmall
    have := Set.ncard_mono (show t ⊆ {i,j} from by
      intro k hk;by_cases he : i = k
      · exact Or.inl he.symm
      exact Or.inr (hsmall k hk he).symm)
    rw [Set.ncard_pair hij] at this;omega
  obtain ⟨α,β,hα,hβ,he⟩ := coefficients (second hl h ht) hb.le hj hk hi hjk hij.symm hik.symm
  have hh := (h.cycle.cycle.pair_move hij.symm hd.symm (-α/d)).cycle
  apply (second hl hh ht hk hi hik.symm).2
  rw [ite_eq_left rfl,ite_eq_right hik.symm,he,div_mul_cancel₀ _ hd0,neg_smul,
    add_comm (α • b j) (β • b k),add_assoc,add_neg_cancel,add_zero]
  exact smul_mem _ _ (mem_span_singleton_self _)

theorem three (hl : LeastSupport a S) (h : Formula a b c) (ht : t ⊆ cell a S l)
    (ht' : t.ncard = 3) (hb : width b t = 2) : width a t = 3 := by
  have := width_le a t
  by_contra hn
  obtain ⟨i,j,k,hij,hik,hjk,he⟩ := Set.ncard_eq_three.mp ht'
  have hi : i ∈ t := by simp [he]
  have hj : j ∈ t := by simp [he]
  have hk : k ∈ t := by simp [he]
  obtain ⟨α,β,hα,hβ,ha⟩ := coefficients (first hl h ht ht' hb) (by omega) hi hj hk hij hik hjk
  obtain ⟨γ,δ,_,_,hb'⟩ := coefficients (second hl h ht) hb.le hi hj hk hij hik hjk
  have hv := vanish (ht hi).1 (related ht hi hj) (related ht hi hk) hα hβ ha
  have hm := hl (move h hij hik hjk ha hb')
  have ht'' : active (fourth a i j k α β) S ⊆ active a S \ {k} := by
    intro x hx
    have hne : x ≠ k := fun he => hv (he ▸ hx)
    obtain ⟨X,hX,hh⟩ := hx
    exact ⟨⟨X,hX,by simpa only [seen,Set.mem_ofPred_eq,fourth,ite_eq_right hne] using hh⟩,hne⟩
  have := hm.trans (Set.ncard_mono ht'')
  have := delete_size (ht hk).1
  omega

theorem third (hl : LeastSupport a S) (h : Formula a b c) (ht : t ⊆ cell a S l) :
    Distinct c t := by
  intro i hi j hj hij
  have hn : c i ≠ 0 := by
    intro he
    have hh := (h.cycle.erase_zero he).cycle.cycle
    exact hl.nonzero hh (ht hi).1 (ite_eq_left rfl)
  refine ⟨hn,?_⟩
  rintro h'
  obtain ⟨d,hd⟩ := mem_span_singleton.mp h'
  have hd0 : d ≠ 0 := by
    intro h0
    have he : c j = 0 := by rw [← hd,h0,zero_smul]
    have hh := (h.cycle.erase_zero he).cycle.cycle
    exact hl.nonzero hh (ht hj).1 (ite_eq_left rfl)
  obtain ⟨r,hr⟩ := cell_ratio (ht hi).1 (related ht hi hj)
  have he := hl ((h.cycle.pair_move hij.symm hd.symm (-r/d)).cycle.cycle)
  have hu : active (fun k => if k = i then a i + (-r / d * d) • a j else a k) S ⊆
      active a S \ {i} := by
    rintro k ⟨X,hx,hk⟩
    change trace ((if k = i then a i + (-r / d * d) • a j else a k) * X) ≠ 0 at hk
    by_cases hki : k = i
    · simp [hki,div_mul_cancel₀ _ hd0,← sub_eq_add_neg,hr _ hx] at hk
    exact ⟨⟨X,hx,by rwa [ite_eq_right hki] at hk⟩,hki⟩
  have := he.trans (Set.ncard_mono hu)
  have := delete_size (ht hi).1
  omega

section

variable {α β γ δ : F₃}

theorem different (hl : LeastSupport a S) (h : Formula a b c) (hi : i ∈ active a S)
    (hj : j ∈ active a S) (hk : k ∈ active a S)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hb : b k = α • b i + β • b j) (hc : c k = γ • c i + δ • c j)
    (hs : ∀ X ∈ S, trace ((a i - (α*γ) • a k) * X) = 0) : False := by
  have he := hl ((move h.cycle hij hik hjk hb hc).cycle.cycle)
  have hu : active (adjust a i j k (α*γ) (β*δ)) S ⊆ active a S \ {i} := by
    rintro m ⟨X,hx,hm⟩
    change trace (adjust a i j k (α*γ) (β*δ) m * X) ≠ 0 at hm
    by_cases hmi : m = i
    · simp [adjust,hmi,hs _ hx] at hm
    refine ⟨?_,hmi⟩
    by_cases hmj : m = j
    · rwa [hmj]
    by_cases hmk : m = k
    · rwa [hmk]
    exact ⟨X,hx,by simpa only [seen,Set.mem_ofPred_eq,adjust,ite_eq_right hmi,ite_eq_right hmj,ite_eq_right hmk] using hm⟩
  have := he.trans (Set.ncard_mono hu)
  have := delete_size hi
  omega

theorem minus (hl : LeastSupport a S) (h : Formula a b c) (ht : t ⊆ cell a S l)
    (hi : i ∈ t) (hj : j ∈ t) (hk : k ∈ t)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ha : α ≠ 0) (hg : γ ≠ 0)
    (hb : b k = α • b i + β • b j) (hc : c k = γ • c i + δ • c j)
    (hx : X ∈ S) (hxi : i ∈ seen a X) :
    trace (a i * X) = -(α*γ) * trace (a k * X) := by
  obtain ⟨d,hd⟩ := cell_ratio (ht hi).1 (related ht hi hk)
  have hne : d ≠ α*γ := fun he => different hl h (ht hi).1 (ht hj).1 (ht hk).1
    hij hik hjk hb hc (he ▸ hd)
  have he := hd _ hx
  rw [Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,smul_eq_mul,sub_eq_zero] at he
  have hd0 : d ≠ 0 := fun h => hxi (by rw [he,h,zero_mul])
  have hs : ∀ x y : F₃, x ≠ 0 → y ≠ 0 → x ≠ y → x = -y := by decide
  rwa [← hs d _ hd0 (mul_ne_zero ha hg) hne]

end

omit [Fintype I] in
theorem switch {α β : F₃} (hb : b k = α • b i + β • b j) (hn : β ≠ 0) :
    b j = -(β⁻¹*α) • b i + β⁻¹ • b k := by
  rw [hb,neg_smul,mul_smul,smul_add,inv_smul_smul₀ hn,neg_add_cancel_left]

theorem also_three (hl : LeastSupport a S) (h : Formula a b c) (ht : t ⊆ cell a S l)
    (ht' : t.ncard = 3) (hb : width b t = 2) : width c t = 3 := by
  have := width_le c t
  by_contra hn
  obtain ⟨i,j,k,hij,hik,hjk,he⟩ := Set.ncard_eq_three.mp ht'
  have hi : i ∈ t := by simp [he]
  have hj : j ∈ t := by simp [he]
  have hk : k ∈ t := by simp [he]
  obtain ⟨α,β,hα,hβ,h₁⟩ := coefficients (second hl h ht) hb.le hi hj hk hij hik hjk
  obtain ⟨γ,δ,hγ,hδ,h₂⟩ := coefficients (third hl h ht) (by omega) hi hj hk hij hik hjk
  obtain ⟨X,hx,hxi⟩ := (ht hi).1
  have h₃ := minus hl h ht hi hj hk hij hik hjk hα hγ h₁ h₂ hx hxi
  have h₄ := minus hl h ht hj hi hk hij.symm hjk hik hβ hδ
    (h₁.trans (add_comm _ _)) (h₂.trans (add_comm _ _)) hx (cell_seen hx hxi (related ht hi hj))
  have h₅ := minus hl h ht hi hk hj hik hij hjk.symm (neg_ne_zero.mpr (mul_ne_zero
    (inv_ne_zero hβ) hα)) (neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hδ) hγ))
    (switch h₁ hβ) (switch h₂ hδ) hx hxi
  rw [h₄,neg_mul_neg,mul_mul_mul_comm β⁻¹ α δ⁻¹ γ,← mul_inv] at h₅
  have h₆ : trace (a i * X) = α*γ * trace (a k * X) := by
    refine h₅.trans ?_
    rw [← mul_assoc,neg_mul_neg,mul_comm (β*δ)⁻¹, mul_assoc (α * γ),inv_mul_cancel₀ (mul_ne_zero hβ hδ),mul_one]
  rw [neg_mul,← h₆] at h₃
  have hs : ∀ t : F₃, t = -t → t = 0 := by decide
  exact hxi (hs _ h₃)

end FiveSwap

/-- A ruling with footprints in each of the other two slots. -/
structure FiveRay (a b c : I → M F₃) (s : Set I) (P : Lines F₃) : Prop
    extends RulingFrame a b c s P where
  caps : AtCaps I
  min : Uniform I 5
  length : Fintype.card I ≤ 22

section

open TightRay

namespace FiveRay

theorem size (h : FiveRay a b c s P) : 15 ≤ s.ncard :=
  h.caps.ruling h.formula h.length h.line h.scope.le

theorem cap (h : FiveRay a b c s P) (hi : i ∈ s) :
    (group a P i).ncard + 10 ≤ s.ncard := by
  have := (h.caps.pencil h.formula h.line cut_le (h.cut_dim hi).ge (h.rest i)).1
  have := Set.ncard_sdiff_add_ncard_of_subset (h.sub i);omega

theorem equation (h : FiveRay a b c s P) (hc : byCols P ≤ hull c t) :
    readWidth c (perp (byCols P)) t + 3 = width c t := by
  have he := exteriorTests_dim hc
  change readWidth c (perp (byCols P)) t + 3 * finrank F₃ P = width c t at he
  rwa [h.line,mul_one] at he

theorem measured (h : FiveRay a b c s P) : readWidth c (perp (byCols P)) s + 3 = width c s :=
  h.equation h.common

theorem low (h : FiveRay a b c s P) : 5 ≤ readWidth c (perp (byCols P)) s := by
  have := h.measured
  have := dim_perp_hull c s
  by_contra! hsmall
  obtain ⟨X,hx,Y,hy,hxy⟩ := some_pair (A := perp (hull c s)) (by omega)
  have := h.caps.heavy_nine h.formula.cycle.cycle h.length hxy.dim
    ((active_mono _ (sup_le ((span_singleton_le_iff_mem _ _).mpr hx)
      ((span_singleton_le_iff_mem _ _).mpr hy))).trans (perp_scope _ _))
    (fun _ _ h0 => (h.min.any_five h.formula.cycle.cycle h0).1)
  have := h.size;have := h.length;have := ncard_parts s;omega

theorem high (h : FiveRay a b c s P) : readWidth c (perp (byCols P)) s ≤ 6 := by
  have := h.measured;have := width_le_dim c s;omega

theorem span (h : FiveRay a b c s P) (hX : X ∈ byCols P) (h0 : X ≠ 0)
    (ht : seen a X ⊆ t) : byCols P ≤ hull c t := by
  have hr := pure_cols h.line (le_refl _) X hX h0
  rw [← Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr hX)
    ((cPart_dim _).trans (hr.trans h.line.symm))]
  exact (h.formula.gives ht).left_space

theorem accounts (h : FiveRay a b c s P) (hi : i ∈ s) :
    byCols P ≤ hull c (s \ group a P i) := by
  obtain ⟨X,hx,hx0⟩ := nonzero_of_dim (A := cut a (byCols P) i) (h.cut_dim hi ▸ by decide)
  exact h.span hx.1 hx0 ((seen_active a hx).trans (h.rest i).le)

theorem sizes (h : FiveRay a b c s P) (hi : i ∈ s) :
    7 ≤ width b (s \ group a P i) ∧
    6 ≤ width c (s \ group a P i) ∧
    (width c (s \ group a P i) = 6 ↔ (s \ group a P i).ncard = 10) ∧
    width b (s \ group a P i) + width c (s \ group a P i) ≤ (s \ group a P i).ncard + 3 := by
  let V := cut a (byCols P) i
  let t := s \ group a P i
  have hp := h.caps.pencil h.formula h.line cut_le (h.cut_dim hi).ge (h.rest i)
  have hc : Computes a b c t V := h.formula.computes (h.rest i).le
  have hl := hc.right_dim
  have hr := column_ruling_dim h.line (show V ≤ byCols P from cut_le)
  have h₀ : finrank F₃ V = 2 := h.cut_dim hi
  have hm := h.formula.active_read (cols_sends (show V ≤ byCols P from cut_le))
  rw [h.rest i] at hm
  have hv := h.equation (h.accounts hi)
  have hh := h.caps.third_cap h.formula.cycle.cycle h.min h.length h.line (h.accounts hi)
  have hw := h.caps.third h.formula.cycle.cycle h.length h.line (h.accounts hi)
  have h₁ : 7 ≤ width b t := by
    by_contra! hsmall
    have hq : finrank F₃ (rightDirs V) = 2 := by omega
    have := h.caps.physical h.formula.cycle hq (Submodule.eq_of_le_of_finrank_le
      hc.right_dirs (by rw [rows_dim,hq];exact Nat.le_of_lt_succ hsmall)).ge
    unfold t at *;omega
  unfold t at *;omega

theorem numbers (h : FiveRay a b c s P) (h15 : s.ncard = 15) (hi : i ∈ s) :
    (group a P i).ncard ≤ 5 ∧
    (5 ≤ (group a P i).ncard →
      width b (s \ group a P i) = 7 ∧ width c (s \ group a P i) = 6) ∧
    ((group a P i).ncard ≤ 4 → 7 ≤ width c (s \ group a P i)) := by
  have := h.caps.pencil h.formula h.line cut_le (h.cut_dim hi).ge (h.rest i)
  have := h.sizes hi
  have := Set.ncard_sdiff_add_ncard_of_subset (h.sub i)
  omega

theorem data (h : FiveRay a b c s P) (hX : X ∈ byCols P) (h0 : X ≠ 0) :
    let t := seen a X
    let m := t.ncard
    let r := readWidth c (perp (byCols P)) t
    let d := width b t
    1 ≤ r ∧ 4 ≤ d ∧ d + r ≤ m ∧
    ((m = 5 ∧ r = 1 ∧ d = 4) ∨ (m = 7 ∧ r = 2 ∧ d = 5) ∨
      (9 ≤ m ∧ 3 ≤ r ∧ 6 ≤ d ∧ (11 ≤ m → 4 ≤ r ∧ 7 ≤ d))) := by
  dsimp only
  have hr := pure_cols h.line (le_refl _) X hX h0
  have hx := (h.formula.gives (Set.Subset.refl (seen a X))).right_space
  have hp := (rPart_dim _).trans hr
  have hc := h.span hX h0 (Set.Subset.refl _)
  have := h.equation hc
  have := h.formula.factor_rank X
  have := (h.min h.formula).fst X hr
  have := h.caps.dyad h.formula h.length hr
  have := h.formula.five_width h.length hr
  have := h.caps.side_cap h.formula.cycle h.min h.length hp hx
  have := h.caps.third_cap h.formula.cycle.cycle h.min h.length h.line hc
  have := h.caps.side h.formula.cycle h.length hp hx
  have := h.caps.third h.formula.cycle.cycle h.length h.line hc
  unfold wt at *;omega

theorem least_at (h : FiveRay a b c s P) (h15 : s.ncard = 15) : LeastSupport a (byCols P) := by
  intro a' b' c' h'
  rw [h.scope,h15]
  exact h.caps.ruling h' h.length h.line (.refl _)

theorem minimum (h : FiveRay a b c s P) (hl : LeastSupport a (byCols P)) (i : I) :
    (1 ≤ (group a P i).ncard → 1 ≤ width b (group a P i)) ∧
    (2 ≤ (group a P i).ncard → 2 ≤ width b (group a P i)) ∧
    (5 ≤ (group a P i).ncard → 3 ≤ width b (group a P i)) := by
  have hh : 2 * (group a P i).ncard < 3 ^ width b (group a P i) :=
    hl.ternary_cell h.formula i
  have h₀ (n : ℕ) (hn : width b (group a P i) ≤ n) : 2 * (group a P i).ncard < 3 ^ n :=
    hh.trans_le (Nat.pow_le_pow_right (by decide) hn)
  have := h₀ 0
  have := h₀ 1
  have := h₀ 2
  omega

end FiveRay

end

structure FyPivots (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (w : Set I)
    (d : I → M F₃) : Prop extends FiveRay a b c s P where
  pins : w ⊆ s
  many : w.ncard = readWidth c (perp (byCols P)) s
  full_read : (perp (byCols P)).map (words c w) = ⊤
  member : ∀ i ∈ w, d i ∈ perp (byCols P)
  diag : ∀ i ∈ w, ∀ j ∈ w, trace (c j * d i) = if j = i then 1 else 0

namespace FyPivots

open TightRay

variable {d : I → M F₃}

theorem mk_pivots (h : FiveRay a b c s P) : ∃ w d, FyPivots a b c s P w d := by
  obtain ⟨w,hw,h4,he⟩ := Panel.basis_pivots c (perp (byCols P)) s
  have hh (i : I) : ∃ X ∈ perp (byCols P), ∀ j ∈ w, trace (c j * X) = if j = i then 1 else 0 := by
    let f : w → F₃ := fun j => if j.val = i then 1 else 0
    obtain ⟨X,hX,hh⟩ := (show f ∈ (perp (byCols P)).map (words c w) by rw [he];exact mem_top)
    exact ⟨X,hX,fun j hj => congrFun hh ⟨j,hj⟩⟩
  choose d hd hd' using hh
  exact ⟨w,d,h,hw,h4,he,fun i _ => hd i,fun i _ => hd' i⟩

theorem num (h : FyPivots a b c s P w d) : 5 ≤ w.ncard ∧ w.ncard ≤ 6 := by
  rw [h.many];exact ⟨h.low,h.high⟩

theorem own (h : FyPivots a b c s P w d) (hi : i ∈ w) : i ∈ seen c (d i) := by
  change trace (c i * d i) ≠ 0
  simp [h.diag i hi i hi]

theorem only (h : FyPivots a b c s P w d) (hi : i ∈ w) (hj : j ∈ w)
    (hj' : j ∈ seen c (d i)) : j = i := by
  by_contra hn
  exact hj' ((h.diag _ hi _ hj).trans (ite_eq_right hn))

theorem matched (h : FyPivots a b c s P w d) (hZ : Z ∈ perp (byCols P))
    (h₀ : ∀ i ∈ w, i ∉ t → trace (c i * Z) = 0) :
    ∃ Y ∈ perp (byCols P),
       (∀ i ∈ s, trace (c i * Y) = trace (c i * Z)) ∧
       (∀ i ∈ s, i ∈ seen c Y → ∃ j ∈ w ∩ t, i ∈ seen c (d j)) := by
  let Y := ∑ i ∈ w.toFinset, trace (c i * Z) • d i
  have hY : Y ∈ perp (byCols P) :=
    sum_mem fun i hi => smul_mem _ _ (h.member _ (Set.mem_toFinset.mp hi))
  have hs : ∀ i ∈ w, trace (c i * (Z-Y)) = 0 := by
    intro i hi
    rw [Matrix.mul_sub,trace_sub,sub_eq_zero,show Y = _ from rfl,Finset.mul_sum,trace_sum,
      Finset.sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi)]
    · simp [trace_smul,h.diag i hi i hi]
    intro k hk hki
    rw [Matrix.mul_smul,trace_smul,h.diag _ (Set.mem_toFinset.mp hk) _ hi,
      ite_eq_right hki.symm,smul_zero]
  have hw : w.ncard ≤ readWidth c (perp (byCols P)) w := by
    rw [readWidth,h.full_read,finrank_top,finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard]
  refine ⟨Y,hY,fun j hj => ?_,fun j _ hYj => ?_⟩
  · have hy : trace (c j * (Z-Y)) = 0 := by
      by_contra hn
      have := read_strict h.pins (sub_mem hZ hY) hj hn hs
      have := h.many;omega
    rw [Matrix.mul_sub,trace_sub,sub_eq_zero] at hy
    exact hy.symm
  by_contra! hno
  apply hYj
  rw [show Y = _ from rfl,Finset.mul_sum,trace_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Matrix.mul_smul,trace_smul]
  by_cases hit : i ∈ t
  · rw [show trace (c j * d i) = 0 from not_not.mp (hno _ ⟨Set.mem_toFinset.mp hi,hit⟩),smul_zero]
  rw [h₀ i (Set.mem_toFinset.mp hi) hit,zero_smul]

theorem resolve (h : Formula a b c) (hi : i ∈ seen a X ∩ seen b Y)
    (hz : X * Y = 0) (ht : seen a X ∩ seen b Y ⊆ insert i t) : c i ∈ hull c t := by
  by_contra hn
  obtain ⟨Z,hZ,hz'⟩ := separator hn
  have he := h X Y Z
  rw [hz,Matrix.zero_mul,trace_zero,Finset.sum_eq_single_of_mem i (mem_univ i)] at he
  · exact mul_ne_zero (mul_ne_zero hi.1 hi.2) hz' he.symm
  intro j _ hj
  by_cases hh : trace (a j * X) * trace (b j * Y) = 0
  · rw [hh,zero_mul]
  have hv : j ∈ seen a X ∩ seen b Y := not_or.mp (mt mul_eq_zero.mpr hh)
  rw [mem_perp_hull.mp hZ j ((ht hv).resolve_left hj),mul_zero]

theorem source (h : FyPivots a b c s P w d) (hi : i ∈ w) (hX : X ∈ byCols P)
    (hx : i ∈ seen a X) :
    b i ∈ hull b ((s \ w) ∩ seen c (d i) ∩ seen a X) := by
  refine resolve h.formula.cycle.cycle ⟨h.own hi,hx⟩ (perp_cols_mul (h.member _ hi) hX) ?_
  intro j hj
  exact or_iff_not_imp_left.mpr fun hn => ⟨⟨⟨h.scope.le ⟨_,hX,hj.2⟩,
    fun hw => hn (h.only hi hw hj.1)⟩,hj.1⟩,hj.2⟩

theorem unpin (_h : FyPivots a b c s P w d) (_ht : t ⊆ s)
    (hv : ∀ i ∈ t, i ∈ w → b i ∈ hull b (t \ w)) : width b t = width b (t \ w) := by
  refine Nat.le_antisymm (finrank_mono (hull_le.mpr fun j hj => ?_))
    (width_mono _ Set.sdiff_subset)
  by_cases hw : j ∈ w
  · exact hv _ hj hw
  exact mem_hull _ ⟨hj,hw⟩

theorem nine (h : FyPivots a b c s P w d) : width b (s \ w) = 9 := by
  rw [← h.full]
  symm
  refine h.unpin (.refl _) fun i hi hw => ?_
  obtain ⟨X,hX,hx⟩ := h.scope.ge hi
  exact hull_mono _ (Set.inter_subset_left.trans Set.inter_subset_left) (h.source hw hX hx)

abbrev loop (b : I → M F₃) (s w : Set I) := {i ∈ s \ w | b i ∈ hull b ((s \ w) \ {i})}

theorem contains (h : FyPivots a b c s P w d) (h15 : s.ncard = 15)
    (hu : u ⊆ s \ w) (hr : width b u < u.ncard) : loop b s w ⊆ u := by
  intro i hi
  by_contra hn
  have hl : hull b (s \ w) ≤ hull b ((s \ w) \ {i}) := by
    refine hull_le.mpr fun j hj => ?_
    by_cases hji : j = i
    · rw [hji];exact hi.2
    exact mem_hull b ⟨hj,hji⟩
  have hd : 9 ≤ width b ((s \ w) \ {i}) := h.nine.ge.trans (finrank_mono hl)
  have he := width_drop b (show u ⊆ (s \ w) \ {i} from
    fun j hj => ⟨hu hj,fun he => hn ((show j = i from he) ▸ hj)⟩)
  rw [Set.ncard_sdiff_singleton_of_mem hi.1] at he
  have := h.num;have := Set.ncard_sdiff_add_ncard_of_subset h.pins;omega

theorem essential (h : FyPivots a b c s P w d) (hu : u ⊆ s \ w)
    (he : loop b s w ⊆ u) : width b u + (s \ w).ncard = u.ncard + 9 := by
  have hm := remove_independent b (show (s \ w) \ u ⊆ s \ w from Set.sdiff_subset)
    (fun i hi hn => hi.2 (he ⟨hi.1,hn⟩))
  rw [Set.sdiff_sdiff_cancel_left hu,h.nine,Set.ncard_sdiff hu] at hm
  have hn := width_drop b hu
  rw [h.nine] at hn
  have := Set.ncard_mono hu;omega

end FyPivots

section

open TightRay

namespace FiveRay

/-- A union of full projective classes of a ruling. -/
def Whole (a : I → M F₃) (P : Lines F₃) (t : Set I) :=
  ∀ i ∈ t, group a P i ⊆ t

omit [Fintype I] in
theorem Whole.diff (ht : Whole a P t) (hu : Whole a P u) : Whole a P (t \ u) := by
  intro i hi j hj
  have hh : i ∈ active a (byCols P) := by
    obtain ⟨X,hx,hX⟩ := hj.1
    exact ⟨X,hx,fun h => hj.2 ⟨X,⟨hx,h⟩,hX⟩⟩
  exact ⟨ht i hi.1 hj,fun h => hi.2 (hu _ h ((cell_eq hj).le (in_cell hh)))⟩

omit [Fintype I] in
theorem Whole.join (ht : Whole a P t) (hu : Whole a P u) : Whole a P (t ∪ u) :=
  fun i hi => hi.elim (fun h => (ht i h).trans Set.subset_union_left)
    (fun h => (hu i h).trans Set.subset_union_right)

omit [Fintype I] in
theorem whole (i : I) : Whole a P (group a P i) :=
  fun _ hj => (cell_eq hj).ge

omit [Fintype I] in
theorem visible (hX : X ∈ byCols P) : Whole a P (seen a X) := fun _ hi => cell_seen hX hi

theorem whole_s (h : FiveRay a b c s P) : Whole a P s := fun i _ => h.sub i

theorem complementary (h : FiveRay a b c s P) (ht : t ⊆ s)
    (hw : width b t + width b (s \ t) ≤ 9) (hu : u ⊆ t) (hv : v ⊆ s \ t) :
    width b (u ∪ v) = width b u + width b v := by
  have he := finrank_sup_add_finrank_inf_eq (hull b t) (hull b (s \ t))
  rw [← hull_union_eq,Set.union_sdiff_cancel ht,← width,h.full] at he
  have hm := finrank_mono (inf_le_inf (hull_mono b hu) (hull_mono b hv))
  have hl := finrank_sup_add_finrank_inf_eq (hull b u) (hull b v)
  rw [← hull_union_eq] at hl
  unfold width at *;omega

end FiveRay

structure FySplit (a b c : I → M F₃) (s : Set I) (P : Lines F₃) : Prop
    extends FiveRay a b c s P where
  fifteen : s.ncard = 15
  split : ∀ i ∈ s, width b (group a P i) + width b (s \ group a P i) = 9

namespace FySplit

open FiveRay

theorem count (h : FySplit a b c s P) (hi : i ∈ s) :
    let G := group a P i
    width b G ≤ 2 ∧ G.ncard ≤ 2 * width b G ∧
    (width b G = 1 → G.ncard = 1) ∧ (width b G = 2 → G.ncard ≤ 4) := by
  have := h.sizes hi;have := h.split i hi
  have := h.minimum (h.least_at h.fifteen) i
  have := width_le b (group a P i)
  dsimp;omega

theorem divide (h : FySplit a b c s P) (ht : t ⊆ s) (hW : Whole a P t) :
    width b t + width b (s \ t) = 9 ∧ t.ncard ≤ 2 * width b t ∧
    (width b t ≤ 1 → t.ncard ≤ 1) ∧ (width b t ≤ 3 → t.ncard ≤ 5) := by
  induction t using WellFounded.induction (measure (fun t : Set I => t.ncard)).wf with
  | h t ih =>
    by_cases hn : t.Nonempty
    · obtain ⟨i,hi⟩ := hn
      let G := group a P i
      have hh : G ⊆ t := hW i hi
      have hi' : i ∈ G := in_cell (h.scope.ge (ht hi))
      have h₀ : 0 < G.ncard := (Set.ncard_pos (s := G)).mpr ⟨i,hi'⟩
      have hm := Set.ncard_sdiff_add_ncard_of_subset hh
      have hr := ih (t \ G) (show (t \ G).ncard < t.ncard by omega)
        (Set.sdiff_subset.trans ht) (hW.diff (whole i))
      have ha := h.complementary (h.sub i) (h.split i (ht hi)).le (Set.Subset.refl G)
        (Set.sdiff_subset_sdiff_left ht : t \ G ⊆ s \ G)
      rw [Set.union_sdiff_cancel hh] at ha
      have hb := h.complementary (h.sub i) (h.split i (ht hi)).le (Set.Subset.refl G)
        (Set.sdiff_subset_sdiff_right hh : s \ t ⊆ s \ G)
      rw [show G ∪ (s \ t) = s \ (t \ G) by have := h.sub i;unfold G at *;grind] at hb
      have hx := h.count (ht hi)
      dsimp only at hx
      unfold G at *
      omega
    rw [Set.not_nonempty_iff_eq_empty.mp hn,Set.sdiff_empty,h.full,Set.ncard_empty]
    have := width_le b ∅
    rw [Set.ncard_empty] at this;omega

end FySplit

end

section

open TightRay FiveRay

namespace FySplit

theorem exact_at (h : FySplit a b c s P) (ht : t ⊆ s) (hW : Whole a P t)
    (hs : ∀ i ∈ t, (group a P i).ncard ≤ 2) :
    width b t = t.ncard := by
  induction t using WellFounded.induction (measure (fun t : Set I => t.ncard)).wf with
  | h t ih =>
    by_cases hn : t.Nonempty
    · obtain ⟨i,hi⟩ := hn
      let G := group a P i
      have hh : G ⊆ t := hW i hi
      have hi' : i ∈ G := in_cell (h.scope.ge (ht hi))
      have h₀ : 0 < G.ncard := (Set.ncard_pos (s := G)).mpr ⟨i,hi'⟩
      have hm := Set.ncard_sdiff_add_ncard_of_subset hh
      have hr := ih (t \ G) (show (t \ G).ncard < t.ncard by omega)
        (Set.sdiff_subset.trans ht) (hW.diff (whole i)) (fun j hj => hs j hj.1)
      have ha := h.complementary (h.sub i) (h.split i (ht hi)).le (Set.Subset.refl G)
        (Set.sdiff_subset_sdiff_left ht : t \ G ⊆ s \ G)
      rw [Set.union_sdiff_cancel hh] at ha
      have := hs i hi;have := h.minimum (h.least_at h.fifteen) i
      have := width_le b G;unfold G at *;omega
    have := width_le b t
    rw [Set.not_nonempty_iff_eq_empty.mp hn,Set.ncard_empty] at *;omega

theorem big (h : FySplit a b c s P) : ∃ i ∈ s, 3 ≤ (group a P i).ncard := by
  by_contra! hno
  have := h.exact_at (Set.Subset.refl _) h.whole_s (fun i hi => Nat.le_of_lt_succ (hno _ hi))
  have := h.full;have := h.fifteen;omega

theorem weight (h : FySplit a b c s P) (hi : i ∈ s) (hm : 3 ≤ (group a P i).ncard)
    (hx : X ∈ cut a (byCols P) i) (h0 : X ≠ 0) :
    let U := (s \ group a P i) \ seen a X
    U.ncard ≤ 1 ∨ (U.ncard = 4 ∧ (group a P i).ncard = 4) := by
  let G := group a P i
  let R := s \ G
  let U := R \ seen a X
  have ht : seen a X ⊆ R := (seen_active a hx).trans (h.rest i).le
  have hu : U ⊆ s := Set.sdiff_subset.trans Set.sdiff_subset
  have hw : Whole a P U := (h.whole_s.diff (whole i)).diff (visible hx.1)
  have hc := h.divide hu hw
  have hh : U ∪ seen a X = R := Set.sdiff_union_of_subset ht
  have he := h.complementary hu hc.1.le (Set.Subset.refl _) (show seen a X ⊆ s \ U from
    fun _ hj => ⟨(ht hj).1,fun h => h.2 hj⟩)
  rw [hh] at he
  have hs := h.count hi
  dsimp only at hs
  have := h.minimum (h.least_at h.fifteen) i
  have := h.split i hi
  have := h.data hx.1 h0
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  have := Set.ncard_sdiff_add_ncard_of_subset (h.sub i)
  have := h.fifteen
  unfold U R G at *
  dsimp only at *;omega

theorem impossible (h : FySplit a b c s P) : False := by
  obtain ⟨i,hi,hm⟩ := h.big
  obtain ⟨X,hx,Y,hy,hxy⟩ := some_pair (h.cut_dim hi).ge
  have hh := hxy.seen_union (h.cut_dim hi) hx hy a
  rw [h.rest i] at hh
  have := (quad a X Y hh).size
  have h₁ := h.weight hi hm hx hxy.1
  have h₂ := h.weight hi hm hy hxy.ne
  have h₃ := h.weight hi hm (add_mem hx hy) hxy.add_nonzero
  have h₄ := h.weight hi hm (sub_mem hx hy) hxy.sub_nonzero
  have := (h.numbers h.fifteen hi).1
  have := Set.ncard_sdiff_add_ncard_of_subset (h.sub i)
  have := h.fifteen
  dsimp only at *;omega

end FySplit

end

namespace FyPivots

open TightRay FiveRay

variable {d : I → M F₃}

def Local (a c d : I → M F₃) (s : Set I) (P : Lines F₃) (i : I) :=
  s ∩ seen c (d i) ⊆ group a P i

theorem same (h : FyPivots a b c s P w d) (h15 : s.ncard = 15) (hi : i ∈ w)
    (hX : X ∈ cut a (byCols P) i) (hj : j ∈ seen c (d i) ∩ seen a X) :
    seen c (d i) ∩ seen a X = loop b s w := by
  have hh : seen c (d i) ∩ seen a X ⊆ s \ w := by
    intro k hk
    refine ⟨h.scope.le ⟨_,hX.1,hk.2⟩,fun hkw => hk.2 ?_⟩
    rw [h.only hi hkw hk.1]
    exact hX.2
  have he := perp_cols_mul (h.member _ hi) hX.1
  refine Set.Subset.antisymm ?_
    (h.contains h15 hh (h.formula.cycle.cycle.inter_relation (.refl _) hj he))
  intro k hk
  exact ⟨hh hk, resolve h.formula.cycle.cycle hk he (fun l hl =>
    or_iff_not_imp_left.mpr fun hn => ⟨hh hl,hn⟩)⟩

theorem off (h : FyPivots a b c s P w d) (h15 : s.ncard = 15) (hi : i ∈ w)
    (hj : j ∈ s ∩ seen c (d i)) (hji : j ∉ group a P i) : j ∈ loop b s w := by
  obtain ⟨X,hX,hx⟩ := (h.rest i).ge ⟨hj.1,hji⟩
  exact (h.same h15 hi hX (show j ∈ seen c (d i) ∩ seen a X from ⟨hj.2,hx⟩)).le ⟨hj.2,hx⟩

theorem enters (h : FyPivots a b c s P w d) (h15 : s.ncard = 15)
    (hi : i ∈ w) (hn : ¬ Local a c d s P i) :
    loop b s w ⊆ seen c (d i) ∩ (s \ group a P i) := by
  obtain ⟨j,hj,hji⟩ := Set.not_subset.mp hn
  obtain ⟨X,hX,hx⟩ := (h.rest i).ge (show j ∈ s \ group a P i from ⟨hj.1,hji⟩)
  rw [← h.same h15 hi hX (show j ∈ seen c (d i) ∩ seen a X from ⟨hj.2,hx⟩)]
  exact Set.inter_subset_inter_right _ (fun _ hk => (h.rest i).le ⟨_,hX,hk⟩)

theorem one (h : FyPivots a b c s P w d) (h15 : s.ncard = 15)
    (h₁ : loop b s w ⊆ group a P j)
    (ht : t ⊆ s) (hW : Whole a P t) : width b t = width b (t \ w) := by
  refine h.unpin ht fun i hi hw => ?_
  by_cases hji : i ∈ group a P j
  · obtain ⟨X,hX,hx⟩ := h.scope.ge (ht hi)
    refine hull_mono _ ?_ (h.source hw hX hx)
    intro l hl
    have hh : l ∈ group a P i := by
      by_contra hn
      exact hn ((cell_eq hji).le (h₁ (h.off h15 hw ⟨hl.1.1.1,hl.1.2⟩ hn)))
    exact ⟨hW _ hi hh,hl.1.1.2⟩
  obtain ⟨X,hX,hx⟩ := (h.rest j).ge ⟨ht hi,hji⟩
  refine hull_mono _ ?_ (h.source hw hX.1 hx)
  intro l hl
  have hh : l ∈ group a P i := by
    by_contra hn
    exact ((h.rest j).le ⟨_,hX,hl.2⟩).2 (h₁ (h.off h15 hw ⟨hl.1.1.1,hl.1.2⟩ hn))
  exact ⟨hW _ hi hh,hl.1.1.2⟩

theorem partition (h : FyPivots a b c s P w d)
    (ht : t ⊆ s) (h₁ : width b t = width b (t \ w))
    (h₂ : width b (s \ t) = width b ((s \ t) \ w))
    (hl : loop b s w ⊆ t ∨ loop b s w ⊆ s \ t) : width b t + width b (s \ t) = 9 := by
  have hd : (t \ w).ncard + ((s \ t) \ w).ncard = (s \ w).ncard := by
    rw [← Set.ncard_union_eq (show Disjoint (t \ w) ((s \ t) \ w) from
      Set.disjoint_left.mpr fun _ hi hj => hj.1.2 hi.1),show (t \ w) ∪ ((s \ t) \ w) = s \ w by grind]
  have hv := width_le b (t \ w)
  have hw := width_le b ((s \ t) \ w)
  have hs := width_union b t (s \ t)
  rw [Set.union_sdiff_cancel ht,h.full] at hs
  rcases hl with hh|hh
  · have := h.essential (Set.sdiff_subset_sdiff_left ht) (fun _ hi => ⟨hh hi,hi.1.2⟩)
    omega
  have := h.essential (show (s \ t) \ w ⊆ s \ w from Set.sdiff_subset_sdiff_left Set.sdiff_subset)
    (fun _ hi => ⟨hh hi,hi.1.2⟩)
  omega

theorem escapes (h : FyPivots a b c s P w d) (h15 : s.ncard = 15) (j : I) :
    ¬ loop b s w ⊆ group a P j := by
  intro hl
  refine FySplit.impossible ⟨h.toFiveRay,h15,?_⟩
  intro i hi
  refine h.partition (h.sub i) (h.one h15 hl (h.sub i) (whole i))
    (h.one h15 hl Set.sdiff_subset (h.whole_s.diff (whole i))) ?_
  by_cases hj : j ∈ group a P i
  · exact Or.inl (hl.trans (cell_eq hj).ge)
  exact Or.inr fun _ hk => ⟨hk.1.1,fun hg => Set.disjoint_left.mp (distinct_cells hj) hg (hl hk)⟩

theorem five (h : FyPivots a b c s P w d) (h15 : s.ncard = 15) : w.ncard = 5 := by
  obtain ⟨i,_⟩ := Set.nonempty_of_ncard_ne_zero (show s.ncard ≠ 0 by omega)
  obtain ⟨j,hj,_⟩ := Set.not_subset.mp (h.escapes h15 i)
  have he : hull b (s \ w) ≤ hull b ((s \ w) \ {j}) := by
    refine hull_le.mpr (fun k hk => ?_)
    by_cases hkj : k = j
    · exact hkj ▸ hj.2
    exact mem_hull _ ⟨hk,hkj⟩
  have hh : width b (s \ w) ≤ width b ((s \ w) \ {j}) := finrank_mono he
  have hs := hh.trans (width_le b _)
  rw [h.nine,Set.ncard_sdiff_singleton_of_mem hj.1,Set.ncard_sdiff h.pins] at hs
  have := h.num
  omega

theorem lock (h : FyPivots a b c s P w d) (h15 : s.ncard = 15) (hi : i ∈ w) (hn : ¬ Local a c d s P i)
    (hX : X ∈ byCols P) (hj : j ∈ loop b s w) (hk : k ∈ loop b s w)
    (hji : j ∉ group a P k) (hxj : j ∉ seen a X) (hxk : k ∉ seen a X) :
    i ∉ seen a X := by
  intro hx
  obtain ⟨Y,hY,hy⟩ := (h.rest k).ge (show j ∈ s \ group a P k from ⟨hj.1.1,hji⟩)
  let r := trace (a i * Y) / trace (a i * X)
  have he : Y - r • X ∈ cut a (byCols P) i := by
    refine ⟨sub_mem hY.1 (smul_mem _ _ hX),?_⟩
    change trace (a i * (Y - r • X)) = 0
    rw [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul,
      div_mul_cancel₀ _ (show trace (a i * X) ≠ 0 from hx),sub_self]
  have hv : j ∈ seen a (Y - r • X) := by
    intro hh
    rw [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,
      show trace (a j * X) = 0 from not_not.mp hxj,smul_zero,sub_zero] at hh
    exact hy hh
  have hs := h.same h15 hi he (show j ∈ seen c (d i) ∩ seen a (Y - r • X) from
    ⟨(h.enters h15 hi hn hj).1,hv⟩)
  apply (hs.ge hk).2
  rw [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,show trace (a k * Y) = 0 from hY.2,
    show trace (a k * X) = 0 from not_not.mp hxk,smul_zero,sub_zero]

theorem escape_word (h : FyPivots a b c s P w d) (h15 : s.ncard = 15) (hi : i ∈ w)
    (hn : ¬ Local a c d s P i) :
    ∃ X ∈ byCols P, X ≠ 0 ∧ Disjoint (seen a X) (loop b s w) ∧
       ∀ k ∈ w, k ∈ seen a X → Local a c d s P k := by
  obtain ⟨k,hk,_⟩ := Set.not_subset.mp (h.escapes h15 i)
  obtain ⟨j,hj,hji⟩ := Set.not_subset.mp (h.escapes h15 k)
  obtain ⟨X,hX,hx,hxj,hxk⟩ := pair_hidden a (byCols P) (i := j) (j := k)
    (by rw [cols_dim,h.line]) (by rintro rfl;exact hji (in_cell (h.scope.ge hk.1.1)))
  have ht (l : I) (hl : l ∈ w) (hl' : ¬ Local a c d s P l) : l ∉ seen a X :=
    h.lock h15 hl hl' hX hj hk hji hxj hxk
  refine ⟨X,hX,hx,Set.disjoint_left.mpr ?_,fun l hl hlx => by_contra fun hno => ht l hl hno hlx⟩
  intro l hl hl'
  have he : X ∈ cut a (byCols P) i := ⟨hX,not_not.mp (ht i hi hn)⟩
  exact hxj ((h.same h15 hi he (show l ∈ seen c (d i) ∩ seen a X from
    ⟨(h.enters h15 hi hn hl').1,hl⟩)).ge hj).2

def Separates (c d : I → M F₃) (s w t : Set I) :=
  ∀ i ∈ w, ∀ j ∈ s, j ∈ seen c (d i) → (i ∈ t ↔ j ∈ t)

theorem Separates.other (h : FyPivots a b c s P w d) (hs : Separates c d s w t) :
    Separates c d s w (s \ t) :=
  fun i hi j hj hj' => by simp [h.pins hi,hj,hs i hi j hj hj']

theorem away (h : FyPivots a b c s P w d) (h15 : s.ncard = 15) (ht : Whole a P t)
    (hd : Disjoint t (loop b s w)) (hl : ∀ i ∈ w, i ∈ t → Local a c d s P i) :
    Separates c d s w t := by
  intro i hi j hj hj'
  refine ⟨fun hit => ht i hit (hl _ hi hit ⟨hj,hj'⟩),fun hjt => ?_⟩
  have hh : j ∈ group a P i := by
    by_contra hn
    exact Set.disjoint_left.mp hd hjt (h.off h15 hi ⟨hj,hj'⟩ hn)
  exact ht j hjt ((cell_eq hh).le (in_cell (h.scope.ge (h.pins hi))))

theorem isolated (h : FyPivots a b c s P w d) (ht : Whole a P t)
    (hl : ∀ i ∈ w, Local a c d s P i) : Separates c d s w t := by
  intro i hi j hj hj'
  have hh := hl i hi ⟨hj,hj'⟩
  exact ⟨fun hit => ht i hit hh,fun hjt => ht j hjt
    ((cell_eq hh).le (in_cell (h.scope.ge (h.pins hi))))⟩

theorem detach (h : FyPivots a b c s P w d) (ht : t ⊆ s) (hs : Separates c d s w t) :
    width b t = width b (t \ w) := by
  refine h.unpin ht (fun i hi hw => ?_)
  obtain ⟨X,hX,hx⟩ := h.scope.ge (ht hi)
  refine hull_mono _ ?_ (h.source hw hX hx)
  exact fun _ hl => ⟨(hs _ hw _ hl.1.1.1 hl.1.2).mp hi,hl.1.1.2⟩

theorem read_bound (h : FyPivots a b c s P w d) (ht : t ⊆ s)
    (hs : Separates c d s w t) : readWidth c (perp (byCols P)) t ≤ (w ∩ t).ncard := by
  let W := perp (byCols P)
  have he : W ⊓ perp (hull c (w ∩ t)) ≤ W ⊓ perp (hull c t) := by
    intro Z hZ
    refine ⟨hZ.1,mem_perp_hull.mpr (fun i hi => ?_)⟩
    obtain ⟨Y,_,hy,hy'⟩ := h.matched (t := s \ t) hZ.1 (fun j hj hj' =>
      mem_perp_hull.mp hZ.2 _ ⟨hj,by_contra fun hno => hj' ⟨h.pins hj,hno⟩⟩)
    rw [← hy i (ht hi)]
    by_contra hn
    obtain ⟨j,hj,hj'⟩ := hy' i (ht hi) hn
    exact hj.2.2 ((hs j hj.1 i (ht hi) hj').mpr hi)
  have := finrank_mono he
  have := read_sum c W t;have := read_sum c W (w ∩ t);have := read_le c W (w ∩ t)
  change readWidth c W t ≤ _;omega

theorem reads (h : FyPivots a b c s P w d) (ht : t ⊆ s)
    (hs : Separates c d s w t) :
    readWidth c (perp (byCols P)) t = (w ∩ t).ncard ∧
    readWidth c (perp (byCols P)) (s \ t) + (w ∩ t).ncard = w.ncard := by
  have hr := h.read_bound ht hs
  have hh := h.read_bound Set.sdiff_subset (hs.other h)
  rw [show w ∩ (s \ t) = w \ (w ∩ t) by have := h.pins;grind] at hh
  have := Set.ncard_sdiff_add_ncard_of_subset (show w ∩ t ⊆ w from Set.inter_subset_left)
  have he := read_union c (perp (byCols P)) t (s \ t)
  rw [Set.union_sdiff_cancel ht,← h.many] at he
  omega

theorem pinned_size (t w : Set I) : (t \ w).ncard + (w ∩ t).ncard = t.ncard := by
  rw [← Set.ncard_union_eq (Set.disjoint_left.mpr fun _ hi hj => hi.2 hj.1)]
  congr 1;grind

theorem charges (h : FyPivots a b c s P w d) (h15 : s.ncard = 15) (hi : i ∈ s)
    (hs : Separates c d s w (group a P i)) :
    let G := group a P i
    width c (s \ G) + (w ∩ G).ncard = 8 ∧
    width b G + (w ∩ G).ncard = G.ncard ∧
    ((G.ncard ≤ 2 ∧ (w ∩ G).ncard = 0) ∨
     (3 ≤ G.ncard ∧ G.ncard ≤ 4 ∧ (w ∩ G).ncard ≤ 1) ∨
     (G.ncard = 5 ∧ (w ∩ G).ncard = 2)) := by
  dsimp only
  have hh := h.equation (h.accounts hi)
  have := h.five h15
  have := (h.reads (h.sub i) hs).2
  have := h.minimum (h.least_at h15) i
  have := h.numbers h15 hi
  have := pinned_size (group a P i) w
  have hx := width_le b (group a P i \ w)
  rw [← h.detach (h.sub i) hs] at hx
  have he := h.escapes h15 i
  have hh : width b (group a P i \ w) = (group a P i \ w).ncard := by
    refine Nat.le_antisymm (width_le _ _) (Nat.le_of_not_gt (fun hl => ?_))
    exact he ((h.contains h15 (Set.sdiff_subset_sdiff_left (h.sub i)) hl).trans Set.sdiff_subset)
  rw [← h.detach (h.sub i) hs] at hh
  omega

theorem clear (h : FyPivots a b c s P w d) (h15 : s.ncard = 15)
    (ht : t ⊆ s) (hs : Separates c d s w t) (hd : Disjoint t (loop b s w)) :
    width b t + width b (s \ t) = 9 ∧
    width b t + readWidth c (perp (byCols P)) t = t.ncard := by
  have he := h.detach ht hs
  refine ⟨h.partition ht he (h.detach Set.sdiff_subset (hs.other h))
    (.inr fun _ hi => ⟨hi.1.1,fun hit => Set.disjoint_left.mp hd hit hi⟩),?_⟩
  have hh : width b (t \ w) = (t \ w).ncard := by
    refine Nat.le_antisymm (width_le _ _) (Nat.le_of_not_gt (fun hl => ?_))
    obtain ⟨i,_⟩ := Set.nonempty_of_ncard_ne_zero (show s.ncard ≠ 0 by omega)
    obtain ⟨j,hj,_⟩ := Set.not_subset.mp (h.escapes h15 i)
    exact Set.disjoint_left.mp hd (h.contains h15 (Set.sdiff_subset_sdiff_left ht) hl hj).1 hj
  rw [he,hh,(h.reads ht hs).1,pinned_size]

end FyPivots

namespace FiveRay

open TightRay FiveOuter

theorem rest_seven (h : FiveRay a b c s P) (h15 : s.ncard = 15) : sᶜ.ncard = 7 := by
  have := ncard_parts s;have := h.length;have := Near.twenty_two h.formula;omega

theorem beyond (h : FiveRay a b c s P) (hi : i ∈ s) : a i ∉ byRows (normal P) := by
  rw [← perp_cols,← inactive,h.scope];exact not_not.mpr hi

theorem gap (h : FiveRay a b c s P) (hi : i ∈ s) (ht : sᶜ ⊆ t) (hit : i ∈ t) :
    width a sᶜ < width a t :=
  Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (hull_mono _ ht)
    (fun he => h.beyond hi (h.physical (he (mem_hull a hit)))))

theorem six (h : FiveRay a b c s P) (h15 : s.ncard = 15) (hi : i ∈ s)
    (hm : (group a P i).ncard = 3) (hk : width b (s \ group a P i) = 7) :
    width a (sᶜ ∪ group a P i) = 6 ∧ width a sᶜ ≤ 5 := by
  let G := group a P i
  obtain ⟨p,hp,hp0⟩ := nonzero_of_dim (A := P) h.line.ge
  obtain ⟨hq,hL⟩ := h.column hi hp hp0
  have hh := h.caps.pencil h.formula.cycle (finrank_span_singleton hq) hL (by
    have := dim_perp_hull b (s \ G);unfold G at *;omega) rfl
  have he := focus_scope b s G
  have hn := Set.ncard_union_le sᶜ G
  have := h.rest_seven h15
  have heq : active b (focus b s G) = sᶜ ∪ G := Set.eq_of_subset_of_ncard_le he (by
    have : 10 ≤ (active b (focus b s G)).ncard := hh.1
    unfold G at *;omega)
  have he' : (active b (focus b s G)).ncard = 10 := by
    have : 10 ≤ (active b (focus b s G)).ncard := hh.1
    rw [heq] at *;unfold G at *;omega
  have hw : width a (sᶜ ∪ G) = 6 := heq ▸ (hh.2.1 he').1
  have hu := h.gap hi Set.subset_union_left (Or.inr (in_cell (h.scope.ge hi)))
  rw [hw] at hu;exact ⟨hw,Nat.le_of_lt_succ hu⟩

theorem short (h : FiveRay a b c s P) (hi : i ∈ s)
    (hw : width a (sᶜ ∪ group a P i) = 6)
    (hk : width c (s \ group a P i) = 7) :
    finrank F₃ (rightDirs (focus c s (group a P i))) = 1 := by
  let G := group a P i
  let R : Lines F₃ := rightDirs (focus c s G)
  have hr : R ≤ normal P := right_min.mpr (perp_hull_le_rows (h.accounts hi))
  have hs : finrank F₃ R < 2 := by
    by_contra! hR
    have ht : R = normal P := Submodule.eq_of_le_of_finrank_le hr ((plane_normal h.line).le.trans hR)
    have h₀ : byRows R ≤ hull a (sᶜ ∪ G) :=
      (h.formula.cycle.cycle.computes (focus_scope c s G)).right_dirs
    have hd : finrank F₃ (byRows R) = 6 := by rw [rows_dim,ht,plane_normal h.line]
    have he := Submodule.eq_of_le_of_finrank_eq h₀ (hd.trans hw.symm)
    exact h.beyond hi (by rw [← ht,he];exact mem_hull _ (Or.inr (in_cell (h.scope.ge hi))))
  have he := finrank_mono (show focus c s G ≤ byRows R from right_min.mp le_rfl)
  rw [rows_dim] at he
  have hd : finrank F₃ (focus c s G) = 2 := by
    have := dim_perp_hull c (s \ G);unfold focus G at *;omega
  exact Nat.le_antisymm (Nat.le_of_lt_succ hs) (by change 1 ≤ finrank F₃ R;rw [hd] at he;omega)

end FiveRay

section

open TightRay FiveOuter FiveRay FyPivots

variable {d : I → M F₃}

/-- A word avoiding the circuit and all nonlocal pivots. -/
structure FyFlat (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (w : Set I) (d : I → M F₃) (X : M F₃) : Prop extends FyPivots a b c s P w d where
  fifteen : s.ncard = 15
  member_X : X ∈ byCols P
  nonzero : X ≠ 0
  misses : Disjoint (seen a X) (loop b s w)
  inside : ∀ i ∈ w, i ∈ seen a X → Local a c d s P i

namespace FyFlat

theorem sub_X (h : FyFlat a b c s P w d X) : seen a X ⊆ s :=
  (seen_active a h.member_X).trans h.scope.le

theorem detaches (h : FyFlat a b c s P w d X) {t : Set I} (ht : t ⊆ seen a X)
    (hW : Whole a P t) : Separates c d s w t :=
  h.away h.fifteen hW (h.misses.mono_left ht) (fun _ hi hit => h.inside _ hi (ht hit))

theorem cuts (h : FyFlat a b c s P w d X) {t : Set I} (ht : t ⊆ seen a X)
    (hW : Whole a P t) :
    width b t + width b (s \ t) = 9 ∧ width b t + (w ∩ t).ncard = t.ncard := by
  have hh := h.detaches ht hW
  have he := h.clear h.fifteen (ht.trans h.sub_X) hh (h.misses.mono_left ht)
  rwa [(h.reads (ht.trans h.sub_X) hh).1] at he

theorem local_sizes (h : FyFlat a b c s P w d X) (hi : i ∈ seen a X) :
    let G := group a P i
    width c (s \ G) + (w ∩ G).ncard = 8 ∧
    width b (s \ G) + G.ncard = 9 + (w ∩ G).ncard ∧
    ((G.ncard ≤ 2 ∧ (w ∩ G).ncard = 0) ∨ (G.ncard = 3 ∧ (w ∩ G).ncard = 1)) := by
  dsimp only
  have ht : group a P i ⊆ seen a X := cell_seen h.member_X hi
  have := h.charges h.fifteen (h.sub_X hi) (h.detaches ht (whole i))
  have := h.cuts ht (whole i)
  have := h.sizes (h.sub_X hi)
  omega

theorem triple (h : FyFlat a b c s P w d X) (hi : i ∈ seen a X) (hw : i ∈ w) :
    let G := group a P i
    G.ncard = 3 ∧ (w ∩ G).ncard = 1 ∧
    width b (s \ G) = 7 ∧ width c (s \ G) = 7 ∧
    width a (sᶜ ∪ G) = 6 ∧ width a sᶜ ≤ 5 ∧
    finrank F₃ (rightDirs (focus c s G)) = 1 ∧ finrank F₃ (focus c s G) = 2 := by
  have he : 0 < (w ∩ group a P i).ncard :=
    Set.ncard_pos (by toFinite_tac) |>.mpr ⟨i,hw,in_cell (seen_active _ h.member_X hi)⟩
  have := h.local_sizes hi
  have hx := h.six h.fifteen (h.sub_X hi) (by omega) (by omega)
  have hu := h.short (h.sub_X hi) hx.1 (by omega)
  have := dim_perp_hull c (s \ group a P i)
  dsimp only [focus];unfold focus at *;omega

theorem private_row (h : FyFlat a b c s P w d X) (hi : i ∈ seen a X) (hw : i ∈ w)
    (hZ : Z ∈ perp (hull c s)) (hz : Z ≠ 0) :
    Z.rank = 1 ∧ focus c s (group a P i) ≤ byRows (rPart Z) := by
  obtain ⟨_,_,_,_,_,_,hr,_⟩ := h.triple hi hw
  have hh : focus c s (group a P i) ≤ byRows (rightDirs (focus c s (group a P i))) :=
    right_min.mp le_rfl
  have ht := rPart_le.mpr (hh (perp_anti (hull_mono c Set.sdiff_subset) hZ))
  have he := Submodule.eq_of_le_of_finrank_le ht (by rw [rPart_dim,hr];exact rank_nonzero hz)
  rw [← rPart_dim,he];exact ⟨hr,hh⟩

theorem unique (h : FyFlat a b c s P w d X) (hi : i ∈ seen a X) (hwi : i ∈ w)
    (hj : j ∈ seen a X) (hwj : j ∈ w) : j = i := by
  obtain ⟨hgi,hwg,_,_,_,_,_,hfi⟩ := h.triple hi hwi
  obtain ⟨hgj,_,_,_,_,_,_,hfj⟩ := h.triple hj hwj
  by_cases he : j ∈ group a P i
  · obtain ⟨l,hl⟩ := Set.ncard_eq_one.mp hwg
    have hu : i ∈ w ∩ group a P i := ⟨hwi,in_cell (seen_active _ h.member_X hi)⟩
    have hv : j ∈ w ∩ group a P i := ⟨hwj,he⟩
    rw [hl] at hu hv
    exact (show j = l from hv).trans (show i = l from hu).symm
  obtain ⟨Z,hZ,hz⟩ := nonzero_of_dim (A := perp (hull c s)) (by
    have := dim_perp_hull c s;have := h.measured;have := h.many;have := h.five h.fifteen;omega)
  obtain ⟨hr,h₁⟩ := h.private_row hi hwi hZ hz
  obtain ⟨_,h₂⟩ := h.private_row hj hwj hZ hz
  have ht := sup_le h₁ h₂
  have hk := Submodule.eq_of_le_of_finrank_le ht (by
    rw [rows_dim,rPart_dim,hr]
    have hm : focus c s (group a P i) < focus c s (group a P i) ⊔ focus c s (group a P j) := by
      refine lt_of_le_not_ge le_sup_left (fun hn => ?_)
      have hv : d j ∈ focus c s (group a P j) :=
        mem_perp_hull.mpr fun k hk => by_contra fun ha => hk.2 (h.inside j hwj hj ⟨hk.1,ha⟩)
      exact h.own hwj (mem_perp_hull.mp (hn (Submodule.mem_sup_right hv)) _ ⟨h.sub_X hj,he⟩)
    have := Submodule.finrank_lt_finrank_of_lt hm;omega)
  have hc := h.caps.ruling' h.formula.cycle.cycle h.length ((rPart_dim _).trans hr)
    (s := sᶜ ∪ group a P i ∪ group a P j) (by
      rw [← hk]
      refine (active_join _ _ _).trans ?_
      have he := focus_scope c s (group a P i)
      have hf := focus_scope c s (group a P j)
      exact fun _ hl => hl.elim (fun h => Or.inl (he h)) (fun h => (hf h).elim (fun k => Or.inl (Or.inl k)) Or.inr))
  have := h.rest_seven h.fifteen
  have := Set.ncard_union_le sᶜ (group a P i)
  have := Set.ncard_union_le (sᶜ ∪ group a P i) (group a P j)
  omega

theorem one_mark (h : FyFlat a b c s P w d X) : (w ∩ seen a X).ncard = 1 := by
  have hh := h.detaches (.refl _) (visible h.member_X)
  have he := (h.reads h.sub_X hh).1
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (w ∩ seen a X).ncard ≠ 0 from
    ne_of_gt (he ▸ (h.data h.member_X h.nonzero).1))
  exact Set.ncard_eq_one.mpr ⟨i,Set.eq_singleton_iff_unique_mem.mpr ⟨hi,
    fun j hj => h.unique hi.2 hi.1 hj.2 hj.1⟩⟩

theorem stats (h : FyFlat a b c s P w d X) :
    (seen a X).ncard = 5 ∧ width b (seen a X) = 4 ∧ width b (s \ seen a X) = 5 ∧
    readWidth c (perp (byCols P)) (seen a X) = 1 := by
  have hh := h.detaches (.refl _) (visible h.member_X)
  have he := (h.reads h.sub_X hh).1
  have := h.data h.member_X h.nonzero
  have := h.cuts (.refl _) (visible h.member_X)
  have := h.one_mark;omega

theorem meets (h : FyFlat a b c s P w d X) (hy : Y ∈ byCols P) (hy₀ : Y ≠ 0)
    (hd : ∀ i ∈ seen a X, i ∉ seen a Y) : False := by
  have hs : seen a Y ⊆ s \ seen a X :=
    fun i hi => ⟨h.scope.le (seen_active a hy hi),fun hx => hd i hx hi⟩
  have he := width_mono b hs
  have hu := read_union c (perp (byCols P)) (seen a X) (seen a Y)
  have hh := h.span h.member_X h.nonzero (show seen a X ⊆ seen a X ∪ seen a Y from Set.subset_union_left)
  have := h.equation hh
  have := h.stats
  have := Set.ncard_union_eq (show Disjoint (seen a X) (seen a Y) from
    Set.disjoint_left.mpr fun i hi => hd i hi)
  have := h.data hy hy₀
  have := h.caps.third h.formula.cycle.cycle h.length h.line hh
  omega

theorem lone (h : FyFlat a b c s P w d X) (hi : i ∈ seen a X) (hwi : i ∈ w)
    (hk : k ∈ seen a X) (hk' : k ∉ group a P i) : width b (s \ {k}) ≤ 8 := by
  let G := group a P i
  let T := seen a X
  have ht : G ⊆ T := cell_seen h.member_X hi
  have hu : s \ {k} ⊆ (s \ T) ∪ G ∪ ((T \ G) \ {k}) := by grind
  have he := width_mono b hu
  have := width_union b (s \ T) G
  have := width_union b (s \ T ∪ G) ((T \ G) \ {k})
  have hm := width_le b ((T \ G) \ {k})
  rw [Set.ncard_sdiff_singleton_of_mem (show k ∈ T \ G from ⟨hk,hk'⟩),Set.ncard_sdiff ht] at hm
  obtain ⟨hn,hv,_,_,_,_,_,_⟩ := h.triple hi hwi
  have hh := h.cuts ht (whole i)
  have := h.stats
  unfold T G at *;omega

end FyFlat

end

namespace FiveRay

open TightRay FiveOuter

theorem kill (h : FiveRay a b c s P) (hi : i ∈ s)
    (ht : t ⊆ group a P i) (hshort : width b (s \ t) ≤ 8)
    (hZ : Z ∈ perp (hull a (sᶜ ∪ t))) (hp : p ∈ P) (hp0 : p ≠ 0) :
    Z *ᵥ a i *ᵥ p = 0 := by
  obtain ⟨Y,hY,hy⟩ := nonzero_of_dim (A := focus b s t)
    (by have := dim_perp_hull b (s \ t);unfold focus;omega)
  have he := h.formula.product_disjoint (perp_scope a (sᶜ ∪ t) |>.trans' (seen_active a hZ))
    (by rw [compl_compl];exact (seen_active _ hY).trans (focus_scope _ _ _))
  obtain ⟨hq,hL⟩ := h.column hi hp hp0
  have hh := hL (perp_anti (hull_mono b (Set.sdiff_subset_sdiff_right ht)) hY)
  have hu := Submodule.eq_of_le_of_finrank_le (cPart_le.mpr hh)
    (by rw [cPart_dim,finrank_span_singleton hq];exact rank_nonzero hy)
  obtain ⟨v,hv⟩ := (show a i *ᵥ p ∈ cPart Y by rw [hu];exact mem_span_singleton_self _)
  change Y *ᵥ v = _ at hv
  rw [← hv,mulVec_mulVec,he,zero_mulVec]

theorem maps (h : FiveRay a b c s P) (hi : i ∈ s)
    (hshort : width b (s \ {i}) ≤ 8) (hZ : Z ∈ perp (hull a sᶜ))
    (hp : p ∈ P) (hp0 : p ≠ 0) : Z *ᵥ a i *ᵥ p ∈ P := by
  obtain ⟨Y,hY,hy⟩ := h.scope.ge hi
  let r := trace (a i * Z) / trace (a i * Y)
  have hv : Z - r • Y ∈ perp (hull a (sᶜ ∪ {i})) := by
    refine mem_perp_hull.mpr fun j hj => ?_
    rw [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul]
    rcases hj with hj|hj
    · have he : trace (a j * Y) = 0 := not_not.mp fun hn => hj (h.scope.le ⟨_,hY,hn⟩)
      rw [mem_perp_hull.mp hZ j hj,he,mul_zero,sub_zero]
    rw [show j = i from hj,show r = _ from rfl,div_mul_cancel₀ _ (show trace (a i * Y) ≠ 0 from hy),
      sub_self]
  have he := h.kill hi (Set.singleton_subset_iff.mpr (in_cell (h.scope.ge hi))) hshort hv hp hp0
  rw [sub_mulVec,smul_mulVec,sub_eq_zero] at he
  rw [he];exact smul_mem _ _ (cPart_le.mpr hY ⟨_,rfl⟩)

theorem shadow (_h : FiveRay a b c s P) (hp : p ∈ P) (hp0 : p ≠ 0)
    (hz : Z ∉ byCols P) (ht : ∀ i ∈ t, Z *ᵥ a i *ᵥ p ∈ P) :
    ∃ Y ∈ byCols P, Y ≠ 0 ∧ ∀ i ∈ t, i ∉ seen a Y := by
  have hh : ∃ q ∈ normal P, q ᵥ* Z ≠ 0 := by
    by_contra! hno
    refine hz (cPart_le.mp fun x hx => ?_)
    obtain ⟨v,rfl⟩ := hx
    rw [← normal_normal P]
    refine normal_mem.mpr fun q hq => ?_
    change Z *ᵥ v ⬝ᵥ q = 0
    rw [dotProduct_comm,dotProduct_mulVec,hno q hq,zero_dotProduct]
  obtain ⟨q,hq,hq'⟩ := hh
  refine ⟨dy p (q ᵥ* Z),dy_cols hp _,fun he => ?_,fun i hi => not_not.mpr ?_⟩
  · have := dy_rank hp0 hq'
    rw [he,rank_zero] at this;omega
  rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,← dotProduct_mulVec]
  exact normal_mem.mp hq _ (ht i hi)

end FiveRay

section

open TightRay FiveOuter FiveRay FyPivots

variable {d : I → M F₃}

theorem FyFlat.impossible (h : FyFlat a b c s P w d X) : False := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (w ∩ seen a X).ncard ≠ 0 by rw [h.one_mark];decide)
  obtain ⟨p,hp,hp0⟩ := nonzero_of_dim (A := P) h.line.ge
  let G := group a P i
  obtain ⟨_,_,hb,_,ha,_⟩ := h.triple hi.2 hi.1
  have hh : ¬ perp (hull a (sᶜ ∪ G)) ≤ byCols P := by
    intro hn
    have he := Submodule.eq_of_le_of_finrank_le hn (by
      rw [cols_dim,h.line];have := dim_perp_hull a (sᶜ ∪ G);unfold G at *;omega)
    have hx : X ∈ perp (hull a (sᶜ ∪ G)) := he.ge h.member_X
    exact hi.2 (mem_perp_hull.mp hx i (Or.inr (in_cell (h.scope.ge (h.pins hi.1)))))
  obtain ⟨Z,hZ,hz⟩ := Set.not_subset.mp hh
  obtain ⟨Y,hY,hy,ht⟩ := h.shadow (t := seen a X) hp hp0 hz (fun k hk => by
    by_cases hkg : k ∈ G
    · have hk' : G = group a P k := cell_eq hkg
      rw [h.kill (h.sub_X hk) hk'.le (t := G) (by unfold G;omega) hZ hp hp0]
      exact zero_mem _
    exact h.maps (h.sub_X hk) (h.lone hi.2 hi.1 hk hkg)
      (perp_anti (hull_mono _ Set.subset_union_left) hZ) hp hp0)
  exact h.meets hY hy ht

theorem FyPivots.local_all (h : FyPivots a b c s P w d) (h15 : s.ncard = 15) :
    ∀ i ∈ w, Local a c d s P i := by
  intro i hi
  by_contra hn
  obtain ⟨X,hX,hx,he,hf⟩ := h.escape_word h15 hi hn
  exact FyFlat.impossible ⟨h,h15,hX,hx,he,hf⟩

structure FyMarks (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (w : Set I)
    (d : I → M F₃) : Prop extends FyPivots a b c s P w d where
  fifteen : s.ncard = 15

namespace FyMarks

theorem detach_all (h : FyMarks a b c s P w d) (ht : Whole a P t) :
    Separates c d s w t :=
  h.isolated ht (h.local_all h.fifteen)

theorem load (h : FyMarks a b c s P w d) (hi : i ∈ w) :
    let G := group a P i
    width c (s \ G) + (w ∩ G).ncard = 8 ∧
    width b G + (w ∩ G).ncard = G.ncard ∧
    ((3 ≤ G.ncard ∧ G.ncard ≤ 4 ∧ (w ∩ G).ncard = 1) ∨ (G.ncard = 5 ∧ (w ∩ G).ncard = 2)) := by
  have he : 0 < (w ∩ group a P i).ncard :=
    (Set.ncard_pos (by toFinite_tac)).mpr ⟨i,hi,in_cell (h.scope.ge (h.pins hi))⟩
  have := h.charges h.fifteen (h.pins hi) (h.detach_all (whole i))
  dsimp only;omega

theorem limit (h : FyMarks a b c s P w d) (ht : t ⊆ s) (hW : Whole a P t) :
    5 * (w ∩ t).ncard ≤ 2 * t.ncard := by
  induction t using WellFounded.induction (measure (fun t : Set I => t.ncard)).wf with
  | h t ih =>
    by_cases hn : (w ∩ t).Nonempty
    · obtain ⟨i,hi⟩ := hn
      let G := group a P i
      have hh : G ⊆ t := hW i hi.2
      have hm := Set.ncard_sdiff_add_ncard_of_subset hh
      have hv := Set.ncard_sdiff_add_ncard_of_subset (show w ∩ G ⊆ w ∩ t from
        Set.inter_subset_inter_right _ hh)
      rw [show (w ∩ t) \ (w ∩ G) = w ∩ (t \ G) by grind] at hv
      have hx := h.load hi.1
      have hr := ih (t \ G) (show (t \ G).ncard < t.ncard by unfold G at *;omega)
        (Set.sdiff_subset.trans ht) (hW.diff (whole i))
      unfold G at *;omega
    rw [Set.not_nonempty_iff_eq_empty.mp hn,Set.ncard_empty];omega

theorem directions (h : FyMarks a b c s P w d) (hi : i ∈ w) (hj : j ∈ w)
    (hji : j ∉ group a P i) (hX : X ∈ byCols P) (h0 : X ≠ 0)
    (hxi : i ∉ seen a X) (hxj : j ∉ seen a X) :
    s \ seen a X = group a P i ∪ group a P j ∧
      (group a P i).ncard = 2 * (w ∩ group a P i).ncard + 1 := by
  let G := group a P i
  let F := group a P j
  let U := s \ seen a X
  have hs : seen a X ⊆ s := (seen_active a hX).trans h.scope.le
  have hW : Whole a P U := h.whole_s.diff (visible hX)
  have hh : G ∪ F ⊆ U := Set.union_subset (hW _ ⟨h.pins hi,hxi⟩) (hW _ ⟨h.pins hj,hxj⟩)
  have hx : Disjoint G F := distinct_cells hji
  have hd := Set.ncard_union_eq hx
  have hu := Set.ncard_union_eq (show Disjoint (w ∩ G) (w ∩ F) from
    hx.mono Set.inter_subset_right Set.inter_subset_right)
  rw [← Set.inter_union_distrib_left] at hu
  have hl := h.limit (show U \ (G ∪ F) ⊆ s from Set.sdiff_subset.trans Set.sdiff_subset)
    (hW.diff ((whole i).join (whole j)))
  have ht := Set.ncard_sdiff_add_ncard_of_subset hh
  have hv := Set.ncard_sdiff_add_ncard_of_subset (show w ∩ (G ∪ F) ⊆ w ∩ U from
    Set.inter_subset_inter_right _ hh)
  rw [show (w ∩ U) \ (w ∩ (G ∪ F)) = w ∩ (U \ (G ∪ F)) by grind] at hv
  have hm := Set.ncard_sdiff_add_ncard_of_subset hs
  have hr := (h.reads Set.sdiff_subset (h.detach_all hW)).2
  rw [show s \ U = seen a X from Set.sdiff_sdiff_cancel_left hs] at hr
  have hy := h.data hX h0
  have := h.load hi;have := h.load hj;have := h.fifteen;have := h.five h.fifteen
  refine ⟨(Set.eq_of_subset_of_ncard_le hh ?_).symm,?_⟩ <;> unfold G F U at * <;> omega

theorem other (h : FyMarks a b c s P w d) (ht : (w ∩ t).ncard ≤ 4) :
    ∃ i ∈ w, i ∉ t := by
  by_contra! hno
  have hw := Set.inter_eq_self_of_subset_left (show w ⊆ t from hno)
  rw [hw,h.five h.fifteen] at ht;omega

theorem size_formula (h : FyMarks a b c s P w d) (hi : i ∈ w) :
    (group a P i).ncard = 2 * (w ∩ group a P i).ncard + 1 := by
  obtain ⟨j,hj,hji⟩ := h.other (t := group a P i) (by have := h.load hi;omega)
  obtain ⟨X,hx,h0,hxi,hxj⟩ := pair_hidden a (byCols P) (i := i) (j := j)
    (by rw [cols_dim,h.line]) (by rintro rfl;exact hji (in_cell (h.scope.ge (h.pins hi))))
  exact (h.directions hi hj hji hx h0 hxi hxj).2

theorem blocks (h : FyMarks a b c s P w d) (hp : p ∈ P) (hp0 : p ≠ 0)
    (hi : i ∈ w) (hj : j ∈ w) (hji : j ∉ group a P i) (hk : k ∈ s)
    (hki : k ∉ group a P i) (hkj : k ∉ group a P j) :
    Intercepts (a i *ᵥ p) (a j *ᵥ p) (a k *ᵥ p) := by
  intro v hv h₁ h₂
  have hh (i : I) : i ∈ seen a (dy p v) ↔ (a i *ᵥ p) ⬝ᵥ v ≠ 0 := by
    change trace (a i * dy p v) ≠ 0 ↔ _
    rw [dy,mul_vecMulVec,trace_vecMulVec]
  have hf := (h.directions hi hj hji (dy_cols hp v) (dy_ne hp0 hv)
    (fun hx => (hh _).mp hx h₁) (fun hx => (hh _).mp hx h₂)).1
  refine (hh _).mp (by_contra (fun hn => ?_))
  exact not_or.mpr ⟨hki,hkj⟩ (hf.le (show k ∈ s \ seen a (dy p v) from ⟨hk,hn⟩))

theorem reverse (h : FyMarks a b c s P w d) (hi : i ∈ w) (hji : j ∉ group a P i) :
    i ∉ group a P j :=
  fun hij => Set.disjoint_left.mp (distinct_cells hji) (in_cell (h.scope.ge (h.pins hi))) hij

theorem no_four (h : FyMarks a b c s P w d)
    (hi : i ∈ w) (hj : j ∈ w) (hk : k ∈ w) (hl : l ∈ w)
    (hji : j ∉ group a P i) (hki : k ∉ group a P i) (hkj : k ∉ group a P j)
    (hli : l ∉ group a P i) (hlj : l ∉ group a P j) (hlk : l ∉ group a P k) : False := by
  let G := group a P i ∪ group a P j
  let F := group a P k ∪ group a P l
  have hv : Disjoint G F :=
    Disjoint.union_left (Disjoint.union_right (distinct_cells hki) (distinct_cells hli))
      (Disjoint.union_right (distinct_cells hkj) (distinct_cells hlj))
  have counts {i j : I} (hi : i ∈ w) (hj : j ∈ w) (hji : j ∉ group a P i) :
      (group a P i ∪ group a P j).ncard = 2 * (w ∩ (group a P i ∪ group a P j)).ncard + 2 := by
    have hh : Disjoint (group a P i) (group a P j) := distinct_cells hji
    rw [Set.ncard_union_eq hh,Set.inter_union_distrib_left,Set.ncard_union_eq
      (hh.mono Set.inter_subset_right Set.inter_subset_right),h.size_formula hi,h.size_formula hj]
    omega
  have hsize : (G ∪ F).ncard < s.ncard := by
    have hh := Set.ncard_mono (show w ∩ (G ∪ F) ⊆ w from Set.inter_subset_left)
    rw [Set.inter_union_distrib_left,Set.ncard_union_eq
      (hv.mono Set.inter_subset_right Set.inter_subset_right),h.five h.fifteen] at hh
    rw [Set.ncard_union_eq hv,h.fifteen]
    have := counts hi hj hji;have := counts hk hl hlk
    unfold G F at *;omega
  obtain ⟨e,he,he'⟩ := Set.not_subset.mp (show ¬ s ⊆ G ∪ F from fun hu =>
    Nat.not_lt_of_ge (Set.ncard_mono hu) hsize)
  obtain ⟨p,hp,hp0⟩ := nonzero_of_dim (A := P) h.line.ge
  obtain ⟨hg,hf⟩ := not_or.mp he'
  obtain ⟨hei,hej⟩ := not_or.mp hg
  obtain ⟨hek,hel⟩ := not_or.mp hf
  exact no_five_directions
    (h.blocks hp hp0 hi hj hji he hei hej)
    (h.blocks hp hp0 hi hk hki he hei hek)
    (h.blocks hp hp0 hj hk hkj he hej hek)
    (h.blocks hp hp0 hi hl hli he hei hel)
    (h.blocks hp hp0 hj hl hlj he hej hel)
    (h.blocks hp hp0 hk hl hlk he hek hel)
    (h.blocks hp hp0 hi hj hji (h.pins hl) hli hlj)
    (h.blocks hp hp0 hi hk hki (h.pins hl) hli hlk)
    (h.blocks hp hp0 hj hk hkj (h.pins hl) hlj hlk)
    (h.blocks hp hp0 hi hj hji (h.pins hk) hki hkj)
    (h.blocks hp hp0 hi hk hki (h.pins hj) hji (h.reverse hj hkj))

end FyMarks

/-- Two classes of size five and a class of size three. -/
structure FyPattern (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (w : Set I)
    (d : I → M F₃) (i j k : I) : Prop extends FyMarks a b c s P w d where
  left : i ∈ w
  right : j ∈ w
  center : k ∈ w
  right_left : j ∉ group a P i
  center_left : k ∉ group a P i
  center_right : k ∉ group a P j
  count_left : (w ∩ group a P i).ncard = 2
  count_right : (w ∩ group a P j).ncard = 2
  count_center : (w ∩ group a P k).ncard = 1

namespace FyMarks

theorem cover_three (h : FyMarks a b c s P w d)
    (hi : i ∈ w) (hj : j ∈ w) (hk : k ∈ w)
    (hji : j ∉ group a P i) (hki : k ∉ group a P i) (hkj : k ∉ group a P j) :
    w ⊆ group a P i ∪ group a P j ∪ group a P k := by
  intro l hl
  by_contra hn
  obtain ⟨hl',hlk⟩ := not_or.mp hn
  obtain ⟨hli,hlj⟩ := not_or.mp hl'
  exact h.no_four hi hj hk hl hji hki hkj hli hlj hlk

theorem cover_sum (h : FyMarks a b c s P w d)
    (hi : i ∈ w) (hj : j ∈ w) (hk : k ∈ w)
    (hji : j ∉ group a P i) (hki : k ∉ group a P i) (hkj : k ∉ group a P j) :
    (w ∩ group a P i).ncard + (w ∩ group a P j).ncard + (w ∩ group a P k).ncard = 5 := by
  have hc := Set.inter_eq_self_of_subset_left (h.cover_three hi hj hk hji hki hkj)
  have he := congrArg Set.ncard hc
  have hh : Disjoint (group a P i ∪ group a P j) (group a P k) :=
    Disjoint.union_left (distinct_cells hki) (distinct_cells hkj)
  have hv : Disjoint (group a P i) (group a P j) := distinct_cells hji
  rwa [Set.inter_union_distrib_left,Set.ncard_union_eq
    (hh.mono Set.inter_subset_right Set.inter_subset_right),Set.inter_union_distrib_left,
    Set.ncard_union_eq (hv.mono Set.inter_subset_right Set.inter_subset_right),h.five h.fifteen] at he

theorem pattern (h : FyMarks a b c s P w d) : ∃ i j k, FyPattern a b c s P w d i j k := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show w.ncard ≠ 0 by rw [h.five h.fifteen];decide)
  obtain ⟨j,hj,hji⟩ := h.other (t := group a P i) (by have := h.load hi;omega)
  have := h.load hi;have := h.load hj
  obtain ⟨k,hk,hk'⟩ := h.other (t := group a P i ∪ group a P j)
    (by rw [Set.inter_union_distrib_left];have := Set.ncard_union_le (w ∩ group a P i) (w ∩ group a P j);omega)
  obtain ⟨hki,hkj⟩ := not_or.mp hk'
  have := h.load hk;have := h.cover_sum hi hj hk hji hki hkj
  by_cases hk1 : (w ∩ group a P k).ncard = 1
  · exact ⟨i,j,k,h,hi,hj,hk,hji,hki,hkj,by omega,by omega,hk1⟩
  by_cases hj1 : (w ∩ group a P j).ncard = 1
  · exact ⟨i,k,j,h,hi,hk,hj,hki,hji,h.reverse hj hkj,by omega,by omega,hj1⟩
  exact ⟨j,k,i,h,hj,hk,hi,hkj,h.reverse hi hji,h.reverse hi hki,by omega,by omega,by omega⟩

end FyMarks

theorem FiveRay.pattern (h : FiveRay a b c s P) (h15 : s.ncard = 15) :
    ∃ w d i j k, FyPattern a b c s P w d i j k := by
  obtain ⟨w,d,hp⟩ := FyPivots.mk_pivots h
  exact ⟨w,d,(show FyMarks a b c s P w d from ⟨hp,h15⟩).pattern⟩

end

namespace AtCaps

theorem dimension (H : AtCaps I) (h : Formula a b c) (hu : Uniform I 5)
    (hn : Fintype.card I ≤ 22) (hs : 14 ≤ s.ncard) : 8 ≤ width a s := by
  by_contra! hsmall
  obtain ⟨X,hx,Y,hy,hxy⟩ := some_pair (A := perp (hull a s)) (by have := dim_perp_hull a s;omega)
  have he : F₃ ∙ X ⊔ F₃ ∙ Y ≤ perp (hull a s) :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr hx) ((span_singleton_le_iff_mem _ _).mpr hy)
  have := H.heavy_nine h hn hxy.dim ((active_mono _ he).trans (perp_scope _ _))
    (fun _ _ h0 => (hu.any_five h h0).1)
  have := ncard_parts s;omega

theorem square16 (H : AtCaps I) (hu : Uniform I 5) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 2) (hq : finrank F₃ Q = 2)
    (ha : active a (rectangle P Q) = s) : 16 ≤ s.ncard := by
  by_contra! hsmall
  have hd : finrank F₃ (rectangle P Q) = 4 := by rw [rect_dim hp,hq]
  have hs : s.ncard = 15 := le_antisymm (by omega) ((H.block h hp inf_le_left ha.le).2.1 hd.ge)
  apply h.square_fifteen hn hp hq ha hs
    (H.dimension h.cycle hu hn (by omega)) (H.dimension h.cycle.cycle hu hn (by omega))
  · exact fun _ hl hd' => H.heavy_twelve h hn hp hl hd' (.refl _) (fun _ _ h0 => (hu.any_five h h0).1)
  · exact H.ruling h.cycle hn (normal_line hq) (.refl _)
  exact H.ruling' h.cycle.cycle hn (normal_line hp) (.refl _)

end AtCaps

namespace FiveSwap

omit [Fintype I] in
theorem affine_line (hd : Distinct a t) (ha : width a t ≤ 2)
    (hx : t ⊆ seen a X) : t.ncard ≤ 3 := by
  by_contra! hsmall
  obtain ⟨u,hu,hu'⟩ := Set.exists_subset_card_eq (s := t) (n := 4) hsmall
  obtain ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,he⟩ := Set.ncard_eq_four.mp hu'
  have hi : i ∈ t := hu (by simp [he])
  have hj : j ∈ t := hu (by simp [he])
  have hk : k ∈ t := hu (by simp [he])
  have hl : l ∈ t := hu (by simp [he])
  obtain ⟨α,β,hα,hβ,h₁⟩ := coefficients hd ha hi hj hk hij hik hjk
  obtain ⟨γ,δ,hγ,hδ,h₂⟩ := coefficients hd ha hi hj hl hij hil hjl
  let e (i : I) := trace (a i * X)
  have he {k : I} {α β : F₃} (hk : k ∈ t) (hα : α ≠ 0) (hβ : β ≠ 0)
      (he : a k = α • a i + β • a j) : α * e i = β * e j := by
    have hh : trace (a k * X) ≠ 0 := hx hk
    rw [he,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,trace_add,trace_smul,trace_smul,
      smul_eq_mul,smul_eq_mul] at hh
    have hs : ∀ a b : F₃, a ≠ 0 → b ≠ 0 → a+b ≠ 0 → a = b := by decide
    exact hs _ _ (mul_ne_zero hα (hx hi)) (mul_ne_zero hβ (hx hj)) hh
  have hh : γ * β = α * δ := by
    apply mul_right_cancel₀ (show e j ≠ 0 from hx hj)
    rw [mul_assoc,← he hk hα hβ h₁,mul_assoc α,← he hl hγ hδ h₂,mul_left_comm]
  apply (hd hk hl hkl).2
  refine mem_span_singleton.mpr ⟨γ/α,?_⟩
  rw [h₁,h₂,smul_add,smul_smul,smul_smul,div_mul_cancel₀ _ hα,div_mul_eq_mul_div,hh,
    mul_div_cancel_left₀ _ hα]

theorem width_three (hl : LeastSupport a S) (h : Formula a b c) (ht : t ⊆ cell a S l)
    (hm : 3 ≤ t.ncard) : 2 ≤ width b t := by
  obtain ⟨u,hu,hu'⟩ := Set.exists_subset_card_eq (s := t) (n := 3) hm
  obtain ⟨i,j,k,hij,_,_,he⟩ := Set.ncard_eq_three.mp hu'
  have hi : i ∈ t := hu (by simp [he])
  have hj : j ∈ t := hu (by simp [he])
  have hh := second hl h ht hi hj hij
  have hb : F₃ ∙ b i ⊔ F₃ ∙ b j ≤ hull b t :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr (mem_hull _ hi))
      ((span_singleton_le_iff_mem _ _).mpr (mem_hull _ hj))
  exact hh.dim.ge.trans (finrank_mono hb)

theorem crossing (hl : LeastSupport a S) (h : Formula a b c) (ht : t ⊆ cell a S l)
    (he : seen c Z ∩ seen a X = t) (hz : Z * X = 0)
    (hm : 3 ≤ t.ncard) : 3 ≤ width a t := by
  induction t using WellFounded.induction (measure (fun t : Set I => t.ncard)).wf generalizing b c with
  | h t ih =>
    obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show t.ncard ≠ 0 by omega)
    have hx : t ⊆ seen a X := he.ge.trans Set.inter_subset_right
    have hc : t ⊆ seen c Z := he.ge.trans Set.inter_subset_left
    have hb := h.cycle.cycle.inter_relation he.le (he.ge hi) hz
    by_cases h3 : t.ncard = 3
    · exact (three hl h ht h3 (by have := width_three hl h ht hm;omega)).ge
    by_contra! hsmall
    have hd : ¬ Distinct a t := fun hv => h3 (Nat.le_antisymm (affine_line hv (by omega) hx) hm)
    unfold Distinct at hd
    push Not at hd
    obtain ⟨i,hi,j,hj,hij,hno⟩ := hd
    have hj0 : a j ≠ 0 := by intro hh;apply hx hj;rw [hh,Matrix.zero_mul,trace_zero]
    have ht' : a i ∈ F₃ ∙ a j := by
      by_contra hn
      exact hno (Apart.symm ⟨hj0,hn⟩)
    obtain ⟨r,hr⟩ := mem_span_singleton.mp ht'
    let u := trace (c i * Z) / trace (c j * Z)
    have hh := (h.cycle.cycle.pair_move hij hr.symm u).cycle
    have heq : seen (fun k => if k = i then c i - u • c j else c k) Z ∩ seen a X = t \ {i} := by
      ext k
      by_cases hki : k = i
      · subst k
        have hn : i ∉ seen (fun k => if k = i then c i - u • c j else c k) Z := by
          apply not_not.mpr
          simp only [ite_true];rw [Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,smul_eq_mul,
            show u = _ from rfl,div_mul_cancel₀ _ (show trace (c j * Z) ≠ 0 from hc hj),sub_self]
        simp [hn]
      rw [← he]
      simp only [Set.mem_inter_iff,Set.mem_sdiff,Set.mem_singleton_iff,seen,Set.mem_ofPred_eq,
        ite_false,hki,not_false_eq_true,and_true]
    have hm' := Set.ncard_sdiff_singleton_of_mem hi
    have hu := ih (t \ {i}) (show (t \ {i}).ncard < t.ncard by omega) hh
      (Set.sdiff_subset.trans ht) heq (by omega)
    exact (Nat.not_lt_of_ge (hu.trans (width_mono _ Set.sdiff_subset))) hsmall

end FiveSwap

section

open TightRay FiveOuter FiveRay FyPivots

/-- A class which holds private readings at a physical seven. -/
structure FyPort (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (G : Set I) : Prop
    extends FiveRay a b c s P where
  fifteen : s.ncard = 15
  eight : width c s = 8
  single : ∃ i ∈ s, G = group a P i
  figures : (G.ncard = 5 ∧ width b G = 3 ∧ width c (s \ G) = 6) ∨
    (G.ncard = 3 ∧ width b G = 2 ∧ width c (s \ G) = 7)

theorem FyMarks.port {d : I → M F₃} (h : FyMarks a b c s P w d) (hi : i ∈ w) :
    FyPort a b c s P (group a P i) := by
  refine ⟨h.toFiveRay,h.fifteen,?_,⟨i,h.pins hi,rfl⟩,?_⟩
  · have := h.five h.fifteen;have := h.measured;have := h.many;omega
  have := h.load hi;have := h.size_formula hi;omega

namespace FyPort

theorem part (h : FyPort a b c s P G) : G ⊆ s := by
  obtain ⟨i,_,rfl⟩ := h.single
  exact h.sub i

theorem plane (h : FyPort a b c s P G) : finrank F₃ (normal P) = 2 :=
  plane_normal h.line

theorem seven (h : FyPort a b c s P G) : sᶜ.ncard = 7 :=
  h.rest_seven h.fifteen

theorem structure_dim (h : FyPort a b c s P G) :
    (G.ncard = 5 ∧ finrank F₃ (focus c s G) = 3 ∧ width b G = 3) ∨
    (G.ncard = 3 ∧ finrank F₃ (focus c s G) = 2 ∧ width b G = 2) := by
  have := dim_perp_hull c (s \ G);have := h.figures;unfold focus;omega

theorem true_C (h : FyPort a b c s P G) : byCols P ≤ hull c (s \ G) := by
  obtain ⟨_,hi,rfl⟩ := h.single
  exact h.accounts hi

theorem right (h : FyPort a b c s P G) : focus c s G ≤ byRows (normal P) :=
  perp_hull_le_rows h.true_C

theorem in_focus (_h : FyPort a b c s P G) : perp (hull c s) ≤ focus c s G :=
  perp_anti (hull_mono c Set.sdiff_subset)

theorem point (h : FyPort a b c s P G) :
    ∃ X ∈ byCols P, G ⊆ seen a X := by
  obtain ⟨i,hi,rfl⟩ := h.single
  obtain ⟨X,hx,hxi⟩ := h.scope.ge hi
  exact ⟨X,hx,cell_seen hx hxi⟩

theorem limits (_h : FyPort a b c s P G) (hz : Z ∈ focus c s G) :
    s ∩ seen c Z ⊆ G :=
  fun _ hi => ((focus_scope c s G) (seen_active c hz hi.2)).resolve_left (not_not.mpr hi.1)

theorem cross (h : FyPort a b c s P G) (hz : Z ∈ focus c s G) :
    ∃ X ∈ byCols P, Z * X = 0 ∧ seen c Z ∩ seen a X = s ∩ seen c Z := by
  obtain ⟨X,hx,hv⟩ := h.point
  refine ⟨X,hx,perp_cols_mul (perp_anti h.true_C hz) hx,Set.Subset.antisymm ?_ ?_⟩
  · exact fun _ hi => ⟨h.scope.le (seen_active _ hx hi.2),hi.1⟩
  exact fun _ hi => ⟨hi.2,hv (h.limits hz hi)⟩

theorem three_hits (h : FyPort a b c s P G) (hz : Z ∈ focus c s G)
    (hi : i ∈ s ∩ seen c Z) :
    3 ≤ (s ∩ seen c Z).ncard ∧ 3 ≤ width a (s ∩ seen c Z) ∧
    width b (s ∩ seen c Z) < (s ∩ seen c Z).ncard := by
  obtain ⟨X,_,hx,he⟩ := h.cross hz
  obtain ⟨l,_,hl⟩ := h.single
  have ht := (h.limits hz).trans hl.le
  have hd := FiveSwap.second (h.least_at h.fifteen) h.formula ht
  have hm : 3 ≤ (s ∩ seen c Z).ncard := by
    by_contra! hsmall
    have hh := resolve h.formula.cycle.cycle (he.ge hi) hx (t := (s ∩ seen c Z) \ {i})
      (by rw [he];grind)
    obtain ⟨j,hj,hb⟩ := (show ∃ j ∈ (s ∩ seen c Z) \ {i}, (s ∩ seen c Z) \ {i} ⊆ {j} from by
      by_cases hn : ((s ∩ seen c Z) \ {i}).Nonempty
      · obtain ⟨j,hj⟩ := hn
        refine ⟨j,hj,Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hj) ?_ |>.ge⟩
        rw [Set.ncard_sdiff_singleton_of_mem hi,Set.ncard_singleton];omega
      have hh' : hull b ((s ∩ seen c Z) \ {i}) ≤ ⊥ := hull_le.mpr fun k hk =>
        (hn ⟨k,hk⟩).elim
      exact (h.formula.cycle.live22 h.length i (hh' hh)).elim)
    exact (hd hj.1 hi (show j ≠ i from hj.2)).2
      ((hull_le.mpr fun k hk => by rw [show k = j from hb hk];exact mem_span_singleton_self _) hh)
  exact ⟨hm,FiveSwap.crossing (h.least_at h.fifteen) h.formula ht he hx hm,
    h.formula.cycle.cycle.inter_relation he.le (he.ge hi) hx⟩

theorem every (h : FyPort a b c s P G) (hi : i ∈ G) :
    i ∈ active c (focus c s G) := by
  rcases h.structure_dim with ⟨hg,hd,_⟩|⟨hg,hd,_⟩
  · have := h.caps.twelve_rows h.formula.cycle.cycle h.min h.length h.plane h.right hd.ge
      (focus_scope c s G)
    have hh := h.caps.twelve_rows h.formula.cycle.cycle h.min h.length h.plane h.right hd.ge
      (Set.Subset.refl _)
    have hv := Set.ncard_union_le sᶜ G;have := h.seven
    rw [Set.eq_of_subset_of_ncard_le (focus_scope c s G) (by omega)]
    exact Or.inr hi
  have hs : ¬ focus c s G ≤ perp (hull c s) := by
    intro hn
    have := finrank_mono hn
    have := dim_perp_hull c s;have := h.eight;omega
  obtain ⟨Z,hz,hn⟩ := Set.not_subset.mp hs
  change Z ∉ perp (hull c s) at hn
  rw [mem_perp_hull] at hn
  push Not at hn
  obtain ⟨j,hj,hj'⟩ := hn
  have := (h.three_hits hz (show j ∈ s ∩ seen c Z from ⟨hj,hj'⟩)).1
  exact ⟨Z,hz,((Set.eq_of_subset_of_ncard_le (h.limits hz) (by omega)).ge hi).2⟩

theorem all_widths (h : FyPort a b c s P G) (hz : Z ∈ focus c s G)
    (hi : i ∈ s ∩ seen c Z) :
    let t := s ∩ seen c Z
    3 ≤ t.ncard ∧ 3 ≤ width a t ∧
    ((t.ncard = 3 ∧ width b t = 2) ∨ (4 ≤ t.ncard ∧ width b t = 3)) := by
  dsimp only
  obtain ⟨hm,ha,hb⟩ := h.three_hits hz hi
  have ht := h.limits hz
  obtain ⟨l,_,hl⟩ := h.single
  have hw := FiveSwap.width_three (h.least_at h.fifteen) h.formula (ht.trans hl.le) hm
  by_cases hn : (s ∩ seen c Z).ncard = 3
  · exact ⟨hm,ha,Or.inl ⟨hn,by omega⟩⟩
  have hc := Set.ncard_mono ht
  have hg := h.figures.resolve_right (by omega)
  refine ⟨hm,ha,Or.inr ⟨by omega,?_⟩⟩
  have ht' : hull b G ≤ hull b (s ∩ seen c Z) := by
    refine hull_le.mpr (fun k hk => ?_)
    by_cases hkt : k ∈ s ∩ seen c Z
    · exact mem_hull _ hkt
    obtain ⟨Y,hy,hyk⟩ := h.every hk
    obtain ⟨X,_,hx,he⟩ := h.cross hy
    refine resolve h.formula.cycle.cycle (he.ge (show k ∈ s ∩ seen c Y from
      ⟨h.part hk,hyk⟩)) hx (he.le.trans ((h.limits hy).trans ?_))
    exact (Set.eq_of_subset_of_ncard_le (show insert k (s ∩ seen c Z) ⊆ G from
      Set.insert_subset hk ht) (by rw [Set.ncard_insert_of_notMem hkt];omega)).ge
  exact Nat.le_antisymm ((width_mono _ ht).trans hg.2.1.le) (hg.2.1.ge.trans (finrank_mono ht'))

theorem full_width (h : FyPort a b c s P G) (hf : finrank F₃ (leftDirs (focus c s G)) = 3) :
    width b (sᶜ ∪ G) = 9 := by
  have hh := finrank_mono (h.formula.cycle.cycle.computes (focus_scope c s G)).left_dirs
  rw [cols_dim,hf] at hh
  exact Nat.le_antisymm (width_le_dim _ _) hh

theorem read_lower (h : FyPort a b c s P G) (hf : finrank F₃ (leftDirs (focus c s G)) = 3)
    (ht : t ⊆ G) :
    width b t + finrank F₃ (perp (hull b sᶜ)) ≤
      readWidth b (perp (hull b sᶜ)) t + width b G := by
  let K := perp (hull b sᶜ)
  let A := K ⊓ perp (hull b t)
  let D := perp (hull b G)
  have he : A ⊔ D ≤ perp (hull b t) := sup_le inf_le_right (perp_anti (hull_mono _ ht))
  have hs : A ⊓ D ≤ perp (hull b (sᶜ ∪ G)) := by
    intro Y hy
    refine mem_perp_hull.mpr (fun k hk => ?_)
    exact hk.elim (mem_perp_hull.mp hy.1.1 k) (mem_perp_hull.mp hy.2 k)
  have hx := finrank_mono hs
  have := finrank_mono he
  have := finrank_sup_add_finrank_inf_eq A D
  have := dim_perp_hull b (sᶜ ∪ G)
  have := dim_perp_hull b G;have := dim_perp_hull b t
  have := h.full_width hf;have := read_sum b K t
  unfold A D K at *;omega

theorem residual (h : FyPort a b c s P G) (_hz : Z ∈ focus c s G)
    (hv : ∀ Y ∈ perp (hull b sᶜ), Y * Z = 0) :
    width a (s ∩ seen c Z) + readWidth b (perp (hull b sᶜ)) (s ∩ seen c Z) ≤
      (s ∩ seen c Z).ncard := by
  rw [← read_top]
  refine h.formula.cycle.cycle.read_orth_cross (.refl _) (.refl _) ?_ ?_
  · intro X _ Y hy
    rw [trace_mul_cycle,hv Y hy,Matrix.zero_mul,trace_zero]
  intro X _ Y hy i hi
  rw [mem_perp_hull.mp hy i hi,mul_zero]

theorem all_if_killed (h : FyPort a b c s P G) (hf : finrank F₃ (leftDirs (focus c s G)) = 3)
    (hz : Z ∈ focus c s G) (hi : i ∈ s ∩ seen c Z)
    (hv : ∀ Y ∈ perp (hull b sᶜ), Y * Z = 0)
    (hk : 2 ≤ finrank F₃ (perp (hull b sᶜ))) :
    G.ncard = 5 ∧ s ∩ seen c Z = G ∧ width a G = 3 ∧ finrank F₃ (perp (hull b sᶜ)) = 2 := by
  have ha := h.all_widths hz hi
  have he := h.residual hz hv
  have hr := h.read_lower hf (h.limits hz)
  have hg := h.figures
  have hn := Set.ncard_mono (h.limits hz)
  have hx := Set.eq_of_subset_of_ncard_le (h.limits hz) (by omega)
  rw [hx] at ha
  dsimp only at ha
  have hu : width a (s ∩ seen c Z) = 3 ∧ finrank F₃ (perp (hull b sᶜ)) = 2 := by
    have := h.all_widths hz hi;omega
  rw [hx] at hu
  exact ⟨by have := h.all_widths hz hi;omega,hx,hu⟩

variable {m : V F₃}

theorem image_le (h : FyPort a b c s P G) (m : V F₃) :
    (focus c s G).map (High.rowEval m) ≤ normal P := by
  rintro _ ⟨Z,hz,rfl⟩
  exact rPart_le.mpr (h.right hz) ⟨m,rfl⟩

theorem image_off (_h : FyPort a b c s P G)
    (hf : finrank F₃ (leftDirs (focus c s G)) = 3) (hm : m ≠ 0) :
    1 ≤ finrank F₃ ((focus c s G).map (High.rowEval m)) := by
  by_contra! hsmall
  have he := finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hsmall))
  have hl : focus c s G ≤ byCols (normal (F₃ ∙ m)) := by
    intro Z hz
    have hu : m ᵥ* Z = 0 := (show High.rowEval m Z ∈ (⊥ : Lines F₃) from
      he.le ⟨Z,hz,rfl⟩)
    refine cPart_le.mp fun v hv => ?_
    obtain ⟨x,rfl⟩ := hv
    refine normal_mem.mpr fun y hy => ?_
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hy
    change Z *ᵥ x ⬝ᵥ r • m = 0
    rw [dotProduct_smul,dotProduct_comm,dotProduct_mulVec,hu,zero_dotProduct,smul_zero]
  have := finrank_mono (left_min.mpr hl)
  rw [hf,plane_normal (finrank_span_singleton hm)] at this;omega

omit [Fintype I] in
theorem hit_kills (hm : m ᵥ* Z = 0) (hy : Y ∈ byRows (F₃ ∙ m)) : Y * Z = 0 := by
  have hs : byRows (F₃ ∙ m) ≤ (LinearMap.mulRight F₃ Z).ker := by
    refine rows_ray.mpr (fun x => ?_)
    change dy x m * Z = 0
    rw [dy,vecMulVec_mul,hm]
    simp
  exact hs hy

omit [Fintype I] in
theorem find_pair (hK : S ≤ byRows (F₃ ∙ m)) (hd : 2 ≤ finrank F₃ S) :
    ∃ L : Lines F₃, finrank F₃ L = 2 ∧ ∀ x ∈ L, dy x m ∈ S := by
  let R : Lines F₃ := S.comap (rowFan m)
  have he : byRows (F₃ ∙ m) ≤ (rowFan m).range :=
    rows_ray.mpr fun x => ⟨x,rowFan_apply m x⟩
  have hh : S ≤ R.map (rowFan m) := by
    intro Y hy
    obtain ⟨x,rfl⟩ := he (hK hy)
    exact ⟨x,hy,rfl⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := some_pair (hd.trans ((finrank_mono hh).trans (finrank_map_le _ _)))
  have ht : F₃ ∙ x ⊔ F₃ ∙ y ≤ R :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr hx) ((span_singleton_le_iff_mem _ _).mpr hy)
  refine ⟨_,hxy.dim,fun x hx => ?_⟩
  rw [← rowFan_apply];exact ht hx

theorem product (h : FyPort a b c s P G)
    (hY : Y ∈ perp (hull b sᶜ)) (hZ : Z ∈ focus c s G) : Y * Z ∈ hull a G := by
  refine h.formula.cycle.cycle.pair_image (fun k hk => h.limits hZ ⟨?_,hk.2⟩)
  exact by_contra fun hn => hk.1 (mem_perp_hull.mp hY k hn)

theorem rectangle_in (h : FyPort a b c s P G) (hL : finrank F₃ L = 2)
    (hl : ∀ x ∈ L, dy x m ∈ perp (hull b sᶜ)) :
    rectangle L ((focus c s G).map (High.rowEval m)) ≤ hull a G := by
  refine rect_le hL (fun x hx r hr => ?_)
  obtain ⟨Z,hz,rfl⟩ := hr
  have hh := h.product (hl _ hx) hz
  rw [dy,vecMulVec_mul] at hh
  exact hh

end FyPort

section

variable {m : V F₃}

namespace FyPort

theorem tight_image (h : FyPort a b c s P G) (hf : finrank F₃ (leftDirs (focus c s G)) = 3)
    (hm : m ≠ 0) (hK : perp (hull b sᶜ) ≤ byRows (F₃ ∙ m)) (hk : 2 ≤ finrank F₃ (perp (hull b sᶜ))) :
    1 ≤ finrank F₃ ((focus c s G).map (High.rowEval m)) ∧
    width a G ≤ 2 * finrank F₃ ((focus c s G).map (High.rowEval m)) + 1 ∧
    finrank F₃ (perp (hull b sᶜ)) = 2 := by
  have hh := h.image_off hf hm
  let R : Lines F₃ := (focus c s G).map (High.rowEval m)
  have he : finrank F₃ R ≤ 2 := (finrank_mono (h.image_le m)).trans h.plane.le
  by_cases hn : focus c s G ⊓ (High.rowEval m).ker ≤ perp (hull c s)
  · have hi := finrank_mono hn
    have := dim_map (High.rowEval m) (focus c s G)
    have := dim_perp_hull c s;have := h.eight;have := h.structure_dim
    have hl := width_le a G
    have hd : finrank F₃ (perp (hull b sᶜ)) ≤ 2 := by
      by_contra! hsmall
      have hv := (Submodule.eq_of_le_of_finrank_le hK
        (by rw [rows_dim,finrank_span_singleton hm];omega)).ge
      have hs : byRows R ≤ hull a G := by
        refine rows_le_iff.mpr (fun r hr x => ?_)
        obtain ⟨Z,hz,rfl⟩ := hr
        have hg := h.product (hv (dy_rows (mem_span_singleton_self m) x)) hz
        rw [dy,vecMulVec_mul] at hg
        exact hg
      have hw : 3 * finrank F₃ R < width a G := by
        rw [← rows_dim]
        refine finrank_lt_finrank_of_lt (lt_of_le_not_ge hs ?_)
        obtain ⟨i,hi,hg⟩ := h.single
        intro hn
        exact h.beyond hi (rPart_le.mp ((rPart_le.mpr (hn (mem_hull _
          (hg.ge (in_cell (h.scope.ge hi)))))).trans (h.image_le m)))
      unfold R at *;omega
    refine ⟨hh,?_,by omega⟩
    unfold R at *;omega
  obtain ⟨Z,hz,hn⟩ := Set.not_subset.mp hn
  change Z ∉ perp (hull c s) at hn
  rw [mem_perp_hull] at hn
  push Not at hn
  obtain ⟨i,hi,hi'⟩ := hn
  obtain ⟨_,_,ha,hk'⟩ := h.all_if_killed hf hz.1 (show i ∈ s ∩ seen c Z from ⟨hi,hi'⟩)
    (fun Y hY => hit_kills hz.2 (hK hY)) hk
  exact ⟨hh,by omega,hk'⟩

theorem private_plane (h : FyPort a b c s P G) (hf : finrank F₃ (leftDirs (focus c s G)) = 3)
    (hm : m ≠ 0) (hK : perp (hull b sᶜ) ≤ byRows (F₃ ∙ m)) (hk : 2 ≤ finrank F₃ (perp (hull b sᶜ)))
    (hL : finrank F₃ L = 2) (hl : ∀ x ∈ L, dy x m ∈ perp (hull b sᶜ)) :
    hull a G ⊓ byRows (normal P) ≤ byCols L := by
  let R : Lines F₃ := (focus c s G).map (High.rowEval m)
  have he := h.image_le m
  have hh : rectangle L R ≤ hull a G ⊓ byRows (normal P) := by
    refine le_inf (h.rectangle_in hL hl) (inf_le_right.trans ?_)
    exact fun _ hy => rPart_le.mp ((rPart_le.mpr hy).trans he)
  have hi : hull a G ⊓ byRows (normal P) < hull a G := by
    obtain ⟨i,hi,hg⟩ := h.single
    refine lt_of_le_not_ge inf_le_left (fun hn => h.beyond hi ?_)
    exact (hn (mem_hull _ (hg.ge (in_cell (h.scope.ge hi))))).2
  have hu : finrank F₃ (hull a G ⊓ byRows (normal P) : Family F₃) < width a G :=
    finrank_lt_finrank_of_lt hi
  have hv := (h.tight_image hf hm hK hk).2.1
  have hs := Submodule.eq_of_le_of_finrank_le hh (by rw [rect_dim hL];unfold R;omega)
  exact hs.ge.trans inf_le_left

end FyPort

end

namespace FyPort

section

variable {m n : V F₃}

omit [Fintype I] in
theorem zero_on (hn : n ∈ normal P) (hZ : Z ∈ byCols P) : n ᵥ* Z = 0 := by
  ext i
  exact normal_mem.mp hn _ (mem_cols.mp hZ i)

theorem row_pull (h : FyPort a b c s P G) (hn : n ∈ normal L)
    (hL : hull a G ⊓ byRows (normal P) ≤ byCols L) (hi : i ∈ sᶜ)
    (hy : sᶜ ∩ seen b Y ⊆ {i}) (hz : Z ∈ focus c s G) :
    n ᵥ* Y ᵥ* Z ∈ F₃ ∙ (n ᵥ* a i) := by
  have hh : Y * Z ∈ hull a (G ∪ {i}) := by
    refine h.formula.cycle.cycle.pair_image (fun k hk => ?_)
    by_cases hks : k ∈ s
    · exact Or.inl (h.limits hz ⟨hks,hk.2⟩)
    exact Or.inr (hy ⟨hks,hk.1⟩)
  rw [hull_union_eq] at hh
  obtain ⟨A,hA,B,hB,hAB⟩ := Submodule.mem_sup.mp hh
  have hb : B ∈ F₃ ∙ a i := hull_le.mpr
    (fun k hk => by rw [show k = i from hk];exact mem_span_singleton_self _) hB
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hb
  have hs : A ∈ byRows (normal P) := by
    have hu : Y * Z ∈ byRows (normal P) := by
      refine rPart_le.mp fun v hv => ?_
      obtain ⟨p,rfl⟩ := hv
      exact rPart_le.mpr (h.right hz) ⟨p ᵥ* Y,vecMul_vecMul p Y Z⟩
    rw [← hAB] at hu
    simpa only [add_sub_cancel_right] using sub_mem hu (smul_mem _ r (h.physical (mem_hull _ hi)))
  rw [vecMul_vecMul,← hAB,vecMul_add,zero_on hn (hL ⟨hA,hs⟩),zero_add,vecMul_smul]
  exact smul_mem _ _ (mem_span_singleton_self _)

omit [Fintype I] in
theorem normal_killed (hs : ∀ Z ∈ H, n ᵥ* Z = 0) : leftDirs H ≤ normal (F₃ ∙ n) := by
  refine left_min.mpr fun Z hz => cPart_le.mp fun v hv => ?_
  obtain ⟨x,rfl⟩ := hv
  refine normal_mem.mpr fun y hy => ?_
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hy
  change Z *ᵥ x ⬝ᵥ r • n = 0
  rw [dotProduct_smul,dotProduct_comm,dotProduct_mulVec,hs _ hz,zero_dotProduct,smul_zero]

omit [Fintype I] in
theorem row_count (hf : ∀ Z ∈ H, Z ≠ 0 → ∃ q : V F₃, q ᵥ* Z ≠ 0 ∧
    finrank F₃ (H.map (High.rowEval q)) ≤ 1) :
    finrank F₃ H ≤ finrank F₃ (leftDirs H) := by
  induction H using WellFounded.induction (measure (fun H : Family F₃ => finrank F₃ (leftDirs H))).wf with
  | h H ih =>
    by_cases hd : 1 ≤ finrank F₃ H
    · obtain ⟨Z,hZ,hz⟩ := nonzero_of_dim hd
      obtain ⟨q,hq,hq'⟩ := hf _ hZ hz
      let S : Family F₃ := H ⊓ (High.rowEval q).ker
      have hh : leftDirs S < leftDirs H := by
        refine lt_of_le_not_ge (left_min.mpr (inf_le_left.trans (left_min.mp le_rfl))) (fun hn => ?_)
        have hl := normal_killed (H := S) (n := q) (fun _ hz => hz.2)
        exact hq (zero_on (by rw [normal_normal];exact mem_span_singleton_self _)
          (left_min.mp (hn.trans hl) hZ))
      have ht := finrank_lt_finrank_of_lt hh
      have hr := ih S ht (fun X hx hx' => by
        obtain ⟨q,hq,hq'⟩ := hf X hx.1 hx'
        exact ⟨q,hq,(finrank_mono (map_mono inf_le_left)).trans hq'⟩)
      have := dim_map (High.rowEval q) H
      unfold S at *;omega
    omega

theorem isolate_one (hb : width b D = D.ncard)
    (hv : n ᵥ* Y ᵥ* Z ≠ 0) (hy : D ∩ seen b Y ⊆ t)
    (hs : ∀ X ∈ perp (hull b D), n ᵥ* X ᵥ* Z = 0) :
    ∃ i ∈ D, ∃ X : M F₃, n ᵥ* X ᵥ* Z ≠ 0 ∧ D ∩ seen b X ⊆ {i} := by
  induction t using WellFounded.induction (measure (fun t : Set I => t.ncard)).wf generalizing Y with
  | h t ih =>
    have hh : Y ∉ perp (hull b D) := fun h => hv (hs _ h)
    rw [mem_perp_hull] at hh
    push Not at hh
    obtain ⟨i,hi,hi'⟩ := hh
    have hu : i ∈ D ∩ seen b Y := ⟨hi,hi'⟩
    have he : readWidth b ⊤ D = readWidth b ⊤ (D \ {i}) + readWidth b ⊤ {i} := by
      rw [read_top,read_top,read_top]
      have ht := width_union b (D \ {i}) {i}
      rw [Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hi)] at ht
      have hh := width_le b (D \ {i})
      have hv := width_le b {i}
      rw [Set.ncard_sdiff_singleton_of_mem hi] at hh
      rw [Set.ncard_singleton] at hv
      have := (Set.ncard_pos (s := D)).mpr ⟨i,hi⟩
      omega
    obtain ⟨X,_,hx,hx'⟩ := read_isolate b ⊤ D {i} he (show Y ∈ ⊤ from mem_top)
    by_cases h0 : n ᵥ* X ᵥ* Z = 0
    · refine ⟨i,hi,Y-X,?_,?_⟩
      · rwa [vecMul_sub,sub_vecMul,h0,sub_zero]
      exact fun j hj => by_contra fun hn => hj.2 (by rw [Matrix.mul_sub,trace_sub,
        hx j ⟨hj.1,hn⟩,sub_self])
    have ht := Set.ncard_sdiff_singleton_of_mem (hy hu)
    have hm := (Set.ncard_pos (s := t)).mpr ⟨i,hy hu⟩
    refine ih (t \ {i}) (show (t \ {i}).ncard < t.ncard by omega) h0 ?_
    intro j hj
    have hji : j ∉ ({i} : Set I) := fun h => hj.2 (hx' j h)
    exact ⟨hy ⟨hj.1,by change trace (b j * Y) ≠ 0;rw [← hx j ⟨hj.1,hji⟩];exact hj.2⟩,hji⟩

omit [Fintype I] in
theorem some_test (hn : n ≠ 0) (hz : Z ≠ 0) : ∃ Y : M F₃, n ᵥ* Y ᵥ* Z ≠ 0 := by
  by_contra! h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  change n i ≠ 0 at hi
  refine hz (Matrix.ext fun j k => ?_)
  have he := h (dy (Pi.single i 1) (Pi.single j 1))
  rw [dy,vecMul_vecMulVec,dotProduct_single,mul_one,smul_vecMul,single_vecMul,
    one_smul,smul_eq_zero] at he
  exact congrFun (he.resolve_left hi) k

theorem compare (h : FyPort a b c s P G) (hF : FyPort a b c s P F)
    (hg : hull a G ⊓ byRows (normal P) ≤ byCols L)
    (hf : hull a F ⊓ byRows (normal P) ≤ byCols L)
    (hd : finrank F₃ L = 2) (hb : width b sᶜ = 7) :
    finrank F₃ (focus c s G ⊔ focus c s F : Family F₃) ≤ 3 := by
  obtain ⟨n,hn,hn0⟩ := nonzero_of_dim (A := normal L) (normal_line hd).ge
  let H : Family F₃ := focus c s G ⊔ focus c s F
  have hh : finrank F₃ H ≤ finrank F₃ (leftDirs H) := by
    refine row_count (fun Z hz h0 => ?_)
    obtain ⟨Y,hy⟩ := some_test hn0 h0
    have hu : ∀ X ∈ perp (hull b sᶜ), n ᵥ* X ᵥ* Z = 0 := by
      intro X hx
      rw [vecMul_vecMul]
      obtain ⟨A,hA,B,hB,rfl⟩ := Submodule.mem_sup.mp hz
      have aux {G : Set I} (h : FyPort a b c s P G)
          (hg : hull a G ⊓ byRows (normal P) ≤ byCols L) {A : M F₃} (hA : A ∈ focus c s G) :
          X * A ∈ byCols L := by
        refine hg ⟨h.product hx hA,rPart_le.mp fun v hv => ?_⟩
        obtain ⟨p,rfl⟩ := hv
        exact rPart_le.mpr (h.right hA) ⟨p ᵥ* X,vecMul_vecMul p X A⟩
      rw [Matrix.mul_add]
      exact zero_on hn (add_mem (aux h hg hA) (aux hF hf hB))
    obtain ⟨i,hi,U,hU,hui⟩ := isolate_one (hb.trans h.seven.symm) hy (.refl _) hu
    have he : H.map (High.rowEval (n ᵥ* U)) ≤ F₃ ∙ (n ᵥ* a i) := by
      rintro _ ⟨W,hw,rfl⟩
      obtain ⟨A,hA,B,hB,rfl⟩ := Submodule.mem_sup.mp hw
      rw [map_add]
      exact add_mem (h.row_pull hn hg hi hui hA) (hF.row_pull hn hf hi hui hB)
    have hv : n ᵥ* a i ≠ 0 := by
      intro hv
      have hu := he (show n ᵥ* U ᵥ* Z ∈ H.map (High.rowEval (n ᵥ* U)) from ⟨Z,hz,rfl⟩)
      rw [hv,span_singleton_eq_bot.mpr rfl] at hu
      exact hU hu
    exact ⟨_,hU,(finrank_mono he).trans (finrank_span_singleton hv).le⟩
  have ht := (leftDirs H).finrank_le
  rw [dimV] at ht
  exact hh.trans ht

end

theorem join_dim (h : FyPort a b c s P G) (hF : FyPort a b c s P F) (hd : Disjoint G F) :
    finrank F₃ (focus c s G ⊔ focus c s F : Family F₃) + 1 =
      finrank F₃ (focus c s G) + finrank F₃ (focus c s F) := by
  have he : focus c s G ⊓ focus c s F = perp (hull c s) := by
    refine le_antisymm ?_ (le_inf h.in_focus hF.in_focus)
    intro Z hz
    refine mem_perp_hull.mpr (fun k hk => by_contra (fun hn => ?_))
    have ht : k ∈ s ∩ seen c Z := ⟨hk,hn⟩
    exact Set.disjoint_left.mp hd (h.limits hz.1 ht) (hF.limits hz.2 ht)
  have he' := finrank_sup_add_finrank_inf_eq (focus c s G) (focus c s F)
  rw [he] at he'
  have := dim_perp_hull c s;have := h.eight;omega

theorem join_large (h : FyPort a b c s P G) (hF : FyPort a b c s P F)
    (hd : Disjoint G F) (h5 : G.ncard = 5) :
    4 ≤ finrank F₃ (focus c s G ⊔ focus c s F : Family F₃) := by
  have := h.join_dim hF hd;have := h.structure_dim;have := hF.structure_dim;omega

theorem join_broad (h : FyPort a b c s P G) (hF : FyPort a b c s P F)
    (hd : Disjoint G F) (h5 : G.ncard = 5)
    (hp : finrank F₃ Q = 2) (hg : focus c s G ≤ byCols Q) (hf : focus c s F ≤ byCols Q) :
    False := by
  let R := rectangle Q (normal P)
  have ht : focus c s G ⊔ focus c s F ≤ R :=
    le_inf (sup_le hg hf) (sup_le h.right hF.right)
  have hh : finrank F₃ R = 4 := by rw [show R = _ from rfl,rect_dim hp,h.plane]
  have he := Submodule.eq_of_le_of_finrank_le ht (hh.le.trans (h.join_large hF hd h5))
  have hs : F.ncard = 3 := by
    have := h.join_dim hF hd
    rw [he,hh] at this
    have := h.structure_dim;have := hF.structure_dim;omega
  have hv : active c R ⊆ sᶜ ∪ G ∪ F := by
    rw [← he]
    refine (active_join _ _ _).trans (fun k hk => ?_)
    exact hk.elim (fun h => Or.inl (focus_scope c s G h))
      (fun h => (focus_scope c s F h).elim (fun k => Or.inl (Or.inl k)) Or.inr)
  have := h.caps.square16 h.min h.formula.cycle.cycle h.length hp h.plane rfl
  change 16 ≤ (active c R).ncard at this
  have := Set.ncard_mono hv;have := Set.ncard_union_le (sᶜ ∪ G) F
  have := Set.ncard_union_le sᶜ G;have := h.seven;omega

theorem full_or (h : FyPort a b c s P G) (hF : FyPort a b c s P F)
    (hd : Disjoint G F) (h5 : G.ncard = 5)
    (hz : Z ∈ perp (hull c s)) (hr : Z.rank = 2) :
    finrank F₃ (leftDirs (focus c s G)) = 3 ∨ finrank F₃ (leftDirs (focus c s F)) = 3 := by
  have narrow {G : Set I} (h : FyPort a b c s P G) (hn : finrank F₃ (leftDirs (focus c s G)) ≠ 3) :
      focus c s G ≤ byCols (cPart Z) := by
    have he : cPart Z ≤ leftDirs (focus c s G) :=
      cPart_le.mpr ((left_min.mp le_rfl) (h.in_focus hz))
    have hh := (leftDirs (focus c s G)).finrank_le
    rw [dimV] at hh
    exact left_min.mp (Submodule.eq_of_le_of_finrank_le he (by rw [cPart_dim,hr];omega)).ge
  by_contra! hno
  exact h.join_broad hF hd h5 ((cPart_dim Z).trans hr) (narrow h hno.1) (narrow hF hno.2)

theorem alone (h : FyPort a b c s P G) (hF : FyPort a b c s P F)
    (hd : Disjoint G F) (h5 : G.ncard = 5)
    (hz : Z ∈ perp (hull c s)) (hr : Z.rank = 2)
    (hg : finrank F₃ (leftDirs (focus c s G)) = 3)
    (hf : finrank F₃ (leftDirs (focus c s F)) = 3) : False := by
  obtain ⟨m,hm,he⟩ := line_shape (normal_line ((cPart_dim Z).trans hr))
  have hk : 2 ≤ finrank F₃ (perp (hull b sᶜ)) := by
    have := dim_perp_hull b sᶜ;have := width_le b sᶜ;have := h.seven;omega
  have hK : perp (hull b sᶜ) ≤ byRows (F₃ ∙ m) := by
    rw [← he]
    exact perp_hull_le_rows (h.formula.cycle.cycle.gives (show seen c Z ⊆ sᶜ from
      fun _ hi hs => hi (mem_perp_hull.mp hz _ hs))).left_space
  obtain ⟨L,hL,hl⟩ := find_pair hK hk
  have hn := (h.tight_image hg hm hK hk).2.2
  have := dim_perp_hull b sᶜ
  have hh := h.compare hF (h.private_plane hg hm hK hk hL hl)
    (hF.private_plane hf hm hK hk hL hl) hL (by omega)
  have := h.join_large hF hd h5;omega

end FyPort

namespace FyPattern

variable {d : I → M F₃}

theorem five_left (h : FyPattern a b c s P w d i j k) : (group a P i).ncard = 5 := by
  rw [h.size_formula h.left,h.count_left]

theorem five_right (h : FyPattern a b c s P w d i j k) : (group a P j).ncard = 5 := by
  rw [h.size_formula h.right,h.count_right]

theorem triple (h : FyPattern a b c s P w d i j k) : (group a P k).ncard = 3 := by
  rw [h.size_formula h.center,h.count_center]

theorem no_two (h : FyPattern a b c s P w d i j k)
    (hz : Z ∈ perp (hull c s)) (hr : Z.rank = 2) : False := by
  have A := h.port h.left;have B := h.port h.right;have C := h.port h.center
  have AB : Disjoint (group a P i) (group a P j) := distinct_cells h.right_left
  have AC : Disjoint (group a P i) (group a P k) := distinct_cells h.center_left
  have BC : Disjoint (group a P j) (group a P k) := distinct_cells h.center_right
  rcases A.full_or B AB h.five_left hz hr with ha|hb
  · rcases B.full_or C BC h.five_right hz hr with hb|hc
    · exact A.alone B AB h.five_left hz hr ha hb
    exact A.alone C AC h.five_left hz hr ha hc
  rcases A.full_or C AC h.five_left hz hr with ha|hc
  · exact A.alone B AB h.five_left hz hr ha hb
  exact B.alone C BC h.five_right hz hr hb hc

end FyPattern

theorem FiveRay.no_two (h : FiveRay a b c s P) (h15 : s.ncard = 15)
    (hz : Z ∈ perp (hull c s)) (hr : Z.rank = 2) : False := by
  obtain ⟨_,_,_,_,_,hp⟩ := h.pattern h15
  exact hp.no_two hz hr

end

namespace AtCaps

theorem seven_price (h : AtCaps I) (hu : Uniform I 5) (hf : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hr : X.rank = 2)
    (ht : seen a X ⊆ t) (hw : hull b t ≤ byRows (rPart X)) :
    t.ncard ≤ 6 := by
  let P := normal (rPart X)
  let s := active b (byCols P)
  have he : s ⊆ tᶜ := by
    intro i hi hi'
    have hh := hw (mem_hull b hi')
    have : b i ∈ perp (byCols P) := by rw [perp_cols];unfold P; rwa [normal_normal]
    exact inactive.mpr this hi
  have H : FiveRay b c a s P :=
    ⟨⟨hf.cycle,normal_line ((rPart_dim X).trans hr),rfl⟩,h,hu,hn⟩
  have hz : X ∈ perp (hull a s) :=
    mem_perp_hull.mpr (fun k hk => not_not.mp fun hx => he hk (ht hx))
  have := H.size;have := Set.ncard_mono he;have := ncard_parts t
  by_contra! hsmall
  exact H.no_two (by omega) hz hr

theorem no_rank_two_seven (h : AtCaps I) (hu : Uniform I 5) (hf : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hr : X.rank = 2) (hw : wt a X = 7) : False := by
  have aux {a b c : I → M F₃} {X : M F₃} (hf : Formula a b c)
      (hr : X.rank = 2) (hw : wt a X = 7) : 7 ≤ width b (seen a X) := by
    by_contra! hs
    have hh := (hf.gives (Set.Subset.refl (seen a X))).right_space
    have := h.seven_price hu hf hn hr (.refl _) (Submodule.eq_of_le_of_finrank_le hh
      (by rw [rows_dim,rPart_dim,hr];exact Nat.le_of_lt_succ hs)).ge
    unfold wt at hw;omega
  have := aux hf hr hw
  have hh := aux (X := Xᵀ) hf.flip ((rank_transpose _).trans hr)
    (by unfold wt;rw [seen_transpose];exact hw)
  rw [seen_transpose,flip_width] at hh
  have := hf.factor_rank X;omega

end AtCaps

end

end Lemmata.MatmulRank23.Ternary
