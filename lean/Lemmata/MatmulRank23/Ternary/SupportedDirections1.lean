module

public import Lemmata.MatmulRank23.Ternary.BlockInterior1
public import Lemmata.MatmulRank23.Ternary.BlockInterior2

/-!
# Directions supporting independent tests (1 of 3)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Splice

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

section

variable {K I : Type} [Field K] [Fintype I] {A Z B C N : Space K I}
    {x y z w u v : I → K} {i j k l r : I}
variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I}

open Side

section

open High

namespace FiveLeaves

variable {a b c : I → M F₃} {P : Lines F₃} {X Y Z : M F₃}
    (j : F₃ →+* K) (H : View (upList j a) (upList j b) (upList j c) (grow j P) s p q)
    (D : FiveLeaves a b c P s)

theorem supported_code :
    H.D = (perp (hull (upList j b) D.regular)).map (words (upList j b) s) := by
  rw [← all_leaves j H (D.rigid j H).2.1,D.linear_eq,missing,spread_ann,← up_hull]

theorem absent {w : s → K} (hw : w ∈ H.D) (i : s) (hi : i.val ∈ D.regular) :
    w i = 0 := by
  rw [D.supported_code j H] at hw
  obtain ⟨Y,hy,rfl⟩ := hw
  exact mem_perp_hull.mp hy _ hi

theorem absent_iff {w : s → K} (hw : w ∈ H.N) :
    w ∈ H.D ↔ ∀ i : s, i.val ∈ D.regular → w i = 0 := by
  refine ⟨fun h i hi => D.absent j H h i hi,fun h => ?_⟩
  obtain ⟨Y,rfl⟩ := hw
  rw [D.supported_code j H]
  exact ⟨Y,mem_perp_hull.mpr fun i hi => h ⟨i,hi.1⟩ hi,rfl⟩

include D in
theorem decomposition {x : V K} (hx : x ∈ grow j P)
    {f : V K} (hf : p ⬝ᵥ f = 0) (he : x ⬝ᵥ f ≠ 0)
    {w : s → K} (hw : w ∈ ann (crossed H.A H.C)) :
    ∃ z ∈ H.D, w - H.adjust x * z ∈ H.N := by
  let R := forward (upList j a) (upList j c) s p f
  let L := ann (crossed H.A H.C)
  have hk : L ⊓ R.ker ≤ H.N := by
    have hg := H.killed hf
    have hh := finrank_mono ((spread_leaves j).trans (H.recovered hx he))
    rw [spread_dim,D.dim] at hh
    have hm := dim_map R L
    have ha := ann_dim (crossed H.A H.C)
    rw [Set.fintypeCard_eq_ncard,H.size,(D.rigid j H).2.2.1] at ha
    apply (Submodule.eq_of_le_of_finrank_le hg _).ge
    rw [H.dim_N]
    unfold L R at *
    omega
  let Y := (x ⬝ᵥ f)⁻¹ • R w
  have hy : Y ∈ spread j (leaves a b P s) := smul_mem _ _ (D.recover j H hf hw)
  have hy' := (spread_leaves j).trans leaves_linear hy
  have hz : words (upList j b) s Y ∈ H.D := by
    rw [← all_leaves j H (D.rigid j H).2.1]
    exact ⟨_,hy,rfl⟩
  refine ⟨_,hz,hk ⟨sub_mem hw ?_,?_⟩⟩
  · refine (H.vanishing _).mpr fun g hg => ?_
    rw [H.thin_rescale hx hy',dotProduct_comm,normal_mem.mp hg _ hx,zero_smul]
  apply LinearMap.mem_ker.mpr
  rw [map_sub]
  unfold R
  rw [H.thin_rescale hx hy',show Y = _ from rfl,smul_inv_smul₀ he,sub_self]

theorem match_regular {w : s → K} (hw : w ∈ ann (crossed H.A H.C)) :
    ∃ Y : M K, ∀ i : s, i.val ∈ D.regular → words (upList j b) s Y i = w i := by
  obtain ⟨x,hx,f,hf,he⟩ := H.dual_line
  obtain ⟨z,hz,Y,hy⟩ := D.decomposition j H hx hf he hw
  refine ⟨Y,fun i hi => ?_⟩
  rw [hy,Pi.sub_apply,Pi.mul_apply,D.absent j H hz _ hi,mul_zero,sub_zero]

theorem supported_decomposition {w : s → K} (hw : w ∈ ann (crossed H.A H.C))
    (hwo : ∀ i : s, i.val ∈ D.regular → w i = 0) :
    ∃ x ∈ grow j P, ∃ d ∈ H.D, ∃ r ∈ H.D, w = d + H.adjust x * r := by
  obtain ⟨x,hx,f,hf,he⟩ := H.dual_line
  obtain ⟨z,hz,hy⟩ := D.decomposition j H hx hf he hw
  refine ⟨x,hx,_,(D.absent_iff j H hy).mpr ?_,z,hz,(sub_add_cancel _ _).symm⟩
  intro i hi
  rw [Pi.sub_apply,Pi.mul_apply,D.absent j H hz _ hi,mul_zero,hwo i hi,sub_zero]

abbrev planePart (_ : FiveLeaves a b c P s) := linearPart a P s

def probe (_ : FiveLeaves a b c P s) : (s → K) →ₗ[K] (linearPart a P s → K) :=
  { toFun := fun w i => w ⟨i.val,i.property.1⟩
    map_add' := by intros;rfl
    map_smul' := by intros;rfl }

def reserve (D : FiveLeaves a b c P s) : (s → K) →ₗ[K] (D.regular → K) :=
  { toFun := fun w i => w ⟨i.val,i.property.1⟩
    map_add' := by intros;rfl
    map_smul' := by intros;rfl }

theorem restriction : (ann (crossed H.A H.C)).map (D.reserve (K := K)) =
    (words (upList j b) D.regular).range := by
  apply le_antisymm
  · rintro _ ⟨w,hw,rfl⟩
    obtain ⟨Y,hy⟩ := D.match_regular j H hw
    exact ⟨Y,funext fun i => hy ⟨_,i.property.1⟩ i.property⟩
  rintro _ ⟨Y,rfl⟩
  exact ⟨words (upList j b) s Y,(H.vanishing _).mpr (fun g hg => by
    rw [on_words H.computes H.hp,dotProduct_comm,normal_mem.mp hg _ H.hp,zero_smul]),rfl⟩

theorem uniform :
    finrank K ((ann (crossed H.A H.C)) ⊓ D.reserve.ker : Space K s) = 10 := by
  have he := dim_map (D.reserve (K := K)) (ann (crossed H.A H.C))
  rw [D.restriction j H,read_rank,up_width,D.regular_width] at he
  have hh := ann_dim (crossed H.A H.C)
  rw [(D.rigid j H).2.2.1,Set.fintypeCard_eq_ncard,H.size] at hh
  omega

theorem sparse :
    10 + finrank K ((crossed H.A H.C).map D.probe) ≤ D.planePart.ncard := by
  let L : Space K s := ann (crossed H.A H.C) ⊓ D.reserve.ker
  have hk : L ⊓ D.probe.ker = ⊥ := by
    refine eq_bot_iff.mpr fun w hw => ?_
    have he : D.reserve w = 0 := hw.1.2
    have hh : D.probe w = 0 := hw.2
    change w = 0
    funext i
    by_cases h : i.val ∈ D.planePart
    · exact congrFun hh ⟨_,h⟩
    exact congrFun he ⟨_,i.property,h⟩
  have hl := dim_map (D.probe (K := K)) L
  rw [hk,finrank_bot,add_zero,show finrank K L = 10 from D.uniform j H] at hl
  rw [← hl,← Set.fintypeCard_eq_ncard]
  apply code_orth
  rintro _ ⟨w,hw,rfl⟩ _ ⟨v,hv,rfl⟩
  refine Eq.trans ?_ (mem_ann.mp hw.1 _ hv)
  let t := D.planePart
  let i : t → s := fun i => ⟨i.val,i.property.1⟩
  rw [dotProduct,dotProduct]
  refine Fintype.sum_of_injective i (fun x y h => Subtype.ext (congrArg (fun z : s => z.val) h))
    _ _ ?_ (fun _ => rfl)
  intro k hk'
  have hn : k.val ∉ D.planePart := fun h => hk' ⟨⟨k.val,h⟩,rfl⟩
  have he : D.reserve w = 0 := hw.2
  rw [show w k = 0 from congrFun he ⟨_,k.property,hn⟩,zero_mul]

theorem marked : ∃ i ∈ D.planePart, i ∈ labels c P s ∧ i ∈ active b (leaves a b P s) := by
  by_contra! h
  have he : leaves a b P s ≤ perp (hull b (labels c P s)) := by
    intro Y hy
    refine mem_perp_hull.mpr fun i hi => ?_
    by_contra hn
    have hu := leaf_mem.mp (leaves_linear hy) ⟨hi.1,hn⟩
    exact h i hu hi ⟨Y,hy,hn⟩
  have := finrank_mono he
  have := dim_perp_hull b (labels c P s)
  have := D.dim
  have := D.label_width
  omega

theorem hits : 1 ≤ finrank K ((crossed H.A H.C).map D.probe) := by
  obtain ⟨i,hi,hj,_⟩ := D.marked
  have hh : i ∈ active (upList j c) (perp (byCols (grow j P))) := by
    rw [← spread_cols,← spread_ann,active_up];exact hj.2
  obtain ⟨w,hw,hiw⟩ := (H.hit_C ⟨i,hj.1⟩).mpr hh
  have ht : w ∈ crossed H.A H.C := by
    simpa only [one_mul] using crossing (show (1 : s → K) ∈ H.A from ⟨_,H.unit⟩) hw
  have hm : Hit ((crossed H.A H.C).map D.probe) ⟨_,hi⟩ := ⟨_,⟨w,ht,rfl⟩,hiw⟩
  have := hm.loss
  omega

theorem ceiling : D.regular.ncard ≤ 7 := by
  let f := extension F₃
  obtain ⟨p,q,H⟩ := view (extend f D.toFrame)
  have := D.sparse f H
  have := D.hits f H
  have := Set.ncard_sdiff_add_ncard_of_subset (show D.planePart ⊆ s from fun _ hi => hi.1)
  have := D.size
  change (s \ D.planePart).ncard ≤ 7
  omega

section

include D

theorem projected_zero (i : s) {d : s → K} (hd : d ∈ H.D) :
    (fun z : s => if Pair H.A i z then 0 else d z) ∈ H.D := by
  obtain ⟨y,hy,hy',he⟩ := (D.rigid j H).2.1.project ⟨_,H.unit⟩ i hd
  convert hy using 1
  funext z
  split
  next h => exact (hy' z h).symm
  next h => exact (he z h).symm

theorem noise (hx : x ∈ grow j P) {d : s → K} (hd : d ∈ H.D) :
    H.adjust x * d ∈ ann (crossed H.A H.C) := by
  rw [D.supported_code j H] at hd
  obtain ⟨Y,hy,rfl⟩ := hd
  have he : Y ∈ missing (upList j b) s (linearPart (upList j a) (grow j P) s) := by
    rw [linear_up];exact hy
  refine (H.vanishing _).mpr fun g hg => ?_
  rw [H.thin_rescale hx he,dotProduct_comm,normal_mem.mp hg _ hx,zero_smul]

theorem isolate (i : s) {w : s → K} (hw : w ∈ ann (crossed H.A H.C))
    (hwo : ∀ i : s, i.val ∈ D.regular → w i = 0) :
    (fun z : s => if Pair H.A i z then 0 else w z) ∈ ann (crossed H.A H.C) := by
  obtain ⟨x,hx,d,hd,r,hr,rfl⟩ := D.supported_decomposition j H hw hwo
  have hs : H.N ≤ ann (crossed H.A H.C) := (H.killed (f := 0) (by simp)).trans inf_le_left
  convert add_mem (hs (H.left (D.projected_zero j H i hd)))
    (D.noise j H hx (D.projected_zero j H i hr)) using 1
  funext z
  by_cases hh : Pair H.A i z <;> simp [hh]

end

section

variable {i : s}

theorem in_regular (hi : i.val ∈ D.regular) :
    b i ∈ perp (leaves a b P s) := by
  rw [D.linear_eq,missing,perp_perp]
  exact mem_hull b hi

theorem lifted_read (hi : i.val ∈ D.regular) {w : s → K}
    (hw : w ∈ ann (crossed H.A H.C)) (g : V K) :
    trace (forward (upList j a) (upList j c) s p g w * up j (b i)) = w i * (p ⬝ᵥ g) := by
  obtain ⟨x,hx,f,hf,he⟩ := H.dual_line
  obtain ⟨z,hz,Y,hy⟩ := D.decomposition j H hx hf he hw
  obtain ⟨Z,hZ,rfl⟩ := (D.supported_code j H).le hz
  have hh : Z ∈ missing (upList j b) s (linearPart (upList j a) (grow j P) s) := by
    rw [linear_up];exact hZ
  have he' : w = words (upList j b) s Y + H.adjust x * words (upList j b) s Z := by
    rw [hy,sub_add_cancel]
  rw [he',map_add,on_words H.computes H.hp,H.thin_rescale hx hh,add_mul,trace_add,
    smul_mul_assoc,trace_smul,smul_mul_assoc,trace_smul,trace_mul_comm Y,trace_mul_comm Z]
  have h0 := mem_perp_hull.mp hZ _ hi
  rw [show trace (up j (b i) * Z) = 0 from h0,smul_zero,add_zero,Pi.add_apply,Pi.mul_apply,
    show words (upList j b) s Z i = 0 from h0,mul_zero,add_zero,smul_eq_mul,mul_comm]
  rfl

theorem exact_at (hi : i.val ∈ D.regular) {w : s → F₃}
    (hw : Marginal a c P s w) (v : V F₃) (hv : v ∈ P) :
    adjacent a c s w (b i) *ᵥ v = w i • v := by
  let f := extension F₃
  obtain ⟨p,q,H⟩ := view (extend f D.toFrame)
  obtain ⟨r,hr⟩ := D.scalar hw (D.in_regular hi)
  have he : up f (adjacent a c s w (b i)) *ᵥ p = f r • p := by
    let T := adjacent a c s w (b i) - r • (1 : M F₃)
    have hh := grow_act f (P := P) (L := ⊥) T (by
      intro x hx
      simp only [T,Submodule.mem_bot,sub_mulVec,smul_mulVec,one_mulVec,hr _ hx,sub_self]) _ H.hp
    have := grow_dim f ⊥
    rw [finrank_bot] at this
    rw [Submodule.finrank_eq_zero.mp this] at hh
    change up f (_ - _) *ᵥ p = 0 at hh
    rw [show up f (adjacent a c s w (b i) - r • 1) =
        up f (adjacent a c s w (b i)) - up f (r • 1) by ext;simp [up],up_smul,
        show up f 1 = 1 by simp,sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at hh
    exact hh
  have hh : f r = f (w i) := by
    obtain ⟨k,hk⟩ := Function.ne_iff.mp H.hp0
    let t : V (AlgebraicClosure F₃) := Pi.single k 1
    have ht : p ⬝ᵥ t ≠ 0 := by simpa [t] using hk
    have hz := D.lifted_read f H hi
      ((H.vanishing (grow f P)).mpr (fun _ hg => (hw.up f).zero H.hp hg)) t
    rw [← mirror,← up_adjacent,he,smul_dotProduct,smul_eq_mul] at hz
    exact mul_right_cancel₀ ht hz
  rw [hr v hv,f.injective hh]

end

/-- A rank-two term in the block with zero exterior label. -/
abbrev spare (D : FiveLeaves a b c P s) := D.regular \ labels c P s

abbrev source (_ : FiveLeaves a b c P s) (i : I) := P.map (a i).mulVecLin
abbrev target (_ : FiveLeaves a b c P s) (i : I) := (c i).mulVecLin.ker

theorem single_sum (i : s) (X : M F₃) :
    adjacent a c s (Pi.single i (1 : F₃)) X = c i * X * a i := by
  rw [adjacent_sum,Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,zero_smul]
  simp

theorem isolate_spare {i : s} (hi : i.val ∈ D.spare) (k : s) (hk : k.val ∈ D.regular)
    (v : V F₃) (hv : v ∈ P) :
    c i *ᵥ b k *ᵥ a i *ᵥ v = ((Pi.single i (1 : F₃) : s → F₃) k) • v := by
  have hc : c i ∈ byCols P := (perp_perp _).le (inactive.mp (fun h => hi.2 ⟨i.property,h⟩))
  have hm : Marginal a c P s (Pi.single i (1 : F₃)) := by
    intro X v hv
    rw [single_sum,← mulVec_mulVec,← mulVec_mulVec]
    exact (cPart_le.mpr hc) ⟨_,rfl⟩
  rw [mulVec_mulVec,mulVec_mulVec,← single_sum]
  exact D.exact_at hk hm _ hv

theorem diagonal_spare (hi : i ∈ D.spare) (v : V F₃) (hv : v ∈ P) :
    c i *ᵥ b i *ᵥ a i *ᵥ v = v := by
  simpa using D.isolate_spare (i := ⟨i,hi.1.1⟩) hi ⟨i,hi.1.1⟩ hi.1 _ hv

theorem other_spare (hi : i ∈ D.spare) (hk : k ∈ D.regular) (hik : k ≠ i)
    {v : V F₃} (hv : v ∈ D.source i) : b k *ᵥ v ∈ D.target i := by
  obtain ⟨x,hx,rfl⟩ := hv
  have he : (⟨k,hk.1⟩ : s) ≠ ⟨i,hi.1.1⟩ := fun h => hik (congrArg Subtype.val h)
  simpa [target,Pi.single_eq_of_ne he] using
    D.isolate_spare (i := ⟨i,hi.1.1⟩) hi ⟨k,hk.1⟩ hk _ hx

theorem coordinate (hi : i ∈ D.spare) (v : V F₃) (hv : v ∈ D.source i) :
    a i *ᵥ c i *ᵥ b i *ᵥ v = v := by
  obtain ⟨x,hx,rfl⟩ := hv
  rw [Matrix.mulVecLin_apply,D.diagonal_spare hi _ hx]

theorem chosen (hi : i ∈ D.spare) (v : V F₃) (hv : v ∈ D.source i)
    (hv0 : v ≠ 0) : b i *ᵥ v ∉ D.target i := by
  intro hh
  have he := D.coordinate hi _ hv
  rw [show c i *ᵥ b i *ᵥ v = 0 from hh,mulVec_zero] at he
  exact hv0 he.symm

theorem source_dim (hi : i ∈ D.regular) : finrank F₃ (D.source i) = 2 := by
  have hh : finrank F₃ (D.source i) ≤ 2 :=
    (Submodule.finrank_map_le _ _).trans D.plane.le
  by_contra hn
  obtain ⟨L,hL,h⟩ := no_pair (D.source i) (show finrank F₃ (D.source i) ≤ 1 from by omega) a (t := {i}) (P := P)
    (by rintro _ rfl v hv;exact ⟨v,hv,rfl⟩)
  exact hi.2 ⟨hi.1,L,hL,h _ rfl⟩

theorem target_small (hi : i ∈ D.spare) : finrank F₃ (D.target i) ≤ 1 := by
  have hp : P ≤ (c i).mulVecLin.range := by
    intro x hx
    exact ⟨_,D.diagonal_spare hi _ hx⟩
  have hh := finrank_mono hp
  have he := (c i).mulVecLin.finrank_range_add_finrank_ker
  rw [D.plane] at hh
  rw [dimV] at he
  have he' : finrank F₃ (c i).mulVecLin.range + finrank F₃ (D.target i) = 3 := he
  have hr := Nat.add_le_add_right hh (finrank F₃ (D.target i))
  exact Nat.le_of_add_le_add_left (hr.trans he'.le)

theorem join_source (hi : i ∈ D.spare) (hk : k ∈ D.spare) (hik : i ≠ k) :
    D.source i ⊔ D.source k = ⊤ := by
  have hh := finrank_mono (show D.source i ≤ D.source i ⊔ D.source k from le_sup_left)
  have he : finrank F₃ (D.source i ⊔ D.source k : Lines F₃) ≤ 3 := by
    have := finrank_le (D.source i ⊔ D.source k)
    rwa [dimV] at this
  by_contra h
  have : finrank F₃ (D.source i ⊔ D.source k : Lines F₃) ≠ 3 := fun hn =>
    h (Submodule.eq_top_of_finrank_eq (by rwa [dimV]))
  rw [D.source_dim hi.1] at hh
  have hf : D.source i ⊔ D.source k = D.source i :=
    (Submodule.eq_of_le_of_finrank_le le_sup_left (show finrank F₃ (D.source i ⊔ D.source k : Lines F₃) ≤ finrank F₃ (D.source i) from by rw [D.source_dim hi.1];omega)).symm
  have ht : D.source k ≤ D.source i := (sup_eq_left.mp hf)
  have hm : (D.source k).map (b k).mulVecLin ≤ D.target i := by
    rintro _ ⟨v,hv,rfl⟩
    exact D.other_spare hi hk.1 hik.symm (ht hv)
  have hz : D.source k ⊓ (b k).mulVecLin.ker = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    have hh := D.coordinate hk _ hv.1
    rw [show b k *ᵥ v = 0 from hv.2,mulVec_zero,mulVec_zero] at hh
    exact hh.symm
  have hd := dim_map (b k).mulVecLin (D.source k)
  rw [D.source_dim hk.1,hz,finrank_bot] at hd
  have := finrank_mono hm
  have := D.target_small hi
  omega

section

variable {m : I} {x y : V F₃}

theorem corner (hi : i ∈ D.spare) (hk : k ∈ D.spare) (hik : i ≠ k) :
    ∃ x ∈ D.source i, x ∈ D.source k ∧ x ≠ 0 := by
  have he := finrank_sup_add_finrank_inf_eq (D.source i) (D.source k)
  rw [D.join_source hi hk hik,finrank_top,dimV,D.source_dim hi.1,D.source_dim hk.1] at he
  obtain ⟨x,hx,hx0⟩ := nonzero_of_dim (A := D.source i ⊓ D.source k)
    (Nat.lt_of_add_lt_add_left ((Nat.lt_succ_self 3).trans_eq he.symm))
  exact ⟨x,hx.1,hx.2,hx0⟩

theorem corner_zero (hi : i ∈ D.spare) (hk : k ∈ D.spare)
    (hm : m ∈ D.regular) (hik : i ≠ k) (hmi : m ≠ i) (hmk : m ≠ k)
    (hx : x ∈ D.source i) (hy : x ∈ D.source k) : b m *ᵥ x = 0 := by
  by_contra hn
  have h₁ := D.other_spare hi hm hmi hx
  have h₂ := D.other_spare hk hm hmk hy
  have h₃ := D.other_spare hk hi.1 hik hy
  have ht : D.target k = F₃ ∙ (b m *ᵥ x) :=
    (Submodule.eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr h₂)
      ((D.target_small hk).trans (finrank_span_singleton hn).ge)).symm
  have hx0 : x ≠ 0 := fun h => hn (by rw [h,mulVec_zero])
  apply D.chosen hi _ hx hx0
  rw [ht] at h₃
  exact ((span_singleton_le_iff_mem _ _).mpr h₁) h₃

theorem corner_basis (hi : i ∈ D.spare) (hk : k ∈ D.spare) (hl : l ∈ D.spare)
    (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l)
    (hm : m ∈ D.regular) (hmi : m ≠ i) (hmk : m ≠ k) (hml : m ≠ l) :
    ∀ x ∈ D.source i, b m *ᵥ x = 0 := by
  obtain ⟨x,hx,hx',hx0⟩ := D.corner hi hk hik
  obtain ⟨y,hy,hy',hy0⟩ := D.corner hi hl hil
  have ha : Apart F₃ x y := by
    refine ⟨hx0,fun h => ?_⟩
    have hz := D.corner_zero hi hk hl.1 hik hil.symm hkl.symm hx hx'
    have hz' : b l *ᵥ y = 0 := by
      obtain ⟨r,rfl⟩ := mem_span_singleton.mp h
      rw [mulVec_smul,hz,smul_zero]
    exact D.chosen hl _ hy' hy0 (by rw [hz'];exact zero_mem _)
  intro z hz
  obtain ⟨r,t,rfl⟩ := ha.expand (D.source_dim hi.1) hx hy hz
  rw [mulVec_add,mulVec_smul,mulVec_smul,D.corner_zero hi hk hm hik hmi hmk hx hx',
    D.corner_zero hi hl hm hil hmi hml hy hy',smul_zero,smul_zero,add_zero]

theorem spare_count : D.spare.ncard ≤ 2 := by
  by_contra! h
  obtain ⟨i,k,l,hi,hk,hl,hik,hil,hkl⟩ := (Set.two_lt_ncard_iff (Set.toFinite _)).mp h
  let t : Set I := {i,k,l}
  have hw : width b D.regular ≤ width b t := by
    apply finrank_mono
    apply hull_le.mpr
    intro m hm
    by_cases hmt : m ∈ t
    · exact mem_hull b hmt
    simp [t] at hmt
    suffices h : b m = 0 by rw [h];exact zero_mem _
    apply Matrix.ext_of_mulVec_single
    intro e
    obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp
      (show Pi.single e 1 ∈ D.source i ⊔ D.source k from by
        rw [D.join_source hi hk hik];exact mem_top)
    rw [zero_mulVec,← he,mulVec_add,D.corner_basis hi hk hl hik hil hkl hm
      hmt.1 hmt.2.1 hmt.2.2 _ hx,D.corner_basis hk hi hl hik.symm hkl hil hm
      hmt.2.1 hmt.1 hmt.2.2 _ hy,add_zero]
  have ht := (width_le b t).trans (Set.ncard_insert_le i {k,l})
  rw [Set.ncard_pair hkl] at ht
  rw [D.regular_width] at hw
  omega

end

section

variable {f v : V F₃}

theorem source_positive (hi : i ∈ s) : 0 < finrank F₃ (D.source i) := by
  by_contra! h
  have he := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  obtain ⟨p,hp,x,hx,hpx⟩ := some_pair D.plane.ge
  have hz (y : V F₃) (hy : y ∈ P) : a i *ᵥ y = 0 := by
    have hh : a i *ᵥ y ∈ D.source i := ⟨_,hy,rfl⟩
    rwa [he,Submodule.mem_bot] at hh
  exact visible_at_pair D.plane hp hx hpx (D.active_eq.ge hi) (fun _ => hz _ hx) (hz _ hp)

theorem one_source (hi : i ∈ D.planePart) : finrank F₃ (D.source i) = 1 := by
  obtain ⟨h,L,hl,he⟩ := hi
  refine le_antisymm ?_ (D.source_positive h)
  apply (finrank_mono (show D.source i ≤ L from ?_)).trans hl.le
  rintro _ ⟨v,hv,rfl⟩
  exact he v hv

def lead (D : FiveLeaves a b c P s) (i : I) :=
  if hi : i ∈ s then (nonzero_of_dim (D.source_positive hi)).choose else 0

theorem point (hi : i ∈ s) : D.lead i ∈ D.source i ∧ D.lead i ≠ 0 := by
  rw [lead,dite_eq_left hi]
  exact (nonzero_of_dim (D.source_positive hi)).choose_spec

theorem generated (hi : i ∈ D.planePart) : D.source i = F₃ ∙ D.lead i :=
  (Submodule.eq_of_le_of_finrank_le
    ((span_singleton_le_iff_mem _ _).mpr (D.point hi.1).1)
    ((D.one_source hi).le.trans (finrank_span_singleton (D.point hi.1).2).ge)).symm

theorem read_lead (hi : i ∈ D.planePart) (hv : v ∈ P) :
    ∃ r : F₃, r • D.lead i = a i *ᵥ v := by
  apply mem_span_singleton.mp
  rw [← D.generated hi]
  exact ⟨_,hv,rfl⟩

abbrev flag (_ : FiveLeaves a b c P s) (f : V F₃) (i : I) := f ᵥ* c i
def joint (D : FiveLeaves a b c P s) (f : V F₃) (i : I) := dy (D.lead i) (D.flag f i)

theorem flag_zero (hf : normal P = F₃ ∙ f) :
    D.flag f i = 0 ↔ c i ∈ byCols P := by
  rw [mem_cols]
  have he (v : V F₃) : v ∈ P ↔ f ⬝ᵥ v = 0 := by
    rw [← normal_normal P,hf,normal_mem,dotProduct_comm f]
    refine ⟨fun h => h _ (mem_span_singleton_self f),fun h x hx => ?_⟩
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp hx
    rw [dotProduct_smul,h,smul_zero]
  simp only [he]
  exact funext_iff

theorem flag_live (hf : normal P = F₃ ∙ f) (hi : i ∈ s) :
    D.flag f i ≠ 0 ↔ i ∈ labels c P s := by
  rw [ne_eq,D.flag_zero hf,labels,Set.mem_inter_iff,and_iff_right hi,← not_iff_not,
    not_not,inactive,perp_perp]

theorem lead_ne (hi : i ∈ s) : upVec j (D.lead i) ≠ 0 := by
  intro h
  apply (D.point hi).2
  exact funext fun l => (map_eq_zero_iff j j.injective).mp (congrFun h l)

include H in
theorem lifted (i : D.planePart) :
    up j (a i) *ᵥ p ∈ grow j (D.source i) := by
  apply grow_act j _ _ p H.hp
  exact fun v hv => ⟨_,hv,rfl⟩

include H in
theorem position (i : D.planePart) : ∃ d : K, d ≠ 0 ∧
    d • upVec j (D.lead i) = up j (a i) *ᵥ p := by
  obtain ⟨d,hd⟩ := direction_multiple ((grow_dim j _).trans (D.one_source i.property))
    ((grow_le j).mp le_rfl _ (D.point i.property.1).1)
    (D.lead_ne j i.property.1) (D.lifted j H i)
  refine ⟨d,fun hh => H.nonzero ⟨_,i.property.1⟩ ?_,hd⟩
  change up j (a i) *ᵥ p = 0
  rw [← hd,hh,zero_smul]

theorem flag_up (i : I) (f : V F₃) :
    dy (upVec j (D.lead i)) (upVec j f) * up j (c i) = up j (D.joint f i) := by
  rw [← up_dy,← up_mul,dy,vecMulVec_mul]
  rfl

end

section

variable {f : V F₃}

abbrev Normalized (d : D.planePart → K) :=
  ∀ i, d i • upVec j (D.lead i) = up j (a i) *ᵥ p

theorem role {d : D.planePart → K} (hd : D.Normalized (p := p) j d)
    (w : s → K) (hw : D.reserve w = 0) (f : V F₃) :
    synth (upList j (D.joint f)) D.planePart (d * D.probe w) =
      forward (upList j a) (upList j c) s p (upVec j f) w := by
  rw [synth,Fintype.linearCombination_apply,forward_sum]
  let i : D.planePart → s := fun i => ⟨i.val,i.property.1⟩
  apply Fintype.sum_of_injective i (fun x y h => Subtype.ext (congrArg (fun z : s => z.val) h))
  · intro k hk
    have ht : k.val ∉ D.planePart := fun h => hk ⟨⟨k.val,h⟩,rfl⟩
    rw [show w k = 0 from congrFun hw ⟨_,k.property,ht⟩,zero_smul]
  intro k
  change (d k * w (i k)) • up j (D.joint f k) =
    w (i k) • (up j (a k) * dy p (upVec j f) * up j (c k))
  rw [dy,mul_vecMulVec,← hd,smul_vecMulVec,smul_mul_assoc,
    ← show up j (D.joint f k) = _ from (D.flag_up j k f).symm,mul_comm,mul_smul]

theorem in_normal (hf : f ∈ normal P) : upVec j f ∈ normal (grow j P) := by
  rw [normal_mem]
  change grow j P ≤ (dotProductBilin K K (upVec j f)).ker
  refine (grow_le j).mpr fun x hx => ?_
  change upVec j f ⬝ᵥ upVec j x = 0
  simpa [dotProduct,upVec,map_sum] using congrArg j (normal_mem.mp hf _ hx)

theorem joint_width {f : V F₃} (hf : f ∈ normal P) :
    width (D.joint f) D.planePart + D.regular.ncard ≤ 8 := by
  let j := extension F₃
  obtain ⟨p,q,H⟩ := view (extend j D.toFrame)
  choose d hd hd' using D.position j H
  let K := AlgebraicClosure F₃
  let L : Space K s := ann (crossed H.A H.C) ⊓ D.reserve.ker
  let R := (scale d).comp D.probe
  have he : L.map R ≤ (synth (upList j (D.joint f)) D.planePart).ker := by
    rintro _ ⟨w,hw,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [show R w = d * D.probe w from rfl,D.role j hd' _ hw.2]
    exact (H.vanishing _).mp hw.1 _ (by
      exact in_normal j hf)
  have hk : L ⊓ R.ker = ⊥ := by
    refine eq_bot_iff.mpr fun w hw => ?_
    have ht : D.reserve w = 0 := hw.1.2
    have hp : D.probe w = 0 := scale_inj hd (by rw [map_zero];exact hw.2)
    change w = 0
    funext i
    by_cases h : i.val ∈ D.planePart
    · exact congrFun hp ⟨_,h⟩
    exact congrFun ht ⟨_,i.property,h⟩
  have hl := dim_map R L
  rw [hk,finrank_bot,add_zero,show finrank K L = 10 from D.uniform j H] at hl
  have hr := finrank_mono he
  rw [hl] at hr
  have hh := synth_dim (upList j (D.joint f)) D.planePart
  rw [up_width] at hh
  have := Set.ncard_sdiff_add_ncard_of_subset (show D.planePart ⊆ s from fun _ hi => hi.1)
  have := D.size
  change width _ _ + (s \ D.planePart).ncard ≤ _
  omega

include D in
theorem full_normal (hf : normal P = F₃ ∙ f) :
    normal (grow j P) = K ∙ upVec j f := by
  have hf0 : upVec j f ≠ 0 := by
    intro he
    have hh : f = 0 := funext fun l => (map_eq_zero_iff j j.injective).mp (congrFun he l)
    have h := normal_line D.plane
    rw [hf,hh] at h
    have h0 : F₃ ∙ (0 : V F₃) = ⊥ := by simp
    rw [h0,finrank_bot] at h; contradiction
  refine (Submodule.eq_of_le_of_finrank_le
    ((span_singleton_le_iff_mem _ _).mpr (in_normal j (hf.ge (mem_span_singleton_self f)))) ?_).symm
  rw [normal_line ((grow_dim j _).trans D.plane),finrank_span_singleton hf0]

theorem test_joint (hf : normal P = F₃ ∙ f)
    {d : D.planePart → K} (hd : D.Normalized (p := p) j d)
    {w : s → K} (hw : D.reserve w = 0) :
    w ∈ ann (crossed H.A H.C) ↔
      synth (upList j (D.joint f)) D.planePart (d * D.probe w) = 0 := by
  rw [H.vanishing (grow j P),D.role j hd _ hw,D.full_normal j hf]
  refine ⟨fun h => h _ (mem_span_singleton_self _),fun h g hg => ?_⟩
  obtain ⟨e,rfl⟩ := mem_span_singleton.mp hg
  rw [forward_sum] at h ⊢
  simp only [dy,vecMulVec_smul,mul_smul_comm,smul_mul_assoc]
  simp_rw [smul_comm (w _) e]
  rw [← smul_sum,h,smul_zero]

theorem lift_sum (f : V F₃) (w : D.planePart → F₃) :
    synth (upList j (D.joint f)) D.planePart (j ∘ w) =
      up j (synth (D.joint f) D.planePart w) := by
  rw [synth,Fintype.linearCombination_apply,synth,Fintype.linearCombination_apply]
  ext i k
  simp [upList,up,onSet,Matrix.sum_apply]

theorem lift_test (hf : normal P = F₃ ∙ f)
    {w : D.planePart → F₃} (hw : synth (D.joint f) D.planePart w = 0) :
    ∃ (d : D.planePart → K) (z : s → K), D.Normalized (p := p) j d ∧
      D.reserve z = 0 ∧ d * D.probe z = j ∘ w ∧ z ∈ ann (crossed H.A H.C) := by
  choose d hd hd' using D.position j H
  let z : s → K := fun i => if hi : i.val ∈ D.planePart then
    j (w ⟨_,hi⟩) / d ⟨_,hi⟩ else 0
  have hz : D.reserve z = 0 := funext fun i => dite_eq_right i.property.2
  have hdz : d * D.probe z = j ∘ w := by
    funext i
    change d i * z ⟨_,i.property.1⟩ = j (w i)
    simp only [z,dite_eq_left i.property]
    field_simp [hd i]
  refine ⟨d,z,hd',hz,hdz,(D.test_joint j H hf hd' hz).mpr ?_⟩
  rw [hdz,D.lift_sum,hw]
  simp

end

theorem matched (i k : D.planePart) :
    ¬ Pair H.A ⟨_,i.property.1⟩ ⟨_,k.property.1⟩ ↔ D.source i = D.source k := by
  let L := grow j (D.source i)
  have hl : finrank K L = 1 := (grow_dim j _).trans (D.one_source i.property)
  refine ⟨fun h => ?_,fun h => H.one L hl _ _ (D.lifted j H i)
    (by change up j (a k) *ᵥ p ∈ grow j (D.source i);rw [h];exact D.lifted j H k)⟩
  have hi : upList j a i *ᵥ p ∈ L := D.lifted j H i
  have hh : up j (a k) *ᵥ p ∈ L :=
    ((span_singleton_le_iff_mem _ _).mpr (hi)) (H.ordered ⟨_,i.property.1⟩ ⟨_,k.property.1⟩ h)
  have he : grow j (D.source k) = L := by
    have hk : up j (a k) *ᵥ p ≠ 0 := H.nonzero ⟨_,k.property.1⟩
    have ht : L ≤ grow j (D.source k) := by
      intro v hv
      obtain ⟨r,rfl⟩ := direction_multiple hl hh hk hv
      exact smul_mem _ _ (D.lifted j H k)
    exact (Submodule.eq_of_le_of_finrank_le ht
      ((grow_dim j _).le.trans ((D.one_source k.property).le.trans hl.ge))).symm
  have hL : finrank F₃ (pull j L) ≤ 1 := (pull_dim _ _).trans hl.le
  have hg (U : Lines F₃) (hU : finrank F₃ U = 1) (hg : grow j U = L) : U = pull j L :=
    Submodule.eq_of_le_of_finrank_le (fun _ hx => (grow_le j).mp hg.le _ hx) (hL.trans hU.ge)
  exact (hg _ (D.one_source i.property) rfl).trans (hg _ (D.one_source k.property) he).symm

section

variable {f : V F₃}

theorem separate (hf : normal P = F₃ ∙ f)
    {w : D.planePart → F₃} (hw : synth (D.joint f) D.planePart w = 0)
    (i : D.planePart) : synth (D.joint f) D.planePart
      (fun k => if D.source i = D.source k then w k else 0) = 0 := by
  let j := extension F₃
  obtain ⟨p,q,H⟩ := view (extend j D.toFrame)
  obtain ⟨d,z,hd,hz,he,hz'⟩ := D.lift_test j H hf hw
  let i' : s := ⟨i.val,i.property.1⟩
  let z' := fun k : s => if Pair H.A i' k then 0 else z k
  have hr (k : s) (hk : k.val ∈ D.regular) : z k = 0 := congrFun hz ⟨_,hk⟩
  have hz0 : D.reserve z' = 0 := by
    funext k
    change z' ⟨_,k.property.1⟩ = 0
    simp [z',hr ⟨_,k.property.1⟩ k.property]
  have hw' : d * D.probe z' =
      j ∘ (fun k : D.planePart => if D.source i = D.source k then w k else 0) := by
    funext k
    change d k * z' ⟨_,k.property.1⟩ = _
    rw [Function.comp_apply]
    by_cases h : Pair H.A i' ⟨_,k.property.1⟩
    · have h' : D.source i ≠ D.source k := fun he => (D.matched j H i k).mpr he h
      simp [z',h,h']
    rw [ite_eq_left ((D.matched j H i k).mp h)]
    simp only [z',ite_eq_right h]
    exact congrFun he k
  have hh := (D.test_joint j H hf hd hz0).mp (D.isolate j H i' hz' hr)
  rw [hw',D.lift_sum] at hh
  ext k l
  exact (map_eq_zero_iff j j.injective).mp (congrArg (fun X => X k l) hh)

end

abbrev response (D : FiveLeaves a b c P s) (X : M F₃) (i : I) := c i *ᵥ X *ᵥ D.lead i

variable {f : V F₃}

theorem mirror_lift {d : D.planePart → K} (hd : D.Normalized (p := p) j d)
    {w : D.planePart → F₃} {z : s → K} (hz : D.reserve z = 0)
    (he : d * D.probe z = j ∘ w) (X : M F₃) :
    adjacent (upList j a) (upList j c) s z (up j X) *ᵥ p =
      upVec j (∑ i : D.planePart, w i • D.response X i) := by
  rw [adjacent_sum,sum_mulVec]
  have hu : upVec j (∑ i : D.planePart, w i • D.response X i) =
      ∑ i : D.planePart, j (w i) • upVec j (D.response X i) := by
    funext k
    simp [upVec]
  rw [hu]
  symm
  let i : D.planePart → s := fun i => ⟨i.val,i.property.1⟩
  apply Fintype.sum_of_injective i (fun x y h => Subtype.ext (congrArg (fun z : s => z.val) h))
  · intro k hk
    have ht : k.val ∉ D.planePart := fun h => hk ⟨⟨k.val,h⟩,rfl⟩
    rw [show z k = 0 from congrFun hz ⟨_,k.property,ht⟩,zero_smul,zero_mulVec]
  intro k
  change j (w k) • upVec j (c k *ᵥ X *ᵥ D.lead k) =
    (z (i k) • (up j (c k)* up j X * up j (a k))) *ᵥ p
  rw [smul_mulVec,← mulVec_mulVec,← mulVec_mulVec,up_act,up_act,← hd,mulVec_smul,mulVec_smul,
    ← mul_smul,mul_comm (z _),show d k * z (i k) = j (w k) from congrFun he k]

theorem balanced (hf : normal P = F₃ ∙ f)
    {w : D.planePart → F₃} (hw : synth (D.joint f) D.planePart w = 0)
    (hi : i ∈ D.regular) :
    (∑ k : D.planePart, w k • D.response (b i) k) = 0 := by
  let j := extension F₃
  obtain ⟨p,q,H⟩ := view (extend j D.toFrame)
  obtain ⟨d,z,hd,hz,he,hz'⟩ := D.lift_test j H hf hw
  have hh : upVec j (∑ k : D.planePart, w k • D.response (b i) k) = 0 := by
    rw [← D.mirror_lift j hd hz he,dotProduct_eq_zero_iff.symm]
    intro g
    rw [mirror,D.lifted_read j H (i := ⟨_,hi.1⟩) hi hz',
      show z ⟨_,hi.1⟩ = 0 from congrFun hz ⟨_,hi⟩,zero_mul]
  exact funext fun l => (map_eq_zero_iff j j.injective).mp (congrFun hh l)

end FiveLeaves

end

theorem factor_all {E F G : Type} [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
    [Module K E] [Module K F] [Module K G] (u : E →ₗ[K] F) (v : E →ₗ[K] G)
    (h : u.ker ≤ v.ker) : ∃ t : F →ₗ[K] G, ∀ e, t (u e) = v e := by
  let m := (u.ker.liftQ v h).comp u.quotKerEquivRange.symm.toLinearMap
  obtain ⟨t,ht⟩ := m.exists_extend
  refine ⟨t,fun e => ?_⟩
  have hh := DFunLike.congr_fun ht (u.quotKerEquivRange (Submodule.Quotient.mk e))
  simpa [m,LinearMap.quotKerEquivRange_apply_mk] using hh

theorem factor_part {E F G : Type} [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
    [Module K E] [Module K F] [Module K G] (u : E →ₗ[K] F) (v : E →ₗ[K] G)
    (L : Submodule K E) (h : L ⊓ u.ker ≤ v.ker) :
    ∃ t : F →ₗ[K] G, ∀ e ∈ L, t (u e) = v e := by
  obtain ⟨t,ht⟩ := factor_all (u.comp L.subtype) (v.comp L.subtype)
    (fun e he => h (show e.val ∈ L ⊓ u.ker from ⟨e.property,he⟩))
  exact ⟨t,fun e he => ht ⟨e,he⟩⟩

theorem factor_hull {G : Type} [AddCommGroup G] [Module K G] (u : I → M K) (v : I → G)
    (t : Set I) (h : ∀ w : t → K, synth u t w = 0 → ∑ i : t, w i • v i = 0) :
    ∃ F : M K →ₗ[K] G, ∀ i ∈ t, F (u i) = v i := by
  let L := Fintype.linearCombination K (fun i : t => v i)
  obtain ⟨F,hF⟩ := factor_all (synth u t) L (fun w hw => h w hw)
  refine ⟨F,fun i hi => ?_⟩
  simpa [synth,onSet,L,Fintype.linearCombination_apply,Pi.single_apply,ite_smul] using
    hF (Pi.single ⟨i,hi⟩ 1)

section

open High

namespace FiveLeaves

variable {a b c : I → M F₃} {P : Lines F₃} {X Y Z : M F₃}
    (j : F₃ →+* K) (H : View (upList j a) (upList j b) (upList j c) (grow j P) s p q)
    (D : FiveLeaves a b c P s)
variable {f v : V F₃}

abbrev transit (D : FiveLeaves a b c P s) (f : V F₃) (i : I) (v : V F₃) :=
  dy (a i *ᵥ v) (D.flag f i)

def Aligned (D : FiveLeaves a b c P s) (f : V F₃) (X : M F₃) (F : M F₃ →ₗ[F₃] V F₃) :=
  ∀ i ∈ D.planePart, F (D.joint f i) = D.response X i

theorem interpolate (hf : normal P = F₃ ∙ f) (hX : X ∈ hull b D.regular) :
    ∃ F, D.Aligned f X F := by
  induction hX using span_induction with
  | mem i hi =>
    obtain ⟨i,hi,rfl⟩ := hi
    exact factor_hull _ _ _ (fun _ hw => D.balanced hf hw hi)
  | zero =>
    exact ⟨0,fun _ _ => by simp [response]⟩
  | add X Y h h' hx hy =>
    obtain ⟨F,hF⟩ := hx
    obtain ⟨G,hG⟩ := hy
    refine ⟨F+G,fun i hi => ?_⟩
    rw [LinearMap.add_apply,hF _ hi,hG _ hi]
    simp [response,add_mulVec,mulVec_add]
  | smul r X h hx =>
    obtain ⟨F,hF⟩ := hx
    refine ⟨r • F,fun i hi => ?_⟩
    rw [LinearMap.smul_apply,hF _ hi]
    simp [response,smul_mulVec,mulVec_smul]

section

variable {D} {F : M F₃ →ₗ[F₃] V F₃}

theorem Aligned.pass (hF : D.Aligned f X F) (hi : i ∈ D.planePart) (hv : v ∈ P) :
    F (D.transit f i v) = c i *ᵥ X *ᵥ a i *ᵥ v := by
  obtain ⟨r,hr⟩ := D.read_lead hi hv
  rw [transit,← hr,dy,smul_vecMulVec,map_smul,show F (vecMulVec (D.lead i) (D.flag f i)) = _ from hF _ hi,response,mulVec_smul,mulVec_smul]

end

theorem sum_label (hf : normal P = F₃ ∙ f) (hv : v ∈ P) (Y : M F₃) :
    (∑ i ∈ s.toFinset, trace (b i*Y) • D.transit f i v) = 0 := by
  rw [sum_subtype (p := (· ∈ s)) _ (fun i => Set.mem_toFinset)
    (fun i => trace (b i*Y) • D.transit f i v)]
  have he := on_words D.computes hv Y f
  rw [dotProduct_comm,normal_mem.mp (hf.ge (mem_span_singleton_self f)) _ hv,
    zero_smul,forward_sum] at he
  simp only [dy,mul_vecMulVec,vecMulVec_mul] at he
  exact he

include D in
theorem sum_value (hv : v ∈ P) (X Y : M F₃) :
    (∑ i ∈ s.toFinset, trace (b i*Y) • (c i *ᵥ X *ᵥ a i *ᵥ v)) = trace (X*Y) • v := by
  rw [sum_subtype (p := (· ∈ s)) _ (fun i => Set.mem_toFinset)
    (fun i => trace (b i*Y) • (c i *ᵥ X *ᵥ a i *ᵥ v))]
  rw [← sub_eq_zero,← dotProduct_eq_zero_iff]
  intro g
  have he := mirror (a := a) (c := c) (w := words b s Y) (X := X) v g
  rw [on_words D.computes hv,smul_mul_assoc,trace_smul,trace_mul_comm Y,
    smul_eq_mul,mul_comm,adjacent_sum,sum_mulVec] at he
  simp only [smul_mulVec,← mulVec_mulVec] at he
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,sub_eq_zero]
  exact he

theorem aligned_sum (hf : normal P = F₃ ∙ f) (hv : v ∈ P) {F : M F₃ →ₗ[F₃] V F₃}
    (hF : D.Aligned f X F) (Y : M F₃) :
    (∑ i ∈ D.regular.toFinset, trace (b i*Y) •
      (c i *ᵥ X *ᵥ a i *ᵥ v - F (D.transit f i v))) = trace (X*Y) • v := by
  have ht : D.regular.toFinset ⊆ s.toFinset :=
    fun _ hi => Set.mem_toFinset.mpr (Set.mem_toFinset.mp hi).1
  rw [sum_subset ht]
  · rw [← D.sum_value hv X Y]
    simp only [smul_sub,sum_sub_distrib,← map_smul F,← map_sum F,D.sum_label hf hv Y,map_zero,sub_zero]
  intro i hi he
  have hh : i ∈ D.planePart := by_contra fun hn =>
    he (Set.mem_toFinset.mpr ⟨Set.mem_toFinset.mp hi,hn⟩)
  rw [hF.pass hh hv,sub_self,smul_zero]

end FiveLeaves

end

section

variable {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {f x y z v : V F₃} (H : Frame a b c P s)
include H

theorem trim_one (ht : s ∩ seen c Z = t)
    (hi : i ∈ t) (hik : i ≠ k)
    (hb : b i ∈ F₃ ∙ (b k)) : ∃ a' c', Frame a' b c' P s ∧ s ∩ seen c' Z = t \ {k} := by
  have he : LeastSupport a (byCols P) := by
    intro a' b' c' h'
    rw [H.active_eq,H.size]
    exact h'.block_support H.length H.plane (.refl _)
  have hi' := ht.ge hi
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hb
  have hd0 : d ≠ 0 := by
    intro h
    apply he.nonzero H.formula (H.active_eq.ge hi'.1)
    rw [← hd,h,zero_smul]
  let r := -trace (c k*Z) / d / trace (c i*Z)
  let a' := fun m => if m = i then a i - r • a k else a m
  let c' := fun m => if m = k then c k + (r*d) • c i else c m
  have h' : Formula a' b c' := H.formula.pair_move hik hd.symm r
  have hs : active a' (byCols P) ⊆ s := by
    rintro m ⟨Q,hQ,hq⟩
    by_cases hm : m = i
    · exact hm ▸ hi'.1
    exact H.active_eq.le ⟨_,hQ,by simpa [a',hm,seen] using hq⟩
  have ha' := Set.eq_of_subset_of_ncard_le hs
    (by rw [H.size];exact h'.block_support H.length H.plane (.refl _))
  refine ⟨a',c',⟨h',H.length,H.plane,ha',H.size⟩,?_⟩
  rw [← ht]
  ext m
  by_cases hm : m = k
  · subst m
    have hu : trace (c' k*Z) = 0 := by
      have hh : trace (c i*Z) ≠ 0 := hi'.2
      simp only [c',ite_true,Matrix.add_mul,smul_mul_assoc,trace_add,trace_smul,smul_eq_mul,r]
      field_simp
      ring
    simp [seen,hu]
  simp [seen,c',hm]

theorem no_pair_width (hz : Z ∈ perp (byCols P)) (ht : s ∩ seen c Z = t)
    (ht' : t.Nonempty) {u v : Set I} (hu : width b u ≤ 1) (hv : width b v ≤ 1)
    (hsub : t ⊆ u ∪ v) : False := by
  induction t using WellFounded.induction (measure (fun t : Set I => t.ncard)).wf generalizing a c with
  | h t ih =>
    have hh (r : Set I) (hr : width b r ≤ 1) : (t ∩ r).ncard ≤ 1 := by
      by_contra! h
      obtain ⟨i,k,hi,hk,hik⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp h
      have he : LeastSupport a (byCols P) := by
        intro a' b' c' h'
        rw [H.active_eq,H.size]
        exact h'.block_support H.length H.plane (.refl _)
      have hl := Twin.line_of_mem hr (mem_hull b hk.2)
        (he.nonzero H.formula (H.active_eq.ge (ht.ge hk.1).1)) (mem_hull b hi.2)
      obtain ⟨a',c',H',h'⟩ := trim_one H ht hi.1 hik hl
      exact ih (t \ {k}) (show (t \ {k}).ncard < t.ncard by have := delete_size hk.1;omega)
        H' h' ⟨_,hi.1,hik⟩ (Set.sdiff_subset.trans hsub)
    have := H.label_min H.eight hz ht ht'
    have hsub' : t ⊆ (t ∩ u) ∪ (t ∩ v) := by grind
    have := (Set.ncard_mono hsub').trans (Set.ncard_union_le _ _)
    have := hh u hu
    have := hh v hv
    omega

end

omit [Fintype I] in
theorem read_defect (a : I → M K) (S : Family K) (s : Set I) :
    readWidth a S s + finrank K (hull a s ⊓ perp S : Family K) = width a s := by
  have he : perp (hull a s ⊔ perp S) = S ⊓ perp (hull a s) := by
    refine le_antisymm (le_inf ?_ (perp_anti le_sup_left))
      (le_perp.mpr (sup_le (le_perp.mp inf_le_right) (perp_anti inf_le_left)))
    simpa using perp_anti (show perp S ≤ hull a s ⊔ perp S from le_sup_right)
  have hh := perp_dim (hull a s ⊔ perp S)
  rw [he] at hh
  have := finrank_sup_add_finrank_inf_eq (hull a s) (perp S)
  have := perp_dim S
  have := read_sum a S s
  unfold width
  omega

omit [Fintype I] in
theorem read_disjoint (hd : Disjoint L Q) (ht : t ⊆ Side.face a P s L) :
    readWidth a (byCols P) t ≤ readWidth a (rectangle P (normal Q)) t := by
  have he : hull a t ⊓ perp (rectangle P (normal Q)) ≤ hull a t ⊓ perp (byCols P) := by
    intro X hx
    refine ⟨hx.1,vanishes.mp (shadow.mpr fun v hv => ?_)⟩
    refine Submodule.disjoint_def.mp hd _
      (image_shadow ⟨X,hx.1,rfl⟩ hv (fun i hi => (ht hi).2 _ hv)) ?_
    rw [← normal_normal Q,normal_mem]
    intro x h'
    have hh := mem_perp.mp hx.2 (dy v x) ⟨dy_cols hv x,dy_rows h' v⟩
    rwa [dy,mul_vecMulVec,trace_vecMulVec] at hh
  have := finrank_mono he
  have := read_defect a (byCols P) t
  have := read_defect a (rectangle P (normal Q)) t
  omega

section

variable {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {f x y z v : V F₃} (H : Frame a b c P s)
include H

theorem intact_line (hL : finrank F₃ L = 1) (ht : t ⊆ Side.face a P s L) :
    width c (s \ t) = 8 := by
  have hm := width_mono c (Set.sdiff_subset : s \ t ⊆ s)
  have := H.short
  by_contra h
  obtain ⟨Z,hz,hn⟩ := outside (A := perp (hull c (s \ t))) (B := perp (hull c s))
    (by have := dim_perp_hull c (s \ t);rw [H.inner.1];omega)
  rw [mem_perp_hull] at hn
  push Not at hn
  obtain ⟨i,hi,hzi⟩ := hn
  have hsub := (H.short_block hL rfl).trans (hull_mono c
    (Set.sdiff_subset_sdiff (Set.Subset.refl s) ht))
  exact H.unconfined L hL Z (perp_anti hsub hz) ⟨i,hi,hzi⟩
    (fun _ hj => ht (by_contra fun hn => hj.2 (mem_perp_hull.mp hz _ ⟨hj.1,hn⟩)))

theorem thin_face (hl : finrank F₃ L = 1) (ht : t ⊆ Side.face a P s L)
    (hs : t ⊆ labels c P s) :
    t.ncard ≤ readWidth a (byCols P) t + 1 := by
  by_cases he : t = ∅
  · simp [he]
  obtain ⟨i,hi⟩ := Set.nonempty_iff_ne_empty.mpr he
  have hn : readWidth a (byCols P) t ≠ 0 :=
    fun h => (read_zero _ _ _).mp h hi (H.active_eq.ge (hs hi).1)
  by_cases hw : readWidth a (byCols P) t ≤ 1
  · obtain ⟨_,hh⟩ := Edge.one_read H.formula H.plane H.active_eq.le
      (ht.trans Side.face_subset) hw
    rw [intact_line H hl ht,H.size] at hh
    omega
  have hm : (Side.face a P s L).ncard < 4 :=
    Nat.lt_of_not_ge (fun hu => Side.Confined.impossible
      (L := L) ⟨H,hl,rfl,hu,i,ht hi,(hs hi).2⟩)
  have := Set.ncard_mono ht
  omega

theorem leaf_width (hl : finrank F₃ L = 1) (hq : finrank F₃ Q = 1)
    (hd : Disjoint L Q) (hz : Z ∈ perp (byCols P))
    (ht : s ∩ seen c Z ⊆ Side.face a P s L ∪ Side.face a P s Q) :
    width b ((s \ Side.face a P s Q) ∩ seen c Z) ≤ 1 := by
  let t := (s \ Side.face a P s Q) ∩ seen c Z
  have hu : t ⊆ Side.face a P s L :=
    fun _ hi => (ht ⟨hi.1.1,hi.2⟩).resolve_right hi.1.2
  have hx : t ⊆ labels c P s := fun _ hi => ⟨hi.1.1,Z,hz,hi.2⟩
  have hr := H.formula.projected_relations
      (cols_sends (show rectangle P (normal Q) ≤ byCols P from inf_le_left))
      (H.cuts hq rfl).le hz (show t ⊆ seen c Z from Set.inter_subset_right)
      (Set.subset_union_left (t := ∅)) Set.inter_subset_left
  rw [show perp (hull b ∅) = ⊤ by simp [perp,hull],read_top] at hr
  have := thin_face H hl hu hx
  have := read_disjoint hd hu
  change width b t ≤ 1
  omega

theorem outside_two (hl : finrank F₃ L = 1) (hq : finrank F₃ Q = 1)
    (hz : Z ∈ perp (byCols P)) (hne : (s ∩ seen c Z).Nonempty)
    (ht : s ∩ seen c Z ⊆ Side.face a P s L ∪ Side.face a P s Q) : False := by
  by_cases he : L = Q
  · exact H.unconfined Q hq Z hz hne (by simpa [he] using ht)
  have hd : Disjoint L Q := by
    refine Submodule.disjoint_def.mpr fun x hx hx' => by_contra (fun hn => he ?_)
    exact (Submodule.eq_of_le_of_finrank_le
      ((span_singleton_le_iff_mem _ _).mpr hx) (hl.le.trans (finrank_span_singleton hn).ge)).symm.trans
      (Submodule.eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr hx')
        (hq.le.trans (finrank_span_singleton hn).ge))
  refine no_pair_width H hz rfl hne (leaf_width H hl hq hd hz ht)
    (leaf_width H hq hl hd.symm hz (by rwa [Set.union_comm])) ?_
  intro i hi
  by_contra hh
  have hx : i ∈ Side.face a P s L := by_contra fun hn => hh (Or.inr ⟨⟨hi.1,hn⟩,hi.2⟩)
  have hy : i ∈ Side.face a P s Q := by_contra fun hn => hh (Or.inl ⟨⟨hi.1,hn⟩,hi.2⟩)
  have h0 := form_pairing (X := a i) (P := P)
    (fun v hv => Submodule.disjoint_def.mp hd _ (hx.2 _ hv) (hy.2 _ hv))
  obtain ⟨X,hX,hX'⟩ := H.active_eq.ge hi.1
  exact hX' (h0 hX)

end

section

open High

namespace FiveLeaves

variable {a b c : I → M F₃} {P : Lines F₃} {X Y Z : M F₃}
    (j : F₃ →+* K) (H : View (upList j a) (upList j b) (upList j c) (grow j P) s p q)
    (D : FiveLeaves a b c P s)

abbrev painted (D : FiveLeaves a b c P s) := D.planePart ∩ labels c P s
abbrev rays (D : FiveLeaves a b c P s) (t : Set I) := D.source '' t

variable {f : V F₃}

theorem distinct (hf : normal P = F₃ ∙ f) (hi : i ∈ D.painted)
    (ht : t ⊆ D.planePart) (ho : D.source i ∉ D.rays t) :
    D.joint f i ∉ hull (D.joint f) t := by
  let G := fun k : I => if D.source i = D.source k then D.joint f k else 0
  have he (w : D.planePart → F₃) (hw : synth (D.joint f) D.planePart w = 0) :
      ∑ k : D.planePart, w k • G k = 0 := by
    refine Eq.trans ?_ (D.separate hf hw ⟨_,hi.1⟩)
    rw [synth,Fintype.linearCombination_apply]
    apply sum_congr rfl
    intro k _
    by_cases h : D.source i = D.source k <;> simp [onSet,G,h]
  obtain ⟨F,hF⟩ := factor_hull _ _ _ he
  have hh : hull (D.joint f) t ≤ F.ker := by
    apply hull_le.mpr
    intro k hk
    rw [LinearMap.mem_ker,hF _ (ht hk)]
    exact ite_eq_right (fun h => ho ⟨_,hk,h.symm⟩)
  intro h
  have hz := LinearMap.mem_ker.mp (hh h)
  rw [hF _ hi.1,show G i = D.joint f i from ite_eq_left rfl] at hz
  have hm := dy_rank (D.point hi.1.1).2 ((D.flag_live hf hi.1.1).mpr hi.2)
  change (D.joint f i).rank = 1 at hm
  rw [hz,rank_zero] at hm
  contradiction

theorem rays_le (hf : normal P = F₃ ∙ f) (ht : t ⊆ D.painted) :
    (D.rays t).ncard ≤ width (D.joint f) t := by
  induction t, Set.toFinite t using Set.Finite.induction_on with
  | empty => simp [rays]
  | @insert i t _ _ ih =>
    have hh := ih ((Set.subset_insert i t).trans ht)
    by_cases hu : D.source i ∈ D.rays t
    · have he : D.rays (insert i t) = D.rays t := by
        rw [rays,Set.image_insert_eq,Set.insert_eq_of_mem hu]
      rw [he]
      exact hh.trans (width_mono _ (Set.subset_insert _ _))
    have h₁ := (Set.ncard_insert_le (D.source i) (D.rays t))
    rw [rays,Set.image_insert_eq]
    refine h₁.trans (Nat.lt_of_le_of_lt hh ?_)
    apply finrank_lt_finrank_of_lt
    refine lt_of_le_not_ge (hull_mono _ (Set.subset_insert _ _)) fun he => ?_
    exact D.distinct hf (ht (Set.mem_insert _ _))
      (((Set.subset_insert i t).trans ht).trans Set.inter_subset_left) hu
      (he (mem_hull _ (Set.mem_insert _ _)))

theorem on_source (hi : i ∈ s) {L : Lines F₃} (he : D.source i ≤ L) :
    i ∈ Side.face a P s L := ⟨hi,fun _ hv => he ⟨_,hv,rfl⟩⟩

theorem three_rays (hz : Z ∈ perp (byCols P)) (ht : s ∩ seen c Z ⊆ D.planePart)
    (hne : (s ∩ seen c Z).Nonempty) : 3 ≤ (D.rays (s ∩ seen c Z)).ncard := by
  let t := s ∩ seen c Z
  have hh (L) (hl : L ∈ D.rays t) : finrank F₃ L = 1 := by
    obtain ⟨i,hi,rfl⟩ := hl
    exact D.one_source (ht hi)
  have he (L Q) (hl : L ∈ D.rays t) (hq : Q ∈ D.rays t)
      (hs : D.rays t ⊆ {L,Q}) : False := by
    refine outside_two D.toFrame (hh L hl) (hh Q hq) hz hne ?_
    intro i hi
    have := hs (show D.source i ∈ D.rays t from ⟨i,hi,rfl⟩)
    rcases (show D.source i = L ∨ D.source i = Q from this) with h|h
    · exact Or.inl (D.on_source hi.1 h.le)
    exact Or.inr (D.on_source hi.1 h.le)
  by_contra! h
  have hu : (D.rays t).Nonempty := hne.image D.source
  have hm := (Set.ncard_pos (Set.toFinite _)).mpr hu
  change (D.rays t).ncard < 3 at h
  rcases (show (D.rays t).ncard = 1 ∨ (D.rays t).ncard = 2 by omega) with ha|ha
  · obtain ⟨L,hl⟩ := Set.ncard_eq_one.mp ha
    exact he L L (by simp [hl]) (by simp [hl]) (by simp [hl])
  obtain ⟨L,Q,_,hh⟩ := Set.ncard_eq_two.mp ha
  exact he L Q (by simp [hh]) (by simp [hh]) hh.le

theorem three_width (hf : normal P = F₃ ∙ f) (hz : Z ∈ perp (byCols P))
    (ht : s ∩ seen c Z ⊆ D.planePart) (hne : (s ∩ seen c Z).Nonempty) :
    3 ≤ width (D.joint f) (s ∩ seen c Z) :=
  (D.three_rays hz ht hne).trans (D.rays_le hf fun _ hi => ⟨ht hi,hi.1,Z,hz,hi.2⟩)

end FiveLeaves

end

def scan (x : V K) : M K →ₗ[K] V K where
  toFun := fun X => x ᵥ* X
  map_add' _ _ := vecMul_add _ _ _
  map_smul' _ _ := vecMul_smul _ _ _

omit [Fintype I] in
theorem scan_le (x : V K) : (hull a t).map (scan x) ≤ L ↔ ∀ i ∈ t, x ᵥ* a i ∈ L := by
  rw [map_le_iff_le_comap,hull_le];rfl

omit [Fintype I] in
theorem scan_value (x u v : V K) : scan x (dy u v) = (x ⬝ᵥ u) • v := vecMul_vecMulVec x u v

omit [Fintype I] in
theorem scan_ker (hf : normal P = K ∙ x) : (scan x).ker = byCols P := by
  ext X
  rw [LinearMap.mem_ker,mem_cols]
  have he (v : V K) : v ∈ P ↔ x ⬝ᵥ v = 0 := by
    rw [← normal_normal P,hf,normal_mem,dotProduct_comm x]
    refine ⟨fun h => h _ (mem_span_singleton_self x),fun h v hv => ?_⟩
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp hv
    rw [dotProduct_smul,h,smul_zero]
  simp only [he]
  exact funext_iff

section

open High

namespace FiveLeaves

variable {a b c : I → M F₃} {P : Lines F₃} {X Y Z : M F₃}
    (j : F₃ →+* K) (H : View (upList j a) (upList j b) (upList j c) (grow j P) s p q)
    (D : FiveLeaves a b c P s)

section

variable {f : V F₃} {L : Lines F₃}

include D in
theorem full_flag (hf : normal P = F₃ ∙ f) :
    finrank F₃ ((hull c s).map (scan f)) = 2 := by
  have he := dim_map (scan f) (hull c s)
  have hl := D.computes.has_plane D.plane le_rfl (by rw [cols_dim,D.plane];decide)
  rw [scan_ker hf,inf_eq_right.mpr hl,cols_dim,D.plane,
    show finrank F₃ (hull c s) = 8 from D.short] at he
  omega

theorem signal (hf : normal P = F₃ ∙ f) (ht : t ⊆ D.planePart)
    (hu : width (D.joint f) t ≤ 2) (hL : finrank F₃ L ≤ 1) :
    ∃ i ∈ s \ t, D.flag f i ∉ L := by
  by_contra! h
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ s, D.flag f i ∉ L := by
    by_contra! hn
    have := (D.full_flag hf).ge.trans (finrank_mono ((scan_le f).mpr hn))
    omega
  rw [← normal_normal L,normal_mem] at hi'
  push Not at hi'
  obtain ⟨x,hx,hx'⟩ := hi'
  let Z := dy x f
  have hz : Z ∈ perp (byCols P) := by
    rw [perp_cols,hf]
    exact dy_rows (mem_span_singleton_self _) _
  have he (k : I) : trace (c k * Z) = D.flag f k ⬝ᵥ x := by
    rw [show Z = dy x f from rfl,dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec]
  have hs : s ∩ seen c Z ⊆ t := by
    intro k hk
    by_contra hh
    apply hk.2
    rw [he,dotProduct_comm,normal_mem.mp hx _ (h _ ⟨hk.1,hh⟩)]
  have hh := D.three_width hf hz (hs.trans ht) ⟨i,hi,by rwa [seen,Set.mem_ofPred,he]⟩
  have := width_mono (D.joint f) hs
  omega

end

section

variable {m : I} {x y z f : V F₃}

abbrev ridge (D : FiveLeaves a b c P s) := D.regular ∩ labels c P s

theorem solo (hi : i ∈ D.spare) : ∃ Y : M F₃, trace (b i*Y) ≠ 0 ∧
    ∀ k ∈ D.regular, k ≠ i → trace (b k*Y) = 0 := by
  obtain ⟨x,hx,hx'⟩ := nonzero_of_dim (A := D.source i) (by rw [D.source_dim hi.1];decide)
  have hn := D.chosen hi _ hx hx'
  rw [← normal_normal (D.target i),normal_mem] at hn
  push Not at hn
  obtain ⟨z,hz,hz'⟩ := hn
  refine ⟨dy x z,?_,fun k hk hki => ?_⟩
  · rwa [dy,mul_vecMulVec,trace_vecMulVec]
  rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,
    normal_mem.mp hz _ (D.other_spare hi hk hki hx)]

theorem divide (hi : i ∈ D.spare) (hk : k ∈ D.spare) (hik : i ≠ k) :
    D.regular = D.ridge ∪ {i,k} := by
  have he : D.spare = {i,k} :=
    (Set.eq_of_subset_of_ncard_le (Set.insert_subset hi (Set.singleton_subset_iff.mpr hk))
      (D.spare_count.trans (Set.ncard_pair hik).ge)).symm
  rw [← he]
  exact (Set.inter_union_sdiff _ _).symm

theorem ridge_ne (hi : i ∈ D.spare) (hm : m ∈ D.ridge) : m ≠ i :=
  fun h => hi.2 (h ▸ hm.2)

theorem ridge_size (hi : i ∈ D.spare) (hk : k ∈ D.spare) (hik : i ≠ k) :
    D.regular.ncard = D.ridge.ncard + 2 := by
  have hd : Disjoint D.ridge {i,k} := Set.disjoint_left.mpr fun _ hm h =>
    (show _ ≠ i from D.ridge_ne hi hm) (h.resolve_right (D.ridge_ne hk hm))
  rw [D.divide hi hk hik,Set.ncard_union_eq hd,Set.ncard_pair hik]

theorem without (hi : i ∈ D.spare) (ht : t ⊆ D.regular) (he : i ∉ t) :
    b i ∉ hull b t := by
  obtain ⟨Y,hy,hz⟩ := D.solo hi
  have hm : Y ∈ perp (hull b t) := mem_perp_hull.mpr
    fun k hk => hz k (ht hk) (fun h => he (h ▸ hk))
  exact fun h => hy (mem_perp'.mp hm _ h)

theorem ridge_width (hi : i ∈ D.spare) (hk : k ∈ D.spare) (hik : i ≠ k) :
    width b D.ridge = 2 := by
  have hw := D.regular_width
  rw [D.divide hi hk hik] at hw
  have hw' := width_union b D.ridge {i,k}
  have hw'' := width_le b {i,k}
  rw [Set.ncard_pair hik] at hw''
  have hs : insert i D.ridge ⊆ D.regular := Set.insert_subset hi.1 Set.inter_subset_left
  have hl : width b D.ridge < width b (insert i D.ridge) := finrank_lt_finrank_of_lt
    (lt_of_le_not_ge (hull_mono b (Set.subset_insert _ _)) (fun h =>
      D.without hi Set.inter_subset_left (fun hm => hi.2 hm.2) (h (mem_hull b (Set.mem_insert _ _)))))
  have hu : width b (insert i D.ridge) < width b D.regular := finrank_lt_finrank_of_lt
    (lt_of_le_not_ge (hull_mono b hs) (fun h => D.without hk hs
      (fun hm => (D.ridge_ne hk (hm.resolve_left hik.symm)) rfl) (h (mem_hull b hk.1))))
  have := D.regular_width
  omega

theorem in_target (hi : i ∈ D.spare) (hX : X ∈ hull b D.ridge) (hx : x ∈ D.source i) :
    X *ᵥ x ∈ D.target i := by
  induction hX using span_induction with
  | mem _ h =>
    obtain ⟨k,hk,rfl⟩ := h
    exact D.other_spare hi hk.1 (D.ridge_ne hi hk) hx
  | zero => rw [zero_mulVec];exact zero_mem _
  | add X Y h h' he he' => rw [add_mulVec];exact add_mem he he'
  | smul r X h he => rw [smul_mulVec];exact smul_mem _ _ he

theorem on_corner (hi : i ∈ D.spare) (hk : k ∈ D.spare) (hik : i ≠ k)
    (hX : X ∈ hull b D.ridge) (hx : x ∈ D.source i) (hx' : x ∈ D.source k) :
    X *ᵥ x = 0 := by
  induction hX using span_induction with
  | mem _ h =>
    obtain ⟨m,hm,rfl⟩ := h
    exact D.corner_zero hi hk hm.1 hik (D.ridge_ne hi hm) (D.ridge_ne hk hm) hx hx'
  | zero => rw [zero_mulVec]
  | add X Y h h' he he' => rw [add_mulVec,he,he',add_zero]
  | smul r X h he => rw [smul_mulVec,he,smul_zero]

theorem one_axis (hi : i ∈ D.spare) (hk : k ∈ D.spare) (hik : i ≠ k) :
    ∃ z x, z ≠ 0 ∧ x ≠ 0 ∧ D.target k = F₃ ∙ z ∧ normal (D.source i) = F₃ ∙ x ∧
      dy z x ∈ hull b D.ridge := by
  obtain ⟨v,hv,hv',hv0⟩ := D.corner hi hk hik
  obtain ⟨w,hw,ha⟩ := pair_inside (D.source_dim hi.1).ge hv hv0
  let R : M F₃ →ₗ[F₃] V F₃ :=
    { toFun := fun X => X *ᵥ w
      map_add' := fun _ _ => add_mulVec _ _ _
      map_smul' := fun _ _ => smul_mulVec _ _ _ }
  have hs : (hull b D.ridge).map R ≤ D.target i := by
    rintro _ ⟨X,hX,rfl⟩
    exact D.in_target hi hX hw
  have hh := (finrank_mono hs).trans (D.target_small hi)
  have he := dim_map R (hull b D.ridge)
  rw [show finrank F₃ (hull b D.ridge) = 2 from D.ridge_width hi hk hik] at he
  obtain ⟨X,hX,hX0⟩ := nonzero_of_dim (A := hull b D.ridge ⊓ R.ker) (by omega)
  have ht (x : V F₃) (hx : x ∈ D.source i) : X *ᵥ x = 0 := by
    obtain ⟨r,t,rfl⟩ := ha.expand (D.source_dim hi.1) hv hw hx
    rw [mulVec_add,mulVec_smul,mulVec_smul,D.on_corner hi hk hik hX.1 hv hv',
      show X *ᵥ w = 0 from hX.2,smul_zero,smul_zero,add_zero]
  have hl : X ∈ byCols (D.target k) := by
    apply cPart_le.mp
    rintro _ ⟨x,rfl⟩
    obtain ⟨u,hu,y,hy,rfl⟩ := mem_sup.mp
      (show x ∈ D.source i ⊔ D.source k from by rw [D.join_source hi hk hik];exact mem_top)
    rw [mulVecLin_apply,mulVec_add,ht _ hu,zero_add]
    exact D.in_target hk hX.1 hy
  have hr : X ∈ byRows (normal (D.source i)) := by
    rw [← perp_cols,← vanishes,shadow]
    exact ht
  obtain ⟨z,x,hz,hx,rfl⟩ := as_dy (le_antisymm
    ((rank_le_cols hl).trans (D.target_small hk)) (rank_nonzero hX0))
  refine ⟨z,x,hz,hx,?_,?_,hX.1⟩
  · exact (Submodule.eq_of_le_of_finrank_le
      ((span_singleton_le_iff_mem _ _).mpr ((dy_cols_iff hx).mp hl))
      ((D.target_small hk).trans (finrank_span_singleton hz).ge)).symm
  exact (Submodule.eq_of_le_of_finrank_le
    ((span_singleton_le_iff_mem _ _).mpr ((dy_rows_iff hz).mp hr))
    (by rw [normal_line (D.source_dim hi.1),finrank_span_singleton hx])).symm

theorem hit_target (hi : i ∈ D.spare) (hk : k ∈ D.spare) (hik : i ≠ k)
    (hy : dy x y ∈ leaves a b P s) (hx : x ∉ D.source i) :
    y ∈ normal (D.target k) := by
  obtain ⟨z,u,hz,hu,hz',hu',hb⟩ := D.one_axis hi hk hik
  have hh : u ⬝ᵥ x ≠ 0 := by
    intro he
    apply hx
    rw [← normal_normal (D.source i),hu',normal_mem]
    intro v hv
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hv
    rw [dotProduct_smul,dotProduct_comm x,he,smul_zero]
  have hw : trace (dy z u * dy x y) = 0 := by
    rw [D.linear_eq] at hy
    exact mem_perp'.mp hy _ (hull_mono b (show D.ridge ⊆ D.regular from Set.inter_subset_left) hb)
  rw [dy,dy,vecMulVec_mul_vecMulVec,vecMulVec_smul,trace_smul,trace_vecMulVec,smul_eq_mul] at hw
  rw [hz',normal_mem]
  intro v hv
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hv
  rw [dotProduct_smul,dotProduct_comm y,(mul_eq_zero.mp hw).resolve_left hh,smul_zero]

theorem off_corner (hi : i ∈ D.spare) (hk : k ∈ D.spare) (hik : i ≠ k)
    (hy : dy x y ∈ leaves a b P s) (hx : x ∉ D.source i) (hx' : x ∉ D.source k) :
    y = 0 := by
  have hyi := D.hit_target hk hi hik.symm hy hx'
  have hyk := D.hit_target hi hk hik hy hx
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp
    (show x ∈ D.source i ⊔ D.source k by rw [D.join_source hi hk hik];exact mem_top)
  obtain ⟨w,hw,hw',hw0⟩ := D.corner hi hk hik
  have he : y ⬝ᵥ b i *ᵥ w = 0 :=
    normal_mem.mp hyk _ (D.other_spare hk hi.1 hik hw')
  have hf : y ⬝ᵥ b i *ᵥ u = 0 := by
    have hh := hy
    rw [D.linear_eq] at hh
    have ht := mem_perp_hull.mp hh _ hi.1
    rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,mulVec_add,dotProduct_add,
      normal_mem.mp hyk _ (D.other_spare hk hi.1 hik hv),add_zero] at ht
    exact ht
  have ha : Apart F₃ w u := ⟨hw0,fun h => hx' (add_mem
    (((span_singleton_le_iff_mem _ _).mpr hw') h) hv)⟩
  have hb (r : V F₃) (hr : r ∈ D.source i) : y ⬝ᵥ b i *ᵥ r = 0 := by
    obtain ⟨a,t,rfl⟩ := ha.expand (D.source_dim hi.1) hw hu hr
    rw [mulVec_add,mulVec_smul,mulVec_smul,dotProduct_add,dotProduct_smul,dotProduct_smul,
      he,hf,smul_zero,smul_zero,add_zero]
  apply dotProduct_eq_zero_iff.mp
  intro r
  have hr : c i *ᵥ r ∈ P :=
    (cPart_le.mpr ((perp_perp _).le (inactive.mp (fun h => hi.2 ⟨hi.1.1,h⟩)))) ⟨r,rfl⟩
  have hm : r - b i *ᵥ a i *ᵥ c i *ᵥ r ∈ D.target i := by
    change c i *ᵥ (r - _) = 0
    rw [mulVec_sub,D.diagonal_spare hi _ hr,sub_self]
  have ht := normal_mem.mp hyi _ hm
  rw [dotProduct_sub,hb _ (show a i *ᵥ c i *ᵥ r ∈ D.source i from ⟨_,hr,rfl⟩),sub_zero] at ht
  exact ht

end

section

variable {m : I} {L Q : Lines F₃}

abbrev below (D : FiveLeaves a b c P s) (i : I) := D.painted ∩ Side.face a P s (D.source i)
abbrev above (D : FiveLeaves a b c P s) (i : I) := D.painted \ D.below i

theorem le_face (hi : i ∈ Side.face a P s L) : D.source i ≤ L := by
  rintro _ ⟨x,hx,rfl⟩
  exact hi.2 x hx

theorem same_face (hl : finrank F₃ L = 1) (hi : i ∈ Side.face a P s L) :
    D.source i = L := Submodule.eq_of_le_of_finrank_le (D.le_face hi)
      (hl.le.trans (D.one_source (covers_linear hl hi)).ge)

theorem directional (hi : i ∈ D.spare) (hk : k ∈ D.spare) (hik : i ≠ k)
    (hm : m ∈ labels c P s) (hm' : m ∈ active b (leaves a b P s)) :
    m ∈ D.below i ∪ D.below k := by
  by_contra hn

  have he : leaves a b P s ≤ (pairing (b m)).ker := by
    refine leaves_le.mpr fun L hl Y hy => ?_
    change trace (b m*Y) = 0
    by_contra ht
    have hu := leaf_mem.mp hy ⟨hm.1,ht⟩
    have hv : m ∈ D.painted := ⟨covers_linear hl hu,hm⟩
    have hy' : Y ≠ 0 := fun h => ht (by rw [h,mul_zero,trace_zero])
    obtain ⟨x,y,hx,hy0,rfl⟩ := as_dy (pure_cols hl (D.long_block hl rfl) _ hy hy')
    have hL : F₃ ∙ x = L := Submodule.eq_of_le_of_finrank_le
      ((span_singleton_le_iff_mem _ _).mpr ((dy_cols_iff hy0).mp (D.long_block hl rfl hy)))
      (hl.le.trans (finrank_span_singleton hx).ge)
    have hix (k) (he : x ∈ D.source k) : m ∈ D.below k := by
      refine ⟨hv,D.on_source hm.1 ?_⟩
      rw [D.same_face hl hu,← hL]
      exact (span_singleton_le_iff_mem _ _).mpr he
    exact hy0 (D.off_corner hi hk hik (leaf hl hy)
      (fun hh => hn (Or.inl (hix i hh))) (fun hh => hn (Or.inr (hix k hh))))
  obtain ⟨Y,hy,hy'⟩ := hm'
  exact hy' (he hy)

end

abbrev floor (D : FiveLeaves a b c P s) := perp (hull b D.ridge)

theorem low (hY : Y ∈ D.floor) (hi : i ∈ s) (h0 : i ∉ active b (leaves a b P s))
    (hm : i ∈ D.planePart) : trace (b i*Y) = 0 := by
  let j := extension F₃
  obtain ⟨p,q,H⟩ := view (extend j D.toFrame)
  let Y' := up j Y
  let w := words (upList j b) s Y'
  let z := fun k : s => if k.val ∈ D.regular then 0 else w k
  have hw : w ∈ ann (crossed H.A H.C) :=
    ((H.killed (f := 0) (by simp)).trans inf_le_left) ⟨_,rfl⟩
  have hz : z ∈ ann (crossed H.A H.C) := by
    refine mem_ann.mpr fun u hu => ?_
    refine Eq.trans ?_ (mem_ann.mp hw _ hu)
    rw [dotProduct,dotProduct]
    apply sum_congr rfl
    intro k _
    by_cases h : k.val ∈ D.regular
    · have hkw : w k = 0 ∨ ¬ Hit H.C k := by
        by_cases hn : Hit H.C k
        · have hl := (H.hit_C k).mp hn
          rw [← spread_cols,← spread_ann,active_up] at hl
          left
          change trace (up j (b k)*up j Y) = 0
          rw [← up_mul,up_trace,mem_perp_hull.mp hY _ ⟨h,k.property,hl⟩,map_zero]
        exact Or.inr hn
      rcases hkw with he|he
      · simp [z,he]
      have ht : crossed H.A H.C ≤ silent k := cross_le.mpr (fun x _ y hy => by
        change x k * y k = 0
        rw [show y k = 0 from by_contra fun hh => he ⟨_,hy,hh⟩,mul_zero])
      rw [show u k = 0 from ht hu,mul_zero,mul_zero]
    simp only [z,ite_eq_right h]
  obtain ⟨x,_,d,hd,r,hr,he⟩ :=
    D.supported_decomposition j H hz (fun _ hk => ite_eq_left hk)
  let l : s := ⟨i,hi⟩
  have hh (t) (ht : t ∈ H.D) : t l = 0 := by
    rw [← all_leaves j H (D.rigid j H).2.1] at ht
    obtain ⟨V,hV,rfl⟩ := ht
    by_contra hn
    rw [← active_up j] at h0
    exact h0 ⟨_,hV,hn⟩
  have ht := congrFun he l
  have hn : l.val ∉ D.regular := fun h => h.2 hm
  rw [Pi.add_apply,Pi.mul_apply,hh _ hd,hh _ hr,mul_zero,add_zero] at ht
  change (if l.val ∈ D.regular then 0 else trace (up j (b i)*up j Y)) = 0 at ht
  rwa [ite_eq_right hn,← up_mul,up_trace,map_eq_zero_iff j j.injective] at ht

variable {f v : V F₃}

theorem at_regular (hf : normal P = F₃ ∙ f) (hY : Y ∈ D.floor)
    (hi : i ∈ D.regular) :
    trace (b i*Y) • D.transit f i v = 0 := by
  by_cases he : i ∈ labels c P s
  · rw [mem_perp_hull.mp hY _ ⟨hi,he⟩,zero_smul]
  have hh : D.flag f i = 0 := not_not.mp fun ht => he ((D.flag_live hf hi.1).mp ht)
  rw [transit,hh,dy,vecMulVec_zero,smul_zero]

theorem local_label (hf : normal P = F₃ ∙ f) (hY : Y ∈ D.floor)
    (hv : v ∈ P) (i : D.planePart) :
    (∑ k : D.planePart, if D.source i = D.source k then
      trace (b k*Y) • D.transit f k v else 0) = 0 := by
  choose r hr using fun k : D.planePart => D.read_lead k.property hv
  let w := fun k : D.planePart => trace (b k*Y)*r k
  have he (k : D.planePart) : w k • D.joint f k = trace (b k*Y) • D.transit f k v := by
    rw [show w k = _ * _ from rfl,mul_smul,joint,transit,dy,← smul_vecMulVec,hr]
  have hw : synth (D.joint f) D.planePart w = 0 := by
    rw [← D.sum_label hf hv Y]
    let t := D.planePart
    have hs : t ⊆ s := fun _ hi => hi.1
    rw [← sum_subset (idx_sub hs)]
    · rw [synth,Fintype.linearCombination_apply,sum_subtype (p := (· ∈ t)) _
        (fun k => Set.mem_toFinset) (fun k => trace (b k*Y) • D.transit f k v)]
      exact sum_congr rfl fun k _ => he k
    exact fun k hk hk' => D.at_regular hf hY
      ⟨Set.mem_toFinset.mp hk,fun h => hk' (Set.mem_toFinset.mpr h)⟩
  have hh := D.separate hf hw i
  rw [synth,Fintype.linearCombination_apply] at hh
  refine Eq.trans ?_ hh
  apply sum_congr rfl
  intro k _
  split
  · exact (he k).symm
  · rw [zero_smul]

end FiveLeaves

end

section

open High

namespace FiveLeaves

variable {a b c : I → M F₃} {P : Lines F₃} {X Y Z : M F₃}
    (j : F₃ →+* K) (H : View (upList j a) (upList j b) (upList j c) (grow j P) s p q)
    (D : FiveLeaves a b c P s)
variable {f v x : V F₃}

abbrev parcel (D : FiveLeaves a b c P s) (f : V F₃) (i : D.planePart) (x : V F₃) :=
  {k ∈ D.planePart | D.source i = D.source k ∧ D.flag f k ⬝ᵥ x ≠ 0}

theorem receipt (hf : normal P = F₃ ∙ f) (hY : Y ∈ D.floor)
    (i : D.planePart) (x : V F₃) :
    (∑ k : D.parcel f i x, (trace (b k*Y) * (D.flag f k ⬝ᵥ x)) • a k) ∈ perp (byCols P) := by
  rw [← vanishes,shadow]
  intro v hv
  have hh := D.local_label hf hY hv i
  have ht := congrArg (fun M => M *ᵥ x) hh
  simp only [sum_mulVec,zero_mulVec] at ht
  rw [sum_mulVec]
  refine Eq.trans ?_ ht
  let j : D.parcel f i x → D.planePart := fun k => ⟨_,k.property.1⟩
  apply Fintype.sum_of_injective j (fun m n h => Subtype.ext (congrArg (fun z : D.planePart => z.val) h))
  · intro k hk
    split
    next h =>
      have he : D.flag f k ⬝ᵥ x = 0 := by_contra fun hn => hk ⟨⟨_,k.property,h,hn⟩,rfl⟩
      rw [smul_mulVec,transit,dy_project,he,zero_smul,smul_zero]
    rw [zero_mulVec]
  intro k
  rw [ite_eq_left k.property.2.1,smul_mulVec,smul_mulVec,transit,dy_project,mul_smul]

theorem parcel_one (hf : normal P = F₃ ∙ f) (i : D.planePart) (x : V F₃) :
    readWidth b D.floor (D.parcel f i x) ≤ 1 := by
  let t := D.parcel f i x
  have ht : t ⊆ Side.face a P s (D.source i) := by
    intro k hk
    exact D.on_source hk.1.1 hk.2.1.ge
  have hu : t ⊆ labels c P s := fun k hk =>
    (D.flag_live hf hk.1.1).mp (fun h => hk.2.2 (by rw [h,zero_dotProduct]))
  have he := thin_face D.toFrame (D.one_source i.property) ht hu
  suffices hh : readWidth b D.floor t + readWidth a (byCols P) t ≤ t.ncard by
    change readWidth b D.floor t ≤ 1
    omega
  let u := fun k : t => D.flag f k ⬝ᵥ x
  have hh : ∀ i, u i ≠ 0 := fun k => k.property.2.2
  rw [readWidth,← dim_inj _ (scale u) (scale_inj hh),readWidth,← Set.fintypeCard_eq_ncard]
  apply code_orth
  rintro _ ⟨_,⟨Y,hY,rfl⟩,rfl⟩ _ ⟨X,hX,rfl⟩
  have hm := mem_perp.mp (D.receipt hf hY i x) _ hX
  rw [sum_mul,trace_sum] at hm
  refine Eq.trans ?_ hm
  rw [dotProduct]
  apply sum_congr rfl
  intro k _
  change (u k * trace (b k * Y)) * trace (a k * X) = _
  rw [smul_mul_assoc,trace_smul,smul_eq_mul,mul_comm (u _)]

theorem reach (hf : normal P = F₃ ∙ f) (hi : i ∈ D.painted) (hk : k ∈ D.painted)
    (h2 : 2 ≤ readWidth b D.floor {i,k}) : D.source i ≠ D.source k := by
  intro he
  obtain ⟨x,hx⟩ := dual_vector ((D.flag_live hf hi.1.1).mpr hi.2)
  obtain ⟨y,hy⟩ := dual_vector ((D.flag_live hf hk.1.1).mpr hk.2)
  have both : ∃ z, D.flag f i ⬝ᵥ z ≠ 0 ∧ D.flag f k ⬝ᵥ z ≠ 0 := by
    by_cases h : D.flag f k ⬝ᵥ x = 0
    · by_cases h' : D.flag f i ⬝ᵥ y = 0
      · exact ⟨x+y,by rw [dotProduct_add,hx,h',add_zero];decide,
          by rw [dotProduct_add,h,hy,zero_add];decide⟩
      exact ⟨y,h',hy ▸ one_ne_zero⟩
    exact ⟨x,hx ▸ one_ne_zero,h⟩
  obtain ⟨z,hz,hz'⟩ := both
  have hu : {i,k} ⊆ D.parcel f ⟨i,hi.1⟩ z :=
    Set.insert_subset ⟨hi.1,rfl,hz⟩ (Set.singleton_subset_iff.mpr ⟨hk.1,he,hz'⟩)
  have := (read_mono b D.floor hu).trans (D.parcel_one hf _ _)
  omega

theorem choose_plane (hi : i ∈ D.spare) (hk : k ∈ D.spare) (hik : i ≠ k) :
    2 ≤ readWidth b D.floor (D.below i) ∨ 2 ≤ readWidth b D.floor (D.below k) := by
  let t := D.below i ∪ D.below k
  have hl : D.floor ⊓ perp (hull b t) ≤ perp (hull b (labels c P s)) := by
    intro Y hy
    refine mem_perp_hull.mpr fun m hm => ?_
    by_cases h : m ∈ D.planePart
    · by_contra hh
      exact hh (mem_perp_hull.mp hy.2 _ (D.directional hi hk hik hm
        (by_contra fun ht => hh (D.low hy.1 hm.1 ht h))))
    exact mem_perp_hull.mp hy.1 _ ⟨⟨hm.1,h⟩,hm⟩
  have := finrank_mono hl
  have := dim_perp_hull b (labels c P s)
  have := D.label_width
  have hm : finrank F₃ D.floor = 7 := by
    have hu := dim_perp_hull b D.ridge
    rw [D.ridge_width hi hk hik] at hu
    unfold floor;omega
  have := read_sum b D.floor t
  have hh : readWidth b D.floor t ≤ readWidth b D.floor (D.below i) +
      readWidth b D.floor (D.below k) := read_union _ _ _ _
  omega

end FiveLeaves

end

variable {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {f x y z v : V F₃} {m n o : I}

/-- Two isolated regular coefficients and a choice of one of their image planes. -/
structure Band (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (i k : I) (f x z : V F₃) : Prop
    extends FiveLeaves a b c P s where
  hi : i ∈ toFiveLeaves.spare
  hk : k ∈ toFiveLeaves.spare
  hik : i ≠ k
  hf : normal P = F₃ ∙ f
  xlive : x ≠ 0
  zlive : z ≠ 0
  xnorm : normal (toFiveLeaves.source i) = F₃ ∙ x
  corner_in : dy z x ∈ hull b toFiveLeaves.ridge
  many : 2 ≤ readWidth b toFiveLeaves.floor (toFiveLeaves.below i)

namespace Band

variable (B : Band a b c P s i k f x z)

abbrev lower (B : Band a b c P s i k f x z) := hull (B.joint f) (B.below i)
abbrev upper (B : Band a b c P s i k f x z) := hull (B.joint f) (B.above i)
abbrev channel (B : Band a b c P s i k f x z) := hull (B.joint f) B.planePart
abbrev projected (B : Band a b c P s i k f x z) := B.upper.map (scan x)

theorem load : width b B.ridge = 2 := B.ridge_width B.hi B.hk B.hik
theorem two : 2 ≤ B.ridge.ncard := B.load.ge.trans (width_le b B.ridge)

theorem lower_two : 2 ≤ finrank F₃ B.lower := by
  obtain ⟨m,hm,n,hn,_,hh⟩ := Side.detect_pair B.many
  have ha := B.reach B.hf hm.1 hn.1 hh
  have he : 1 < (B.rays (B.below i)).ncard :=
    (Set.one_lt_ncard_iff (Set.toFinite _)).mpr ⟨_,_,⟨m,hm,rfl⟩,⟨n,hn,rfl⟩,ha⟩
  exact he.trans_le (B.rays_le B.hf Set.inter_subset_left)

theorem total : finrank F₃ B.channel + B.ridge.ncard ≤ 6 := by
  have hh := B.joint_width (B.hf.ge (mem_span_singleton_self f))
  rw [B.ridge_size B.hi B.hk B.hik] at hh
  change width _ _ + _ ≤ _
  omega

theorem part : B.channel = B.lower ⊔ B.upper := by
  rw [lower,upper,← Edge.hull_add,
    Set.union_sdiff_cancel (show B.below i ⊆ B.painted from Set.inter_subset_left)]
  refine le_antisymm (hull_le.mpr fun m hm => ?_)
    (hull_mono _ Set.inter_subset_left)
  by_cases hh : m ∈ labels c P s
  · exact mem_hull _ ⟨hm,hh⟩
  have he := not_not.mp (mt (B.flag_live B.hf hm.1).mp hh)
  rw [FiveLeaves.joint,he,dy,vecMulVec_zero];exact zero_mem _

theorem priority (m : B.planePart) :
    ∃ F : M F₃ →ₗ[F₃] M F₃, ∀ n ∈ B.planePart,
      F (B.joint f n) = if B.source m = B.source n then B.joint f n else 0 := by
  refine factor_hull (B.joint f) (fun n => if B.source m = B.source n then B.joint f n else 0)
    B.planePart ?_
  intro w hw
  refine Eq.trans ?_ (B.separate B.hf hw m)
  rw [synth,Fintype.linearCombination_apply]
  apply sum_congr rfl
  intro k _
  split
  · rfl
  rw [smul_zero,zero_smul]

theorem disjoint : Disjoint B.lower B.upper := by
  have hs : B.below i ⊆ B.planePart := fun _ h => h.1.1
  refine Submodule.disjoint_def.mpr fun X hX hu => ?_
  obtain ⟨w,hw⟩ := (sum_image _ _).ge hX
  have he : ∀ L ∈ B.rays (B.below i),
      (∑ m : B.below i, if L = B.source m then w m • B.joint f m else 0) = 0 := by
    rintro _ ⟨n,hn,rfl⟩
    obtain ⟨F,hF⟩ := B.priority ⟨n,hs hn⟩
    have hh : B.upper ≤ F.ker := by
      refine hull_le.mpr fun m hm => ?_
      rw [LinearMap.mem_ker,hF _ hm.1.1]
      refine ite_eq_right fun h => hm.2 ⟨hm.1,B.on_source hm.1.1.1 ?_⟩
      exact h.ge.trans (B.le_face hn.2)
    have hz : F (synth (B.joint f) (B.below i) w) = 0 := by
      rw [hw];exact hh hu
    rw [synth,Fintype.linearCombination_apply,map_sum] at hz
    refine Eq.trans ?_ hz
    refine sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) ?_
    intro m _
    rw [map_smul,show F (onSet (B.joint f) (B.below i) m) = _
      from hF _ (hs m.property)]
    split
    · rfl
    rw [smul_zero]
  let R := B.rays (B.below i)
  have hh : (∑ L ∈ R.toFinset, ∑ m : B.below i,
      if L = B.source m then w m • B.joint f m else 0) = 0 :=
    sum_eq_zero fun _ h => he _ (Set.mem_toFinset.mp h)
  rw [sum_comm] at hh
  rw [← hw,Fintype.linearCombination_apply]
  refine Eq.trans ?_ hh
  refine sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) ?_
  intro m _
  have ht : B.source m ∈ R.toFinset :=
    Set.mem_toFinset.mpr ⟨m,m.property,rfl⟩
  rw [sum_ite_eq' _ _ (fun _ => w m • B.joint f m),ite_eq_left ht]

theorem sum_rank : finrank F₃ B.channel = finrank F₃ B.lower + finrank F₃ B.upper := by
  have he := finrank_sup_add_finrank_inf_eq B.lower B.upper
  rwa [← B.part,B.disjoint.eq_bot,finrank_bot,add_zero] at he

theorem cost : finrank F₃ B.upper + B.ridge.ncard ≤ 4 := by
  have := B.lower_two
  have hh := B.total
  rw [B.sum_rank] at hh
  omega

theorem budget : finrank F₃ B.upper ≤ 2 := by
  have := B.cost
  have := B.two
  omega

theorem reserve_three : 3 ≤ readWidth b B.floor B.painted := by
  have hl : B.floor ⊓ perp (hull b B.painted) ≤ perp (hull b (labels c P s)) := by
    intro Y hy
    refine mem_perp_hull.mpr fun m hm => ?_
    by_cases h : m ∈ B.planePart
    · exact mem_perp_hull.mp hy.2 _ ⟨h,hm⟩
    exact mem_perp_hull.mp hy.1 _ ⟨⟨hm.1,h⟩,hm⟩
  have := finrank_mono hl
  have := dim_perp_hull b (labels c P s)
  have := B.label_width
  have hm : finrank F₃ B.floor = 7 := by
    have hu := dim_perp_hull b B.ridge
    rw [B.load] at hu
    unfold FiveLeaves.floor;omega
  have := read_sum b B.floor B.painted
  omega

theorem three : 3 ≤ (B.rays B.painted).ncard := by
  obtain ⟨m,hm,n,hn,_,hh⟩ := Side.detect_pair ((show 2 ≤ 3 by decide).trans B.reserve_three)
  have ha := B.reach B.hf hm hn hh
  have he : 1 < (B.rays B.painted).ncard :=
    (Set.one_lt_ncard_iff (Set.toFinite _)).mpr ⟨_,_,⟨m,hm,rfl⟩,⟨n,hn,rfl⟩,ha⟩
  by_contra! h
  obtain ⟨L,Q,_,hw⟩ := Set.ncard_eq_two.mp (show (B.rays B.painted).ncard = 2 by omega)
  let t (L : Lines F₃) := {m ∈ B.painted | B.source m = L}
  have ht (L) : readWidth b B.floor (t L) ≤ 1 := by
    by_contra! h
    obtain ⟨r,hr,l,hl,_,h⟩ := Side.detect_pair h
    exact B.reach B.hf hr.1 hl.1 h (hr.2.trans hl.2.symm)
  have hu : B.painted ⊆ t L ∪ t Q := by
    intro r hr
    rcases (show B.source r = L ∨ B.source r = Q from hw.le ⟨r,hr,rfl⟩) with h|h
    · exact Or.inl ⟨hr,h⟩
    exact Or.inr ⟨hr,h⟩
  have := B.reserve_three.trans ((read_mono b B.floor hu).trans (read_union _ _ _ _))
  have := ht L
  have := ht Q
  omega

theorem at_most_three : B.ridge.ncard ≤ 3 := by
  have he := B.three.trans ((B.rays_le B.hf (.refl _)).trans
    (width_mono _ (show B.painted ⊆ B.planePart from Set.inter_subset_left)))
  change 3 ≤ finrank F₃ B.channel at he
  have := B.total
  omega

abbrev sample (_ : Band a b c P s i k f x z) (m : I) := x ᵥ* a m

theorem absent (v : V F₃) : x ⬝ᵥ v = 0 ↔ v ∈ B.source i := by
  refine ⟨fun h => ?_,fun h => normal_mem.mp
    (B.xnorm.ge (mem_span_singleton_self x)) _ h⟩
  rw [← normal_normal (B.source i),B.xnorm,normal_mem]
  intro y hy
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hy
  rw [dotProduct_smul,dotProduct_comm v,h,smul_zero]

theorem kills (hm : m ∈ B.below i) : x ⬝ᵥ B.lead m = 0 :=
  (B.absent _).mpr (B.le_face hm.2 (B.point hm.1.1.1).1)

theorem catches (hm : m ∈ B.above i) : x ⬝ᵥ B.lead m ≠ 0 := by
  intro hh
  apply hm.2
  refine ⟨hm.1,B.on_source hm.1.1.1 ?_⟩
  rw [B.generated hm.1.1]
  exact (span_singleton_le_iff_mem _ _).mpr ((B.absent _).mp hh)

theorem lower_drop : B.lower ≤ (scan x).ker := by
  refine hull_le.mpr fun m hm => ?_
  rw [LinearMap.mem_ker,FiveLeaves.joint,scan_value,B.kills hm,zero_smul]

theorem image : B.channel.map (scan x) = B.projected := by
  have he : B.lower.map (scan x) = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro _ ⟨X,hX,rfl⟩
    exact B.lower_drop hX
  rw [B.part,Submodule.map_sup,he,bot_sup_eq]

theorem contains (hm : m ∈ B.above i) : B.flag f m ∈ B.projected := by
  apply (B.projected.smul_mem_iff (B.catches hm)).mp
  rw [← scan_value]
  exact ⟨_,mem_hull _ hm,rfl⟩

theorem projected_dim : finrank F₃ B.projected ≤ finrank F₃ B.upper :=
  Submodule.finrank_map_le _ _

theorem upper_hit (h : finrank F₃ B.projected = 0) : B.upper = ⊥ := by
  apply eq_bot_iff.mpr
  apply hull_le.mpr
  intro m hm
  have hh := B.contains hm
  rw [Submodule.finrank_eq_zero.mp h,Submodule.mem_bot] at hh
  rw [FiveLeaves.joint,hh,dy,vecMulVec_zero]
  exact zero_mem _

theorem label_else (hu : 4 ≤ finrank F₃ B.upper + B.ridge.ncard)
    (hp : finrank F₃ B.projected ≤ 1) :
    ∃ m ∈ B.ridge, B.flag f m ∉ B.projected := by
  have hh : finrank F₃ B.lower ≤ 2 := by
    have := B.total
    have := B.sum_rank
    omega
  obtain ⟨m,hm,hu⟩ := B.signal B.hf (t := B.below i) (fun _ h => h.1.1) hh hp
  have he : m ∈ labels c P s :=
    (B.flag_live B.hf hm.1).mp (fun h => hu (by rw [h];exact zero_mem _))
  exact ⟨m,⟨⟨hm.1,fun h => hu (B.contains ⟨⟨h,he⟩,hm.2⟩)⟩,he⟩,hu⟩

theorem signal_label (hp : finrank F₃ B.projected ≤ 1)
    (hr : B.ridge.ncard = 3 ∨ 2 ≤ finrank F₃ B.upper) :
    ∃ m ∈ B.ridge, B.flag f m ∉ B.projected := by
  by_cases hu : 0 < finrank F₃ B.upper
  · have := B.two
    exact B.label_else (by omega) hp
  obtain ⟨m,hm⟩ := Set.nonempty_of_ncard_ne_zero
    (show B.ridge.ncard ≠ 0 from by have := B.two;omega)
  refine ⟨m,hm,?_⟩
  have hh := B.projected_dim
  rw [Submodule.finrank_eq_zero.mp (show finrank F₃ B.projected = 0 by omega),Submodule.mem_bot]
  exact (B.flag_live B.hf hm.1.1).mpr hm.2

def FreeAt (B : Band a b c P s i k f x z) (m : I) :=
  m ∈ B.ridge ∧ b m ∉ hull b (B.ridge \ {m})

def off (B : Band a b c P s i k f x z) (m : I) :=
  ∀ v ∈ P, B.sample m ⬝ᵥ v = 0

theorem clear (hm : B.FreeAt m) : ∃ Y : M F₃, trace (b m*Y) ≠ 0 ∧
    ∀ n ∈ B.ridge, n ≠ m → trace (b n*Y) = 0 := by
  obtain ⟨Y,hy,hy'⟩ := separator hm.2
  exact ⟨_,hy',fun n hn hn' => mem_perp_hull.mp hy _ ⟨hn,hn'⟩⟩

theorem full_clear (hm : B.FreeAt m) : ∃ Y : M F₃, trace (b m*Y) ≠ 0 ∧
    ∀ n ∈ B.regular, n ≠ m → trace (b n*Y) = 0 := by
  obtain ⟨Y,hy,he⟩ := B.clear hm
  obtain ⟨U,hu,h₁⟩ := B.solo B.hi
  obtain ⟨V,hv,h₂⟩ := B.solo B.hk
  let Y' := Y - (trace (b i*Y)/trace (b i*U)) • U - (trace (b k*Y)/trace (b k*V)) • V
  have hh (n : I) (hn : n ∈ B.ridge) : trace (b n*Y') = trace (b n*Y) := by
    unfold Y'
    rw [Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,trace_sub,trace_sub,
      trace_smul,trace_smul,h₁ n hn.1 (B.ridge_ne B.hi hn),h₂ n hn.1 (B.ridge_ne B.hk hn),
      smul_zero,smul_zero,sub_zero,sub_zero]
  refine ⟨Y',by rwa [hh m hm.1],fun n hn hn' => ?_⟩
  rcases (B.divide B.hi B.hk B.hik).le hn with hn|hn
  · rw [hh n hn,he n hn hn']
  unfold Y'
  rw [Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,trace_sub,trace_sub,
    trace_smul,trace_smul,smul_eq_mul,smul_eq_mul]
  rcases hn with rfl|hn
  · rw [h₂ _ B.hi.1 B.hik,mul_zero,sub_zero,div_mul_cancel₀ _ hu,sub_self]
  rw [show n = k from hn,h₁ _ B.hk.1 B.hik.symm,mul_zero,sub_zero,div_mul_cancel₀ _ hv,sub_self]

theorem single (hm : B.FreeAt m) (hv : v ∈ P) (ho : o ∈ B.regular)
    {F : M F₃ →ₗ[F₃] V F₃} (hF : B.Aligned f (b o) F) :
    c m *ᵥ b o *ᵥ a m *ᵥ v - F (B.transit f m v) = if o = m then v else 0 := by
  obtain ⟨Y,hy,he⟩ := B.full_clear hm
  have hh := B.aligned_sum B.hf hv hF Y
  rw [sum_eq_single_of_mem m (Set.mem_toFinset.mpr hm.1.1)] at hh
  · apply (show Function.Injective (fun w : V F₃ => trace (b m*Y) • w) by
      intro r u hh;simpa [inv_smul_smul₀ hy] using congrArg (fun w : V F₃ => (trace (b m*Y))⁻¹ • w) hh)
    dsimp
    split
    next h => subst o;exact hh
    next h => rw [hh,he _ ho h,zero_smul,smul_zero]
  intro n hn hn'
  rw [he _ (Set.mem_toFinset.mp hn) hn',zero_smul]

theorem point_in (hv : v ∈ P) (hm : m ∈ B.planePart) :
    B.transit f m v ∈ B.channel := by
  obtain ⟨r,hr⟩ := B.read_lead hm hv
  rw [FiveLeaves.transit,← hr,dy,smul_vecMulVec]
  exact smul_mem _ _ (mem_hull (B.joint f) hm)

theorem sum_in (hv : v ∈ P) (Y : M F₃) :
    (∑ m ∈ B.ridge.toFinset, trace (b m*Y) • B.transit f m v) ∈ B.channel := by
  have ht : B.ridge.toFinset ⊆ s.toFinset :=
    fun m hm => Set.mem_toFinset.mpr (Set.mem_toFinset.mp hm).1.1
  have hh := B.sum_label B.hf hv Y
  rw [← sum_sdiff ht] at hh
  rw [eq_neg_of_add_eq_zero_right hh]
  apply neg_mem
  apply sum_mem
  intro m hm
  obtain ⟨hr,he⟩ := mem_sdiff.mp hm
  have hs := Set.mem_toFinset.mp hr
  by_cases hn : m ∈ B.planePart
  · exact smul_mem _ _ (B.point_in hv hn)
  have hz : B.flag f m = 0 := not_not.mp fun ht =>
    he (Set.mem_toFinset.mpr ⟨⟨hs,hn⟩,(B.flag_live B.hf hs).mp ht⟩)
  rw [FiveLeaves.transit,hz,dy,vecMulVec_zero,smul_zero]
  exact zero_mem _

theorem single_in (hm : B.FreeAt m) (hv : v ∈ P) : B.transit f m v ∈ B.channel := by
  obtain ⟨Y,hy,he⟩ := B.clear hm
  have ht := B.sum_in hv Y
  rw [sum_eq_single_of_mem m (Set.mem_toFinset.mpr hm.1)] at ht
  · exact (B.channel.smul_mem_iff hy).mp ht
  intro n hn hn'
  rw [he _ (Set.mem_toFinset.mp hn) hn',zero_smul]

theorem projected_sum (hv : v ∈ P) (Y : M F₃) :
    (∑ m ∈ B.ridge.toFinset, (trace (b m*Y) * (B.sample m ⬝ᵥ v)) • B.flag f m) ∈
      B.projected := by
  rw [← B.image]
  refine ⟨_,B.sum_in hv Y,?_⟩
  rw [map_sum]
  apply sum_congr rfl
  intro m _
  rw [map_smul,FiveLeaves.transit,scan_value,dotProduct_mulVec,mul_smul]

theorem free_off (hm : B.FreeAt m) (he : B.flag f m ∉ B.projected) : B.off m := by
  intro v hv
  by_contra hn
  apply he
  refine (B.projected.smul_mem_iff hn).mp ?_
  rw [← B.image]
  exact ⟨_,B.single_in hm hv,by rw [FiveLeaves.transit,scan_value,dotProduct_mulVec]⟩

end Band

end

section

variable {K I : Type} [Field K] [Fintype I] {A Z C N : Space K I}
    {x y z w u v : I → K} {i j k l r : I}
variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I}

open Side

variable {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {f x y z v : V F₃} {m n o : I}

namespace Band

variable (B : Band a b c P s i k f x z)

abbrev Adjusted (B : Band a b c P s i k f x z) (G : V F₃ →ₗ[F₃] V F₃) :=
  B.Aligned f (dy z x) (G.comp (scan x))

theorem response (hv : v ∈ P) (Y : M F₃) (G : V F₃ →ₗ[F₃] V F₃) (hG : B.Adjusted G) :
    (∑ m ∈ B.ridge.toFinset, (trace (b m*Y) * (B.sample m ⬝ᵥ v)) •
      (c m *ᵥ z - G (B.flag f m))) = trace (dy z x * Y) • v := by
  have ht := B.aligned_sum B.hf hv hG Y
  rw [← ht]
  have hs : B.ridge.toFinset ⊆ B.regular.toFinset :=
    fun m hm => Set.mem_toFinset.mpr (Set.mem_toFinset.mp hm).1
  refine Eq.trans ?_ (sum_subset hs ?_)
  · apply sum_congr rfl
    intro m _
    rw [dy_project,mulVec_smul,LinearMap.comp_apply,FiveLeaves.transit,scan_value,map_smul,
      ← smul_sub,dotProduct_mulVec,mul_smul]
  intro m hm he
  have hr := Set.mem_toFinset.mp hm
  have hz : B.flag f m = 0 := not_not.mp fun ht =>
    he (Set.mem_toFinset.mpr ⟨hr,(B.flag_live B.hf hr.1).mp ht⟩)
  rw [FiveLeaves.transit,hz,show dy (a m *ᵥ v) 0 = 0 from vecMulVec_zero _,map_zero,sub_zero]
  have ht : m ∈ B.spare := ⟨hr,fun h => he (Set.mem_toFinset.mpr ⟨hr,h⟩)⟩
  have hh : dy z x *ᵥ a m *ᵥ v ∈ B.target m :=
    B.in_target ht B.corner_in (show a m *ᵥ v ∈ B.source m from ⟨_,hv,rfl⟩)
  rw [show c m *ᵥ _ = 0 from hh,smul_zero]

include B in
theorem avoids (w : V F₃) :
    ∃ v ∈ P, v ≠ 0 ∧ w ⬝ᵥ v = 0 := by
  let L := dotProductBilin F₃ F₃ w
  have he := dim_map L P
  have hh := (P.map L).finrank_le
  rw [finrank_self] at hh
  rw [B.plane] at he
  change finrank F₃ (P.map L) + finrank F₃ (P ⊓ L.ker : Lines F₃) = 2 at he
  obtain ⟨v,hv,hv0⟩ := nonzero_of_dim (A := P ⊓ L.ker) (by omega)
  exact ⟨v,hv.1,hv0,hv.2⟩

include B in
theorem corner_nonzero : dy z x ≠ 0 := dy_ne B.zlive B.xlive

theorem drop (hm : m ∈ B.ridge) (hn : n ∈ B.ridge) (hmn : m ≠ n) :
    (B.ridge \ {m,n}).ncard + 2 = B.ridge.ncard := by
  have ht : {m,n} ⊆ B.ridge := Set.insert_subset hm (Set.singleton_subset_iff.mpr hn)
  rw [← Set.ncard_pair hmn]
  exact Set.ncard_sdiff_add_ncard_of_subset ht

end Band

end

section

variable {K I : Type} [Field K] [Fintype I] {A Z B C N : Space K I}
    {x y z w u v : I → K} {i j k l r : I}
variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I}

open Side

variable {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {f x y z v : V F₃} {m n o : I}

namespace Band

variable (B : Band a b c P s i k f x z)

theorem pin_at (G : V F₃ →ₗ[F₃] V F₃) (hG : B.Adjusted G) (hm : m ∈ B.ridge)
    (hn : n ∈ B.ridge) (hmn : m ≠ n)
    (hbad : B.ridge.ncard = 2 ∨ B.flag f m ∉ B.projected) :
    b n ∈ F₃ ∙ dy z x := by
  have hh := B.drop hm hn hmn
  obtain ⟨o,ho,h2⟩ : ∃ o : I, B.ridge \ {m,n} ⊆ {o} ∧ (o = m ∨ B.flag f m ∉ B.projected) := by
    by_cases h : B.ridge.ncard = 2
    · exact ⟨m,⟨by rw [(Set.ncard_eq_zero (Set.toFinite _)).mp (show (B.ridge \ {m,n}).ncard = 0 by omega)];
                   exact Set.empty_subset _,Or.inl rfl⟩⟩
    have := B.at_most_three
    obtain ⟨o,ho⟩ := Set.ncard_eq_one.mp (show (B.ridge \ {m,n}).ncard = 1 by omega)
    exact ⟨o,ho.le,Or.inr (hbad.resolve_left h)⟩
  obtain ⟨v,hv,hv0,he⟩ := B.avoids (B.sample o)
  have he' : dy z x ∈ F₃ ∙ b n := by
    rw [← perp_perp (F₃ ∙ b n)]
    refine mem_perp.mpr fun Y hY => ?_
    have hw : trace (b n * Y) = 0 := by
      rw [trace_mul_comm];exact mem_perp.mp hY _ (mem_span_singleton_self _)
    have hz : ∀ j ∈ B.ridge.toFinset, j ≠ m → trace (b j * Y) * (B.sample j ⬝ᵥ v) = 0 := by
      intro j hj hj'
      by_cases hjn : j = n
      · rw [hjn,hw,zero_mul]
      have hjo : j = o := ho ⟨Set.mem_toFinset.mp hj,fun h => h.elim hj' hjn⟩
      rw [hjo,he,mul_zero]
    have hu : trace (b m * Y) * (B.sample m ⬝ᵥ v) = 0 := by
      rcases h2 with rfl|h2
      · rw [he,mul_zero]
      by_contra ht
      apply h2
      have hh := B.projected_sum hv Y
      rw [sum_eq_single_of_mem m (Set.mem_toFinset.mpr hm) (fun j hj h => by
        rw [hz j hj h,zero_smul])] at hh
      exact (B.projected.smul_mem_iff ht).mp hh
    have ht := B.response hv Y _ hG
    rw [sum_eq_single_of_mem m (Set.mem_toFinset.mpr hm) (fun j hj h => by
      rw [hz j hj h,zero_smul]),hu,zero_smul] at ht
    exact (smul_eq_zero.mp ht.symm).resolve_right hv0
  obtain ⟨r,hr⟩ := mem_span_singleton.mp he'
  have hr0 : r ≠ 0 := fun h => B.corner_nonzero (hr.symm.trans (by rw [h,zero_smul]))
  exact mem_span_singleton.mpr ⟨r⁻¹,by rw [← hr,inv_smul_smul₀ hr0]⟩

theorem pinned (G : V F₃ →ₗ[F₃] V F₃) (hG : B.Adjusted G) (hm : m ∈ B.ridge)
    (hbad : B.flag f m ∉ B.projected) : B.FreeAt m := by
  have he : hull b (B.ridge \ {m}) ≤ F₃ ∙ dy z x :=
    hull_le.mpr fun n hn => B.pin_at _ hG hm hn.1 (Ne.symm hn.2) (Or.inr hbad)
  refine ⟨hm,fun h => ?_⟩
  have hh : hull b B.ridge ≤ F₃ ∙ dy z x := by
    refine hull_le.mpr fun n hn => he ?_
    by_cases hnm : n = m
    · exact hnm.symm ▸ h
    exact mem_hull _ ⟨hn,hnm⟩
  have hx : width b B.ridge ≤ 1 := (finrank_mono hh).trans (finrank_span_singleton B.corner_nonzero).le
  rw [B.load] at hx
  omega

theorem required (G : V F₃ →ₗ[F₃] V F₃) (hG : B.Adjusted G) :
    B.ridge.ncard = 3 ∧ finrank F₃ B.projected = 1 := by
  have hh : ¬ (B.ridge.ncard = 2 ∨ finrank F₃ B.projected = 0) := by
    intro ht
    have hh : hull b B.ridge ≤ F₃ ∙ dy z x := by
      refine hull_le.mpr fun n hn => ?_
      obtain ⟨m,o,hm,ho,hmo⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp B.two
      have ha (m : I) (hm : m ∈ B.ridge) (hmn : m ≠ n) : b n ∈ F₃ ∙ dy z x := by
        apply B.pin_at _ hG hm hn hmn
        refine ht.imp_right fun ht => ?_
        rw [Submodule.finrank_eq_zero.mp ht,mem_bot]
        exact (B.flag_live B.hf hm.1.1).mpr hm.2
      by_cases h : m = n
      · exact ha _ ho (h ▸ hmo.symm)
      exact ha _ hm h
    have hx : width b B.ridge ≤ 1 :=
      (finrank_mono hh).trans (finrank_span_singleton B.corner_nonzero).le
    rw [B.load] at hx
    omega
  have := B.two
  have := B.at_most_three
  have := B.projected_dim
  have := B.cost
  omega

theorem free_pair (h : B.ridge.ncard = 2) (hm : m ∈ B.ridge) : B.FreeAt m := by
  refine ⟨hm,fun he => ?_⟩
  have hh : hull b B.ridge ≤ hull b (B.ridge \ {m}) := by
    refine hull_le.mpr fun n hn => ?_
    by_cases hnm : n = m
    · exact hnm.symm ▸ he
    exact mem_hull _ ⟨hn,hnm⟩
  have hx : width b B.ridge ≤ (B.ridge \ {m}).ncard := (finrank_mono hh).trans (width_le _ _)
  rw [B.load,Set.ncard_sdiff_singleton_of_mem hm,h] at hx
  omega

abbrev blind (B : Band a b c P s i k f x z) := B.upper ⊓ (scan x).ker

theorem upper_rank : finrank F₃ B.projected + finrank F₃ B.blind = finrank F₃ B.upper :=
  dim_map (scan x) B.upper

theorem blind_small : finrank F₃ B.blind ≤ 1 := by
  by_cases hh : finrank F₃ B.projected = 0
  · have := B.upper_rank
    rw [B.upper_hit hh,finrank_bot] at this
    omega
  have := B.upper_rank
  have := B.budget
  omega

section

variable {F : M F₃ →ₗ[F₃] V F₃}

theorem corner_map : ∃ F, B.Aligned f (dy z x) F := by
  refine B.interpolate B.hf ?_
  exact hull_mono b (show B.ridge ⊆ B.regular from Set.inter_subset_left) B.corner_in

theorem lean_lower (hF : B.Aligned f (dy z x) F) : B.lower ≤ F.ker := by
  refine hull_le.mpr fun m hm => ?_
  rw [LinearMap.mem_ker,hF m hm.1.1,FiveLeaves.response,dy_project,B.kills hm,zero_smul,mulVec_zero]

theorem cut {X : M F₃} (hX : X ∈ B.channel) (h0 : (scan x) X = 0) :
    ∃ U ∈ B.lower, ∃ V ∈ B.blind, U + V = X := by
  rw [B.part] at hX
  obtain ⟨U,hu,V,hv,rfl⟩ := Submodule.mem_sup.mp hX
  rw [map_add,show scan x U = 0 from B.lower_drop hu,zero_add] at h0
  exact ⟨U,hu,V,⟨hv,h0⟩,rfl⟩

theorem adapt (hF : B.Aligned f (dy z x) F) (hh : B.blind ≤ F.ker) :
    ∃ G, B.Adjusted G := by
  have he : B.channel ⊓ (scan x).ker ≤ F.ker := by
    intro X hX
    obtain ⟨U,hu,V,hv,rfl⟩ := B.cut hX.1 hX.2
    exact add_mem (B.lean_lower hF hu) (hh hv)
  obtain ⟨G,hG⟩ := factor_part (scan x) F B.channel he
  refine ⟨G,fun m hm => ?_⟩
  rw [LinearMap.comp_apply,hG _ (mem_hull _ hm),hF _ hm]

theorem blind_tight (h : B.blind ≠ ⊥) :
    B.ridge.ncard = 2 ∧ finrank F₃ B.upper = 2 ∧ finrank F₃ B.projected = 1 := by
  have he : finrank F₃ B.blind ≠ 0 := mt Submodule.finrank_eq_zero.mp h
  have hp : finrank F₃ B.projected ≠ 0 := by
    intro hh
    have := B.upper_rank
    rw [B.upper_hit hh,finrank_bot] at this
    omega
  have := B.upper_rank
  have := B.cost
  have := B.two
  omega

theorem blind_injects (hF : B.Aligned f (dy z x) F) : Disjoint B.blind F.ker := by
  by_cases h : B.blind = ⊥
  · rw [h];exact disjoint_bot_left
  have hh : ¬ B.blind ≤ F.ker := by
    intro hh
    obtain ⟨G,hG⟩ := B.adapt hF hh
    have := (B.blind_tight h).1
    have := (B.required _ hG).1
    omega
  apply disjoint_iff.mpr
  apply Submodule.finrank_eq_zero.mp
  have : finrank F₃ (B.blind ⊓ F.ker : Family F₃) < finrank F₃ B.blind :=
    finrank_lt_finrank_of_lt (inf_lt_left.mpr hh)
  have := B.blind_small
  omega

theorem choose : finrank F₃ B.lower ≤ 2 ∧ ∃ m, B.FreeAt m ∧ B.off m := by
  by_cases h : B.blind = ⊥
  · obtain ⟨F,hF⟩ := B.corner_map
    obtain ⟨G,hG⟩ := B.adapt hF (h ▸ bot_le)
    obtain ⟨hr,hp⟩ := B.required _ hG
    obtain ⟨m,hm,he⟩ := B.signal_label hp.le (Or.inl hr)
    have ht := B.pinned _ hG hm he
    have := B.projected_dim
    have := B.sum_rank
    have := B.total
    exact ⟨by omega,m,ht,B.free_off ht he⟩
  obtain ⟨hr,hu,hp⟩ := B.blind_tight h
  obtain ⟨m,hm,he⟩ := B.signal_label hp.le (Or.inr hu.ge)
  have ht := B.free_pair hr hm
  have := B.sum_rank
  have := B.total
  exact ⟨by omega,m,ht,B.free_off ht he⟩

end

theorem match_plane (hm : B.FreeAt m) (h0 : B.off m) : B.source m = B.source i := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v,hv,rfl⟩
    apply (B.absent _).mp
    change x ⬝ᵥ a m *ᵥ v = 0
    rw [dotProduct_mulVec];exact h0 v hv
  rw [B.source_dim hm.1.1,B.source_dim B.hi.1]

theorem corner_killed (hm : B.FreeAt m) (h0 : B.off m)
    {F : M F₃ →ₗ[F₃] V F₃} (hF : B.Aligned f (dy z x) F) :
    ∀ v ∈ P, F (B.transit f m v) = 0 := by
  obtain ⟨Y,hy,he⟩ := B.full_clear hm
  let t := -(trace (b m*Y))⁻¹ * trace (dy z x*Y)
  have heq : ∀ v ∈ P, F (B.transit f m v) = t • v := by
    intro v hv
    have hh := B.aligned_sum B.hf hv hF Y
    rw [sum_eq_single_of_mem m (Set.mem_toFinset.mpr hm.1.1),dy_project,dotProduct_mulVec,
        h0 v hv,zero_smul,mulVec_zero,zero_sub] at hh
    · unfold t
      rw [mul_smul,← hh,neg_smul,inv_smul_smul₀ hy,neg_neg]
    intro n hn hn'
    rw [he _ (Set.mem_toFinset.mp hn) hn',zero_smul]
  have ht : t = 0 := by
    by_contra ht
    have hl : P ≤ B.blind.map F := by
      intro v hv
      apply ((B.blind.map F).smul_mem_iff ht).mp
      rw [← heq v hv]
      have hh : scan x (B.transit f m v) = 0 := by
        rw [FiveLeaves.transit,scan_value,dotProduct_mulVec,h0 v hv,zero_smul]
      obtain ⟨U,hu,V,hV,h⟩ := B.cut (B.single_in hm hv) hh
      refine ⟨_,hV,?_⟩
      rw [← h,map_add,show F U = 0 from B.lean_lower hF hu,zero_add]
    have := (finrank_mono hl).trans ((Submodule.finrank_map_le _ _).trans B.blind_small)
    rw [B.plane] at this
    omega
  intro v hv
  rw [heq v hv,ht,zero_smul]

theorem single_lower (hm : B.FreeAt m) (h0 : B.off m) (hv : v ∈ B.source i) :
    dy v (B.flag f m) ∈ B.lower := by
  obtain ⟨F,hF⟩ := B.corner_map
  rw [← B.match_plane hm h0] at hv
  obtain ⟨v,hv,rfl⟩ := hv
  have hh : scan x (B.transit f m v) = 0 := by
    rw [FiveLeaves.transit,scan_value,dotProduct_mulVec,h0 v hv,zero_smul]
  obtain ⟨U,hu,V,hV,h⟩ := B.cut (B.single_in hm hv) hh
  have hm' := B.corner_killed hm h0 hF v hv
  rw [← h,map_add,show F U = 0 from B.lean_lower hF hu,zero_add] at hm'
  have he : V = 0 := Submodule.disjoint_def.mp (B.blind_injects hF) _ hV hm'
  change B.transit f m v ∈ _
  rw [← h,he,add_zero]
  exact hu

theorem match_lower (hl : finrank F₃ B.lower ≤ 2) (hm : B.FreeAt m) (h0 : B.off m) :
    B.lower = (B.source i).map (rowFan (B.flag f m)) := by
  have he : Function.Injective (rowFan (B.flag f m)) := by
    intro u v hh
    obtain ⟨w,hw⟩ := dual_vector ((B.flag_live B.hf hm.1.1.1).mpr hm.1.2)
    have ht := congrArg (fun X => X *ᵥ w) hh
    simpa [rowFan_apply,dy_project,hw] using ht
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v,hv,rfl⟩
    rw [rowFan_apply]
    exact B.single_lower hm h0 hv
  rw [dim_inj _ _ he,B.source_dim B.hi.1]
  exact hl

theorem catches_row (hl : finrank F₃ B.lower ≤ 2) (hm : B.FreeAt m) (h0 : B.off m)
    (hn : n ∈ B.below i) : B.flag f m ∈ F₃ ∙ B.flag f n := by
  have ht : B.joint f n ∈ B.lower := mem_hull _ hn
  rw [B.match_lower hl hm h0] at ht
  obtain ⟨v,hv,hv'⟩ := ht
  obtain ⟨w,hw⟩ := dual_vector (B.point hn.1.1.1).2
  have he := congrArg (scan w) hv'.symm
  rw [FiveLeaves.joint,scan_value,dotProduct_comm,hw,one_smul,rowFan_apply,scan_value] at he
  exact Twin.other_eq ((B.flag_live B.hf hn.1.1.1).mpr hn.1.2) (mem_span_singleton.mpr ⟨_,he.symm⟩)

theorem catches_point (hm : B.FreeAt m) (h0 : B.off m) :
    ∃ n ∈ B.below i, b k *ᵥ B.lead n ≠ 0 := by
  by_contra! h
  have he (X : M F₃) (hX : X ∈ B.lower) : b k * X = 0 := by
    induction hX using span_induction with
    | mem X hX =>
      obtain ⟨n,hn,rfl⟩ := hX
      rw [FiveLeaves.joint,dy,mul_vecMulVec,h _ hn,zero_vecMulVec]
    | zero => rw [Matrix.mul_zero]
    | add U V _ _ hU hV => rw [Matrix.mul_add,hU,hV,add_zero]
    | smul r U _ hU => rw [Matrix.mul_smul,hU,smul_zero]
  obtain ⟨v,hv,hv',hv0⟩ := B.corner B.hi B.hk B.hik
  have ht := he _ (B.single_lower hm h0 hv)
  rw [dy,mul_vecMulVec] at ht
  exact dy_ne (fun h => B.chosen B.hk v hv' hv0 (by rw [h];exact zero_mem _))
    ((B.flag_live B.hf hm.1.1.1).mpr hm.1.2) ht

end Band

end

variable {K I : Type} [Field K] [Fintype I] {A Z C N : Space K I}
    {x y z w u v : I → K} {i j k l r : I}
variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I}

open Side

variable {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {f x y z v : V F₃} {m n o : I}

namespace Band

variable (B : Band a b c P s i k f x z)

theorem compare_one (hm : B.FreeAt m) (hv : v ∈ P) (he : a m *ᵥ v = B.lead n)
    (hn : n ∈ B.below i) {r : F₃} (hr : r • B.flag f n = B.flag f m)
    (ho : o ∈ B.regular) :
    c m *ᵥ b o *ᵥ B.lead n - r • (c n *ᵥ b o *ᵥ B.lead n) = if o = m then v else 0 := by
  obtain ⟨F,hF⟩ := B.interpolate B.hf (mem_hull _ ho)
  have ht := B.single hm hv ho hF
  have ha : B.transit f m v = r • B.joint f n := by
    rw [FiveLeaves.transit,he,← hr,FiveLeaves.joint,dy,vecMulVec_smul]
  rw [ha,map_smul,hF _ hn.1.1,he] at ht
  exact ht

include B in
theorem impossible : False := by
  obtain ⟨hl,m,hm,h0⟩ := B.choose
  obtain ⟨n,hn,he⟩ := B.catches_point hm h0
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (B.catches_row hl hm h0 hn)
  have ht := B.le_face hn.2 (B.point hn.1.1.1).1
  obtain ⟨d,hd⟩ := mem_span_singleton.mp (Twin.line_of_mem (B.target_small B.hi)
    (B.other_spare B.hi B.hk.1 B.hik.symm ht) he
    (B.other_spare B.hi hm.1.1 (B.ridge_ne B.hi hm.1) ht))
  rw [← B.match_plane hm h0] at ht
  obtain ⟨v,hv,hv'⟩ := ht
  change a m *ᵥ v = _ at hv'
  have hu := B.compare_one hm hv hv' hn hr B.hk.1
  rw [ite_eq_right (B.ridge_ne B.hk hm.1).symm] at hu
  have hw := B.compare_one hm hv hv' hn hr hm.1.1
  rw [ite_eq_left rfl,← hd,mulVec_smul,mulVec_smul,smul_comm r d,← smul_sub,hu,smul_zero] at hw
  exact (B.point hn.1.1.1).2 (hv'.symm.trans (by rw [← hw,mulVec_zero]))

end Band

namespace FiveLeaves

variable (D : FiveLeaves a b c P s)

theorem no_pair (hi : i ∈ D.spare) (hk : k ∈ D.spare) (hik : i ≠ k)
    (hh : 2 ≤ readWidth b D.floor (D.below i)) : False := by
  obtain ⟨z,x,hz,hx,_,hx',he⟩ := D.one_axis hi hk hik
  obtain ⟨f,_,hf⟩ := line_shape (show finrank F₃ (normal P) = 1 from by
    have := normal_dim P;have := D.plane;omega)
  exact Band.impossible (a := a) (b := b) (c := c) (P := P) (s := s)
    (i := i) (k := k) (f := f) (x := x) (z := z) ⟨D,hi,hk,hik,hf,hx,hz,hx',he,hh⟩

theorem one_spare : D.spare.ncard ≤ 1 := by
  by_contra! h
  obtain ⟨i,k,hi,hk,hik⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp h
  rcases D.choose_plane hi hk hik with h|h
  · exact D.no_pair hi hk hik h
  exact D.no_pair hk hi hik.symm h

end FiveLeaves

end

end Lemmata.MatmulRank23.Ternary.Splice
