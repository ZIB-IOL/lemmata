module

public import Lemmata.PerfectComm.Weighted.Cycles

/-! A weighted, fixed-density Rödl lemma. The unit s bounds all atoms.
At depth i a successful union doubles the guaranteed mass, while the
internal maximum degree increases by only s. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Weighted
open Finset Classical
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ} {U X Y : Finset α} {k l s : ℝ}

private def Pair (G : SimpleGraph α) (w : α → ℝ) (U : Finset α) (k s : ℝ) :=
  ∃ X ⊆ U, ∃ Y ⊆ U, Disjoint X Y ∧ k*s ≤ mass w X ∧ k*s ≤ mass w Y ∧
    (∀ x ∈ X, deg G w Y x ≤ s) ∧ (∀ y ∈ Y, deg G w X y ≤ s)

private def scale (k l : ℝ) := 100*k*k*(l+1)

private lemma scale_lb (hk : 1 ≤ k) (hl : 1 ≤ l) : 8*k + l ≤ scale k l := by
  unfold scale
  have hp : 0 ≤ k := by linarith
  have lower := mul_le_mul_of_nonneg_left hk hp
  have hl' := mul_le_mul_of_nonneg_right (show 1 ≤ k*k by linarith) (by linarith : 0 ≤ l)
  linarith

/-- A large set of vertices with too few neighbors in a large pool yields
a pair with small maximum cross degrees in both directions. -/
private lemma few_bad (nn : NN w) (atom : ∀ x ∈ U, w x ≤ s) (ps : 0 < s)
    (hk : 1 ≤ k) (hl : 1 ≤ l) (yu : Y ⊆ U) (hy : scale k l * s ≤ mass w Y)
    (no : ¬Pair G w U k s) :
    mass w (U.filter (fun x => deg G w Y x < l*s)) < 2*k*s := by
  have pk : 0 < k := by linarith
  have ks := mul_le_mul_of_nonneg_right hk ps.le
  by_contra! many
  obtain ⟨A,ab,al,ar⟩ := nn.trim (by positivity) many (fun x hx => atom x (mem_filter.mp hx).1)
  have au : A ⊆ U := ab.trans (filter_subset ..)
  have asz : mass w A ≤ 3*k*s := by linarith
  have cross (x) (hx : x ∈ A) : deg G w Y x ≤ l*s := (mem_filter.mp (ab hx)).2.le
  let B := Y.filter (fun y => s/(3*k) < deg G w A y)
  have by' : B ⊆ Y := filter_subset ..
  have bsz : mass w B ≤ 9*k*k*l*s := by
    have h := nn.cross (G:=G) (U:=B) (V:=A) (d:=s/(3*k)) (e:=l*s)
      (fun y yh => (mem_filter.mp yh).2.le)
      (fun x hx => (nn.dmono G by' x).trans (cross x hx))
    have he := h.trans (mul_le_mul_of_nonneg_right asz (mul_nonneg (by linarith) ps.le))
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 3*k)] at he
    apply le_of_mul_le_mul_right _ ps
    linarith only [he]
  let T := Y \ (A ∪ B)
  have tm : k*s ≤ mass w T := by
    have big := mul_le_mul_of_nonneg_right
      (show 4*k + 9*k*k*l ≤ scale k l by
        unfold scale
        have hh := mul_le_mul_of_nonneg_left hk pk.le
        have hh' : 0 ≤ k*k*l := mul_nonneg (by positivity) (by linarith)
        linarith) ps.le
    dsimp [T]
    linarith only [hy,big,nn.diff Y (A ∪ B),nn.join A B,bsz,asz]
  have tu : T ⊆ U := sdiff_subset.trans yu
  obtain ⟨D,dt,dl,dr⟩ := nn.trim (by positivity) tm (fun x hx => atom x (tu hx))
  have da (y) (hy' : y ∈ D) : deg G w A y ≤ s/(3*k) := by
    obtain ⟨yy,h⟩ := mem_sdiff.mp (dt hy')
    exact le_of_not_gt fun hgt => h (mem_union.mpr (.inr (mem_filter.mpr ⟨yy,hgt⟩)))
  let E := A.filter (fun x => s < deg G w D x)
  have ea : E ⊆ A := filter_subset ..
  have esz : mass w E ≤ s := by
    have h := nn.cross (G:=G) (U:=E) (V:=D) (d:=s) (e:=s/(3*k))
      (fun _ he => (mem_filter.mp he).2.le) (fun y hd => (nn.dmono G ea y).trans (da y hd))
    have hd := mul_le_mul_of_nonneg_right (show mass w D ≤ 3*k*s by linarith)
      (by positivity : 0 ≤ s/(3*k))
    apply le_of_mul_le_mul_right _ ps
    exact (h.trans hd).trans_eq (by field_simp)
  apply no
  refine ⟨A \ E,sdiff_subset.trans au,D,dt.trans tu,?_,?_,dl,?_,?_⟩
  · apply disjoint_left.mpr
    intro x ha hd
    exact (mem_sdiff.mp (dt hd)).2 (mem_union.mpr (.inl (mem_sdiff.mp ha).1))
  · linarith only [nn.diff A E,esz,ks,al]
  · intro x hx
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
    exact le_of_not_gt fun ht => hn (mem_filter.mpr ⟨ha,ht⟩)
  · intro y hd
    refine (nn.dmono G sdiff_subset y).trans ((da y hd).trans ?_)
    rw [div_le_iff₀ (by positivity : 0 < 3*k)]
    linarith

private lemma pick_four (nn : NN w) (atom : ∀ x ∈ U, w x ≤ s) (ps : 0 < s)
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hx : scale k l * s ≤ mass w X)
    (xu : X ⊆ U) (A B C D : SimpleGraph α)
    (a b c d : Finset α)
    (h₁ : a ⊆ U) (h₂ : b ⊆ U) (h₃ : c ⊆ U) (h₄ : d ⊆ U)
    (p₁ : scale k l * s ≤ mass w a) (p₂ : scale k l * s ≤ mass w b)
    (p₃ : scale k l * s ≤ mass w c) (p₄ : scale k l * s ≤ mass w d)
    (n₁ : ¬Pair A w U k s) (n₂ : ¬Pair B w U k s)
    (n₃ : ¬Pair C w U k s) (n₄ : ¬Pair D w U k s) :
    ∃ x ∈ X, l*s ≤ deg A w a x ∧ l*s ≤ deg B w b x ∧
      l*s ≤ deg C w c x ∧ l*s ≤ deg D w d x := by
  by_contra! h
  let bad (F : SimpleGraph α) (V : Finset α) := U.filter fun x => deg F w V x < l*s
  have sub : X ⊆ (bad A a ∪ bad B b) ∪ (bad C c ∪ bad D d) := by
    intro x hxx
    simp only [bad,mem_union,mem_filter,xu hxx,true_and]
    by_cases hA : deg A w a x < l*s
    · exact .inl (.inl hA)
    by_cases hB : deg B w b x < l*s
    · exact .inl (.inr hB)
    by_cases hC : deg C w c x < l*s
    · exact .inr (.inl hC)
    exact .inr (.inr (h x hxx (le_of_not_gt hA) (le_of_not_gt hB) (le_of_not_gt hC)))
  have he := nn.cover sub
  have big := mul_le_mul_of_nonneg_right
    (show 8*k ≤ scale k l by linarith [scale_lb hk hl]) ps.le
  have lo := he.trans (add_le_add (nn.join _ _) (nn.join _ _))
  dsimp only [bad] at lo
  linarith only [lo,hx,big,few_bad nn atom ps hk hl h₁ p₁ n₁,
    few_bad nn atom ps hk hl h₂ p₂ n₂,few_bad nn atom ps hk hl h₃ p₃ n₃,
    few_bad nn atom ps hk hl h₄ p₄ n₄]

private def tower (k : ℝ) := scale k (scale k (scale k (scale k 1)))

private lemma pair_step (h : No5 G) (nn : NN w) (atom : ∀ x ∈ U, w x ≤ s) (ps : 0 < s)
    (hk : 1 ≤ k) (hu : tower k * s ≤ mass w U) :
    Pair G w U k s ∨ Pair Gᶜ w U k s := by
  by_contra! hn
  obtain ⟨nr,nb⟩ := hn
  have step {t} (ht : 1 ≤ t) : 1 ≤ scale k t := by linarith [scale_lb hk ht]
  have h1 := step (le_refl 1)
  have h2 := step h1
  have h3 := step h2
  obtain ⟨a,_,a2,a3,a4,a5⟩ := pick_four nn atom ps hk h3 hu le_rfl
    G Gᶜ Gᶜ G U U U U le_rfl le_rfl le_rfl le_rfl hu hu hu hu nr nb nb nr
  let V₂ := nbr G U a
  let V₃ := nbr Gᶜ U a
  have s2 : V₂ ⊆ U := nbr_sub ..
  have s3 : V₃ ⊆ U := nbr_sub ..
  obtain ⟨b,hb,b3,b4,b5,_⟩ := pick_four nn atom ps hk h2 a2 s2
    G Gᶜ Gᶜ Gᶜ V₃ V₃ V₂ V₂ s3 s3 s2 s2 a3 a4 a5 a5 nr nb nb nb
  let W₃ := nbr G V₃ b
  let W₄ := nbr Gᶜ V₃ b
  let W₅ := nbr Gᶜ V₂ b
  have t3 : W₃ ⊆ U := (nbr_sub ..).trans s3
  have t4 : W₄ ⊆ U := (nbr_sub ..).trans s3
  have t5 : W₅ ⊆ U := (nbr_sub ..).trans s2
  obtain ⟨c,hc,c4,c5,_,_⟩ := pick_four nn atom ps hk h1 b3 t3
    G Gᶜ G Gᶜ W₄ W₅ W₄ W₅ t4 t5 t4 t5 b4 b5 b4 b5 nr nb nr nb
  let Z₄ := nbr G W₄ c
  let Z₅ := nbr Gᶜ W₅ c
  have r4 : Z₄ ⊆ U := (nbr_sub ..).trans t4
  have r5 : Z₅ ⊆ U := (nbr_sub ..).trans t5
  obtain ⟨d,hd,d5,_,_,_⟩ := pick_four nn atom ps hk (le_refl 1) c4 r4
    G G G G Z₅ Z₅ Z₅ Z₅ r5 r5 r5 r5 c5 c5 c5 c5 nr nr nr nr
  obtain ⟨e,he,de⟩ := pos_nbr (lt_of_lt_of_le (by simpa using ps : 0 < 1*s) d5)
  simp only [V₂,V₃,W₄,W₅,Z₅,mem_nbr] at hb hc hd he
  exact h a b c d e hb.2 hc.2 hd.2 de he.1.1.2.symm hc.1.2 hd.1.2 he.2
    hd.1.1.2.symm he.1.2.symm

private def Good (G : SimpleGraph α) (w : α → ℝ) (U : Finset α) (s : ℝ) (i : ℕ) :=
  ∃ X ⊆ U, 2^i*s ≤ mass w X ∧ Sparse G w X ((i+2 : ℝ)*s)

private lemma base (G : SimpleGraph α) (nn : NN w) (ps : 0 < s)
    (atom : ∀ x ∈ U, w x ≤ s) (h : s ≤ mass w U) : Good G w U s 0 := by
  obtain ⟨X,xu,xl,xh⟩ := nn.trim ps h atom
  exact ⟨X,xu,by simpa using xl,fun x _ => (nn.dle G X x).trans (by push_cast; linarith)⟩

private lemma merge {i : ℕ} (nn : NN w) (pair : Pair G w U k s)
    (B : Finset α → Prop) (go : ∀ X ⊆ U, k*s ≤ mass w X → Good G w X s i ∨ B X)
    (lift : ∀ X ⊆ U, B X → B U) :
    Good G w U s (i+1) ∨ B U := by
  obtain ⟨X,xu,Y,yu,dis,xm,ym,xy,yx⟩ := pair
  rcases go X xu xm with ⟨A,ax,al,ah⟩ | xb
  · rcases go Y yu ym with ⟨D,dy,dl,dh⟩ | yb
    · left
      refine ⟨A ∪ D,union_subset (ax.trans xu) (dy.trans yu),?_,?_⟩
      · have plus : mass w (A ∪ D) = mass w A + mass w D :=
          sum_union (dis.mono ax dy)
        rw [plus,pow_succ]
        linarith
      · intro x hx
        apply (nn.djoin G A D x).trans
        push_cast
        rcases mem_union.mp hx with ha | hd
        · linarith [ah x ha,(nn.dmono G dy x).trans (xy x (ax ha))]
        · linarith [dh x hd,(nn.dmono G ax x).trans (yx x (dy hd))]
    · exact Or.inr (lift _ yu yb)
  · exact Or.inr (lift _ xu xb)

private lemma lift_good {i : ℕ} (xu : X ⊆ U) (h : Good G w X s i) : Good G w U s i := by
  obtain ⟨A,ax,ha⟩ := h
  exact ⟨A,ax.trans xu,ha⟩

private def Rodl (i j : ℕ) :=
  ∃ k : ℝ, 1 ≤ k ∧ ∀ {α : Type} (G : SimpleGraph α) (w : α → ℝ) (U : Finset α)
    (s : ℝ), No5 G → NN w → 0 < s → (∀ x ∈ U, w x ≤ s) → k*s ≤ mass w U →
      Good G w U s i ∨ Good Gᶜ w U s j

private lemma rodl_aux (n i j : ℕ) (hn : i+j ≤ n) : Rodl i j := by
  induction n generalizing i j with
  | zero =>
    have hz : i = 0 := by omega
    subst i
    exact ⟨1,le_rfl,fun G w U s _ nn ps atom big =>
      .inl (base G nn ps atom (by simpa using big))⟩
  | succ m ih =>
    cases i with
    | zero =>
      exact ⟨1,le_rfl,fun G w U s _ nn ps atom big =>
        .inl (base G nn ps atom (by simpa using big))⟩
    | succ i =>
      cases j with
      | zero =>
        exact ⟨1,le_rfl,fun G w U s _ nn ps atom big =>
          .inr (base Gᶜ nn ps atom (by simpa using big))⟩
      | succ j =>
        obtain ⟨a,ha,left⟩ := ih i (j+1) (by omega)
        obtain ⟨b,hb,right⟩ := ih (i+1) j (by omega)
        let c := max a b
        have hc : 1 ≤ c := ha.trans (le_max_left _ _)
        have next {t} (ht : 1 ≤ t) : 1 ≤ scale c t := by linarith [scale_lb hc ht]
        refine ⟨tower c,next (next (next (next le_rfl))),?_⟩
        intro α G w U s h nn ps atom big
        rcases pair_step h nn atom ps hc big with red | blue
        · refine merge nn red (fun X => Good Gᶜ w X s (j+1)) ?_ (fun _ => lift_good)
          intro X xu xm
          exact left _ _ _ _ h nn ps (fun x hx => atom x (xu hx))
            ((mul_le_mul_of_nonneg_right (le_max_left a b) ps.le).trans xm)
        · apply Or.symm
          refine merge nn blue (fun X => Good G w X s (i+1)) ?_ (fun _ => lift_good)
          intro X xu xm
          exact (right _ _ _ _ h nn ps (fun x hx => atom x (xu hx))
            ((mul_le_mul_of_nonneg_right (le_max_right a b) ps.le).trans xm)).symm

/-- An absolute retained fraction for a fixed sparse degree threshold. -/
theorem rodl :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ {α : Type} (G : SimpleGraph α)
      (w : α → ℝ) (U : Finset α), No5 G → NN w → 0 < mass w U →
      ∃ V ⊆ U, ρ * mass w U ≤ mass w V ∧
        (Sparse G w V (mass w V / 10^9) ∨ Sparse Gᶜ w V (mass w V / 10^9)) := by
  obtain ⟨k,hk,go⟩ := rodl_aux 100 50 50 le_rfl
  have pk : 0 < k := by linarith
  refine ⟨1/k,by positivity,by rw [div_le_iff₀ pk]; linarith,?_⟩
  intro α G w U h nn pu
  let s := (1/k) * mass w U
  have ps : 0 < s := by unfold s; positivity
  by_cases atom : ∀ x ∈ U, w x ≤ s
  · have use {F : SimpleGraph α} (hs : Good F w U s 50) :
        ∃ V ⊆ U, s ≤ mass w V ∧ Sparse F w V (mass w V / 10^9) := by
      obtain ⟨V,vu,vl,vh⟩ := hs
      refine ⟨V,vu,by linarith,?_⟩
      exact vh.sub nn le_rfl (by push_cast; linarith)
    rcases go _ _ _ s h nn ps atom (by unfold s; field_simp; exact le_rfl) with red | blue
    · obtain ⟨V,vu,vl,vh⟩ := use red
      exact ⟨V,vu,vl,.inl vh⟩
    · obtain ⟨V,vu,vl,vh⟩ := use blue
      exact ⟨V,vu,vl,.inr vh⟩
  · push Not at atom
    obtain ⟨x,hx,gt⟩ := atom
    refine ⟨{x},singleton_subset_iff.mpr hx,by simpa [mass,s] using gt.le,.inl ?_⟩
    intro y hy
    have eq := mem_singleton.mp hy
    subst y
    have empty : nbr G {x} x = ∅ := by ext y; simp; rintro rfl; exact G.irrefl
    rw [deg,empty]
    simp only [mass,sum_empty,sum_singleton]
    exact div_nonneg (nn x) (by positivity)

end Lemmata.PerfectComm.Weighted
