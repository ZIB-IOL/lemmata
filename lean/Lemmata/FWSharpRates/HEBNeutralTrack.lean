module

public import Lemmata.FWSharpRates.HEBBand

@[expose] public section
namespace Lemmata.FWSharpRates
open Lemmata.FWCurvatureLB Set Filter Topology

private theorem HEBOneSafe.next_radius {short : Bool} {p a L k : ℝ} {z : ℝ × ℝ}
    (h : HEBOneSafe short p a L k z) :
    (hebNext short p a L z).1 ∈ Ioc (0:ℝ) z.1 := by
  obtain ⟨hz,_,hd,hγ,hm,_⟩ := h
  change 0<z.1*(1-_) ∧ z.1*(1-_)≤z.1
  exact ⟨mul_pos hz (sub_pos.mpr hm),
    mul_le_of_le_one_right hz.le (by linarith [mul_pos hγ.1 hd])⟩

/-- A two-step outward band selects one initial ordinate for an infinite, actual
    one-step recurrence. Both parities converge to the transverse fixed point. -/
theorem heb_neutral_tracked {short : Bool} {p a L C l r cap k : ℝ}
    (B : HEBNeutralBand short p a L C l r cap k) (hp : 1<p) (ha : 2≤a)
    (hC : 0<C) (hA : 0<1-C^conj p/p) (hfix : hebF short p L C = C)
    (u₀ : ℝ) (h₀ : u₀ ∈ Ioc (0:ℝ) cap) :
    ∃ u y : ℕ → ℝ, u 0 = u₀ ∧ y 0 ∈ Icc l r ∧ HEBRecurrence short p a L u y ∧
      Tendsto u atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 C) := by
  let J := Icc l r
  let X := Ioc (0:ℝ) cap
  let T := hebNext short p a L
  let realPair (z : X × J) : ℝ × ℝ := (z.1.val,z.2.val)
  have mem (z : X × J) : realPair z ∈ X ×ˢ J := ⟨z.1.property,z.2.property⟩
  have hpair : Continuous realPair := (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)
  have h2 : Continuous (fun z : X × J => T (T (realPair z))) :=
    B.cont.comp_continuous hpair mem
  have safe (z : X × J) := B.both (realPair z) (mem z)
  let R (z : X × J) : X := ⟨(T (T (realPair z))).1,
    (safe z).2.next_radius.1,
    (safe z).2.next_radius.2.trans ((safe z).1.next_radius.2.trans z.1.property.2)⟩
  let P (z : X × J) := (T (T (realPair z))).2
  have hr : Continuous R := h2.fst.subtype_mk _
  have hP : Continuous P := h2.snd
  obtain ⟨ue,ye,hu₀,trans⟩ := strip_orbit B.hlr R P hr hP
    (Or.inr (fun u => B.faces u u.property)) (⟨u₀,h₀⟩ : X)
  let E (n : ℕ) : ℝ × ℝ := realPair (ue n,ye n)
  have erec (n : ℕ) : E (n+1) = T (T (E n)) := by
    exact Prod.ext (congrArg Subtype.val (trans n).1) (trans n).2
  let path (n : ℕ) : ℝ × ℝ := if n%2=0 then E (n/2) else T (E (n/2))
  have pe (n : ℕ) : path (2*n) = E n := by simp [path]
  have po (n : ℕ) : path (2*n+1) = T (E n) := by
    simp [path,show (2*n+1)/2=n by omega]
  have ps (n : ℕ) : path (n+1) = T (path n) := by
    rcases Nat.even_or_odd' n with ⟨j,rfl|rfl⟩
    · rw [po,pe]
    · rw [show 2*j+1+1=2*(j+1) by omega,pe,po,erec]
  have psafe (n : ℕ) : HEBOneSafe short p a L k (path n) := by
    rcases Nat.even_or_odd' n with ⟨j,rfl|rfl⟩
    · rw [pe]; exact (safe (ue j,ye j)).1
    · rw [po]; exact (safe (ue j,ye j)).2
  let u (n : ℕ) := (path n).1
  let y (n : ℕ) := (path n).2
  have hstepu (n : ℕ) : u (n+1) = u n*(1-hebGamma short p a L (u n) (y n)*dD p (u n) (y n)) :=
    congrArg Prod.fst (ps n)
  have hstepy (n : ℕ) : y (n+1) = hebPhi short p a (2/L) (u n) (y n) :=
    congrArg Prod.snd (ps n)
  have orb : HEBRecurrence short p a L u y :=
    ⟨fun n => (psafe n).1,fun n => (psafe n).2.1,fun n => (psafe n).2.2.1,
      fun n => (psafe n).2.2.2.1,hstepu,hstepy,fun _ n => (psafe n).2.2.2.2.2.2⟩
  have hm : 0<a-2/p := by
    have := (div_lt_iff₀ (show 0<p by linarith)).mpr (show 2<2*p by linarith)
    linarith
  have ul : Tendsto u atTop (𝓝 0) := heb_radial_decay hm B.hk orb.upos (fun n => by
    have h := mul_le_mul_of_nonneg_right (psafe n).2.2.2.2.2.1
      (show 0 ≤ u n*u n^(a-2/p) by have := orb.upos n; positivity)
    rw [hstepu]
    change _ ≤ u n-u n*(1-(u n^(a-2/p)*hebMultiplier short p a (2/L) (u n) (y n))*dD p (u n) (y n))
    change _*(u n*u n^(a-2/p)) ≤ (_*_)*(u n*u n^(a-2/p)) at h
    nlinarith only [h])
  have tu : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    (strictMono_nat_of_lt_succ (fun n => by omega)).tendsto_atTop
  have ueven := ul.comp tu
  have ymem (n : ℕ) : y (2*n) ∈ Icc l r := by
    dsimp only [y]; rw [pe]; exact (ye n).property
  let H := fun y => hebF short p L (hebF short p L y)
  have err : Tendsto (fun n => y (2*(n+1))-H (y (2*n))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨t,ht,A⟩ := B.approx (ε/2) (by positivity)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (ueven.eventually (gt_mem_nhds ht))
    refine ⟨N,fun n hn => ?_⟩
    have h := A _ ⟨orb.upos _,(hN n hn).le⟩ _ (ymem n)
    change |(T (T (path (2*n)))).2-H (y (2*n))|≤ε/2 at h
    rw [Real.dist_eq,sub_zero]
    dsimp only [y] at h ⊢
    rw [pe,pe,erec]
    rw [pe] at h
    exact h.trans_lt (half_lt_self hε)
  have even := trapped_outward_tendsto (y := fun n => y (2*n)) B.contF2 ymem B.outward err
  have seq : SeqHyp (fun n => u (2*n)) (fun n => y (2*n)) C :=
    ⟨fun n => orb.upos _,ueven,fun n => orb.ypos _,even,hC⟩
  have odd : Tendsto (fun n => y (2*n+1)) atTop (𝓝 C) := by
    have L := hebPhi_limit (β := 2/L) seq hp ha hA short
    change Tendsto _ atTop (𝓝 (hebF short p _ C)) at L
    rw [hfix] at L
    exact L.congr' (Eventually.of_forall fun n => (hstepy _).symm)
  have yl : Tendsto y atTop (𝓝 C) := by
    rw [Metric.tendsto_atTop] at even odd ⊢
    intro ε hε
    obtain ⟨M,hM⟩ := even ε hε
    obtain ⟨N,hN⟩ := odd ε hε
    refine ⟨2*max M N,fun n hn => ?_⟩
    rcases Nat.even_or_odd' n with ⟨j,rfl|rfl⟩
    · exact hM j (by omega)
    · exact hN j (by omega)
  exact ⟨u,y,congrArg Subtype.val hu₀,(ye 0).property,orb,ul,yl⟩

end Lemmata.FWSharpRates
