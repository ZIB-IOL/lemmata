module

public import Lemmata.MaximumRatioAugmentation.LowerRows
public import Lemmata.MaximumRatioAugmentation.Dimensions

@[expose] public section

namespace Lemmata.MaximumRatioAugmentation.Arithmetic
open Finset

def points {n : ℕ} (x : ℕ → Vertex n) (K : ℕ) := (range (K+1)).image x
variable {n m q : ℕ} {x : ℕ → Vertex n} {c : Fin n → ℤ}

lemma Geometry.next_max (g : Geometry m q x c) (hm : 12≤m) {i : ℕ} (hi : i<H m*q) :
    RatioMax (points x (H m*q)) c (x i) (x (i+1)) := by
  have ord := g.ordered hm
  have hp := ord (a:=⟨i,by omega⟩) (b:=⟨i+1,by omega⟩) (by exact Nat.lt_succ_self i)
  change objective c (x i) < objective c (x (i+1)) at hp
  refine ⟨mem_image.mpr ⟨i+1,mem_range.mpr (by omega),rfl⟩,sub_pos.mpr hp,?_⟩
  intro z hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  have bound : j≤H m*q := by have := mem_range.mp hj; omega
  by_cases h : i<j
  · have := (g.row hm h bound).1; unfold margin at this; omega
  · have hh := ord.monotone (a:=⟨j,by omega⟩) (b:=⟨i,by omega⟩) (by exact le_of_not_gt h)
    have hz' : gain c (x i) (x j) ≤ 0 := sub_nonpos.mpr hh
    exact (mul_nonpos_of_nonpos_of_nonneg hz' (by positivity)).trans (mul_nonneg (sub_pos.mpr hp).le (by positivity))

lemma Geometry.max_iff (g : Geometry m q x c) (hm : 12≤m) {i j : ℕ} (hi : i<H m*q) (hj : j≤H m*q) :
    RatioMax (points x (H m*q)) c (x i) (x j) ↔ Allowed (H m) i j := by
  have nx := g.next_max hm hi
  have ord := g.ordered hm
  constructor
  · intro step
    have hg := step.2.1
    have hlt : i<j := by
      by_contra! h
      exact (not_lt.mpr (ord.monotone (a:=⟨j,by omega⟩) (b:=⟨i,by omega⟩) h)) (sub_pos.mp hg)
    apply (g.row hm hlt hj).2.mp
    have h := step.2.2 _ nx.1; have h' := (g.row hm hlt hj).1
    unfold margin at *; omega
  · intro a
    have hlt : i<j := by rcases a.1 with h|h <;> omega
    have eq := (g.row hm hlt hj).2.mpr a
    have hp : 0<gain c (x i) (x j) := sub_pos.mpr (ord (a:=⟨i,by omega⟩) (b:=⟨j,by omega⟩) hlt)
    have dp : 0 < (hamming (x i) (x (i+1)) : ℤ) := by
      exact_mod_cast hamming_pos (fun he => (ne_of_gt nx.2.1) (by simp [gain,he]))
    refine ⟨mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩,hp,?_⟩
    intro z hz
    have best := nx.2.2 z hz
    unfold margin at eq
    apply le_of_mul_le_mul_left ?_ dp
    nlinarith only [mul_le_mul_of_nonneg_right best (show 0≤(hamming (x i) (x j):ℤ) by positivity),
      congrArg (fun u : ℤ => u * hamming (x i) z) (sub_eq_zero.mp eq)]

/-- Lift an actual terminal execution to the unique indices of the arithmetic sequence. -/
theorem Geometry.indices (g : Geometry m q x c) (hm : 12≤m) {N : ℕ} (y : ℕ → Vertex n)
    (start : y 0=x 0) (steps : ∀ k<N, RatioMax (points x (H m*q)) c (y k) (y (k+1)))
    (stop : ∀ z ∈ points x (H m*q), objective c z ≤ objective c (y N)) :
    ∃ p : ℕ → ℕ, p 0=0 ∧ p N=H m*q ∧ (∀ k≤N, y k=x (p k)) ∧ ∀ k<N, Allowed (H m) (p k) (p (k+1)) := by
  classical
  let K := H m*q
  have mem (k : ℕ) (hk:k≤N) : y k∈points x K := by
    cases k with
    | zero => rw [start]; exact mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩
    | succ k => exact (steps k (by omega)).1
  have ind (k : ℕ) : ∃ i : Fin (K+1), k≤N → y k=x i := by
    by_cases h : k≤N
    · obtain ⟨i,hi,he⟩ := mem_image.mp (mem k h)
      exact ⟨⟨i,mem_range.mp hi⟩,fun _ => he.symm⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  let idx (k : ℕ) := (ind k).choose
  have he (k : ℕ) (hk:k≤N) : y k=x (idx k) := (ind k).choose_spec hk
  have ord := g.ordered hm
  have first : (idx 0).val=0 := by
    have h : idx 0=0 := ord.injective (congrArg (objective c) ((he 0 (Nat.zero_le _)).symm.trans start))
    exact congrArg Fin.val h
  have last : (idx N).val=K := by
    have h := stop (x K) (mem_image.mpr ⟨K,mem_range.mpr (by omega),rfl⟩)
    rw [he N le_rfl] at h
    have hlo : (⟨K,by omega⟩ : Fin (K+1)) ≤ idx N := ord.le_iff_le.mp h
    exact le_antisymm (Nat.le_of_lt_succ (idx N).isLt) hlo
  refine ⟨fun k => (idx k).val,first,last,he,?_⟩
  intro k hk
  have h := steps k hk
  rw [he k hk.le,he (k+1) hk] at h
  have hlt : (idx k).val<(idx (k+1)).val := ord.lt_iff_lt.mp (sub_pos.mp h.2.1)
  have hj := (idx (k+1)).isLt
  exact (g.max_iff hm (hlt.trans_le (Nat.le_of_lt_succ hj)) (Nat.le_of_lt_succ hj)).mp h

/-- Lower bound on *any* terminal execution from the specified start. -/
theorem Geometry.forced_count (g : Geometry m q x c) (hm : 12≤m) {N : ℕ} (y : ℕ → Vertex n)
    (start : y 0=x 0) (steps : ∀ k<N, RatioMax (points x (H m*q)) c (y k) (y (k+1)))
    (stop : ∀ z ∈ points x (H m*q), objective c z ≤ objective c (y N)) : q*((3*m+1)/2) ≤ N := by
  obtain ⟨p,hs,he,_,hp⟩ := g.indices hm y start steps stop
  exact every_run_count (H:=H m) (by dsimp [H]; omega) p hs he hp

/-- Every stage endpoint is visited; consecutive endpoint visits are at least ceil(H/2) moves apart. -/
theorem Geometry.stage_visits (g : Geometry m q x c) (hm : 12≤m) {N : ℕ} (y : ℕ → Vertex n)
    (start : y 0=x 0) (steps : ∀ k<N, RatioMax (points x (H m*q)) c (y k) (y (k+1)))
    (stop : ∀ z ∈ points x (H m*q), objective c z ≤ objective c (y N)) :
    ∃ times : Fin (q+1) → ℕ, (∀ μ, times μ≤N ∧ y (times μ)=x (H m*μ)) ∧
      ∀ μ : Fin q, times μ.castSucc + ((H m+1)/2) ≤ times μ.succ := by
  obtain ⟨p,hs,he,hy,hp⟩ := g.indices hm y start steps stop
  have hH : 0<H m := by dsimp [H]; omega
  have ex (μ : Fin (q+1)) : ∃ k, H m*μ.val≤p k := ⟨N,he ▸ Nat.mul_le_mul_left _ (Nat.le_of_lt_succ μ.isLt)⟩
  let times (μ : Fin (q+1)) := Nat.find (ex μ)
  have bound (μ) : times μ≤N := Nat.find_min' (ex μ) (he ▸ Nat.mul_le_mul_left _ (Nat.le_of_lt_succ μ.isLt))
  have at_time (μ) : p (times μ)=H m*μ.val := by
    have hl := Nat.find_spec (ex μ)
    change H m*μ.val≤p (times μ) at hl
    rcases eq_zero_or_pos (times μ) with h|h
    · rw [h,hs] at hl ⊢; omega
    · have hlt : times μ-1<times μ := by omega
      have before := lt_of_not_ge (Nat.find_min (ex μ) hlt)
      have ss := hp (times μ-1) (hlt.trans_le (bound μ))
      rw [show times μ-1+1=times μ by omega] at ss
      exact le_antisymm (no_skipped_endpoint hH ss before) hl
  refine ⟨times,fun μ => ⟨bound μ,(hy _ (bound μ)).trans (congrArg x (at_time μ))⟩,?_⟩
  intro μ
  have hle : times μ.castSucc ≤ times μ.succ := Nat.find_min' (ex μ.castSucc) ((at_time μ.succ) ▸ Nat.mul_le_mul_left _ (Nat.le_succ μ.val))
  have speed {a b : ℕ} (hab:a≤b) (hb:b≤N) : p b≤p a+2*(b-a) := by
    induction b,hab using Nat.le_induction with
    | base => simp
    | succ k h ih =>
      have ss := (hp k (by omega)).1; have := ih (by omega)
      rcases ss with h|h <;> omega
  have hs' := speed hle (bound μ.succ)
  rw [at_time,at_time] at hs'; simp only [Fin.val_succ,Fin.val_castSucc,Nat.mul_add_one] at hs'; omega

end Lemmata.MaximumRatioAugmentation.Arithmetic
