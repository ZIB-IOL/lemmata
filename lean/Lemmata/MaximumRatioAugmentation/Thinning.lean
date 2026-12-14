module

public import Lemmata.MaximumRatioAugmentation.Padding
public import Lemmata.MaximumRatioAugmentation.LowerRuns

@[expose] public section

namespace Lemmata.MaximumRatioAugmentation.Arithmetic
open Finset

/-- An equal positive ratio to a global maximizer is again a global maximizer. -/
private lemma tied_best {n} {S : Finset (Vertex n)} {c : Fin n → ℤ} {x y z : Vertex n}
    (hy : RatioMax S c x y) (hz : z∈S) (hne : z≠x)
    (eq : gain c x z*hamming x y=gain c x y*hamming x z) : RatioMax S c x z := by
  have py : 0<(hamming x y:ℤ) := by exact_mod_cast hamming_pos (fun h => hy.2.1.ne' (by simp [gain,h]))
  have pz : 0<(hamming x z:ℤ) := by exact_mod_cast hamming_pos hne.symm
  have pos := mul_pos hy.2.1 pz; rw [←eq] at pos
  refine ⟨hz,pos_of_mul_pos_left pos py.le,?_⟩
  intro w hw
  apply le_of_mul_le_mul_left ?_ py
  nlinarith only [mul_le_mul_of_nonneg_right (hy.2.2 w hw) pz.le,congrArg (fun u : ℤ => u*hamming x w) eq]

variable {n m q : ℕ} {x : ℕ → Vertex n} {c : Fin n → ℤ}

noncomputable def thin (x : ℕ → Vertex n) (H K : ℕ) : Finset (Vertex n) := by
  classical exact ((range (K+1)).filter (kept H ·)).image x

/-- With a complete stage at the right boundary, there is a concrete, terminal,
long run on the thinned point set, strictly beating *every* other candidate. -/
theorem Geometry.thin_forced (g : Geometry m q x c) (hm : 12≤m) :
    ∃ (y : ℕ → Vertex n) (N : ℕ), y 0=x 0 ∧ q*((3*m+1)/2)=N ∧
      ForcedRatioRun (thin x (H m) (H m*q)) c y N := by
  classical
  let H' := H m; let K := H'*q
  have hH : 0<H' := by dsimp [H',H]; omega
  let next (i : ℕ) := if h : i<K ∧ kept H' i then (unique_kept_successor hH h.2).exists.choose else i
  let idx : ℕ → ℕ := fun k => next^[k] 0
  have iz : idx 0=0 := rfl
  have isucc (k : ℕ) : idx (k+1)=next (idx k) := Function.iterate_succ_apply' ..
  have spec (i : ℕ) (h : i<K) (hi : kept H' i) : Allowed H' i (next i) ∧ kept H' (next i) := by
    simpa [next,h,hi] using (unique_kept_successor hH hi).exists.choose_spec
  have inv (k : ℕ) : idx k≤K ∧ kept H' (idx k) ∧ min k K ≤ idx k := by
    induction k with
    | zero => simp [iz,kept]
    | succ k ih =>
      rw [isucc]
      by_cases endp : idx k=K
      · have ns : next (idx k)=K := by simp [next,endp]
        rw [ns]; exact ⟨le_rfl,endp ▸ ih.2.1,min_le_right ..⟩
      · have hlt : idx k<K := lt_of_le_of_ne ih.1 endp
        obtain ⟨a,b⟩ := spec _ hlt ih.2.1
        have mx := no_skipped_endpoint hH a (μ:=q) hlt
        refine ⟨mx,b,?_⟩; rcases a.1 with h|h <;> omega
  have ex : ∃ k, idx k=K := ⟨K,by have := inv K; simp at this; omega⟩
  let N := Nat.find ex
  have ends : idx N=K := Nat.find_spec ex
  have ltN (k) (hk:k<N) : idx k<K := lt_of_le_of_ne (inv k).1 (Nat.find_min ex hk)
  have allowed (k) (hk:k<N) : Allowed H' (idx k) (idx (k+1)) := by
    rw [isucc]; exact (spec _ (ltN _ hk) (inv k).2.1).1
  have mono : StrictMono (fun k : Fin (N+1) => idx k.val) := by
    apply Fin.strictMono_iff_lt_succ.mpr; intro k
    rcases (allowed k.val k.isLt).1 with h|h <;> change idx k.val < idx (k.val+1) <;> omega
  have ord := g.ordered hm
  have xinj (a b : ℕ) (ha:a≤K) (hb:b≤K) (he:x a=x b) : a=b :=
    congrArg Fin.val (ord.injective (a₁:=⟨a,Nat.lt_succ_of_le ha⟩) (a₂:=⟨b,Nat.lt_succ_of_le hb⟩) (congrArg (objective c) he))
  have mem (k) : x (idx k)∈thin x H' K := mem_image.mpr ⟨idx k,mem_filter.mpr ⟨mem_range.mpr (by have := (inv k).1; omega),(inv k).2.1⟩,rfl⟩
  have tally (k : ℕ) (hk:k≤N) : work H' (idx k)=k := by
    induction k with
    | zero => simp [iz,work]
    | succ k ih => rw [work_kept_step hH (inv k).2.1 (allowed k hk),ih (Nat.le_of_succ_le hk)]
  have cnt := tally N le_rfl
  rw [ends] at cnt
  have count : q*((H'+1)/2)=N := by simpa [work,K,Nat.mul_div_cancel_left _ hH] using cnt
  refine ⟨fun k => x (idx k), N, rfl,count,fun k _ => mem k,?_,?_,?_⟩
  · intro a ha b hb he
    exact congrArg Fin.val (mono.injective (a₁:=⟨a,Nat.lt_succ_of_le ha⟩) (a₂:=⟨b,Nat.lt_succ_of_le hb⟩) (xinj _ _ (inv a).1 (inv b).1 he))
  · intro k hk
    let i := idx k; let j := idx (k+1)
    have best := (g.max_iff hm (ltN _ hk) (inv (k+1)).1).mpr (allowed k hk)
    refine ⟨mem _,best.2.1,?_⟩
    intro z hz hzi hzj
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
    obtain ⟨hl,kl⟩ := mem_filter.mp hl
    have hlK : l≤K := Nat.le_of_lt_succ (mem_range.mp hl)
    have hzfull : x l∈points x K := mem_image.mpr ⟨l,hl,rfl⟩
    apply lt_of_le_of_ne (best.2.2 _ hzfull)
    intro eq
    have also := tied_best best hzfull hzi eq
    have al := (g.max_iff hm (ltN _ hk) hlK).mp also
    obtain ⟨v,_,uniq⟩ := unique_kept_successor hH (inv k).2.1
    have el : l=v := uniq l ⟨al,kl⟩
    have ej : j=v := uniq j ⟨allowed k hk,(inv _).2.1⟩
    exact hzj (congrArg x (el.trans ej.symm))
  · intro z hz
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
    have hlK := mem_range.mp (mem_filter.mp hl).1
    change objective c (x l) ≤ objective c (x (idx N)); rw [ends]
    exact ord.monotone (a:=⟨l,hlK⟩) (b:=⟨K,Nat.lt_succ_self K⟩) (Nat.le_of_lt_succ hlK)

end Lemmata.MaximumRatioAugmentation.Arithmetic
