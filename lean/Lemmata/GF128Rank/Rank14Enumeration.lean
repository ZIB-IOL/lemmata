module

public import Lemmata.GF128Rank.Rank14Apply

@[expose] public section

namespace Lemmata.GF128Rank

private theorem xorFold_perm {xs ys : List (BitVec 7)} (h : xs.Perm ys) (z : BitVec 7) :
    xs.foldl (· ^^^ ·) z = ys.foldl (· ^^^ ·) z := by
  induction h generalizing z with
  | nil => rfl
  | cons a _ ih => exact ih (z ^^^ a)
  | swap a b xs =>
    simp only [List.foldl_cons]
    rw [BitVec.xor_assoc, BitVec.xor_comm b a, ← BitVec.xor_assoc]
  | trans _ _ ih ih' => exact (ih z).trans (ih' z)

theorem mem_typeThreeAnchors_of_normalized (a : Rank13Anchor) (b c : BitVec 7)
    (hbc : (b,c) ∈ planeRepresentatives) (hp : (List.ofFn a.vertex).Perm (wordPlane b c))
    (ho : a.x1.toNat ≤ a.x2.toNat)
    (hcommon : checkAnchorCommon [a.x0,a.x1,a.x2] a.common = true) :
    a ∈ typeThreeAnchors (wordPlane b c) := by
  have hn := hp.nodup_iff.mpr (representative_plane_nodup b c hbc)
  have hi := List.nodup_ofFn.mp hn
  have hm (i : Fin 4) : a.vertex i ∈ wordPlane b c := hp.mem_iff.mp (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have hd : a.x3 = a.x0 ^^^ a.x1 ^^^ a.x2 := by
    have hh := xorFold_perm hp 0
    rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero] at hh
    change 0#7 ^^^ a.x0 ^^^ a.x1 ^^^ a.x2 ^^^ a.x3 =
      0#7 ^^^ 1 ^^^ b ^^^ c ^^^ (1 ^^^ b ^^^ c) at hh
    rw [show (0#7 ^^^ 1 ^^^ b ^^^ c ^^^ (1 ^^^ b ^^^ c)) = 0 by
      rw [BitVec.zero_xor,BitVec.xor_self]; rfl, BitVec.zero_xor] at hh
    exact (BitVec.xor_eq_zero_iff.mp hh).symm
  unfold typeThreeAnchors
  refine List.mem_flatMap.mpr ⟨a.x0,hm 0,List.mem_flatMap.mpr ⟨a.x1,hm 1,
    List.mem_flatMap.mpr ⟨a.x2,hm 2,?_⟩⟩⟩
  have h01 : a.x0 ≠ a.x1 := hi.ne (show (0 : Fin 4) ≠ 1 by decide)
  have h02 : a.x0 ≠ a.x2 := hi.ne (show (0 : Fin 4) ≠ 2 by decide)
  have h12 : a.x1 ≠ a.x2 := hi.ne (show (1 : Fin 4) ≠ 2 by decide)
  simp only [bne_iff_ne, Bool.and_eq_true, decide_eq_true_eq]
  rw [if_pos ⟨⟨⟨h01,h02⟩,h12⟩,ho⟩]
  apply List.mem_map.mpr
  refine ⟨a.common,List.mem_filter.mpr ⟨mem_allFieldWords _,hcommon⟩,?_⟩
  cases a with
  | mk x0 x1 x2 x3 common => exact congrArg (fun w => Rank13Anchor.mk x0 x1 x2 w common) hd.symm

end Lemmata.GF128Rank
