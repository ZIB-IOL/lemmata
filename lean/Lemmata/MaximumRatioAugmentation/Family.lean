module

public import Lemmata.MaximumRatioAugmentation.Splices
public import Lemmata.MaximumRatioAugmentation.Clock
public import Lemmata.MaximumRatioAugmentation.LowerRuns

@[expose] public section

/-! Concrete prefix after deleting constant tail coordinates and dividing the
objective by their common power of two. Pair planes permute the paper's coordinates. -/
namespace Lemmata.MaximumRatioAugmentation.Arithmetic
open Finset Lemmata.MaximumRatioAugmentation.Walsh

abbrev dim (m q : ℕ) := width m+(width m+U m q)
noncomputable def X (m q μ t : ℕ) : Vertex (dim m q) :=
  Fin.append (fun j : Fin (width m) => (splice m μ (cut m t) j).1)
    (Fin.append (fun j : Fin (width m) => (splice m μ (cut m t) j).2) (tail m q μ t))
def cost (m q : ℕ) : Fin (dim m q) → ℤ :=
  Fin.append (fun _ : Fin (width m) => 0) (Fin.append (fun _ : Fin (width m) => 0) (fun j : Fin (U m q) => -(2:ℤ)^j.val))

lemma dimension {m q} (hq:0<q) : dim m q=prefixDim m q := by unfold dim prefixDim width U bwidth; omega
lemma X_value (m q μ t : ℕ) : objective (cost m q) (X m q μ t) = -(tailNat m q μ t : ℤ) := by
  have he := binary_objective (U m q) _ (tail_bound m q μ t)
  simpa [objective,cost,X,dim,Fin.sum_univ_add,tail,← sum_neg_distrib] using congrArg Neg.neg he

lemma X_dist (m q μ ν t u : ℕ) : (hamming (X m q μ t) (X m q ν u) : ℤ) =
    ydist m μ ν (cut m t) (cut m u) + hamming (tail m q μ t) (tail m q ν u) := by
  unfold X hamming; simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,Nat.cast_add,Nat.cast_sum]
  rw [←add_assoc]; congr 1
  rw [←sum_add_distrib,ydist,←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl; intro j _
  by_cases a : (splice m μ (cut m t) j).1=(splice m ν (cut m u) j).1 <;>
    by_cases b : (splice m μ (cut m t) j).2=(splice m ν (cut m u) j).2 <;> simp [pd,delta,a,b]

lemma tailNat_clock (m q μ t : ℕ) (ht:t≤H m) : (tailNat m q μ t : ℤ)=(4*(m:ℤ)-t)*G q μ := by
  have hh : t≤4*m := by unfold H at ht; omega
  simp [tailNat,z,shift,G,Nat.cast_sub hh,pow_mul]

lemma endpoint (m q μ : ℕ) (hμ:μ+1<q) : X m q μ (H m)=X m q (μ+1) 0 := by
  have he : tailNat m q μ (H m)=tailNat m q (μ+1) 0 := by
    have hz : z m (H m)=m := by unfold z H; omega
    have hs : shift q μ=shift q (μ+1)+2 := by unfold shift; omega
    rw [tailNat,tailNat,hz,hs,pow_add]; simp [z]; ring
  have w (j : Fin (width m)) : splice m μ (cut m (H m)) j=splice m (μ+1) (cut m 0) j := by simp [cut_end,cut_zero,splice,j.isLt]
  simp only [X,tail,he,w]

noncomputable def vertex (m q i : ℕ) : Vertex (dim m q) :=
  let μ := min (i/H m) (q-1)
  X m q μ (i-H m*μ)
lemma vertex_at {m q μ t} (hm:12≤m) (hμ:μ<q) (ht:t≤H m) :
    vertex m q (H m*μ+t) = X m q μ t := by
  have hH : 0<H m := by dsimp [H]; omega
  rcases lt_or_eq_of_le ht with h|rfl
  · simp [vertex,Nat.mul_add_div hH,Nat.div_eq_of_lt h,min_eq_left (show μ≤q-1 by omega)]
  · by_cases h : μ+1<q
    · rw [endpoint m q μ h,←Nat.mul_succ]; simp [vertex,Nat.mul_div_cancel_left _ hH,min_eq_left (show μ+1≤q-1 by omega)]
    · have he : q-1=μ := by omega
      simp [vertex,Nat.mul_add_div hH,Nat.div_self hH,he]

private lemma cancel_distance (m q μ ν t u : ℕ) (hm:12≤m) {k : ℤ}
    (hy : ydist m μ ν (cut m t) (cut m u) = k+cut m u-(cut m t:ℤ)) :
    (hamming (X m q μ t) (X m q ν u):ℤ) = k+poly m u-poly m t+2*removed (tail m q μ t) (tail m q ν u) := by
  rw [X_dist,hy,hamming_count_identity,tail_pop,tail_pop,cut_cast hm,cut_cast hm]; unfold offset; ring

lemma concrete_geometry {m q : ℕ} (hm:12≤m) (hq:q≤30*m^2-1) :
    Geometry m q (vertex m q) (cost m q) := by
  have he {t} (ht:t≤H m) : z m t=4*m-t := rfl
  have hmon {t u} (htu:t<u) (hu:u≤H m) : z m u<z m t := by unfold z; dsimp [H] at hu; omega
  have sameDist (μ t u : ℕ) (htu:t<u) (hu:u≤H m) :
      (hamming (X m q μ t) (X m q μ u):ℤ) = ((u:ℤ)-t)*(2*m+t+u)+2*removed (tail m q μ t) (tail m q μ u) := by
    rw [cancel_distance m q μ μ t u hm (k:=0) (by simpa using ydist_same (μ:=μ) (cut_mono hm htu).le (cut_le hm hu))]; unfold poly; ring
  constructor
  · intro μ hμ t ht; rw [vertex_at hm hμ ht,X_value,tailNat_clock _ _ _ _ ht]; ring
  · intro μ hμ t ht
    have ht' : t+1≤H m := ht
    have hp : 0<z m t := by unfold z H at *; omega
    have hz : z m (t+1)=z m t-1 := by unfold z; omega
    rw [vertex_at hm hμ ht.le,vertex_at hm hμ ht',sameDist _ _ _ (by omega) ht',removed_within,hz,binary_decrement_removes_one _ _ hp (clock_fits ..)]
    dsimp [L]; push_cast; ring
  · intro μ hμ t u htu hu
    rw [vertex_at hm hμ (htu.le.trans hu),vertex_at hm hμ hu,sameDist _ _ _ htu hu]
    have hp := removals_pos (q:=q) (μ:=μ) (ν:=μ) (t:=t) (u:=u) (Nat.mul_lt_mul_of_pos_right (hmon htu hu) (by positivity))
    linarith
  · intro μ hμ t ht
    have hp : 2≤z m t := by unfold z H at *; omega
    have hz : z m (t+2)=z m t-2 := by unfold z; omega
    rw [vertex_at hm hμ (by omega),vertex_at hm hμ ht,sameDist _ _ _ (by omega) ht,removed_within,hz,binary_sub_two _ _ hp (clock_fits ..)]
    dsimp [L]; push_cast; ring
  · intro μ hμ t u hu hut ht
    rw [vertex_at hm (by omega) ht.le,vertex_at hm hμ (hut.trans ht.le)]
    have hcut : cut m u≤cut m t := by rcases lt_or_eq_of_le hut with h|rfl; exact (cut_mono hm h).le; rfl
    have hdist := cancel_distance m q μ (μ+1) t u hm (k:=(width m:ℤ)) (by rw [ydist_adjacent hcut (cut_le hm ht.le)]; ring)
    rw [hdist]
    have hshift : shift q μ=shift q (μ+1)+2 := by unfold shift; omega
    have hd : tailNat m q (μ+1) u<tailNat m q μ t := by
      rw [tailNat,tailNat,hshift,pow_add]; rw [show z m t*(2^shift q (μ+1)*2^2)= (4*z m t)*2^shift q (μ+1) by ring]
      apply Nat.mul_lt_mul_of_pos_right _ (by positivity); dsimp [z,H] at *; omega
    have hp := removals_pos hd
    dsimp [width,poly]; push_cast; nlinarith
  · intro μ ν hv hν t u ht hu hu' hfar
    rw [vertex_at hm (by omega) ht.le,vertex_at hm hν hu',X_dist]
    have hν' : ν+1<2*width m := by unfold width; omega
    have hsp := ydist_far hv hν' (cut_le hm ht.le) (cut_le hm hu') (hfar.imp id (cut_mono hm))
    change (width m:ℤ)-_ ≤ _; omega

end Lemmata.MaximumRatioAugmentation.Arithmetic
