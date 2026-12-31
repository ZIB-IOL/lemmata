module

public import Lemmata.RollingBallRegret.Concealment
public import Lemmata.RollingBallRegret.TiltedLoss
public import Lemmata.RollingBallRegret.MinimaxStatement
public import Mathlib.Tactic

/-! Instances equipped with one ordered measurable oracle at every
truncation. The full body and each comparison body have the public diameter
and rolling radius. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Minimax
open scoped RealInnerProductSpace
variable {k Q T : ℕ} {D r L : ℝ}

def slotAt (hk : 0 < k) (s : ℕ) : Slot k :=
  finProdFinEquiv.symm ⟨s%(k*k),Nat.mod_lt _ (Nat.mul_pos hk hk)⟩

theorem stamp_slot (hk : 0 < k) {s : ℕ} (hs : s < k*k) : stamp (slotAt hk s) = s := by
  let i : Fin (k*k) := ⟨s,hs⟩
  have eq : slotAt hk s = finProdFinEquiv.symm i := by
    unfold slotAt; congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt hs
  rw [eq]
  have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)
  simpa only [finProdFinEquiv_apply_val,i,stamp,Nat.add_comm,Nat.mul_comm] using h

noncomputable def prefixAtoms (F : Labels k Q) (w : ℝ) (hk : 0 < k) (h : ℕ) :=
  (List.range h).map (fun s => atom (directionFrame F) w (slotAt hk s))

noncomputable def coreAnswer (F : Labels k Q) (D r w : ℝ) (hk : 0 < k) (h : ℕ)
    (q : Space (dimension k Q)) :=
  Hull.select q (diskPoint (verticalAxis k Q) (decoyRadius w k) q)
    (hullVertices D r (anchorAxis k Q) (prefixAtoms F w hk h))

noncomputable def answer (F : Labels k Q) (D r w : ℝ) (hk : 0 < k) (h : ℕ) :=
  parallelSelector 0 r (coreAnswer F D r w hk h)

theorem agree_answer {F F' : Labels k Q} (w : ℝ) (hk : 0 < k) (i : ℕ) (hi : i < k*k)
    (agree : Agree F F' (2*i+1)) :
    answer F D r w hk (i+1) = answer F' D r w hk (i+1) := by
  have he : prefixAtoms F w hk (i+1) = prefixAtoms F' w hk (i+1) := by
    apply List.map_congr_left
    intro s hs
    have h := List.mem_range.mp hs
    have val := stamp_slot hk (show s < k*k by omega)
    exact agree_atom _ (agree.mono (by rw [val]; omega)) w
  unfold answer coreAnswer; rw [he]

private theorem prefix_append (F : Labels k Q) (w : ℝ) (hk : 0 < k) (a c : ℕ) (hac : a ≤ c) :
    prefixAtoms F w hk c = prefixAtoms F w hk a ++
      (List.range (c-a)).map (fun j => atom (directionFrame F) w (slotAt hk (a+j))) := by
  conv_lhs => rw [show c=a+(c-a) by omega]
  simp [prefixAtoms,List.range_add,List.map_map,Function.comp_def]

theorem clean_answer {F : Labels k Q} {w : ℝ} (hw : 0 < w) (hk : 0 < k) {i c : ℕ}
    (hi : i < c) (hc : c ≤ k*k) {q : Space (dimension k Q)} (clean : Clean F w i q) :
    answer F D r w hk c q = answer F D r w hk (i+1) q := by
  have ii := stamp_slot hk (hi.trans_le hc)
  let v := verticalAxis k Q
  let ax := anchorAxis k Q
  let b := decoyRadius w k
  let d := diskPoint v b q
  let head := hullVertices D r ax (prefixAtoms F w hk (i+1))
  let tail := (List.range (c-(i+1))).map (fun j => atom (directionFrame F) w (slotAt hk (i+1+j)))
  have hb : 0 ≤ b := by dsimp [b,decoyRadius]; positivity
  have hv := norm_verticalAxis k Q
  have append : hullVertices D r ax (prefixAtoms F w hk c) = head++tail := by
    rw [prefix_append F w hk (i+1) c hi]; rfl
  suffices he : coreAnswer F D r w hk c q = coreAnswer F D r w hk (i+1) q by
    simp only [answer,parallelSelector,he]
  change Hull.select q d _ = Hull.select q d head
  rw [append]
  by_cases zero : horizontal v q = 0
  · have all (x : Space (dimension k Q)) (hx : x ∈ d :: (head++tail)) : ⟪q,x⟫=0 := by
      have flat : ⟪v,x⟫=0 := by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact (diskPoint_mem hv hb q).2
        rw [← append] at hx
        rcases (by simpa only [hullVertices,List.mem_cons] using hx :
          x=0 ∨ x=((D-2*r)/2) • ax ∨ x= -(((D-2*r)/2) • ax) ∨ x∈prefixAtoms F w hk c)
          with rfl | rfl | rfl | hx
        · simp
        · simp [real_inner_smul_right,v,ax,perpendicular_axes]
        · simp [real_inner_smul_right,v,ax,perpendicular_axes]
        · obtain ⟨s,_,rfl⟩ := List.mem_map.mp hx
          exact atom_flat _ _ (fun h => (perpendicular_frame F h).1) _ _
      rw [← horizontal_inner v q flat,zero,inner_zero_left]
    have pick (xs : List (Space (dimension k Q))) (hh : ∀ x ∈ d :: xs, x ∈ d :: (head++tail)) :
        Hull.select q d (0::xs) = 0 := by
      rw [Hull.select,ite_eq_left]
      simp [all _ (hh _ (Hull.select_mem q d xs))]
    apply (pick _ ?_).trans (pick _ ?_).symm <;> intro x hx <;>
      simp [head,hullVertices,List.append] at hx ⊢ <;> tauto
  · apply Hull.select_append_strict
    intro y hy
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    have h' := List.mem_range.mp hj
    have jj := stamp_slot hk (show i+1+j < k*k by omega)
    have hcomp := future_worse hw (i := slotAt hk i) (j := slotAt hk (i+1+j))
      (by rw [ii,jj]; omega) (by rwa [ii] : Clean F w (stamp (slotAt hk i)) q)
      (norm_pos_iff.mpr zero)
    have ini : atom (directionFrame F) w (slotAt hk i) ∈ head := by
      simp only [head,hullVertices,List.mem_cons]
      exact Or.inr (Or.inr (Or.inr (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩)))
    have hd := Hull.select_min q d head d List.mem_cons_self
    have ha := Hull.select_min q d head _ (List.mem_cons_of_mem _ ini)
    rw [show ⟪q,d⟫ = -b*‖horizontal v q‖ from diskPoint_val hv hb q] at hd
    exact (le_min hd ha).trans_lt hcomp

noncomputable def hardCore (F : Labels k Q) (hk : 0 < k) (hd : 2*r < D) (c : ℕ) :
    FlatCore (dimension k Q) D r := by
  let w := (D-2*r)/3
  have hw : 0 < w := by dsimp [w]; linarith
  have hk1 : 1 ≤ Real.sqrt k := by simpa using Real.sqrt_le_sqrt (by exact_mod_cast hk : (1:ℝ) ≤ k)
  have bd : decoyRadius w k ≤ (D-2*r)/2 := by
    have := div_le_self hw.le hk1
    dsimp only [decoyRadius,w] at *; linarith
  apply flatHull (anchorAxis k Q) (verticalAxis k Q) (norm_anchorAxis ..) (norm_verticalAxis ..)
    (perpendicular_axes ..) (by dsimp [decoyRadius]; positivity : 0 ≤ decoyRadius w k) bd (prefixAtoms F w hk c)
  · intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact (atom_norm _ (directionFrame_orth F) hw.le _).trans_eq (by dsimp [w]; ring)
  · intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact atom_flat _ _ (fun h => (perpendicular_frame F h).1) _ _

noncomputable def hardOracle (F : Labels k Q) (hk : 0 < k) (hd : 2*r < D) (hr : 0 ≤ r) (c : ℕ) :
    Oracle ((hardCore F hk hd c).body hr) := by
  let w := (D-2*r)/3
  have hb : 0 ≤ decoyRadius w k := by dsimp [decoyRadius,w]; positivity [sub_pos.mpr hd]
  let K := hardCore F hk hd c
  exact Body.parallelOracle K.compact K.convex hr K.width (K.anchor hr) (coreAnswer F D r w hk c)
    (fun q => hull_select_mem (norm_verticalAxis ..) hb _ q)
    (fun q => hull_min (norm_verticalAxis ..) hb _ q)

theorem hardOracle_answer (F : Labels k Q) (hk : 0 < k) (hd : 2*r < D) (hr : 0 ≤ r) (c : ℕ) :
    (hardOracle F hk hd hr c).answer = answer F D r ((D-2*r)/3) hk c := rfl

theorem hardOracle_measurable (F : Labels k Q) (hk : 0 < k) (hd : 2*r < D) (hr : 0 ≤ r) (c : ℕ) :
    Measurable (hardOracle F hk hd hr c).answer :=
  measurable_parallelSelector 0 r (Hull.measurable_select _ (measurable_diskPoint ..) _)

end Lemmata.RollingBallRegret.Minimax
