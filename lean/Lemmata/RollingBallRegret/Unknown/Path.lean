module

public import Lemmata.RollingBallRegret.Unknown.Recurrence
public import Mathlib.Tactic

/-! Advance estimates on the actual job path. At the top the two old
cores are zero, hence their two oracle calls agree even on a flat face. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.ListRule
open Grid Refresh Finset Plan
open scoped RealInnerProductSpace
variable {n m T : ℕ} {U : Units T m} {G : Grid U} {A : ListRule G n}
  {a : Space n} {C : Body a A.D A.b} {O : Oracle C} {X : Inputs G n}
  {P : Plan G} {z g : ℕ → Space n} {t i k : ℕ}

theorem top_query (A : ListRule G n) (X : Inputs G n) (k j : ℕ) (hj : j/2 = k) :
    A.query 0 (A.row X 0) j = -A.normal 0 (A.row X 0) k := by
  let v := A.normal 0 (A.row X 0) k
  have hn : ‖v‖ = 1 := A.normal_unit ..
  have hv : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  rw [query,ray,hj,show (A.row X 0).2.1.2.2 j = 0 from rfl,smul_zero,add_zero]
  change -A.direction v = -v
  rw [direction,ite_eq_right hv,unitDirection,hn,inv_one,one_smul]

namespace Valid
variable (h : A.Valid O X)
include h

theorem maximal (hk : k < G.pairs 0) :
    let r := A.row X 0
    ⟪A.normal 0 r k,X.2.2.1 0 - X.2.1⟫ - A.gains 0 r k / 2 ≤
      Face.score (X.2.2.1 0 - X.2.1) (A.recipe.face X) := by
  let r := A.row X 0
  let j : Fin (G.calls 0) := ⟨2*k,by unfold Grid.calls; omega⟩
  have hq : A.ask 0 j X = -A.normal 0 r k := A.top_query X k (2*k) (by omega)
  have he : A.callEntry 0 r (2*k+1) = A.callEntry 0 r (2*k) := by
    have hh (l : ℕ) (hl : l < G.calls 0) (hd : l/2 = k) :
        A.callEntry 0 r l = (O.answer (-A.normal 0 r k), A.normal 0 r k) := by
      unfold r callEntry
      rw [h.actual (Nat.zero_le _) hl,A.top_query X k l hd,neg_neg]
    rw [hh _ (by unfold Grid.calls; omega) (by omega),hh (2*k) j.isLt (by omega)]
  have hc : A.core r.1 (A.callEntry 0 r (2*k)) = (Face.entry A.D A.b (A.ask 0) X j).2 := by
    unfold core callEntry
    have hr : r.2.2.2 (2*k) = X.2.2.2 0 j := A.row_reply X 0 j
    rw [hr]
    rfl
  change ⟪A.normal 0 r k,X.2.2.1 0 - X.2.1⟫ - A.gains 0 r k / 2 ≤ _
  rw [gains,gainAt,gainAt,he,hc]
  exact Face.maximal A.D A.b (Q := A.ask 0) (X := X) j hq (G.coeff 0)

theorem path (ht : 3 * P.calendar.N ≤ t) (hg : ∀ i ≤ t, ‖g i‖ ≤ 1)
    (hbase : X.2.1 = blockTarget U.a 2 (smooth T) 0 (P.delayed g 0 t))
    (htarget : ∀ i, X.2.2.1 i = P.targetAt z g i t)
    (hhalf : ⟪(A.recipe.face X).1,z t - (A.recipe.face X).2⟫ ≤ 0) :
    P.Path z g t (A.output X).2 := by
  have hB := smooth_pos U.ht
  have ha := U.pos
  have hinit : ‖X.2.1‖ ≤ U.a / 2 := by
    rw [hbase,blockTarget,zero_add,radius,show U.a * (1 - 2 / 4) = U.a / 2 by ring,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (norm_ball hB _)
  have hq (j : Fin (G.d + 1)) : (A.row X j).2.2.1 =
      blockTarget U.a (mass j) (smooth T) (P.averages z t (j.val+1)) (P.delayed g j t) :=
    (A.row_target X j).trans (htarget j)
  refine ⟨A.energy X,A.unsealed X,A.initial X hinit,fun i _ => A.energy_next X i,
    ?_,?_,A.last_freeze X⟩
  · intro i hi k hk
    have hl := P.lag ht ⟨i,Nat.lt_succ_of_le hi⟩ g hg
    cases i with
    | zero =>
      have hu := (A.face_support O h.fits X h.origin h.reply).1
      refine h.recurrence hi hk hu (norm_ball hB _) ?_
      have hm := h.maximal hk
      have h₀ : mass 0 = 1 := by norm_num [mass]
      have hd : X.2.2.1 0 =
          blockTarget U.a 1 (smooth T) (P.averages z t 1) (P.delayed g 0 t) := by
        rw [← h₀]
        exact htarget 0
      have hl' : 512 * ‖P.delayed g 0 t - ∑ r ∈ range (t + 1), g r‖ ≤ smooth T := by
        change _ ≤ mass 0 * smooth T at hl
        rwa [h₀,one_mul] at hl
      dsimp only [Face.score] at hm
      rw [hd,hbase] at hm
      dsimp only
      rw [step,h₀,div_one,show (A.row X 0).2.2.1 = X.2.2.1 0 from A.row_target X 0,
        show (A.row X 0).2.1.2.1 = X.2.1 from rfl,hd,hbase]
      exact top_score ha (G.weight_pos 0).le hB hl' hu hm hhalf
    | succ i =>
      let j : Fin (G.d + 1) := ⟨i,by omega⟩
      let l : Fin (G.d + 1) := ⟨i+1,by omega⟩
      have hv := A.normal_unit (i+1) (A.row X (i+1)) k
      refine h.recurrence hi hk hv (norm_ball hB _) ?_
      obtain ⟨_,_,_,_,_,_,_,_,hpos⟩ := h.matched hi hk
      have hj := P.lag ht j g hg
      have hh : mass j = 2 * mass (i+1) := (endpoint_mass i).symm
      rw [hh] at hj
      have prev : (A.row X (i+1)).2.1.2.1 =
          blockTarget U.a (2 * mass (i+1)) (smooth T) (P.averages z t (i+1)) (P.delayed g j t) := by
        rw [← hh]
        exact hq j
      have cur : (A.row X (i+1)).2.2.1 =
          blockTarget U.a (mass (i+1)) (smooth T) (P.averages z t (i+2)) (P.delayed g l t) := hq l
      dsimp only
      rw [step,cur,prev]
      exact finer_score ha (G.weight_pos _).le (mass_pos (i+1)) (mass_le _) hB hl hj hv hpos _ _
  · have hb := h.final_bound
    have he : (A.row X G.d).2.2.1 =
        blockTarget U.a (mass G.d) (smooth T) (P.averages z t (G.d+1))
          (P.delayed g (Fin.last G.d) t) := hq (Fin.last G.d)
    rwa [he] at hb

end Valid
end Lemmata.RollingBallRegret.Unknown.ListRule
