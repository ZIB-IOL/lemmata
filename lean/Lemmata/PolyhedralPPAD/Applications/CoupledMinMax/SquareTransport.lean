module

public import Lemmata.PolyhedralPPAD.Applications.CoupledMinMax.SquareCode

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Transport soundness for every answer and polynomial-size rational witnesses. -/

open Finset
noncomputable section
namespace Lemmata.PolyhedralPPAD.MinMax
open Superstring.BitCode Superstring.BitCode.Poly Complexity Asm OutF OutE PDBin PDDec
variable {n r : ℕ}

def padWitness (xs : List QEnt) := xs ++ (List.range (extra xs.length)).map (fun _ => zq)

theorem poly_padWitness : Poly padWitness :=
  Poly.append.comp (Poly.id.pair (mapFn (f := fun _ : List QEnt × ℕ => zq) (const _)
    (Poly.range.comp (poly_extra.comp Poly.length))))

lemma padWitness_ok {xs : List QEnt} (h : RatW n xs) :
    RatW (n + extra n) (padWitness xs) := by
  refine ⟨by simp [padWitness,h.1],fun q hq => ?_⟩
  rcases List.mem_append.mp hq with hq|hq
  · exact h.2 q hq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hq
  simp [zq]

lemma front_pt (xs : List QEnt) (n r : ℕ) :
    front (ptOf xs (n+r)) = ptOf xs n := rfl

lemma front_padWitness {xs : List QEnt} (h : RatW n xs) :
    front (ptOf (padWitness xs) (n + extra n)) = ptOf xs n := by
  funext i
  rw [front_pt]
  have hi : i.val < xs.length := by simp [h.1]
  simp only [ptOf,Complexity.entry,padWitness,List.getElem?_append_left hi]

lemma back_padWitness {xs : List QEnt} (h : RatW n xs) :
    back (n := n) (ptOf (padWitness xs) (n + extra n)) = 0 := by
  funext i
  simp [back,ptOf,Complexity.entry,padWitness,h.1,i.isLt]

/-- Word-level relation between a base game and its extension by a free cube. -/
def ExtendsGame (n : ℕ) (I J : MMInst) (a : ℚ) : Prop :=
  ∀ x y : Fin (n + extra n) → ℝ, J.Sol (n + extra n) x y ↔
    I.Sol n (front x) (front y) ∧ (back x,back y) ∈ band (cube (Fin (extra n))) (a : ℝ)

lemma transport_hard {I J : MMInst} {a : ℚ} (ha : 0 < a) (hi : I.1 = n) (hj : J.1 = n + extra n)
    (hp : J.Promises (n + extra n) ∧ (J.lipG : ℝ) * J.del = 1 / (2 * a) * J.eps)
    (he : ExtendsGame n I J a) {Sol : List Bool → Prop} {dec : List QEnt → List Bool}
    {N : ℕ} (h : HardAt a I Sol dec N) {Q : Polynomial ℕ}
    (hQ : ∀ xs, bitSize (padWitness xs) ≤ Q.eval (bitSize xs)) :
    HardAt a J Sol dec (Q.eval N) := by
  unfold HardAt HasSolW at h ⊢
  rw [hi] at h
  rw [hj]
  obtain ⟨hn,_,_,hd,xs,ys,hx,hy,hxy,hbx,hby⟩ := h
  refine ⟨by omega,hp.1,hp.2,fun u v hu => hd u v ((he _ _).mp hu).1,
    padWitness xs,padWitness ys,padWitness_ok hx,padWitness_ok hy,(he _ _).mpr ?_,
    (hQ xs).trans (eval_mono_nat Q hbx),(hQ ys).trans (eval_mono_nat Q hby)⟩
  rw [front_padWitness hx,front_padWitness hy,back_padWitness hx,back_padWitness hy]
  have h0 : (0 : Fin (extra n) → ℝ) ∈ cube _ := fun _ => ⟨le_rfl,zero_le_one⟩
  exact ⟨hxy,h0,h0,fun _ => by simp; exact_mod_cast ha.le⟩

variable {src : List ℕ} {rs : List PRowE} {R : List (ARow (Fin n))} {M : Matching (Fin n)}

lemma mmE_local (hs : SrcOK src M) {a : ℚ} (hr : RowsOK n rs R a)
    (x y : Fin n → ℝ) :
    (mmE a n src rs).Sol n x y ↔ IsLocalMinMax
      (payoff (1 / (⌈Real.sqrt n⌉₊ : ℝ)) M) (band (polyOf R) a) (4 * (a : ℝ)^2) a x y := by
  have ep : (fun u v => (mmE a n src rs).pay u v) = payoff (1 / (⌈Real.sqrt n⌉₊ : ℝ)) M :=
    funext fun _ => funext fun _ => mmE_pay rfl hs _ _ _
  have ec : {p : (Fin n → ℝ) × (Fin n → ℝ) | (mmE a n src rs).con p.1 p.2 ≤ 0} =
      band (polyOf R) a := by
    simp only [mmE_con hr,setOf_gOf _ zero_lt_one,sband_one]
  obtain ⟨hε,hδ,_⟩ := mmE_params a n src rs
  rw [MMInst.Sol,ep,ec,hε,hδ]
  push_cast
  rfl

lemma mmG_local (hs : SrcOK src M) {a : ℚ} (hr : RowsOK n rs R a)
    (γ δ : QEnt) (x y : Fin n → ℝ) :
    (mmG a γ δ n src rs).Sol n x y ↔ IsLocalMinMax
      (payoff (qval γ : ℝ) M) (band (polyOf R) a)
      (4 * (a : ℝ) * qval γ * ⌈Real.sqrt n⌉₊ * qval δ) (qval δ) x y := by
  have ep : (fun u v => (mmG a γ δ n src rs).pay u v) = payoff (qval γ : ℝ) M :=
    funext fun _ => funext fun _ => mmG_pay hs _ _ _ _ _
  have ec : {p : (Fin n → ℝ) × (Fin n → ℝ) | (mmG a γ δ n src rs).con p.1 p.2 ≤ 0} =
      band (polyOf R) a := by
    simp only [mmG_con hr,setOf_gOf _ zero_lt_one,sband_one]
  rw [MMInst.Sol,ep,ec,mmG_eps,mmG_del]

lemma extendsE (hs : SrcOK src M) (hc : polyOf R ⊆ cube _) {a : ℚ}
    (hr : RowsOK n rs R a) (hp : RowsOK (n + extra n) (padRows n (extra n) rs)
      (extendRows (extra n) R) a) :
    ExtendsGame n (mmE a n src rs)
      (mmE a (n + extra n) (padSrc (extra n) src) (padRows n (extra n) rs)) a := by
  intro x y
  rw [mmE_local (padSrc_ok hs _) hp,mmE_local hs hr,ceil_dim,square_local hc]

lemma extendsG (hs : SrcOK src M) (hc : polyOf R ⊆ cube _) {a : ℚ}
    (hr : RowsOK n rs R a) (hp : RowsOK (n + extra n) (padRows n (extra n) rs)
      (extendRows (extra n) R) a) (γ δ : QEnt) :
    ExtendsGame n (mmG a γ δ n src rs)
      (mmG a γ δ (n + extra n) (padSrc (extra n) src) (padRows n (extra n) rs)) a := by
  intro x y
  rw [mmG_local (padSrc_ok hs _) hp,mmG_local hs hr,ceil_dim,square_local hc]

end Lemmata.PolyhedralPPAD.MinMax
