module

public import Lemmata.PolyhedralPPAD.Applications.CoupledMinMax.SquareGeometry

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Free cube factors preserve exactly the available deviations on the original coordinates. -/

open Finset
noncomputable section
namespace Lemmata.PolyhedralPPAD.MinMax
open Superstring.BitCode Superstring.BitCode.Poly Complexity Asm OutF OutE PDBin PDDec
variable {n r : ℕ}

@[simp] lemma front_append (x : Fin n → ℝ) (y : Fin r → ℝ) :
    front (Fin.append x y) = x := by funext i; simp [front]

@[simp] lemma back_append (x : Fin n → ℝ) (y : Fin r → ℝ) :
    back (Fin.append x y) = y := by funext i; simp [back]

def extendRow (r : ℕ) (u : ARow (Fin n)) : ARow (Fin (n+r)) :=
  ⟨Fin.append u.α (fun _ => 0), u.β⟩

def extendRows (r : ℕ) (R : List (ARow (Fin n))) : List (ARow (Fin (n+r))) :=
  boxRows ++ R.map (extendRow r)

lemma extendRow_dot (u : ARow (Fin n)) (x : Fin (n+r) → ℝ) :
    dot (extendRow r u).α x = dot u.α (front x) := by
  simp [dot,Fin.sum_univ_add,extendRow,front]

variable {R : List (ARow (Fin n))}

lemma extendRows_iff (hc : polyOf R ⊆ cube _) (x : Fin (n+r) → ℝ) :
    x ∈ polyOf (extendRows r R) ↔ front x ∈ polyOf R ∧ back x ∈ cube (Fin r) := by
  rw [extendRows,polyOf_append,polyOf_boxRows,Set.mem_inter_iff,split_cube (n := n)]
  constructor
  · intro h
    refine ⟨fun u hu => ?_,h.1.2⟩
    have := h.2 _ (List.mem_map_of_mem hu)
    rw [extendRow_dot] at this
    exact this
  rintro ⟨ha,hb⟩
  refine ⟨⟨hc ha,hb⟩,fun v hv => ?_⟩
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  rw [extendRow_dot]
  exact ha u hu

lemma extendRows_nonempty (hc : polyOf R ⊆ cube _) (hne : (polyOf R).Nonempty) (r : ℕ) :
    (polyOf (extendRows r R)).Nonempty := by
  obtain ⟨x,hx⟩ := hne
  refine ⟨Fin.append x (fun _ => 0),(extendRows_iff hc _).mpr ?_⟩
  rw [front_append,back_append]
  exact ⟨hx,fun _ => ⟨le_rfl,zero_le_one⟩⟩

lemma extendRows_range (r : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hr : ∀ q : ℝ, 1 ≤ q → ∀ u ∈ R, ∀ x ∈ cube _, |dot u.α x - u.β / q| ≤ 4) :
    RangeOK (extendRows r R) a := by
  intro q hq x y hx hy
  have hp : 0 < q := by linarith
  refine gOf_bandRows_range (by positivity) (by rw [div_le_iff₀ hp]; linarith) ?_ hx hy
  intro v hv z hz
  rcases List.mem_append.mp hv with h|h
  · exact boxRows_range hq v h z hz
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  rw [extendRow_dot]
  exact hr q hq u hu _ ((split_cube z).mp hz).1

lemma extendRows_strict (A : FullInstance) (r : ℕ) (hζ : (A.ζ : ℝ) ≤ 2) :
    ∀ u ∈ extendRows r (fullRows A),
      dot u.α (Fin.append (fun i => (A.x0 i : ℝ)) (fun _ => 1/2)) ≤ u.β - (A.ζ : ℝ)/4 := by
  intro u hu
  rcases List.mem_append.mp hu with h|h
  · let z : Fin (A.n+r) → ℝ := Fin.append (fun i => (A.x0 i : ℝ)) (fun _ => 1/2)
    have hz (i : Fin (A.n+r)) : (A.ζ : ℝ)/4 ≤ z i ∧ z i ≤ 1 - (A.ζ : ℝ)/4 := by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [z,Fin.append_left]
        exact_mod_cast A.strict_box j
      simp only [z,Fin.append_right]; constructor <;> linarith
    obtain ⟨i,rfl|rfl⟩ := mem_boxRows.mp h
    · change dot (-Pi.single i 1) z ≤ 0 - (A.ζ : ℝ)/4
      rw [dot_neg_left,dot_single]; linarith [(hz i).1]
    change dot (Pi.single i 1) z ≤ 1 - (A.ζ : ℝ)/4
    rw [dot_single]; exact (hz i).2
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  rw [extendRow_dot]
  simpa only [front_append,extendRow] using fullRows_strict A v hv

lemma split_band (hc : polyOf R ⊆ cube _) (a : ℝ) (x y : Fin (n+r) → ℝ) :
    (x,y) ∈ band (polyOf (extendRows r R)) a ↔
      (front x,front y) ∈ band (polyOf R) a ∧
      (back x,back y) ∈ band (cube (Fin r)) a := by
  simp only [band,Set.mem_ofPred,extendRows_iff hc]
  constructor
  · rintro ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,hb⟩
    exact ⟨⟨hx,hy,fun i => hb (Fin.castAdd r i)⟩,hx',hy',fun i => hb (Fin.natAdd n i)⟩
  rintro ⟨⟨hx,hy,hb⟩,⟨hx',hy',hb'⟩⟩
  exact ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,fun i => Fin.addCases hb hb' i⟩

/-- Keeping the unused suffix unchanged lifts every feasible deviation
without changing its length. Restriction can only decrease that length. -/
theorem square_local (hc : polyOf R ⊆ cube _) (M : Matching (Fin n)) (a γ ε δ : ℝ)
    (x y : Fin (n+r) → ℝ) :
    IsLocalMinMax (payoff γ (zeroBlock M r)) (band (polyOf (extendRows r R)) a) ε δ x y ↔
    IsLocalMinMax (payoff γ M) (band (polyOf R) a) ε δ (front x) (front y) ∧
      (back x,back y) ∈ band (cube (Fin r)) a := by
  constructor
  · rintro ⟨h,hx,hy⟩
    obtain ⟨hf,hb⟩ := (split_band hc a x y).mp h
    refine ⟨⟨hf,fun u hu hd => ?_,fun v hv hd => ?_⟩,hb⟩
    · have h' := hx (Fin.append u (back x)) ((split_band hc _ _ _).mpr (by
        simpa only [front_append,back_append] using And.intro hu hb)) (by rw [vary_dist]; exact hd)
      simpa only [zeroBlock_pay,front_append] using h'
    have h' := hy (Fin.append v (back y)) ((split_band hc _ _ _).mpr (by
      simpa only [front_append,back_append] using And.intro hv hb)) (by rw [vary_dist]; exact hd)
    simpa only [zeroBlock_pay,front_append] using h'
  rintro ⟨⟨hf,hx,hy⟩,hb⟩
  refine ⟨(split_band hc a x y).mpr ⟨hf,hb⟩,fun u hu hd => ?_,fun v hv hd => ?_⟩
  · rw [zeroBlock_pay,zeroBlock_pay]
    exact hx _ ((split_band hc a u y).mp hu).1 ((front_dist u x).trans hd)
  rw [zeroBlock_pay,zeroBlock_pay]
  exact hy _ ((split_band hc a x v).mp hv).1 ((front_dist v y).trans hd)

end Lemmata.PolyhedralPPAD.MinMax
