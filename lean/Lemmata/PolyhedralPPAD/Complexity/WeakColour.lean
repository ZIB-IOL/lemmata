module

public import Lemmata.PolyhedralPPAD.Complexity.WeakRational

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Uniform colour circuit on a binary grid

Variable pins are exactly the row-major inputs used by the door compiler.
The promise on the evaluator is used solely at rational points of the cube.
-/

noncomputable section

namespace Lemmata.PolyhedralPPAD.WeakCompiler

open Superstring.BitCode Superstring.BitCode.Poly Circ

open Complexity WeakBits WeakFP WeakEOL WeakCirc

variable {α : Type} [Coded α] {n w N : ℕ}

def pins (n w : ℕ) : List (Fin n × Fin w) :=
  (List.ofFn fun i => List.ofFn fun j => (i,j)).flatten

def layout (n w : ℕ) : List ℕ :=
  ((List.range n).map fun i => (List.range w).map fun t => i*w+t).flatten

lemma pins_layout (n w : ℕ) :
    (pins n w).map (fun p => p.1.val*w + p.2.val) = layout n w := by
  simp only [pins, List.map_flatten, List.map_ofFn, Function.comp_def, layout]
  simp only [ofFn_val]
  rw [ofFn_val n (fun i => (List.range w).map (fun t => i*w+t))]

theorem poly_layout : Poly (fun p : ℕ × ℕ => layout p.1 p.2) := by
  unfold layout
  apply Poly.flatten.comp
  fun_prop

lemma row_flat (v : Fin n → Fin w → Bool) (i : Fin n) :
    row (List.ofFn fun j => List.ofFn (v j)).flatten w i.val = List.ofFn (v i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [row]
    · simp only [Fin.val_succ, row, Nat.succ_mul]
      rw [Nat.add_comm, ← List.drop_drop, List.drop_left' List.length_ofFn]
      exact ih (fun k => v k.succ) j

lemma row_pins (v : Fin n × Fin w → Bool) (i : Fin n) :
    bv (row ((pins n w).map v) w i.val) = ofBits (fun t => v (i,t)) := by
  simp only [pins, List.map_flatten, List.map_ofFn, Function.comp_def]
  rw [row_flat]
  have e := bv_bitsL w (ofBits (fun t => v (i,t)))
  simpa only [bitsL, toBits_ofBits, Nat.mod_eq_of_lt (ofBits_lt _)] using e

def coord (v : Fin n × Fin (Nat.size N) → Bool) (i : Fin n) :=
  ofBits (fun t => v (i,t))

def location (v : Fin n × Fin (Nat.size N) → Bool) (i : Fin n) :=
  (coord v i : ℝ) / N

lemma grid_ok {d : List Bool} (hd : bv d = N) (hN : 0 < N)
    (v : Fin n × Fin (Nat.size N) → Bool) :
    Point (grid n d ((pins n (Nat.size N)).map v)) (location v) := by
  have hw : (normB d).length = Nat.size N := by rw [← size_NB, NB_eq, hd]
  refine ⟨by simp [grid], ?_, ?_⟩
  · intro r hr
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
    exact hd.symm ▸ hN
  · funext i
    simp [Asm.ptOf, entry, grid, hw, frac_real, row_pins, hd, location, coord]

omit [Coded α] in
lemma pick_eq {d : List Bool} (hd : bv d = N) (hN : 0 < N)
    {T : (Fin n → ℝ) → Fin n → ℝ} {a : α} {f : α × List QEnt → List QEnt}
    (hf : Evaluates f a T) (v : Fin n × Fin (Nat.size N) → Bool)
    (hv : ∀ i, coord v i ≤ N) :
    let vs := (pins n (Nat.size N)).map v
    pick n d vs (f (a,grid n d vs)) = gridColour T N (coord v) := by
  have hd' : 0 < bv d := hd.symm ▸ hN
  have hw : (normB d).length = Nat.size N := by rw [← size_NB, NB_eq, hd]
  have hx : location v ∈ cube (Fin n) := fun i =>
    ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
     (div_le_one (show (0 : ℝ) < N by exact_mod_cast hN)).mpr (by exact_mod_cast hv i)⟩
  have hy := hf _ _ (grid_ok hd hN v) hx
  dsimp only
  apply first_colour (x := location v) (T := T)
  intro i
  obtain ⟨hr,he⟩ := hy.at_index i
  rw [badBit_iff _ _ _ hd' hr, he, hw, row_pins, hd]
  rfl


/-- The gate code is produced from the instance, dimension and binary mesh
denominator alone. Every promised evaluator yields the exact grid colouring
on all valid vertices, with no promise on the unused bit patterns. -/
theorem colour_circuit {f : α × List QEnt → List QEnt} (hf : Poly f) :
    ∃ gen : Data α → RC, Poly gen ∧
      ∀ {n N : ℕ} (a : α) (d : List Bool) (T : (Fin n → ℝ) → Fin n → ℝ),
      bv d = N → 0 < N → Evaluates f a T →
      ∃ C : ColCirc n N (gridColour T N),
        Circ.Rep C.G (fun p => p.1.val * Nat.size N + p.2.val) Fin.val (gen (a,n,d)) := by
  obtain ⟨make,hm,hs⟩ := compile (evaluate f) (poly_evaluate hf)
  let gen : Data α → RC := fun q =>
    make (q, layout q.2.1 (normB q.2.2).length, Nat.size q.2.1 + 1)
  have hg : Poly gen := hm.comp (Poly.id.pair
    ((poly_layout.comp ((fst.comp snd).pair (Poly.length.comp (normBFn (snd.comp snd))))).pair
      (Poly.succ.comp (poly_sizeFn (fst.comp snd)))))
  refine ⟨gen, hg, ?_⟩
  intro n N a d T hd hN he
  have hw : (normB d).length = Nat.size N := by rw [← size_NB, NB_eq, hd]
  have h := hs (fun p => p.1.val * Nat.size N + p.2.val) (a,n,d)
    (pins n (Nat.size N)) (Nat.size n + 1)
  rw [pins_layout] at h
  obtain ⟨G,hG⟩ := h
  refine ⟨⟨_, G, ?_⟩, ?_⟩
  · intro v hv
    have e := pick_eq hd hN he v hv
    simp only [evaluate, e, bitsL_getD]
    apply ofBits_toBits
    have hc : gridColour T N (coord v) ≤ n := colour_le
    exact hc.trans_lt ((Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  · simp only [gen, hw]
    exact hG

end Lemmata.PolyhedralPPAD.WeakCompiler
