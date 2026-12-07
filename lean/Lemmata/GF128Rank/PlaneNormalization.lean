module

public import Lemmata.GF128Rank.PlaneOrbitCompute
public import Lemmata.GF128Rank.FieldBits
public import Mathlib.Data.List.Sort

/-! PlaneOrbit -/

@[expose] public section

namespace Lemmata.GF128Rank

theorem frobeniusPowerWord_spec (n : ℕ) (w : BitVec 7) :
    decodeField (frobeniusPowerWord n w) = (frobenius^[n]) (decodeField w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [frobeniusPowerWord, squareWord_spec, ih, Function.iterate_succ_apply']

theorem samePlaneWords_iff (p q : List (BitVec 7)) :
    samePlaneWords p q = true ↔ ∀ w, w ∈ p ↔ w ∈ q := by
  simp only [samePlaneWords, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  exact ⟨fun ⟨h, h'⟩ w => ⟨h w, h' w⟩, fun h => ⟨fun w => (h w).mp, fun w => (h w).mpr⟩⟩

theorem mem_normalizedPairSeconds (b c : BitVec 7) :
    c ∈ normalizedPairSeconds b ↔ normalizedPlanePair b c := by
  simp only [normalizedPairSeconds, List.mem_filter, decide_eq_true_eq]
  have hc : c ∈ (List.range 128).map (BitVec.ofNat 7) := by
    refine List.mem_map.mpr ⟨c.toNat, List.mem_range.mpr c.toFin.isLt, ?_⟩
    apply BitVec.eq_of_toNat_eq
    exact Nat.mod_eq_of_lt c.toFin.isLt
  simp [hc]

/-- Statement directly validated by one orbit witness. -/
def OrbitWitnessSpec (reps : List (BitVec 7 × BitVec 7)) (b : BitVec 7)
    (w : PlaneOrbitWitness) : Prop :=
  ∃ p q, reps[w.representative]? = some (p, q) ∧ normalizedPlanePair p q ∧
    w.dilation ≠ 0 ∧ w.power < 7 ∧
    ∀ x, x ∈ wordPlane b w.second ↔ x ∈ wordPlaneAction w.dilation w.power (wordPlane p q)

theorem checkOrbitWitness_iff (reps : List (BitVec 7 × BitVec 7)) (b : BitVec 7)
    (w : PlaneOrbitWitness) :
    checkOrbitWitness reps b w = true ↔ OrbitWitnessSpec reps b w := by
  unfold checkOrbitWitness OrbitWitnessSpec
  cases h : reps[w.representative]? with
  | none => simp
  | some pair =>
    obtain ⟨p, q⟩ := pair
    simp [Bool.and_eq_true, samePlaneWords_iff, and_assoc]

theorem checkOrbitShard_iff (reps : List (BitVec 7 × BitVec 7)) (b : BitVec 7)
    (ws : List PlaneOrbitWitness) :
    checkOrbitShard reps b ws = true ↔
      normalizedPairSeconds b = ws.map PlaneOrbitWitness.second ∧
      ∀ w ∈ ws, OrbitWitnessSpec reps b w := by
  simp only [checkOrbitShard, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, checkOrbitWitness_iff]

/-- Shards certifying all first words certify coverage of all normalized planes. -/
theorem representatives_cover_normalized (reps : List (BitVec 7 × BitVec 7))
    (shards : BitVec 7 → List PlaneOrbitWitness)
    (h : ∀ b, checkOrbitShard reps b (shards b) = true)
    {b c : BitVec 7} (hc : normalizedPlanePair b c) :
    ∃ (p q s : BitVec 7) (n : ℕ), (p, q) ∈ reps ∧ s ≠ 0 ∧ n < 7 ∧
      ∀ x, x ∈ wordPlane b c ↔ x ∈ wordPlaneAction s n (wordPlane p q) := by
  obtain ⟨hs, hw⟩ := (checkOrbitShard_iff _ _ _).mp (h b)
  have he := (mem_normalizedPairSeconds b c).mpr hc
  rw [hs] at he
  obtain ⟨w, hw', hsecond⟩ := List.mem_map.mp he
  obtain ⟨p, q, hrep, _, hd, hn, hh⟩ := hw w hw'
  exact ⟨p, q, w.dilation, w.power, List.mem_of_getElem? hrep, hd, hn, hsecond ▸ hh⟩

end Lemmata.GF128Rank

end

/-! PlaneNormalization -/

@[expose] public section

namespace Lemmata.GF128Rank

/-- Sorting a normalized affine plane identifies it with the two stored
nonunit words and the fourth word forced by the relation. -/
theorem normalizedPlane_of_list (xs : List (BitVec 7)) (hlen : xs.length = 4)
    (hnd : xs.Nodup) (h1 : 1 ∈ xs) (hz : 0 ∉ xs)
    (hsum : (xs.map decodeField).sum = 0) :
    ∃ b c, normalizedPlanePair b c ∧ (wordPlane b c).Perm xs := by
  let le (x y : BitVec 7) := decide (x.toNat ≤ y.toNat)
  let ys := xs.mergeSort le
  have hp : ys.Perm xs := List.mergeSort_perm _ _
  have hs : ys.Pairwise (fun a b : BitVec 7 => a.toNat ≤ b.toNat) := by
    simpa only [le, decide_eq_true_eq] using List.pairwise_mergeSort
      (le := le) (fun _ _ _ a b => decide_eq_true ((of_decide_eq_true a).trans (of_decide_eq_true b)))
      (fun a b => by
        rcases Nat.le_total a.toNat b.toNat with h | h <;> simp [le, h]) xs
  have hlen' : ys.length = 4 := hp.length_eq.trans hlen
  have h1' : 1 ∈ ys := hp.mem_iff.mpr h1
  have hz' : 0 ∉ ys := fun h => hz (hp.mem_iff.mp h)
  have hn : ys.Nodup := hp.nodup_iff.mpr hnd
  have hsum' := (hp.map decodeField).sum_eq.trans hsum
  have hex (l : List (BitVec 7)) (hl : l.length = 4) : ∃ a b c d, l = [a, b, c, d] := by
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;>
      simp only [List.length_cons, List.length_nil] at hl
    all_goals try omega
    have hr := List.length_eq_zero_iff.mp (by omega : rest.length = 0)
    exact ⟨a, b, c, d, by rw [hr]⟩
  obtain ⟨a, b, c, d, hy⟩ := hex ys hlen'
  rw [hy] at hp hs h1' hz' hn hsum'
  have ha0 : a.toNat ≠ 0 := fun h =>
    hz' (by simp [(BitVec.eq_of_toNat_eq h : a = 0)])
  have ha1 : a.toNat ≤ 1 := by
    rcases List.mem_cons.mp h1' with h | h
    · simp [← h]
    · exact (List.pairwise_cons.mp hs).1 1 h
  have ha : a = 1 := BitVec.eq_of_toNat_eq (by change a.toNat = 1; omega)
  have hbc : b.toNat < c.toNat := by
    have hl := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 c (by simp)
    exact lt_of_le_of_ne hl (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
      (by simp [(BitVec.eq_of_toNat_eq h : b = c)]))
  have hcd : c.toNat < d.toNat := by
    have hl := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).2).1 d
      (by simp)
    exact lt_of_le_of_ne hl (fun h =>
      (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hn).2).2).1
        (by simp [(BitVec.eq_of_toNat_eq h : c = d)]))
  have hab : 1 < b.toNat := by
    have hl := (List.pairwise_cons.mp hs).1 b (by simp)
    rw [ha] at hl
    exact lt_of_le_of_ne hl (fun h => (List.nodup_cons.mp hn).1
      (by simp [ha.trans (BitVec.eq_of_toNat_eq h : (1 : BitVec 7) = b)]))
  have hd : d = 1 ^^^ b ^^^ c := by
    apply decodeField_injective
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum'
    rw [← ha, decodeField_xor, decodeField_xor]
    have h : decodeField d + (decodeField a + decodeField b + decodeField c) = 0 := by
      calc
        _ = decodeField a + (decodeField b + (decodeField c + decodeField d)) := by ac_rfl
        _ = 0 := hsum'
    rw [← CharTwo.sub_eq_add] at h
    exact sub_eq_zero.mp h
  refine ⟨b, c, ⟨hab, hbc, by rw [← hd]; exact hcd⟩, ?_⟩
  change [1, b, c, 1 ^^^ b ^^^ c].Perm xs
  rwa [← hd, ← ha]

/-- The field vertex set of a plane lies in an orbit of a covered normalized
representative. The scale is allowed to be any nonzero field element. -/
theorem representatives_cover_affine (reps : List (BitVec 7 × BitVec 7))
    (shards : BitVec 7 → List PlaneOrbitWitness)
    (h : ∀ b, checkOrbitShard reps b (shards b) = true)
    (x : Fin 4 → GF128) (hi : Function.Injective x) (hn : ∀ i, x i ≠ 0)
    (hx : ∑ i, x i = 0) :
    ∃ (p q : BitVec 7) (s : GF128) (n : ℕ), (p, q) ∈ reps ∧ s ≠ 0 ∧ n < 7 ∧
      ∀ z, (∃ i, x i = z) ↔
        ∃ w ∈ wordPlane p q, s * (frobenius^[n]) (decodeField w) = z := by
  let a := x 0
  have ha : a ≠ 0 := hn 0
  let f (i : Fin 4) := encodeField (a⁻¹ * x i)
  have hfi : Function.Injective f := by
    intro i j hh
    apply hi
    have he := congrArg decodeField hh
    simp only [f, decodeField_encodeField] at he
    exact mul_left_cancel₀ (inv_ne_zero ha) he
  have hf1 : f 0 = 1 := by
    apply decodeField_injective
    rw [decodeField_one]
    dsimp only [f]
    rw [decodeField_encodeField]
    exact inv_mul_cancel₀ ha
  have hf0 : ∀ i, f i ≠ 0 := by
    intro i hh
    have he := congrArg decodeField hh
    dsimp only [f] at he
    rw [decodeField_encodeField, decodeField_zero] at he
    exact mul_ne_zero (inv_ne_zero ha) (hn i) he
  have hfs : ((List.ofFn f).map decodeField).sum = 0 := by
    rw [List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_apply, f, decodeField_encodeField, ← Finset.mul_sum, hx, mul_zero]
  obtain ⟨b, c, hc, hp⟩ := normalizedPlane_of_list (List.ofFn f) (by simp)
    (List.nodup_ofFn.mpr hfi) (List.mem_ofFn.mpr ⟨0, hf1⟩)
    (fun hzero => let ⟨i, hi⟩ := List.mem_ofFn.mp hzero; hf0 i hi) hfs
  obtain ⟨p, q, d, n, hpq, hd, hn', hcov⟩ := representatives_cover_normalized reps shards h hc
  refine ⟨p, q, a * decodeField d, n, hpq,
    mul_ne_zero ha (fun h => hd (decodeField_injective (h.trans decodeField_zero.symm))), hn',
    fun z => ?_⟩
  have he (i : Fin 4) (w : BitVec 7) :
      f i = mulWord d (frobeniusPowerWord n w) ↔
        x i = a * decodeField d * (frobenius^[n]) (decodeField w) := by
    rw [← decodeField_injective.eq_iff]
    dsimp only [f]
    rw [decodeField_encodeField, mulWord_spec, frobeniusPowerWord_spec]
    constructor
    · intro h'
      have hh := congrArg (a * ·) h'
      simpa only [← mul_assoc, mul_inv_cancel₀ ha, one_mul] using hh
    · intro h'
      rw [h', ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  constructor
  · rintro ⟨i, rfl⟩
    have hf := (hcov (f i)).mp (hp.mem_iff.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩))
    obtain ⟨w, hw, hwi⟩ := List.mem_map.mp hf
    exact ⟨w, hw, ((he i w).mp hwi.symm).symm⟩
  · rintro ⟨w, hw, rfl⟩
    have hf := hp.mem_iff.mp ((hcov _).mpr (List.mem_map.mpr ⟨w, hw, rfl⟩))
    obtain ⟨i, hi'⟩ := List.mem_ofFn.mp hf
    exact ⟨i, (he i w).mp hi'⟩

end Lemmata.GF128Rank

end
