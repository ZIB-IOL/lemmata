module

public import Lemmata.SparseEquilibria.GameBits

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Bit bounds for decoding a rational column marginal

The repair uses a strict law defined with a choice of real dual multipliers. Only
two statistics of that law reach the decoder, its mass and its mean empirical
density block. They are exactly one and the scaled constant-field table law.
Thus the actual candidates admit a rational formula even without rationality of
the chosen dual multipliers.
-/

open Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD Lemmata.PolyhedralPPAD.Exact
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax
open Asm Size

variable {A : FullInstance} {H lam : ℕ}

/-- The strict column law on tables uses just the supplied point and the matching. -/
def strictColLaw (A : FullInstance) (H : ℕ) : Addr A.n H → Table H → ℝ :=
  realLaw fun _ _ _ _ => jmap A.M (fun i => (A.x0 i : ℝ))

lemma finU_density (hn : 0 < A.n) (hl : 0 < lam) (ι : Addr A.n H) (φ : Table H) :
    ∑ t : FStr A H lam, finU hn t * emp t (.inl (true, false, ι, φ)) =
      finScale A H * Fintype.card (Table H) * strictColLaw A H ι φ := by
  unfold finU
  rw [powLaw_emp ((finLetter A H).mass _) hl, finLetter_vis, finVis_law]
  rfl

/-- The linear component of the repair. -/
def projectedCol (q : FStr A H lam → ℝ) (t : FStr A H lam) : ℝ :=
  q t - mv (finΨ A H lam) q t

/-- The coefficient of the strict law in the repair. -/
def strictWeight (A : FullInstance) (H lam : ℕ) : ℝ := finH A H lam / βStar A H ^ lam

/-- Repaired column mean without forming any slack coordinates of the strict law. -/
def directMean (q : FStr A H lam → ℝ) (ι : Addr A.n H) (φ : Table H) : ℝ :=
  ((∑ t, projectedCol q t) + strictWeight A H lam)⁻¹ *
    ((∑ t, projectedCol q t * emp t (.inl (true, false, ι, φ))) +
      strictWeight A H lam * (finScale A H * Fintype.card (Table H) * strictColLaw A H ι φ)) /
    (finScale A H * Fintype.card (Table H))

/-- The formula holds for every input vector, with no premise on the normalizer. -/
theorem finColMean_direct (hn : 0 < A.n) (hl : 0 < lam) (q : FStr A H lam → ℝ) :
    finColMean (finRep hn q) = directMean q := by
  funext ι φ
  let r := repair (finΨ A H lam) (finU hn) (finH A H lam) (βStar A H ^ lam) q
  have he (t) : r t = projectedCol q t + strictWeight A H lam * finU hn t := rfl
  have hm : ∑ t, r t = (∑ t, projectedCol q t) + strictWeight A H lam := by
    simp only [he, sum_add_distrib, ← mul_sum, (finU_law hn).2, mul_one]
  let l : FinAlph A H := .inl (true, false, ι, φ)
  have hd : ∑ t, r t * emp t l = (∑ t, projectedCol q t * emp t l) +
      strictWeight A H lam * (finScale A H * Fintype.card (Table H) * strictColLaw A H ι φ) := by
    simp only [he, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
    rw [finU_density hn hl ι φ, mul_assoc (finScale A H)]
  change (∑ t, ((∑ s, r s)⁻¹ * r t) * emp t l) / _ = _
  simp only [mul_assoc, ← mul_sum, hm, hd, directMean]
  rfl

/-! ### Height of the strict column law -/

lemma x0_bits (E : EndOfLine) (i : Fin (instF E).n) :
    RatBits (4 * (zetaE E).den) ((instF E).x0 i : ℝ) := by
  obtain ⟨hd, h0, h1⟩ := x0_den_dvd E i
  have hden := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 4) (zetaE E).den_pos) hd
  refine RatBits.of_rat _ ?_ hden
  let q := (instF E).x0 i
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr h0
  have hle : q.num ≤ q.den := by
    have hu := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg q.den : (0 : ℚ) ≤ q.den)
    rw [Rat.mul_den_eq_num, one_mul] at hu
    exact_mod_cast hu
  change q.num.natAbs ≤ _
  change q.den ≤ _ at hden
  omega

lemma matching_bits {ι : Type*} {x : ι → ℝ} {b : ℕ} (M : Matching ι)
    (hx : ∀ i, RatBits b (x i)) (i : ι) : RatBits b (M.apply x i) := by
  unfold Matching.apply
  split
  · exact RatBits.zero _
  · exact hx _

lemma signProb_bits {x : ℝ} {b : ℕ} (hx : RatBits b x) (σ : Bool) :
    RatBits (2 + (b + 16) + 1 + 1) (signProb (prob x) σ) := by
  have h2 : RatBits 2 2 := by simpa using RatBits.nat 2
  have h16 : RatBits 16 16 := by simpa using RatBits.nat 16
  have hp : RatBits (2 + (b + 16) + 1) (prob x) := by
    simpa only [zero_add, prob] using ((RatBits.one 0).div h2).add (hx.div h16)
  unfold signProb
  split
  · exact hp.mono (Nat.le_succ _)
  · simpa only [zero_add] using (RatBits.one 0).sub hp

theorem polyBits_strictColLaw (H : ℕ) :
    ∃ b : EndOfLine → ℕ, PolyN b ∧ ∀ E ι φ, RatBits (b E) (strictColLaw (instF E) H ι φ) := by
  let a := fun E => 4 * (zetaE E).den
  have pa : PolyN a := (PolyN.const 4).mul poly_zeta_den
  refine ⟨fun E => H * (2 ^ H * (2 + (a E + a E + 1 + 16) + 1 + 1)), by polyN, fun E ι φ => ?_⟩
  have hx (i) : RatBits (a E + a E + 1) (jmap (instF E).M (fun j => ((instF E).x0 j : ℝ)) i) :=
    (x0_bits E i).add (matching_bits (instF E).M (x0_bits E) i)
  unfold strictColLaw realLaw fac
  refine RatBits.mono (b := (univ : Finset (Fin H)).card *
    (2 ^ H * (2 + (a E + a E + 1 + 16) + 1 + 1))) ?_ (by simp)
  apply RatBits.prod
  intro k _
  refine (RatBits.prod (s := univ) (fun node _ => signProb_bits (hx (ι k)) (φ k node))).mono ?_
  apply Nat.mul_le_mul_right
  simp only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact Nat.pow_le_pow_right (by decide) k.isLt.le

/-! ### From a marginal of polynomial height to the candidate list -/

lemma polyRat_strictWeight (H lam : ℕ) : PolyRat fun E => strictWeight (instF E) H lam := by
  have hb := (polyRat_βStar H).pow lam
  have he := (PolyRat.const (ofNat_mem ratS 2)).mul (polyRat_finEps H lam)
  exact ((he.mul ((polyRat_finDbar H).add (PolyRat.const finE0_rat))).div hb).div hb

lemma polyBits_projectedCol (H lam : ℕ) {b : EndOfLine → ℕ} (pb : PolyN b) :
    ∃ r : EndOfLine → ℕ, PolyN r ∧ ∀ E (q : FStr (instF E) H lam → ℝ),
      (∀ t, RatBits (b E) (q t)) → ∀ t, RatBits (r E) (projectedCol q t) := by
  obtain ⟨p, pp, hp⟩ := polyBits_finΨ H lam
  refine ⟨_, (pb.add ((poly_finN H lam).mul ((pp.add pb).add (PolyN.const 1)))).add
    (PolyN.const 1), fun E q hq t => ?_⟩
  exact (hq t).sub (RatBits.univSum fun s => (hp E t s).mul (hq s))

theorem polyBits_directMean (H lam : ℕ) {b : EndOfLine → ℕ} (pb : PolyN b) :
    ∃ d : EndOfLine → ℕ, PolyN d ∧ ∀ E (q : FStr (instF E) H lam → ℝ),
      (∀ t, RatBits (b E) (q t)) → ∀ ι φ, RatBits (d E) (directMean q ι φ) := by
  obtain ⟨r, pr, hr⟩ := polyBits_projectedCol H lam pb
  obtain ⟨w, pw, hw⟩ := polyRat_strictWeight H lam
  obtain ⟨z, pz, hz⟩ := polyBits_strictColLaw H
  obtain ⟨c, pc, hc⟩ := (polyRat_scale H).mul
    (PolyRat.const (natCast_mem_ratS (Fintype.card (Table H))))
  let n := fun E => finN (instF E) H lam
  have pn : PolyN n := poly_finN H lam
  refine ⟨fun E => (n E * (r E + 1) + w E + 1) +
    (n E * (r E + (lam + lam) + 1) + (w E + (c E + z E)) + 1) + c E, by polyN,
    fun E q hq ι φ => ?_⟩
  have h := hr E q hq
  have hs := ((RatBits.univSum h).add (hw E)).inv
  have ht := RatBits.univSum (fun t => (h t).mul (emp_bits t (.inl (true, false, ι, φ))))
  exact (hs.mul (ht.add ((hw E).mul ((hc E).mul (hz E ι φ))))).div (hc E)

/-- Budget for one branch ratio, followed by its affine rescaling. -/
def readBits (H b : ℕ) : ℕ :=
  16 + (Fintype.card (Table H) * (b + 1) + Fintype.card (Table H) * (b + 1) + 2 + 1)

lemma readField_bits {n b : ℕ} {a : Addr n H → Table H → ℝ} (ha : ∀ ι φ, RatBits b (a ι φ))
    (ι : Addr n H) (k : Fin H) (s o : Signs H) (i : Fin n) :
    RatBits (readBits H b) (readField a ι k s o i) := by
  have h2 : RatBits 2 (1 / 2) := by
    have hc : RatBits 2 2 := by simpa using RatBits.nat 2
    simpa only [zero_add] using (RatBits.one 0).div hc
  have h16 : RatBits 16 16 := by simpa using RatBits.nat 16
  unfold readField readBits reach
  refine h16.mul (RatBits.sub (RatBits.div (RatBits.univSum fun θ => ?_)
    (RatBits.univSum fun θ => ?_)) h2) <;> split <;> first | exact ha _ _ | exact RatBits.zero _

/-- Uniform in both the marginal and the history. No rank or regret assumption
is required for this bound on the decoder's intermediate rational points. -/
theorem polyBits_finCandidate (H : ℕ) (hl : 0 < lam) {b : EndOfLine → ℕ} (pb : PolyN b) :
    ∃ d : EndOfLine → ℕ, PolyN d ∧ ∀ E (q : SparseVI.Actions (finN (instF E) H lam)),
      (∀ t, RatBits (b E) (q t)) → ∀ ι k s o i,
        RatBits (d E) (finCandidate (instF_pos E) q ι k s o i) := by
  obtain ⟨r, pr, hr⟩ := polyBits_directMean H lam pb
  have pd : PolyN fun E => readBits H (r E) := by unfold readBits; polyN
  refine ⟨_, (pd.add pd).add (PolyN.const 1), fun E q hq ι k s o i => ?_⟩
  let p := q ∘ finIndex (instF E) H lam
  have hf := readField_bits (hr E p (fun t => hq _)) ι k o s
  unfold finCandidate
  rw [finColMean_direct (instF_pos E) hl]
  exact (hf i).sub (matching_bits (instF E).M hf i)

/-- An entrywise polynomial height bound on the answer table suffices. -/
theorem polyBits_tableCandidate (H : ℕ) (hl : 0 < lam) {b : EndOfLine → ℕ} (pb : PolyN b) :
    ∃ d : EndOfLine → ℕ, PolyN d ∧ ∀ E (w : SparseVI.Law (finN (instF E) H lam)),
      (∀ i j, RatBits (b E) (w i j)) → ∀ ι k s o i,
        RatBits (d E) (finCandidate (instF_pos E) (SparseVI.colMarg w) ι k s o i) := by
  obtain ⟨d, pd, hd⟩ := polyBits_finCandidate H hl
    ((poly_finN H lam).mul (pb.add (PolyN.const 1)))
  refine ⟨d, pd, fun E w hw => hd E (SparseVI.colMarg w) (fun j => ?_)⟩
  simpa only [Fintype.card_fin, SparseVI.colMarg] using RatBits.univSum (fun i => hw i j)

end Lemmata.SparseEquilibria.Exchange
