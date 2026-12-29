module

public import Lemmata.PolyhedralPPAD.Size.KBound

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The integer normalization of `kQ`

Every entry `Rq r x` lies in `(1/(dA·m))ℤ` (`Rq_QD`), so
`N(r,x) := Rq r x · dA · m` is an integer. With `Dm = dA·m` and
`g = gcd(Dm, |N(r,x)| over all r, x)`:

* `Lc = Dm / g` (`Lc_eq`), refining `Lc ∣ Dm` (`Lc_dvd`);
* `kX r x = (|O| + |V| + 1) · N(r,x) / g` (`kX_eq`), an exact integer division.

So the builder needs only integer sums, one gcd and exact divisions; no rational arithmetic.
The generic statement (`lcm_den_eq`): for integers `N i` and `D > 0`, the lcm of the reduced
denominators of `N i / D` is `D / gcd(D, gcd_i |N i|)`. It covers zero entries (`gcd(D, 0) = D`)
and signs (only `|N i|` enters the gcd; the sign stays in `N i`).
-/

open Finset

namespace Lemmata.PolyhedralPPAD.KNorm

open Logical

section Generic

variable {ι : Type*} (s : Finset ι) (N : ι → ℤ) {D : ℕ}

/-- The gcd of `D` and all `|N i|`. -/
def gN (D : ℕ) : ℕ := Nat.gcd D (s.gcd fun i => (N i).natAbs)

lemma gN_dvd_D : gN s N D ∣ D := Nat.gcd_dvd_left _ _

lemma gN_dvd (i : ι) (hi : i ∈ s) : (gN s N D : ℤ) ∣ N i := by
  rw [Int.natCast_dvd]
  exact (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd hi)

lemma gN_pos (hD : 0 < D) : 0 < gN s N D := Nat.gcd_pos_of_pos_left _ hD

/-- **The lcm of the denominators of `N i / D` is `D / gcd(D, gcd_i |N i|)`.** -/
theorem lcm_den_eq (hD : 0 < D) :
    s.lcm (fun i => ((N i : ℚ) / D).den) = D / gN s N D := by
  set g := gN s N D
  have hg : 0 < g := gN_pos s N hD
  have hgD : g ∣ D := gN_dvd_D s N
  have hL : 0 < D / g := Nat.div_pos (Nat.le_of_dvd hD hgD) hg
  apply Nat.dvd_antisymm
  · refine Finset.lcm_dvd fun i hi => QD.den_dvd ?_ hL
    obtain ⟨t, ht⟩ := gN_dvd (D := D) s N i hi
    refine ⟨t, ?_⟩
    obtain ⟨u, hu⟩ := hgD
    have hu0 : (u : ℚ) ≠ 0 := by
      rintro h; norm_cast at h; subst h; simp at hu; omega
    have hg0 : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
    rw [hu, Nat.mul_div_cancel_left u hg, ht]
    push_cast
    field_simp
    ring
  · set Lc := s.lcm (fun i => ((N i : ℚ) / D).den)
    have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    -- `D ∣ |N i| · Lc` for every `i`.
    have h1 : ∀ i ∈ s, D ∣ (N i).natAbs * Lc := by
      intro i hi
      obtain ⟨z, hz⟩ := QD.of_den_dvd (Finset.dvd_lcm (f := fun i => ((N i : ℚ) / D).den) hi)
      have e : N i * (Lc : ℤ) = z * D := by
        have : ((N i : ℚ) / D) * Lc * D = z * D := by rw [hz]
        field_simp at this
        have h' : N i * (Lc : ℤ) = D * z := by exact_mod_cast this
        rw [h', mul_comm]
      have : (D : ℤ) ∣ N i * Lc := ⟨z, by rw [e, mul_comm]⟩
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul] at this
      simpa using this
    have h2 : D ∣ (s.gcd fun i => (N i).natAbs) * Lc := by
      have := Finset.dvd_gcd (s := s) (f := fun i => (N i).natAbs * Lc) h1
      rwa [Finset.gcd_mul_right, normalize_eq] at this
    have h3 : D ∣ g * Lc := by
      have := Nat.dvd_gcd (dvd_mul_right D Lc) h2
      rwa [Nat.gcd_mul_right] at this
    exact (Nat.div_dvd_iff_dvd_mul hgD hg).2 h3

/-- The reduced denominator of `N / D`. -/
theorem den_eq (n : ℤ) (hD : 0 < D) : ((n : ℚ) / D).den = D / Nat.gcd n.natAbs D := by
  have := lcm_den_eq ({()} : Finset Unit) (fun _ => n) hD
  simp only [Finset.lcm_singleton, normalize_eq, gN, Finset.gcd_singleton] at this
  rw [this, Nat.gcd_comm]

end Generic

end Lemmata.PolyhedralPPAD.KNorm

namespace Lemmata.PolyhedralPPAD.Asm

open Lookup Coding LG Logical Compiler KNorm
open _root_.Lemmata.PolyhedralPPAD.Field

variable {Γ : LocalGraph} (𝔈 : Enc Γ) (P : Prog 𝔈.m NIN NSC 3) {vs : Γ.Label}
  (H : Γ.Recip vs) {d : ℕ}

/-- The integer `N(r,x) = Rq r x · d · m`. -/
noncomputable def NQ (d : ℕ) (r x : XV 𝔈 P.nF) : ℤ := (Rq 𝔈 P H r x * (d * 𝔈.m : ℕ)).num

/-- The gcd of `d·m` and all `|N(r,x)|`. -/
noncomputable def gQ (d : ℕ) : ℕ :=
  gN (univ : Finset (XV 𝔈 P.nF × XV 𝔈 P.nF)) (fun rx => NQ 𝔈 P H d rx.1 rx.2) (d * 𝔈.m)

theorem gQ_dvd (r x : XV 𝔈 P.nF) : (gQ 𝔈 P H d : ℤ) ∣ NQ 𝔈 P H d r x := by
  unfold gQ
  exact gN_dvd (D := d * 𝔈.m) univ (fun rx => NQ 𝔈 P H d rx.1 rx.2) (r, x) (mem_univ _)

lemma gQ_dvd_Dm : gQ 𝔈 P H d ∣ d * 𝔈.m := by unfold gQ; exact gN_dvd_D _ _

lemma gQ_pos (hd : 0 < d) : 0 < gQ 𝔈 P H d := by
  unfold gQ; exact gN_pos _ _ (Nat.mul_pos hd 𝔈.m_pos)

variable (hP : P.DenDvd d)
include hP

theorem NQ_cast (r x : XV 𝔈 P.nF) :
    (NQ 𝔈 P H d r x : ℚ) = Rq 𝔈 P H r x * (d * 𝔈.m : ℕ) := by
  obtain ⟨z, hz⟩ := Rq_QD 𝔈 P H hP r x
  unfold NQ
  push_cast at hz ⊢
  rw [hz, Rat.num_intCast]

theorem Rq_eq_NQ (hd : 0 < d) (r x : XV 𝔈 P.nF) :
    Rq 𝔈 P H r x = (NQ 𝔈 P H d r x : ℚ) / (d * 𝔈.m : ℕ) := by
  have : ((d * 𝔈.m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hd 𝔈.m_pos).ne'
  rw [NQ_cast 𝔈 P H hP, mul_div_cancel_right₀ _ this]

/-- **`Lc = d·m / gcd(d·m, |N(r,x)| over all r, x)`.** -/
theorem Lc_eq (hd : 0 < d) : Lc 𝔈 P H = d * 𝔈.m / gQ 𝔈 P H d := by
  unfold Lc gQ
  rw [← lcm_den_eq _ _ (Nat.mul_pos hd 𝔈.m_pos)]
  congr 1
  funext rx
  rw [Rq_eq_NQ 𝔈 P H hP hd]

/-- **`kX r x = (|O| + |V| + 1) · N(r,x) / g`**, an exact division (`gQ_dvd`). -/
theorem kX_eq (hd : 0 < d) (r x : XV 𝔈 P.nF) :
    kX 𝔈 P H r x = (Fintype.card (Sys 𝔈 P).O + Fintype.card (Sys 𝔈 P).V + 1 : ℕ) *
      NQ 𝔈 P H d r x / (gQ 𝔈 P H d : ℤ) := by
  have hDm := Nat.mul_pos hd 𝔈.m_pos
  have hg := gQ_pos 𝔈 P H hd
  have hgD := gQ_dvd_Dm 𝔈 P H (d := d)
  obtain ⟨t, ht⟩ := gQ_dvd 𝔈 P H (d := d) r x
  have hg0 : (gQ 𝔈 P H d : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [ht, mul_left_comm, Int.mul_ediv_cancel_left _ hg0]
  have hq := kX_cast_q 𝔈 P H r x
  rw [Rq_eq_NQ 𝔈 P H hP hd, ht, Kc, Lc_eq 𝔈 P H hP hd] at hq
  obtain ⟨u, hu⟩ := hgD
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hu; omega
  rw [hu, Nat.mul_div_cancel_left u hg] at hq
  generalize (Fintype.card (Sys 𝔈 P).O + Fintype.card (Sys 𝔈 P).V + 1) = M at hq ⊢
  generalize kX 𝔈 P H r x = k at hq ⊢
  generalize gQ 𝔈 P H d = g at hq hg hg0 ⊢
  have hgq : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  have huq : (u : ℚ) ≠ 0 := by exact_mod_cast hu0
  have : (k : ℚ) = ((M * t : ℤ) : ℚ) := by
    rw [hq]; push_cast; field_simp
  exact_mod_cast this

end Lemmata.PolyhedralPPAD.Asm

namespace Lemmata.PolyhedralPPAD.Asm

open Lookup Compiler LG

variable (E : EndOfLine)

/-- **The integer matrix of `E`**: `kX r x = (|O| + |V| + 1) · N(r,x) / g` with
`N(r,x) = Rq r x · dA · m` and `g = gcd(dA·m, all |N(r,x)|)`. -/
theorem kX_E (r x : XV (encE E) (progA (encE E).m).nF) :
    kX (encE E) (progA (encE E).m) (recip E) r x =
      (Fintype.card (Sys (encE E) (progA (encE E).m)).O +
        Fintype.card (Sys (encE E) (progA (encE E).m)).V + 1 : ℕ) *
      NQ (encE E) (progA (encE E).m) (recip E) dA r x /
        (gQ (encE E) (progA (encE E).m) (recip E) dA : ℤ) :=
  kX_eq _ _ _ (progA_den (encE E).m_pos) dA_pos r x

end Lemmata.PolyhedralPPAD.Asm
