module

public import Lemmata.PerfectComm.Extension
public import Lemmata.PerfectComm.Forbidden

/-! Integer formulations of the asymptotic comparisons, with no real logarithms. -/
@[expose] public section
namespace Lemmata.PerfectComm

/-- Both little-o bounds in one calculation. For each fixed q, the number
of bits times q is at most log² n, and raising the extension size to the
q-th power still gives at most n^(log n), once n is large enough. -/
theorem asymptotic_saving (q : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      bits n * q ≤ (Nat.log 2 n)^2 ∧
      (n + 2 ^ bits n)^q ≤ n^(Nat.log 2 n) := by
  let a := (constant+2) * 4 * q
  refine ⟨2 ^ (2 ^ a), ?_⟩
  intro n hn
  let l := Nat.log 2 n
  let L := digits n
  let d := digits L
  have large : 2^a ≤ l := Nat.le_log_of_pow_le (by decide) hn
  have lp : 0 < l := lt_of_lt_of_le (by positivity) large
  have lL : L = l + 1 := rfl
  have Lp : 0 < L := by omega
  have dl : d ≤ L := Nat.log_lt_self 2 Lp.ne'
  have ad : a < d := Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide)
    (large.trans (show l ≤ L by omega)))
  have hb : bits n * d ≤ constant * L^2 := Nat.div_mul_le_self ..
  have pay : (bits n + L + 1) * d ≤ (constant + 2) * L^2 := by
    have hh : (L+1)*d ≤ (2*L)*L := Nat.mul_le_mul (by omega) dl
    nlinarith only [hb, hh]
  have budget : (bits n + L + 1) * q ≤ l^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < d by omega)
    calc
      _ = ((bits n + L + 1) * d) * q := by ring
      _ ≤ ((constant + 2) * L^2) * q := Nat.mul_le_mul_right _ pay
      _ ≤ ((constant + 2) * (2*l)^2) * q := by
        have : L ≤ 2*l := by omega
        gcongr
      _ = l^2 * a := by unfold a; ring
      _ ≤ l^2 * d := Nat.mul_le_mul_left _ ad.le
  refine ⟨(Nat.mul_le_mul_right _ (show bits n ≤ bits n + L + 1 by omega)).trans budget, ?_⟩
  have bound : n + 2 ^ bits n ≤ 2 ^ (bits n + L + 1) := by
    have h1 : n ≤ 2^L := (Nat.lt_pow_succ_log_self (by decide) n).le
    have h2 : 2^L ≤ 2^(bits n+L) := Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)
    have h3 : 2^bits n ≤ 2^(bits n+L) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)
    rw [pow_succ]
    omega
  have np : 0 < n := lt_of_lt_of_le (by positivity) hn
  calc
    _ ≤ (2^(bits n + L + 1))^q := Nat.pow_le_pow_left bound _
    _ = 2^((bits n + L + 1)*q) := (pow_mul ..).symm
    _ ≤ 2^(l^2) := Nat.pow_le_pow_right (by decide) budget
    _ = (2^l)^l := by rw [sq,pow_mul]
    _ ≤ n^l := Nat.pow_le_pow_left (Nat.pow_log_le_self _ np.ne') _

/-- The extension bound itself, with the asymptotic comparison quantified
uniformly over all perfect graphs above the threshold. -/
theorem perfect_saving (q : ℕ) :
    ∃ N : ℕ, ∀ {α : Type} [Fintype α] {G : SimpleGraph α}, Perfect G →
      N ≤ Fintype.card α → ∃ s : ℕ, HasCliqueLift G s ∧
        s^q ≤ Fintype.card α ^ Nat.log 2 (Fintype.card α) := by
  obtain ⟨N,hn⟩ := asymptotic_saving q
  exact ⟨N, fun {_} _ {_} pg h => ⟨_, perfect_extension pg, (hn _ h).2⟩⟩

/-- If the protocol requires more than floor(log n)^2 / q bits, G must
contain every induced graph of order h in the indicated range. -/
theorem General.universal_of_hard {α : Type} [Fintype α] {G : SimpleGraph α}
    {q h : ℕ} (hq : 0 < q) (hh : 2 ≤ h)
    (hard : ¬Can (game G) ((Nat.log 2 (Fintype.card α))^2 / q))
    (small : 576*h^3*q ≤ Nat.log 2 (digits (Fintype.card α))) (H : SimpleGraph (Fin h)) :
    ∃ f : Fin h → α, Function.Injective f ∧ ∀ i j, H.Adj i j ↔ G.Adj (f i) (f j) := by
  by_contra om
  let n := Fintype.card α
  let l := Nat.log 2 n
  let L := digits n
  let d := digits L
  have big : 20*h^3 ≤ Nat.log 2 L := by
    exact (Nat.mul_le_mul_right _ (by decide : 20 ≤ 576)).trans
      ((Nat.le_mul_of_pos_right _ hq).trans small)
  have lp : 0 < l := by
    have hp : 0 < 20*h^3 := by positivity
    have lt : Nat.log 2 L < L := Nat.log_lt_self 2 (by unfold L digits; omega)
    have : L = l+1 := rfl
    omega
  have bd : generalBits h n * d ≤ 144*h^3*L^2 := Nat.div_mul_le_self ..
  apply hard
  apply (forbidden_communication (G:=G) (H:=H) om hh big).pad
  apply (Nat.le_div_iff_mul_le hq).mpr
  apply Nat.le_of_mul_le_mul_right _ (show 0 < d from Nat.succ_pos _)
  calc
    _ = (generalBits h n * d) * q := by change generalBits h n * q * d = _; ring
    _ ≤ 144*h^3*L^2*q := Nat.mul_le_mul_right _ bd
    _ ≤ 144*h^3*(2*l)^2*q := by
      have : L ≤ 2*l := by change l+1 ≤ 2*l; omega
      gcongr
    _ = l^2*(576*h^3*q) := by ring
    _ ≤ l^2*d := Nat.mul_le_mul_left _ (Nat.le_succ_of_le small)

end Lemmata.PerfectComm
