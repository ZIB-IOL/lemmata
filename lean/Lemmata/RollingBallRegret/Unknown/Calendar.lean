module

public import Lemmata.RollingBallRegret.Unknown.Service
public import Mathlib.Tactic

/-! Translate between the greedy service order and the actual protocol.
One tick consists of a test round followed by a work round. Only the
second round contributes slots. Tick zero is reserved for initialization. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open Finset

structure Calendar (n m : ℕ) where
  ticks : Fin n → ℕ
  top : ℕ
  calls : Fin n → ℕ
  cap : 0 < m
  pos : ∀ i, 0 < ticks i
  divides : ∀ i, ticks i ∣ top
  top_pos : 0 < top
  chain : ∀ i j, i ≤ j → ticks j ∣ ticks i
  load : ∑ i, (calls i : ℝ) / ↑(2 * ticks i) ≤ (m : ℝ) / 2

namespace Calendar
variable {n m : ℕ} (C : Calendar n m) {i j : Fin n} {t u s : ℕ}

def L (i : Fin n) := 2 * C.ticks i
def N := 2 * C.top

theorem le_top (i : Fin n) : C.ticks i ≤ C.top :=
  Nat.le_of_dvd C.top_pos (C.divides i)

theorem aligned (i : Fin n) :
    0 < C.L i ∧ 3 * C.L i ≤ 3 * C.N ∧ C.L i ∣ 3 * C.N := by
  have := C.pos i
  have := C.le_top i
  exact ⟨by unfold L; omega, by unfold L N; omega,
    dvd_mul_of_dvd_right (Nat.mul_dvd_mul_left 2 (C.divides i)) _⟩

def service : Service n where
  period i := C.ticks i * m
  demand := C.calls
  first := 3 * C.top * m
  pos i := Nat.mul_pos (C.pos i) C.cap
  nested i j h := by
    rcases le_total j i with hj | hi
    · exact Nat.mul_dvd_mul_right (C.chain j i hj) _
    · have h' := Nat.mul_le_mul_right m (Nat.le_of_dvd (C.pos i) (C.chain i j hi))
      exact dvd_of_eq (le_antisymm h h')
  load := by
    have hm : 0 < (m : ℝ) := by exact_mod_cast C.cap
    calc
      _ = (∑ i, (C.calls i : ℝ) / ↑(2 * C.ticks i)) * (2 / m) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro i _
        push_cast
        have hp : 0 < (C.ticks i : ℝ) := by exact_mod_cast C.pos i
        field_simp
      _ ≤ m / 2 * (2 / (m : ℝ)) := by gcongr; exact C.load
      _ = 1 := by field_simp

/-- Play and work starts in ticks, release in slots. -/
def block (i : Fin n) (t : ℕ) := t / 2 / C.ticks i * C.ticks i
def work (i : Fin n) (t : ℕ) := C.block i t - 2 * C.ticks i
def release (i : Fin n) (t : ℕ) := C.work i t * m

theorem block_bounds (i : Fin n) (t : ℕ) :
    2 * C.block i t ≤ t ∧ t < 2 * C.block i t + C.L i := by
  have := Nat.div_mul_le_self (t / 2) (C.ticks i)
  have := Nat.lt_div_mul_add (a := t / 2) (C.pos i)
  unfold block L
  omega

theorem block_rounds (i : Fin n) (t : ℕ) :
    t / C.L i * C.L i = 2 * C.block i t := by
  unfold L block
  rw [Nat.div_div_eq_div_mul]
  ring

theorem block_dvd (i : Fin n) (t : ℕ) : C.ticks i ∣ C.block i t := dvd_mul_left ..

theorem before_block (h : C.ticks i ∣ s) (hs : 2 * s ≤ t) : s ≤ C.block i t := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.mul_comm _ k] at hs ⊢
  exact Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le (C.pos i)).mpr (by omega))

theorem release_spec (ht : 3 * C.N ≤ t) (i : Fin n) :
    C.service.period i ∣ C.release i t ∧
    C.service.first ≤ C.release i t + 2 * C.service.period i ∧
    C.ticks i ≤ C.work i t ∧ C.work i t + 2 * C.ticks i = C.block i t := by
  have h := C.before_block (dvd_mul_of_dvd_right (C.divides i) 3)
    (show 2 * (3 * C.top) ≤ t by unfold N at ht; omega)
  have := C.le_top i
  refine ⟨Nat.mul_dvd_mul_right
    (Nat.dvd_sub (C.block_dvd i t) (dvd_mul_left _ _)) _, ?_, by unfold work; omega,
    by unfold work; omega⟩
  change 3 * C.top * m ≤ C.work i t * m + 2 * (C.ticks i * m)
  rw [← mul_assoc 2, ← add_mul]
  exact Nat.mul_le_mul_right _ (by unfold work; omega)

noncomputable def slots (i : Fin n) (t : ℕ) :=
  (Ico (C.release i t) (C.release i t + C.service.period i)).filter
    fun s => C.service.run s = some i

theorem size (ht : 3 * C.N ≤ t) (i : Fin n) : (C.slots i t).card = C.calls i := by
  obtain ⟨hd,hf,_⟩ := C.release_spec ht i
  simpa only [Service.count, sum_boole, Nat.cast_id] using! C.service.finishes hd hf

/-- Call number in a job ↦ global slot, in strictly increasing order. -/
noncomputable def call (ht : 3 * C.N ≤ t) (i : Fin n) : Fin (C.calls i) ↪o ℕ :=
  (C.slots i t).orderEmbOfFin (C.size ht i)

theorem call_spec (ht : 3 * C.N ≤ t) (i : Fin n) (k : Fin (C.calls i)) :
    C.release i t ≤ C.call ht i k ∧ C.call ht i k < C.release i t + C.service.period i ∧
    C.service.run (C.call ht i k) = some i := by
  have h := mem_filter.mp ((C.slots i t).orderEmbOfFin_mem (C.size ht i) k)
  exact ⟨(mem_Ico.mp h.1).1, (mem_Ico.mp h.1).2, h.2⟩

theorem call_start (ht : 3 * C.N ≤ t) (i : Fin n) (k : Fin (C.calls i)) :
    C.service.start i (C.call ht i k) = C.release i t :=
  C.service.start_eq (C.release_spec ht i).1 (C.call_spec ht i k).1 (C.call_spec ht i k).2.1

theorem shared (ht : 3 * C.N ≤ t) (hu : 3 * C.N ≤ u) (h : C.block i t = C.block i u) :
    C.call ht i = C.call hu i := by
  have he : C.slots i t = C.slots i u := by unfold slots release work; rw [h]
  unfold call
  congr

/-- The only reuse of a slot is by plays inheriting the very same job. -/
theorem collision (ht : 3 * C.N ≤ t) (hu : 3 * C.N ≤ u)
    (k : Fin (C.calls i)) (l : Fin (C.calls j)) (he : C.call ht i k = C.call hu j l) :
    i = j ∧ C.block i t = C.block j u ∧ k.val = l.val := by
  have hs := (C.call_spec ht i k).2.2
  rw [he, (C.call_spec hu j l).2.2] at hs
  obtain rfl := Option.some.inj hs
  have h := C.call_start ht j k
  rw [he, C.call_start hu] at h
  have hw := Nat.eq_of_mul_eq_mul_right C.cap h
  have hb : C.block j t = C.block j u := by
    rw [← (C.release_spec ht j).2.2.2, ← (C.release_spec hu j).2.2.2, hw]
  rw [C.shared ht hu hb] at he
  exact ⟨rfl, hb, congrArg Fin.val ((C.call hu j).injective he)⟩

/-- Decode a flattened slot to a zero-based round and an in-round query index. -/
def round (m s : ℕ) := 2 * (s / m) + 1
def index (hm : 0 < m) (s : ℕ) : Fin m := ⟨s % m, Nat.mod_lt _ hm⟩

theorem ordered (hm : 0 < m) (h : s < u) :
    round m s < round m u ∨ (round m s = round m u ∧ index hm s < index hm u) := by
  have hle : s / m ≤ u / m := Nat.div_le_div_right h.le
  unfold round
  rcases hle.eq_or_lt with he | hl
  · right
    refine ⟨by omega, ?_⟩
    change s % m < u % m
    have hs := Nat.div_add_mod s m
    rw [he] at hs
    have := Nat.div_add_mod u m
    omega
  · left; omega

theorem timing (ht : 3 * C.N ≤ t) (i : Fin n) (k : Fin (C.calls i)) :
    let r := round m (C.call ht i k)
    1 < r ∧ r % 2 = 1 ∧ 2 * C.work i t ≤ r ∧ r < 2 * C.work i t + C.L i ∧ r < t := by
  obtain ⟨lo, hi, _⟩ := C.call_spec ht i k
  have h₁ := (Nat.le_div_iff_mul_le C.cap).mpr (show C.work i t * m ≤ _ from lo)
  change _ < C.work i t * m + C.ticks i * m at hi
  rw [← add_mul] at hi
  have h₂ := (Nat.div_lt_iff_lt_mul C.cap).mpr hi
  have := (C.release_spec ht i).2.2
  have := (C.block_bounds i t).1
  have := C.pos i
  unfold round L
  omega

/-- The averaging interval ends precisely when work is released. The lag
counts the current gradient as well as all intervening gradients. -/
theorem data (ht : 3 * C.N ≤ t) (i : Fin n) :
    t / C.L i * C.L i - 3 * C.L i + C.L i = 2 * C.work i t ∧
    2 * C.work i t ≤ t ∧ t + 1 ≤ 2 * C.work i t + 3 * C.L i := by
  rw [C.block_rounds]
  have h := C.block_bounds i t
  have := (C.release_spec ht i).2.2
  unfold L at *
  omega

/-- In a common play the entire parent precedes every child call,
even for coincident work blocks and within-round dependencies. -/
theorem parent (ht : 3 * C.N ≤ t) (hij : i < j)
    (k : Fin (C.calls i)) (l : Fin (C.calls j)) :
    C.call ht i k < C.call ht j l := by
  obtain ⟨_,hi,si⟩ := C.call_spec ht i k
  obtain ⟨lo,_,sj⟩ := C.call_spec ht j l
  by_cases he : C.ticks i = C.ticks j
  · have hp : C.service.period i = C.service.period j := by simp [service, he]
    have h := C.service.parent_first hij hp sj
    have hs : C.service.start i (C.call ht j l) = C.release i t := by
      rw [Service.start, hp, ← Service.start, C.call_start]
      unfold release work block
      rw [he]
    rw [hs] at h
    have h' := (C.service.selected si).2.1
    rw [C.call_start] at h'
    exact lt_of_not_ge fun hn => (not_lt_of_ge (h.trans (Service.count_mono hn))) h'
  · have hd := C.chain i j hij.le
    have hb := C.before_block (hd.trans (C.block_dvd i t)) (C.block_bounds i t).1
    have h2 : 2 * C.ticks j ≤ C.ticks i := by
      obtain ⟨d,hd⟩ := hd
      have : 2 ≤ d := by
        have := C.pos i
        rcases d with _ | _ | d
        · simp at hd; omega
        · simp at hd; contradiction
        · omega
      rw [hd, mul_comm 2]
      exact Nat.mul_le_mul_left _ this
    have := (C.release_spec ht i).2.2.2
    have := (C.release_spec ht j).2.2.2
    apply hi.trans_le
    apply le_trans _ lo
    change C.work i t * m + C.ticks i * m ≤ C.work j t * m
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)

end Calendar
end Lemmata.RollingBallRegret.Unknown
