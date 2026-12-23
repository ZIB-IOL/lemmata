module

public import Lemmata.TspBounds.TspKit.Directed

@[expose] public section

namespace Lemmata.TspBounds

/-! The two normalized coordinates are shared by all enclosures.
Evaluations below are in integer units until the final division. -/
noncomputable section
namespace TspKit.Directed
set_option maxHeartbeats 800000

lemma Qpos : (0:ℝ) < Q := by norm_num [Q]
lemma Qpos' : 0 < Q := by decide

lemma floor_error (a : ℤ) {b : ℤ} (hb : 0 < b) :
    |(a:ℝ)/b - ↑(a/b)| ≤ 1 := by
  have hp := Int.cast_pos (R := ℝ) |>.mpr hb
  have hl := (Int.cast_le (R := ℝ)).mpr (Int.ediv_mul_le a hb.ne')
  have hu := (Int.cast_lt (R := ℝ)).mpr (Int.lt_ediv_add_one_mul_self a hb)
  push_cast only [Int.cast_add,Int.cast_one,Int.cast_mul] at hl hu
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hp).mpr hl))]
  linarith only [(div_lt_iff₀ hp).mpr hu]

structure Point where
  u : ℝ
  v : ℝ
  hu : |u| ≤ 1
  hv : |v| ≤ 1

namespace Form

def lin (f : Form) (p : Point) : ℝ := f.x*p.u + f.y*p.v
def near (f : Form) (p : Point) : ℝ := f.c + f.lin p
def up (f : Form) (p : Point) : ℝ := f.near p + f.e
def Close (f : Form) (p : Point) (z : ℝ) := |z - f.near p| ≤ f.e
def Fits (f : Form) (p : Point) (r : ℝ) := f.Close p (Q*r)

variable {f g : Form} {z w r s : ℝ} {p : Point}

lemma one_ok (p : Point) : one.Fits p 1 := by
  simp [Fits,Close,near,lin,one,wide]
lemma zero_ok (p : Point) : zero.Fits p 0 := by
  simp [Fits,Close,near,lin,zero,wide]
lemma half_ok (p : Point) (hl : 0 ≤ r) (hu : r ≤ 1) : half.Fits p r := by
  norm_num [Fits,Close,near,lin,half,wide,Q,abs_le]
  constructor <;> linarith

lemma lin_le (f : Form) (p : Point) : |f.lin p| ≤ |(f.x:ℝ)| + |(f.y:ℝ)| := by
  unfold lin
  refine (abs_add_le ..).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact mul_le_of_le_one_right (abs_nonneg _) p.hu
  exact mul_le_of_le_one_right (abs_nonneg _) p.hv

lemma Close.error_nn (h : f.Close p z) : 0 ≤ (f.e:ℝ) := (abs_nonneg _).trans h
lemma Close.radius (h : f.Close p z) : |z-f.c| ≤ f.R := by
  unfold R
  push_cast
  refine (abs_sub_le z (f.near p) f.c).trans ?_
  rw [near,add_sub_cancel_left,add_assoc]
  exact add_le_add h (lin_le _ _)
lemma Close.radius_nn (h : f.Close p z) : 0 ≤ (f.R:ℝ) := (abs_nonneg _).trans h.radius
lemma Close.bounds (h : f.Close p z) : (f.lo:ℝ) ≤ z ∧ z ≤ f.hi := by
  unfold lo hi
  push_cast
  obtain ⟨hl,hu⟩ := abs_le.mp h.radius
  constructor <;> linarith
lemma Close.below (h : f.Close p z) : z ≤ f.up p := by
  unfold up
  linarith only [(abs_le.mp h).2]
lemma Close.center_pos (h : f.Close p z) (hl : 0 < f.lo) : 0 < (f.c:ℝ) := by
  have hg := Int.cast_pos (R := ℝ) |>.mpr hl
  rw [lo,Int.cast_sub] at hg
  linarith only [hg,h.radius_nn]
lemma Close.pos (h : f.Close p z) (hl : 0 < f.lo) : 0 < z :=
  lt_of_lt_of_le ((Int.cast_pos (R := ℝ)).mpr hl) h.bounds.1

lemma Fits.below (h : f.Fits p r) : (Q:ℝ)*r ≤ f.up p := Close.below h
lemma Fits.pos (h : f.Fits p r) (hl : 0 < f.lo) : 0 < r :=
  pos_of_mul_pos_right (Close.pos h hl) Qpos.le

lemma Close.add (h : f.Close p z) (k : g.Close p w) : (f + g).Close p (z + w) := by
  change (f.plus g).Close p _
  simp only [Close,near,lin,plus,Int.cast_add] at *
  convert (abs_add_le ..).trans (add_le_add h k) using 2
  ring
lemma Close.neg (h : f.Close p z) : (-f).Close p (-z) := by
  change f.opp.Close p _
  simp only [Close,near,lin,opp,Int.cast_neg] at *
  rw [show -z - _ = -(z - (f.c+(f.x*p.u+f.y*p.v))) by ring,abs_neg]
  exact h
lemma Close.stretch (h : f.Close p z) (n : ℤ) : (f.stretch n).Close p (n*z) := by
  simp only [Close,near,lin,Form.stretch,Int.cast_mul,Int.cast_abs] at *
  rw [show (n:ℝ)*z - _ = n*(z-(f.c+(f.x*p.u+f.y*p.v))) by ring,abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

lemma Fits.add (h : f.Fits p r) (k : g.Fits p s) : (f + g).Fits p (r+s) := by
  rw [Fits,mul_add]; exact Close.add h k
lemma Fits.neg (h : f.Fits p r) : (-f).Fits p (-r) := by
  rw [Fits,mul_neg]; exact Close.neg h
lemma Fits.sub (h : f.Fits p r) (k : g.Fits p s) : (f-g).Fits p (r-s) := by
  rw [sub_eq_add_neg]; exact h.add k.neg
lemma Fits.stretch (h : f.Fits p r) (n : ℤ) : (f.stretch n).Fits p (n*r) := by
  rw [Fits,mul_left_comm]; exact Close.stretch h n

end Form
end TspKit.Directed
