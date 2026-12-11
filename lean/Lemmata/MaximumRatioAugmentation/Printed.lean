module

public import Lemmata.MaximumRatioAugmentation.Lower
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-! Return to the literal interleaved pairs and the complete unscaled binary
objective in items (i)--(vi). The compressed prefix omitted low constant bits. -/
namespace Lemmata.MaximumRatioAugmentation.Arithmetic
open Finset

/-- The Walsh convention equals item (i)'s low bit of the binary inner product. -/
theorem eps_formula (m i j : ℕ) : eps m i j = decide ((∑ k : Fin (digits m),
    ((affine (prime m) i (j/2^(digits m))).testBit k.val).toNat * (j.testBit k.val).toNat)%2=1) := by
  let d := digits m; let a := affine (prime m) i (j/2^d)
  have factor (k : Fin d) : Walsh.signBit ((binary d a k) && (binary d (j%2^d) k)) =
      (-1:ℤ)^((a.testBit k.val).toNat*(j.testBit k.val).toNat) := by
    simp only [binary,Nat.testBit_mod_two_pow,k.isLt,decide_true,Bool.true_and]
    cases a.testBit k.val <;> cases j.testBit k.val <;> decide
  change decide ((∏ k : Fin d, Walsh.signBit ((binary d a k) && (binary d (j%2^d) k)))=(-1:ℤ))=_
  simp only [factor,prod_pow_eq_pow_sum,neg_one_pow_eq_neg_one_iff_odd (by decide : (-1:ℤ)≠1),Nat.odd_iff]; rfl

def firstIdx (w u : ℕ) (j : Fin w) : Fin (w+(w+u)) := Fin.castAdd (w+u) j
def secondIdx (w u : ℕ) (j : Fin w) : Fin (w+(w+u)) := Fin.natAdd w (Fin.castAdd u j)
def tailIdx (w u : ℕ) (j : Fin u) : Fin (w+(w+u)) := Fin.natAdd w (Fin.natAdd w j)

def pairPlane {w u} (x : Vertex (w+(w+u))) (j : Fin (w*2)) :=
  let ix := finProdFinEquiv.symm j
  if ix.2=0 then x (firstIdx w u ix.1) else x (secondIdx w u ix.1)

def restore {w u} (s : ℕ) (x : Vertex (w+(w+u))) : Vertex (w*2+(s+u)) :=
  Fin.append (pairPlane x) (Fin.append (fun _ : Fin s => false) (fun j => x (tailIdx w u j)))

def printedCost (w u s : ℕ) : Fin (w*2+(s+u)) → ℤ :=
  Fin.append (fun _ : Fin (w*2) => 0) (fun j => -(2:ℤ)^j.val)

lemma restored_objective (m q s : ℕ) (x : Vertex (dim m q)) :
    objective (printedCost (width m) (U m q) s) (restore s x) = 2^s*objective (cost m q) x := by
  simp [objective,printedCost,restore,Fin.sum_univ_add,cost,bit,tailIdx,pow_add,mul_sum,Fin.val_natAdd,mul_assoc]

lemma restored_dist {w u} (s : ℕ) (x y : Vertex (w+(w+u))) : hamming (restore s x) (restore s y)=hamming x y := by
  have pairs : (∑ j : Fin (w*2), if pairPlane x j=pairPlane y j then 0 else 1 : ℕ) =
      (∑ j : Fin w, if x (firstIdx w u j)=y (firstIdx w u j) then 0 else 1) +
      ∑ j : Fin w, if x (secondIdx w u j)=y (secondIdx w u j) then 0 else 1 := by
    rw [←Equiv.sum_comp (@finProdFinEquiv w 2),Fintype.sum_prod_type,←sum_add_distrib]
    apply sum_congr rfl; intro j _; simp [Fin.sum_univ_two,pairPlane]
  simp [hamming,restore,Fin.sum_univ_add,pairs,firstIdx,secondIdx,tailIdx,add_assoc]; rfl

private lemma restored_step_iff {m q s} {x : ℕ → Vertex (dim m q)} {K i j : ℕ} :
    RatioMax (points (fun k => restore s (x k)) K) (printedCost (width m) (U m q) s) (restore s (x i)) (restore s (x j)) ↔
    RatioMax (points x K) (cost m q) (x i) (x j) := by
  have pos : 0<(2:ℤ)^s := by positivity
  have gain_eq (a b : Vertex (dim m q)) : gain (printedCost _ _ s) (restore s a) (restore s b) = 2^s*gain (cost m q) a b := by simp [gain,restored_objective,mul_sub]
  have inj : Function.Injective (restore (w:=width m) (u:=U m q) s) := by
    intro a b eq; apply (hamming_eq_zero_iff ..).mp; rw [←restored_dist s,eq]; exact (hamming_eq_zero_iff ..).mpr rfl
  have mem (a) : restore s a∈points (fun k => restore s (x k)) K ↔ a∈points x K := by
    constructor <;> intro h <;> obtain ⟨k,hk,eq⟩ := mem_image.mp h
    · exact mem_image.mpr ⟨k,hk,inj eq⟩
    · exact mem_image.mpr ⟨k,hk,congrArg (restore s) eq⟩
  constructor <;> rintro ⟨hj,hp,hb⟩
  · refine ⟨(mem _).mp hj,?_,?_⟩
    · simpa only [gain_eq,mul_pos_iff_of_pos_left pos] using hp
    · intro z hz; simpa only [gain_eq,restored_dist,mul_assoc,mul_le_mul_iff_right₀ pos] using hb (restore s z) ((mem _).mpr hz)
  · refine ⟨(mem _).mpr hj,by rw [gain_eq]; exact mul_pos pos hp,?_⟩
    intro z hz; obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    simpa only [gain_eq,restored_dist,mul_assoc,mul_le_mul_iff_right₀ pos] using hb (x k) (mem_image.mpr ⟨k,hk,rfl⟩)

def stages (m : ℕ) := 30*m^2-1
abbrev printedDim (m : ℕ) := width m*2+(2+U m (stages m))
noncomputable def printed (m i : ℕ) : Vertex (printedDim m) := restore 2 (vertex m (stages m) i)
def cm (m : ℕ) := printedCost (width m) (U m (stages m)) 2

/-- The advertised T_m and n_m, not just asymptotic equivalents. -/
theorem printed_size {m : ℕ} (hm:12≤m) : H m*stages m=90*m^3-3*m ∧ printedDim m=90*m^2+m.log2+1 := by
  have h : 2≤30*m^2 := by nlinarith [Nat.mul_self_le_mul_self hm]
  constructor
  · have hh : stages m+1=30*m^2 := by unfold stages; omega
    dsimp [H]; have he := congrArg (3*m*·) hh; rw [Nat.mul_add_one,show 3*m*(30*m^2)=90*m^3 by ring] at he; omega
  · unfold printedDim width U bwidth stages; omega

/-- `thm:lower` on the literally interleaved full-dimensional set with c_m:
complete listed run and an exact characterization of every maximizing move. -/
theorem printed_lower {m} (hm:12≤m) : let K := H m*stages m; let x := printed m; let S := points x K
    FullRun S (cm m) x K ∧ ∀ i j, i<K → j≤K → (RatioMax S (cm m) (x i) (x j) ↔ Allowed (H m) i j) := by
  have g := concrete_geometry (m:=m) hm (le_refl (stages m))
  have full := g.full hm
  refine ⟨⟨mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩,fun i hi => restored_step_iff.mpr (full.2.1 i hi),?_⟩,fun i j hi hj => restored_step_iff.trans (g.max_iff hm hi hj)⟩
  intro z hz; obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
  have eq := full.2.2 _ (mem_image.mpr ⟨k,hk,rfl⟩)
  simpa only [printed,cm,restored_objective] using (mul_le_mul_of_nonneg_left eq (show 0≤(2:ℤ)^2 by decide))

/-- The literal endpoint and per-stage conclusions for every maximizing tie decision. -/
theorem printed_stage_visits {m N : ℕ} (hm:12≤m) (y : ℕ → Vertex (printedDim m)) (start : y 0=printed m 0)
    (run : FullRun (points (printed m) (H m*stages m)) (cm m) y N) :
    ∃ times : Fin (stages m+1) → ℕ, (∀ μ, times μ≤N ∧ y (times μ)=printed m (H m*μ)) ∧
      ∀ μ : Fin (stages m), times μ.castSucc + ((H m+1)/2) ≤ times μ.succ := by
  classical
  let x := vertex m (stages m); let K := H m*stages m
  have p (k : ℕ) : ∃ i : ℕ, k≤N → y k=printed m i := by
    by_cases h : k≤N
    · have hmem : y k∈points (printed m) K := by cases k with | zero => exact run.1 | succ k => exact (run.2.1 k (by omega)).1
      obtain ⟨i,_,he⟩ := mem_image.mp hmem; exact ⟨i,fun _ => he.symm⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  let idx k := (p k).choose
  have he (k) (hk:k≤N) : y k=printed m (idx k) := (p k).choose_spec hk
  have inj {a b : Vertex (dim m (stages m))} (e:restore 2 a=restore 2 b) : a=b :=
    (hamming_eq_zero_iff ..).mp (by rw [←restored_dist 2,e]; exact (hamming_eq_zero_iff ..).mpr rfl)
  have hs : x (idx 0)=x 0 := inj ((he _ (Nat.zero_le _)).symm.trans start)
  have steps (k) (hk:k<N) : RatioMax (points x K) (cost m (stages m)) (x (idx k)) (x (idx (k+1))) := by
    apply (restored_step_iff (s:=2)).mp; have hh := run.2.1 k hk; rwa [he k hk.le,he (k+1) hk] at hh
  have stop (z) (hz:z∈points x K) : objective (cost m (stages m)) z ≤ objective (cost m (stages m)) (x (idx N)) := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    have hb := run.2.2 _ (mem_image.mpr ⟨j,hj,rfl⟩); rw [he N le_rfl] at hb
    simpa [cm,printed,restored_objective,x] using hb
  obtain ⟨times,vis,dist⟩ := (concrete_geometry hm (le_refl (stages m))).stage_visits hm (fun k => x (idx k)) hs steps stop
  refine ⟨times,fun μ => ⟨(vis μ).1,(he _ (vis μ).1).trans (congrArg (restore 2) (vis μ).2)⟩,dist⟩

end Lemmata.MaximumRatioAugmentation.Arithmetic
