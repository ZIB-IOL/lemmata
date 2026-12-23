module

public import Lemmata.TspBounds.TspKit.PrismStrataMenu
public import Lemmata.TspBounds.TspKit.PrismWarpKnots

@[expose] public section

namespace Lemmata.TspBounds

/-! Rounding the linear price of the first negative square. -/
noncomputable section
namespace Prism.Strata.Stage
open TspKit.Directed
open Tensor.Pack (A C)
open Tensor.Pack.Quad (priceTable)
open Tensor.Pack.Quad.Rebate (bottom offset)
open Chart (Input Menu)
set_option maxHeartbeats 1300000

def slope (d : Stage) : ℝ := d.number/1000000
def rate (d : Stage) (v : A × C) := priceTable v + offset d.slope v

lemma extra_bound (n : ℤ) (v : A × C) :
    Q*offset ((n:ℝ)/1000000) v ≤ extra n v.1 v.2 := by
  let z := Q * (2000000*n*raw n v.1 v.2 - 268435456*n*n)
  have he := Int.ediv_mul_le z (b := 536870912000000000000) (by decide)
  have hr := Int.cast_le (R := ℝ) |>.mpr he
  have hc : (0:ℝ) ≤ n/1000000 ↔ (0:ℤ) ≤ n := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<1000000),zero_mul]
    norm_cast
  have hv : Tensor.Pack.Quad.Rebate.edge
      (if 0 ≤ (n:ℝ)/1000000 then bottom else Tensor.Pack.Quad.Rebate.top) v =
      (raw n v.1 v.2:ℝ)/268435456 := by
    rw [if_congr hc rfl rfl]
    unfold Tensor.Pack.Quad.Rebate.edge Tensor.Pack.Quad.Rebate.ordinate raw
    push_cast
    norm_num [Tensor.Pack.Quad.S,Tensor.Pack.Quad.center]
  rw [Tensor.Pack.Quad.Rebate.offset,hv]
  change _ ≤ ((-(z/536870912000000000000):ℤ):ℝ)
  rw [Int.cast_neg]
  rw [Int.cast_mul,Int.cast_ofNat] at hr
  have hz : (z:ℝ) =
      (Q:ℝ)*(2000000*n*raw n v.1 v.2 - 268435456*n*n) := by
    unfold z
    push_cast
    rfl
  rw [hz] at hr
  linarith only [hr]

theorem data (d : Stage) : Menu.Data d.menu Warp.logX Chart.logY d.rate := by
  refine ⟨fun a => Warp.tx_le a.1,fun a => Chart.cx_le a.2,fun v => ?_⟩
  have he : d.menu.extra = Tensor.Pack.Quad.margin := by
    norm_num [Menu.extra,menu,Tensor.Pack.Quad.margin]
  rw [he]
  change _ ≤ ((Chart.bill v.1 v.2 + extra d.number v.1 v.2 : ℤ):ℝ)
  rw [Int.cast_add,rate,slope]
  linarith only [Chart.bill_le v,extra_bound d.number v]

end Prism.Strata.Stage
