module

public import Lemmata.TspBounds.TspKit.PrismEliminate

@[expose] public section

namespace Lemmata.TspBounds

/-! Flip one exterior sign in all 32 fields with a single mask. -/
namespace Prism.Tensor.Pack
open TspKit Finset Radix
open scoped BigOperators
open Weave (Color)
set_option maxHeartbeats 1300000
abbrev Five := Bool × Bool × Bool × Bool × Bool
def signs : Five ≃ Signs where
  toFun p := ![p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2]
  invFun x := (x 0,x 1,x 2,x 3,x 4)
  left_inv _ := rfl
  right_inv x := by funext i;fin_cases i <;> rfl
def head (i : Color) (d : Signs) : Bool := ![d 0,d 1,d 2] i
def stride : Color → ℕ := ![16,8,4]
def flip (i : Color) := changeSign (offset (unit i))
def low (i : Color) (g : Signs → ℕ) (d : Signs) := if head i d then 0 else g d
def stencil (i : Color) := low i (fun _ => 2^122-1)
def mask : Color → ℕ := ![504953219864234489073669948260467999288451883176965126931027250229435969209948160174679443078324381037578349769795707401033848486886762111258114868801691247299412342111736549462146128706156416222171828036920408561461586389771118875160351626010137657386996169363067328694236447245252665447778135756720007917595822287395442867396866260627560125054548128873655855886757234222009179113354220336106350127635250728550973098174431451359148662342133882282429134514666565426783049422900634457702249668183956840168062375752315494226262203673094866022919635474481711786614079029738986811087372250048931509705908577026413953023,
90775093677655594732179727082883974525177853585052162571780998725459860497687637311461861111578824557675788693958381254500577758065092861970599308549256341867204766408777290236763215684289292543775521463878952541676862696366924939246679771828707461978535544142466976041528977936507318842546169899604537212696238827052271825565285932382946005753226121428868085039740759133945900946279322534793330463018647603281161054733398091503881063377046282042540116954135394051781586717072654578874529254734294289565272803382553595724811060781883135696993828536710892188855778448274578134259186014998939652406511190523287871463762710986631481096259410199726282562554132949608408960898994918963319884546200131012184191088602250664320572667173513999432855898333853889895739284732783571728943358909406125195152631555909141432394070567996480173848661232471280411843796025036064985461687668858565998059139531312223441330503995358313011216383,
1217095020852552793195448553936071853436602148633920581059073287368960245946106274640226796055314166015193520296623494048999711503932121506706478452520014621890182435577972876448127959522297480057283151863402641350570917292584697032524760256548112223649348664516416497506436880585031667614186479614848946006035731284559885045296388963390155796624280178805864592994090028826310305589209679031203519170772082842167009807192785714486490363822643553093925100919885963299792095259448352630170708126006869586742635248848237737841144628941938516413722722959195670803006631093020386391088926639981384751670233545598495071885390573245708124457849507268922661286497147264959371340389212268361338809767014336391066376627669108343164844404500260799680642057194119846041764423960230923851429514044199326858883875111701075362677092923167401273433452803949184128498358999145860755922183097563295754137440675725220370789259268463048628452575026802492679118886709588859864488998924475665416692016732951133827792566625964903344505900370167631605982581819405423674907940638317069870081481390424063]
def screen (i : Color) :=
  both fun a => both fun b => both fun c => both fun d => both fun e =>
    let z : Signs := ![a,b,c,d,e]
    stencil i z * radix^address z
def swap (i : Color) (v : ℕ) :=
  let q := Nat.mul 128 (stride i)
  let a := Nat.land v (mask i)
  Nat.add (Nat.shiftLeft a q) (Nat.shiftRight (Nat.sub v a) q)

lemma mask_eq (i) : mask i = lane (stencil i) := by
  have he : ∀ i, mask i = screen i := by decide +kernel
  rw [he,lane,collect,← Equiv.sum_comp signs]
  simp only [screen,both,Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

lemma lane_small (g : Signs → ℕ) (h : ∀ d, g d < 2^122) : ∑ d, g d < radix := by
  exact sum_lt (fun d => (h d).le)
    (by rw [show Fintype.card Signs = 32 by simp [Signs]]; decide)

lemma mask_get (i) (g : Signs → ℕ) (h : ∀ d, g d < 2^122) :
    lane g &&& mask i = lane (low i g) := by
  have he (d) : stencil i d < 2^122 := by unfold stencil low;split <;> norm_num
  rw [mask_eq,lane,lane,lane,radix,keep (by decide : 0 < 128) address_injective
    (lane_small g h) (lane_small _ he)]
  refine congrArg (collect radix address) ?_
  funext d
  unfold stencil low
  split
  · simp
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (h d)]

lemma flip_flip (i d) : flip i (flip i d) = d := shift_shift _ _
lemma head_flip (i d) : head i (flip i d) = !head i d := by
  fin_cases i <;> simp [head,flip,changeSign,shift,offset,unit]
lemma addr_flip (i d) (h : head i d = false) : address (flip i d) = address d + stride i := by
  fin_cases i <;> simp [head] at h <;>
    simp [address,flip,changeSign,shift,offset,unit,stride,h] <;> omega

lemma divide (i) (g : Signs → ℕ) :
    lane g = lane (low i g) + (lane (low i (g ∘ flip i)) <<< (128*stride i)) := by
  have he : lane (low i (g ∘ flip i)) <<< (128*stride i) =
      ∑ d, (if head i d then g d else 0)*radix^address d := by
    rw [← Equiv.sum_comp (flip i),Nat.shiftLeft_eq,pow_mul,lane,collect,sum_mul]
    refine sum_congr rfl fun d _ => ?_
    rw [head_flip,low]
    cases hd : head i d
    · simp [addr_flip i d hd,radix,pow_add,mul_assoc]
    simp
  rw [he,lane,lane,collect,collect,← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  unfold low
  cases head i d <;> simp

lemma swap_eq (i) (g : Signs → ℕ) (h : ∀ d, g d < 2^122) :
    swap i (lane g) = lane (g ∘ flip i) := by
  change ((lane g &&& mask i) <<< (128*stride i)) +
    ((lane g - (lane g &&& mask i)) >>> (128*stride i)) = _
  rw [mask_get i g h,divide i (g ∘ flip i),
    show (g ∘ flip i) ∘ flip i = g by funext d;simp [flip_flip]]
  have hh := congrArg (fun z => z - lane (low i g)) (divide i g)
  simp only [Nat.add_sub_cancel_left] at hh
  rw [hh,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq (lane (low i (g ∘ flip i))),
    Nat.mul_div_cancel _ (by positivity),add_comm]

end Prism.Tensor.Pack
