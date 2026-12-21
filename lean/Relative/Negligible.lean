import Relative.Speeds

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {β : Type*} {f : Filter β} {T b v y : β → ℝ}

def SmallAt (f : Filter β) (b T y : β → ℝ) :=
  Tendsto (fun i => b i / (y i * log (T i))) f (𝓝 0)

theorem negligible_cost (ht : Tendsto T f atTop) (hy : Tendsto y f atTop)
    (hr : Tendsto (fun i => log (T i) / y i) f (𝓝 0))
    (hb : SmallAt f b T y) (hv : SmallAt f v T y)
    {d ε : ℝ} (hd : 0 < d) (he : 0 < ε) (M A : ℝ) :
    ∀ᶠ i in f, M*((d*log (T i))^2+b i) - d*log (T i)*(ε*y i) ≤ -v i*A := by
  have h1 := hr.const_mul (M*d^2)
  have h2 := (show Tendsto _ _ _ from hb).const_mul M
  have h3 := (show Tendsto _ _ _ from hv).const_mul A
  have h4 := (h1.add h2).add h3
  have hl := h4.eventually_le_const (show M*d^2*0 + M*0 + A*0 < d*ε by
    simpa only [mul_zero,add_zero] using mul_pos hd he)
  filter_upwards [hl,ht.eventually_gt_atTop 1,hy.eventually_gt_atTop 0] with i hi hT hy'
  have hp := log_pos hT
  field_simp at hi
  linarith

theorem time_small (ht : Tendsto T f atTop) : SmallAt f T T T := by
  apply ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (log_top ht)).congr'
  filter_upwards [ht.eventually_gt_atTop 1] with i hi
  have := log_pos hi
  have : 0 < T i := by linarith
  field_simp

theorem fixed_small (T y : β → ℝ) : SmallAt f (fun _ => 0) T y := by
  simpa only [SmallAt,zero_div] using
    (show Tendsto (fun _ => (0:ℝ)) f (𝓝 0) from tendsto_const_nhds)

end Relative
