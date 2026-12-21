import Relative.RankMarkov
import Relative.Negligible
import Relative.ExponentialTransfer

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {β Ω ι : Type*} [Fintype ι] {f : Filter β}
  {s : β → Finset Ω} {X : β → Ω → ι → ℝ} {T h b : β → ℝ}
variable {r : β → Ω → ι → ℝ}

/-- Uniform bounds for the varying rank vector. -/
def Jumps (f : Filter β) (s : β → Finset Ω) (r : β → Ω → ι → ℝ)
    (T b : β → ℝ) : Prop :=
  ∃ M d : ℝ, 0 < d ∧ ∀ᶠ i in f, RankMoments (s i) (r i) (T i) (b i) M d

namespace Jumps
variable (g : Jumps f s r T b)
include g

theorem equivalent (X : β → Ω → ι → ℝ) (μ : β → ι → ℝ)
    {y v : β → ℝ} (ht : Tendsto T f atTop) (hy : Tendsto y f atTop)
    (hr : Tendsto (fun i => log (T i) / y i) f (𝓝 0))
    (hb : SmallAt f b T y) (hv : SmallAt f v T y) :
    (sample s (X+r) μ y v).Equivalent (sample s X μ y v) f := by
  obtain ⟨M,d,hd,hg⟩ := g
  refine ⟨rfl,rfl,fun ε hε A => ?_⟩
  have hl := (log_top ht).const_mul_atTop hd
  filter_upwards [hg,hl.eventually (eventually_ge_atTop 1),hy.eventually_gt_atTop 0,
    negligible_cost ht hy hr hb hv hd hε M A] with i hi hu he hn
  exact (sample_rare (X := X) μ y v he hi hu ε).trans (exp_le_exp.mpr hn)

theorem large_equiv (X : β → Ω → ι → ℝ)
    (ht : Tendsto T f atTop) (hb : SmallAt f b T T) :
    (large s (X+r) T).Equivalent (large s X T) f :=
  g.equivalent X 0 ht ht (log_speed ht) hb (time_small ht)

theorem moderate_equiv (X : β → Ω → ι → ℝ) (μ : ι → ℝ)
    (v : Moderate f T h) (hb : SmallAt f b T (fun i => h i * √(T i))) :
    (moderate s (X+r) T h μ).Equivalent (moderate s X T h μ) f :=
  g.equivalent X _ v.time v.height v.log_height hb v.ratio

end Jumps

end Relative
