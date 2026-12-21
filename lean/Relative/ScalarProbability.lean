import Relative.ScalarRate

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Scalar
variable {κ ι : Type*} [Fintype κ] [Fintype ι]
    {B : κ → ι → ℝ} {α : κ → ℝ} {j : ι} {q t L : ℝ}
variable {β Ω : Type*} {f : Filter β} {P : Trial β Ω ι}
    (p : P.Principle f (PoissonRate B α))
    (ha : ∀ i, 0 < α i) (e : slope B α j t = q)

include p ha e

theorem upper (ht : t < 0) (hu : L < cost B α j t) :
    ∀ᶠ i in f, P.prob i {x | x j < q} ≤ exp (-P.speed i * L) := by
  obtain ⟨A,hA,hB⟩ := exists_between hu
  have hs : ∀ x ∈ {x : ι → ℝ | x j ≤ q}, ¬ PoissonRate B α x A := by
    intro x hx he
    have hh := mul_le_mul_of_nonpos_left (show x j ≤ q from hx) ht.le
    rw [cost,e] at hB
    linarith only [hh,hB,test_bound ha he j t]
  have hclosed : IsClosed {x : ι → ℝ | x j ≤ q} :=
    isClosed_le (continuous_apply j) continuous_const
  have hsub : {x : ι → ℝ | x j < q} ⊆ {x | x j ≤ q} := fun x hx => (show x j < q from hx).le
  have hc := p.closed _ hclosed A L hA hs
  exact hc.mono fun i hi => (P.prob_mono i hsub).trans hi

theorem lower (h : ∀ c, 0 ≤ B c j) (hp : ∃ c, 0 < B c j)
    (hl : cost B α j t < L) :
    ∀ᶠ i in f, exp (-P.speed i * L) ≤ P.prob i {x | x j < q} := by
  obtain ⟨x,A,hx,hA,hz⟩ := strict_side h hp ha e hl
  exact p.lower _ (isOpen_lt (continuous_apply j) continuous_const) x hx A L hA hz

theorem exact_log (h : ∀ c, 0 ≤ B c j) (hp : ∃ c, 0 < B c j) (ht : t < 0) :
    (∀ᶠ i in f, 0 < P.prob i {x | x j < q}) ∧
    Tendsto (fun i => log (P.prob i {x | x j < q}) / P.speed i) f
      (𝓝 (-cost B α j t)) := by
  constructor
  · have hh := lower p ha e h hp (lt_add_one _)
    exact hh.mono fun i hi => (exp_pos _).trans_le hi
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hε := half_pos he
  filter_upwards [p.speed.eventually_gt_atTop 0,upper p ha e ht (sub_lt_self _ hε),
    lower p ha e h hp (lt_add_of_pos_right _ hε)] with i hv hu hl
  have hn := (exp_pos _).trans_le hl
  have h1 := log_le_log (exp_pos _) hl
  have h2 := log_le_log hn hu
  rw [log_exp] at h1 h2
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ hv,div_lt_iff₀ hv]
  constructor <;> linarith [mul_pos he hv]

end Scalar

end Relative
