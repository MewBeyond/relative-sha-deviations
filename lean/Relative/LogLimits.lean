import Relative.DriftExpansion
import Relative.Sampling
import Relative.Divide
import Relative.ExponentialTransfer

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {β Ω ι : Type*} [Fintype ι] {f : Filter β}
  {s : β → Finset Ω} {X : β → Ω → ι → ℝ} {T h b : β → ℝ}
variable {κ : Type*} [Fintype κ] {B : κ → ι → ℝ} {α : κ → ℝ} {a : β → κ → ℝ}

/-- Intermediate estimates. The arithmetic family supplies both clauses. -/
structure Approximation (f : Filter β) (s : β → Finset Ω) (X : β → Ω → ι → ℝ)
    (B : κ → ι → ℝ) (α : κ → ℝ) (a : β → κ → ℝ) (T : β → ℝ) : Prop where
  time : Tendsto T f atTop
  populated : ∀ᶠ i in f, (s i).Nonempty
  drift : ∃ M, ∀ᶠ i in f, Drift (a i) α (T i) M
  laplace : ∀ F : ℝ, 1 ≤ F → ∃ D, ∀ᶠ i in f, ∀ t, l1 t ≤ F →
    |logMoment (s i) (X i) t - lap B (a i) t| ≤ D

namespace Approximation
variable (p : Approximation f s X B α a T)
include p

theorem large_limits : (large s X T).Limits f (lap B α) := by
  refine ⟨p.time,p.populated,fun t => ?_⟩
  obtain ⟨D,hd⟩ := p.laplace (1+l1 t) (le_add_of_nonneg_right (l1_nn t))
  obtain ⟨M,hm⟩ := p.drift
  apply root_error (a := fun i => (large s X T).logZ i t) (D := D)
    (M := firstCost B M t) p.time
  filter_upwards [p.time.eventually_gt_atTop 0,p.populated,hd,hm] with i ht hs he hv
  rw [large_log hs X ht]
  exact (abs_sub_le _ (lap B (a i) t) _).trans
    (add_le_add (he t (le_add_of_nonneg_left one_pos.le)) (hv.fixed B t))

theorem moderate_limits (ha : ∀ i, 0 ≤ α i) (v : Moderate f T h) :
    (moderate s X T h (project B α)).Limits f (quadratic B α) := by
  refine ⟨square_top v.grows,p.populated,fun t => ?_⟩
  obtain ⟨D,hd⟩ := p.laplace (1+l1 t) (le_add_of_nonneg_right (l1_nn t))
  obtain ⟨M,hm⟩ := p.drift
  apply moderate_error (a := fun i => (moderate s X T h (project B α)).logZ i t)
    (D := D) (M := secondCost B M t) (C := cubicCost B α t) v
  have he : ∀ᶠ i in f, h i/√(T i)*amplitude B t ≤ 1 :=
    (v.small.mul_const (amplitude B t)).eventually_le_const (by simp)
  filter_upwards [p.time.eventually_gt_atTop 0,v.grows.eventually_gt_atTop 0,p.populated,
    hd,hm,he,v.small.eventually_le_const one_pos] with i ht hh hs hu hv hi hz
  rw [moderate_log hs X _ ht hh]
  have hq : l1 ((h i/√(T i)) • t) ≤ 1 + l1 t := by
    rw [l1_scale,abs_of_pos (by positivity : 0 < h i/√(T i))]
    exact (mul_le_of_le_one_left (l1_nn t) hz).trans (le_add_of_nonneg_left one_pos.le)
  apply le_trans _ (add_le_add (hu _ hq) (hv.expansion ha ht hh hi))
  apply le_trans _ (abs_add_le _ _)
  exact le_of_eq (congrArg abs (by ring))

end Approximation

end Relative
