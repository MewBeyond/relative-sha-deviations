import Relative.LogLimits
import Relative.Equivalence

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {β Ω ι : Type*} [Fintype ι] {f : Filter β}
  {s : β → Finset Ω} {X : β → Ω → ι → ℝ} {T h b : β → ℝ}
variable {κ : Type*} [Fintype κ] {B : κ → ι → ℝ} {α : κ → ℝ} {a : β → κ → ℝ}

variable {Γ : Type*} [Fintype Γ] {cl : Γ → κ} {u : ℝ}

theorem class_quad (cl : Γ → κ) (u : ℝ) (B : κ → ι → ℝ) :
    quadratic B (classRate cl u) = quadratic (B ∘ cl) (fun _ => u) := by
  funext t
  rw [quadratic,quadratic,← sum_div,← sum_div]
  congr 1
  exact class_sum cl u (fun i => test B t i ^ 2)

theorem class_cov (cl : Γ → κ) (u : ℝ) (B : κ → ι → ℝ) :
    cov B (classRate cl u) = cov (B ∘ cl) (fun _ => u) := by
  apply LinearMap.ext
  intro t
  funext i
  rw [← pair_axis i (cov B (classRate cl u) t),← pair_axis i (cov (B ∘ cl) (fun _ => u) t),cov_pair,cov_pair]
  simp only [mul_assoc]
  exact class_sum cl u (fun c => test B t c * test B (axis i) c)

def NormalRate (B : κ → ι → ℝ) (α : κ → ℝ) (x : ι → ℝ) (L : ℝ) :=
  x ∈ LinearMap.range (cov B α) ∧ pair x (pseudo B α x)/2 ≤ L

namespace Approximation
variable (p : Approximation f s X B (classRate cl u) a T) (hu : 0 < u)
include p hu

theorem ldp : (large s X T).Principle f (PoissonRate (B ∘ cl) (fun _ => u)) := by
  have he := p.large_limits
  rw [show lap B (classRate cl u) = _ from funext (class_lap cl u B)] at he
  exact he.poisson (fun _ => hu)

theorem mdp (hp : Function.Surjective cl) (v : Moderate f T h) :
    (moderate s X T h (project (B ∘ cl) (fun _ => u))).Principle f
      (NormalRate (B ∘ cl) (fun _ => u)) := by
  have he := p.moderate_limits (fun i => (class_pos cl hp hu i).le) v
  rw [class_quad,class_project] at he
  exact he.pseudoinverse (fun _ => hu.le)

end Approximation

namespace Jumps
variable {r : β → Ω → ι → ℝ} (j : Jumps f s r T b)
    (p : Approximation f s (X+r) B (classRate cl u) a T) (hu : 0 < u)
include j p hu

theorem ldp (hb : SmallAt f b T T) :
    (large s X T).Principle f (PoissonRate (B ∘ cl) (fun _ => u)) :=
  (p.ldp hu).transfer (j.large_equiv X p.time hb)

theorem mdp (hp : Function.Surjective cl) (v : Moderate f T h)
    (hb : SmallAt f b T (fun i => h i * √(T i))) :
    (moderate s X T h (project (B ∘ cl) (fun _ => u))).Principle f
      (NormalRate (B ∘ cl) (fun _ => u)) :=
  (p.mdp hu hp v).transfer (j.moderate_equiv X _ v hb)

end Jumps

end Relative
