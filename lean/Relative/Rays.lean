import Relative.Directions

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {ι : Type*} [Fintype ι]

theorem pair_ray (t u x : ι → ℝ) :
    HasDerivAt (fun a : ℝ => pair (t + a • u) x) (pair u x) 0 := by
  simp_rw [pair_add_left,pair_smul_left]
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (pair u x)).const_add (pair t x))

theorem ray_exp (t u x : ι → ℝ) :
    HasDerivAt (fun a : ℝ => exp (pair (t + a • u) x))
      (exp (pair t x) * pair u x) 0 := by
  simpa using (pair_ray t u x).exp

theorem ray_sq (t u x : ι → ℝ) :
    HasDerivAt (fun a : ℝ => (pair (t + a • u) x)^2)
      (2 * pair t x * pair u x) 0 := by
  simpa using (pair_ray t u x).fun_pow 2

theorem ray_norm (t u : ι → ℝ) :
    HasDerivAt (fun a : ℝ => pair (t + a • u) (t + a • u)) (2 * pair u t) 0 := by
  simp only [pair_add_left,pair_smul_left,pair_add,pair_smul,pair_comm t u]
  have h1 := ((hasDerivAt_id' (0:ℝ)).mul_const (pair u t)).const_add (pair t t)
  have h2 := ((hasDerivAt_id' (0:ℝ)).mul_const (pair u u)).const_add (pair u t)
  simpa only [mul_one,one_mul,zero_mul,add_zero,two_mul] using
    h1.fun_add ((hasDerivAt_id' (0:ℝ)).fun_mul h2)

end Relative
