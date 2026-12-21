import Relative.Benchmark

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Benchmark

abbrev Square (p : ℕ) := Fin p × Fin p × Fin p × Fin p

variable {p : ℕ} [NeZero p]
def det (a : Square p) : Fin p := a.1 * a.2.2.2 - a.2.1 * a.2.2.1

def fixedVectors (a : Square p) : ℕ :=
  #{v : Fin p × Fin p |
    (a.1 * v.1 + a.2.1 * v.2, a.2.2.1 * v.1 + a.2.2.2 * v.2) = v}

def sizes (p : ℕ) [NeZero p] : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let s := univ.filter (fun a : Square p => det a = 1)
  (#{a : Square p | det a ≠ 0},s.card,
    #{a ∈ s | fixedVectors a = 1},
    #{a ∈ s | fixedVectors a = p},
    #{a ∈ s | fixedVectors a = p^2})

theorem two_table : sizes 2 = (6,6,2,3,1) := by decide

set_option maxHeartbeats 1200000 in
theorem three_table : sizes 3 = (48,24,15,8,1) := by decide

end Benchmark

end Relative
