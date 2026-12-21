import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

/-- A finite real vector paired with a real test. -/
def pair {ι : Type*} [Fintype ι] (t x : ι → ℝ) : ℝ := ∑ i, t i * x i

theorem pair_add {ι : Type*} [Fintype ι] (t x y : ι → ℝ) :
    pair t (x + y) = pair t x + pair t y := by
  simp only [pair, Pi.add_apply, mul_add, sum_add_distrib]

end Relative
