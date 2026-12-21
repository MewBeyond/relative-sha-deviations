import Relative.Different
import Relative.DescentData

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Completion
open Cohomology

/-- Release of one valuation at each new prime, before imposing any
Frobenius constraint. The last group is the localized ideal class group. -/
structure Relations (l b : ℕ) where
  units : Ab
  classes : Ab
  ideal : Ab
  localized : Ab
  [finite : Finite ideal]
  i : units →+ classes
  j : classes →+ tor l localized
  f : ideal →+ localized
  free : ℕ
  inj : Function.Injective i
  exactness : i.range = j.ker
  onto : Function.Surjective j
  quotient : Function.Surjective f
  unitOrder : Nat.card units = l ^ (b+free)

attribute [instance] Relations.finite

namespace Relations
variable {l b : ℕ} (R : Relations l b)

def bound := l ^ R.free * Nat.card R.ideal
def relative (d : ℕ) : ℝ := d * (Nat.card R.classes : ℝ)
def absolute (d k : ℕ) : ℝ := k * R.relative d

theorem bounds (hl : 1 < l) :
    l^b ≤ Nat.card R.classes ∧ Nat.card R.classes ≤ l^b * R.bound :=
  relation_size l b R.free R.i R.j R.f R.inj R.exactness R.onto R.quotient R.unitOrder hl

theorem degree (hl : 1 < l) {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    {C : ℝ} (hc : k * (d * (R.bound : ℝ)) ≤ C) :
    exp (b * log (l:ℝ)) ≤ R.relative d ∧ R.relative d ≤ R.absolute d k ∧
    R.absolute d k ≤ C * exp (b * log (l:ℝ)) := by
  have ht := R.bounds hl
  obtain ⟨h1,h2⟩ := kummer_degree (k := k) hl hd ht.1 ht.2
  exact ⟨h1,le_mul_of_one_le_left ((exp_pos _).le.trans h1)
    (by exact_mod_cast hk),h2.trans (mul_le_mul_of_nonneg_right hc (exp_pos _).le)⟩

end Relations
end Completion

end Relative
