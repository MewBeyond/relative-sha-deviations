import Relative.OrderRatio
import Relative.FixedClasses

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Cohomology.Descent

/-- In degree two the full two-torsion may be used as well. -/
structure Two (E : Descent) where
  M : Ab
  a : tor 2 E.V →+ M
  cor : M →+ tor 2 E.loc.ker
  res : tor 2 E.loc.ker →+ M
  σ : M →+ M

structure Two.Laws {E : Descent} (j : E.Two) : Prop where
  fin : Finite j.M
  inj : Function.Injective j.a
  fix : ∀ x : j.M, x ∈ j.a.range ↔ j.σ x = x
  killed : ∀ x : j.M, 2 • x = 0
  trace : ∀ x, j.res (j.cor x) = x + j.σ x

/-- Choice in one coordinate. Only the last three cases use order finiteness. -/
inductive Observable (E : Descent) (l : ℕ) : ℝ → Prop
  | fixed : Observable E l (E.Z l)
  | two (eq : l = 2) (j : E.Two) (hj : j.Laws) : Observable E l (v 2 j.M)
  | inv (fin : Finite E.loc.ker) : Observable E l (E.U l)
  | coker (P : E.Isogeny) (K : P.Kummer l) (p : P.Laws l K) : Observable E l (P.D l)
  | order (P : E.Isogeny) (K : P.Kummer l) (p : P.Laws l K) : Observable E l (P.Y l)

def budget (E : Descent) (l : ℕ) : ℕ := E.sA l + 4 * E.sC l + v l E.loc.ker

theorem from_nat {a r b k : ℕ} (hu : a + r ≤ b + k) (hl : b ≤ a + r + k) :
    |(a : ℝ) + r - b| ≤ k := by
  have h1 : (a : ℝ) + r ≤ b + k := by exact_mod_cast hu
  have h2 : (b : ℝ) ≤ a + r + k := by exact_mod_cast hl
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable {E : Descent} {l : ℕ} {u : ℝ}

theorem Observable.bound (ho : E.Observable l u) (h : E.Laws l) :
    |u + E.r - E.deltaAll l| ≤ E.budget l := by
  unfold budget
  cases ho with
  | fixed =>
    have ha := fixed_bounds h
    apply from_nat <;> omega
  | two he j hj =>
    subst l
    haveI := hj.fin
    have ha := full_two_bounds h j.a j.cor j.res j.σ hj.inj hj.fix hj.killed hj.trace
    apply from_nat <;> omega
  | inv hf =>
    have ha := invariant_bounds h hf
    apply from_nat <;> omega
  | coker P K p =>
    have ha := Isogeny.cokernel_bounds h p
    apply from_nat <;> omega
  | order P K p =>
    apply (Isogeny.ratio_bounds h p).trans
    exact_mod_cast (show E.sA l + E.sC l ≤ E.sA l + 4 * E.sC l + v l E.loc.ker by omega)

theorem Observable.exact_vanishing (ho : E.Observable l u) (h : E.Laws l)
    (ha : E.sA l = 0) (hc : E.sC l = 0) :
    u + E.r = E.deltaAll l := by
  cases ho with
  | fixed => exact_mod_cast fixed_exact h ha hc
  | two he j hj =>
    subst l
    haveI := hj.fin
    have ht := full_two_bounds h j.a j.cor j.res j.σ hj.inj hj.fix hj.killed hj.trace
    exact_mod_cast (show v 2 j.M + E.r = E.deltaAll 2 by omega)
  | inv hf => exact_mod_cast invariant_exact h hf ha hc
  | coker P K p => exact_mod_cast (Isogeny.strict_zero h p ha hc).1
  | order P K p => exact (Isogeny.strict_zero h p ha hc).2

/-- On the finite exceptional set we only need a fixed bound per place.
Outside it, a local contribution is zero or the appropriate fixed-space dimension. -/
theorem Observable.comparison (ho : E.Observable l u) (h : E.Laws l)
    (S : Finset E.places) (good cap : E.places → ℕ)
    (hs : S ⊆ E.finiteSet)
    (hl : ∀ p ∈ S, v l (E.data p).defect ≤ cap p)
    (hg : ∀ p ∈ E.finiteSet \ S, v l (E.data p).defect = good p) :
    |u + E.r - ∑ p ∈ E.finiteSet \ S, (good p : ℝ)| ≤
      (E.budget l : ℝ) + ∑ p ∈ S, (cap p : ℝ) := by
  have he : (E.deltaAll l : ℝ) =
      (∑ p ∈ E.finiteSet \ S, (good p : ℝ)) + ∑ p ∈ S, (v l (E.data p).defect : ℝ) := by
    unfold deltaAll
    have e : (∑ p ∈ E.finiteSet \ S, v l (E.data p).defect) =
        ∑ p ∈ E.finiteSet \ S, good p := sum_congr rfl hg
    have hsum := sum_sdiff hs (f := fun p => v l (E.data p).defect)
    rw [e] at hsum
    exact_mod_cast hsum.symm
  have ht := ho.bound h
  have hb : (∑ p ∈ S, (v l (E.data p).defect : ℝ)) ≤ ∑ p ∈ S, (cap p : ℝ) :=
    sum_le_sum (fun p hp => Nat.cast_le.mpr (hl p hp))
  have hn : 0 ≤ ∑ p ∈ S, (cap p : ℝ) := by positivity
  have hz : 0 ≤ ∑ p ∈ S, (v l (E.data p).defect : ℝ) := by positivity
  rw [abs_le] at ht ⊢
  constructor <;> linarith

end Cohomology.Descent

end Relative
