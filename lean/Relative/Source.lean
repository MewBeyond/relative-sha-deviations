import Relative.PrimeInputs
import Relative.Readout

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Census
variable {P Q κ F χ τ Ω ι : Type*} [AddCommGroup F] [Fintype κ] [Nonempty κ] [Fintype ι]
    {C : Census P Q κ F χ τ Ω} {X : Ω → ι → ℝ} {B : κ → ι → ℝ}
    {a : κ → ℝ} {p : Panel}

/-- Arithmetic and single-prime data. The functions X and r are respectively
the chosen (unadjusted) statistics and the rank increments. -/
structure Source (C : Census P Q κ F χ τ Ω) (l : ℕ) (X r : Ω → ι → ℝ)
    (B : κ → ι → ℝ) (a : κ → ℝ) (p : Panel) : Prop where
  prime : l.Prime
  mult : C.mult = l - 1
  order : (C.mult : ℝ) = p.k
  logarithm : p.L = log l
  gen : C.Generators
  valid : p.Valid
  range : ∀ i ∈ C.labels, Scale.Range p.k p.L p.b p.T p.Z (C.sheet i).z
  conductor : ∀ i ∈ C.labels, p.Z - (C.sheet i).z ≤ p.O
  classGroup : ∀ i ∈ C.labels, (C.sheet i).CFT p.M
  harmonic : ∀ i ∈ C.labels, (C.sheet i).A.pool.rates = a
  total : ∑ i, a i ≤ p.E * p.T
  primes : ∀ i ∈ C.labels, (C.sheet i).A.PrimeInput p (C.sheet i).z
  truncation : ∀ i ∈ C.labels, ∃ V,
    (C.sheet i).A.PrimeSums V (C.sheet i).z p.α p.D p.G
  columns : ∀ c, ‖B c‖ ≤ p.J
  localGroups : ∀ i ∈ C.labels, ∀ x ∈ (C.sheet i).chars, ∀ j,
    Sheet.Arithmetic (C.sheet i).A B l ((C.sheet i).support x) j
      (X (C.field i x) j) (r (C.field i x) j) p.H

variable {l : ℕ} {r : Ω → ι → ℝ}

omit [Nonempty κ] in
theorem Source.inputs (h : C.Source l X r B a p) {i} (hi : i ∈ C.labels) :
    (C.sheet i).Inputs ((X+r) ∘ C.field i) B a p := by
  have hr := h.range i hi
  obtain ⟨V,hv⟩ := h.truncation i hi
  exact ⟨hr,h.conductor i hi,h.classGroup i hi,h.harmonic i hi,h.total,
    (h.primes i hi).bounds h.valid hr,⟨V,hv.reserve⟩,
    Sheet.readout (C.sheet i) (X ∘ C.field i) (r ∘ C.field i) h.valid.radius l
      (h.localGroups i hi),h.columns⟩

theorem Source.compare (h : C.Source l X r B a p) :
    Comparison C.fields (X+r) B a p.width p.capacity p.U (C.measure p) p.price (p.cost κ) :=
  comparison h.gen h.valid (fun _ hi => h.inputs hi)

theorem Source.upper_cost (h : C.Source l X r B a p) {D : ℝ}
    (hd : 0 ≤ D) (ht : 288 * (p.U*p.E + (D+1)) ≤ p.T)
    (f : (ι → ℝ) → ℝ) (w : (κ → ℕ) → ℝ) (u : κ → ℝ) (R Y : ℝ)
    (env : Envelope B f p.width p.U R u) (hw : ∀ n, 0 ≤ w n)
    (hb : ∀ n x, dist x (grid B n) ≤ p.width → f x ≤ w n)
    (hy : ∀ W : Finset (κ → ℕ), ∑ n ∈ W, coeff a n * w n ≤ Y) :
    ∑ x ∈ C.fields, f ((X+r) x) ≤
      C.measure p * p.cost κ * (Y + R*exp (-D*p.T)) := by
  have hm : 0 < (C.mult:ℝ) := by exact_mod_cast h.gen.positive
  apply le_of_mul_le_mul_left _ hm
  rw [← tally h.gen (fun ω => f ((X+r) ω)),← mul_assoc,← mul_assoc,measure_clear h.gen p,
      mul_assoc (C.labels.card : ℝ), mul_assoc (C.labels.card : ℝ),
      ← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i hi =>
    Sheet.upper_cost h.valid (h.inputs hi) hd ht f w u R Y env hw hb hy

end Census

end Relative
