import Relative.Planning
import Relative.ClassFibre

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

/-- At a given index the character and functional spaces may vary.
The field labels and the base primes do not change their types. -/
structure Book (Ω κ Q : Type) where
  P : Type
  F : Type
  [add : AddCommGroup F]
  χ : Type
  τ : Type
  data : Census P Q κ F χ τ Ω

attribute [instance] Book.add

namespace Family
variable {β Ω Γ κ ι Q : Type} [Fintype Γ] [Fintype κ] [Fintype ι]
    (D : Family β Ω Γ κ ι Q)
    (C : Constants) (i : β) (R : Book Ω κ Q)

/-- The arithmetic bridge, independent of any compact tilt or truncation.
The zero tilt in the prime clause just specifies the scale and degree. -/
structure Archive : Prop where
  fields : R.data.fields = D.fields i
  fixed : R.data.fixed.card = C.tuples
  inert : R.data.inert = D.j i
  mult : R.data.mult = D.G.l - 1
  gen : R.data.Generators
  cutoff : ∀ j ∈ R.data.labels, D.Z i - (R.data.sheet j).z ∈ Set.Icc 0 C.O
  coordinates : ∀ j ∈ R.data.labels, Nonempty ((R.data.sheet j).Presentation C.M)
  marks : ∀ j ∈ R.data.labels, D.Marks i (R.data.sheet j).A
  primes : ∀ j ∈ R.data.labels, (R.data.sheet j).A.Sourcing D.G.l D.G.cyc D.G.base
    (D.places i) D.g D.A₀ (D.panel C 0 0 i) (R.data.sheet j).z
  columns : ∀ c, ‖D.G.B c‖ ≤ C.J
  localGroups : ∀ j ∈ R.data.labels, ∀ x ∈ (R.data.sheet j).chars, ∀ q,
    Sheet.Groups (R.data.sheet j).A D.G.B D.G.l ((R.data.sheet j).support x) q
      (D.kind q) (D.stat i (R.data.field j x) q) (D.rank i (R.data.field j x) q) C.H

namespace Archive
variable {D C i R} {F G : ℝ}
    (a : D.Archive C i R) (h : D.Ready C i F G)
include a

theorem cft (j) (hj : j ∈ R.data.labels) : (R.data.sheet j).CFT C.M := by
  obtain ⟨u⟩ := a.coordinates j hj
  exact u.cft

include h

theorem source : R.data.Source D.G.l (D.stat i) (D.rank i) D.G.B (D.a i) (D.panel C F G i) := by
  have ht := h.threshold
  have hp := h.prescribed
  have hz j (hj : j ∈ R.data.labels) : D.Z i ≤ 2*(R.data.sheet j).z := by
    linarith [(a.cutoff j hj).2,ht.conductor]
  refine ⟨D.G.prime,a.mult,Nat.cast_inj.mpr a.mult,rfl,a.gen,ht.valid,
    fun j hj => hp.range ht.time (hz j hj) (sub_nonneg.mp (a.cutoff j hj).1),
    fun j hj => (a.cutoff j hj).2,a.cft,fun j hj => (a.marks j hj).rates,ht.total hp,
    ?_,?_,a.columns,fun j hj x hx q => (a.localGroups j hj x hx q).arithmetic⟩
  · intro j hj
    have hh := (a.primes j hj).input D.G.prime.one_lt D.G.cyc_pos
      D.G.base_pos rfl rfl hp.normBound
    simpa only [Letters.PrimeInput,Letters.Growing,panel] using hh
  intro j hj
  obtain ⟨V,hv⟩ := h.small
  have := D.G.A_pos
  have := ht.pos
  exact (a.marks j hj).truncate hv (by change 0 < D.T i / (2*D.G.A); positivity)
    (D.factor_pos C F).le (ht.full hp) (hz j hj)

theorem compare : Comparison (D.fields i) (D.plus i) D.G.B (D.a i) C.H₀
    (D.panel C F G i).capacity (C.U F) (R.data.measure (D.panel C F G i))
    (C.lowerBound (D.factor C F) G) (C.upperBound κ) := by
  haveI : Nonempty κ := ⟨D.G.cl D.G.identity⟩
  rw [← a.fields]
  exact (a.source h).compare

end Archive
end Family

end Relative
