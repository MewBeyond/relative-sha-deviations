import Relative.Evidence
import Relative.Periods

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Census

variable {P Q κ F χ τ Ω : Type*} [AddCommGroup F] {C : Census P Q κ F χ τ Ω}

theorem Generators.cover (h : C.Generators) {w} (hw : w ∈ C.fields) :
    ∃ j ∈ C.labels, ∃ x ∈ (C.sheet j).chars, C.field j x = w := by
  by_contra! hf
  have he := h.exactMult w hw
  have hz : ∀ j ∈ C.labels, #{x ∈ (C.sheet j).chars | C.field j x = w} = 0 :=
    fun j hj => card_eq_zero.mpr (filter_eq_empty_iff.mpr (hf j hj))
  rw [sum_eq_zero hz] at he
  exact h.positive.ne he

end Census

open Cohomology
namespace Family
variable {β Ω Γ κ ι Q : Type} [Fintype Γ] [Fintype κ] [Fintype ι]
    {D : Family β Ω Γ κ ι Q} {C : Constants} {f : Filter β}
    {i : β} {F G : ℝ}
variable {R : Book Ω κ Q} {j : ι} {w : Ω}

theorem Archive.actual (a : D.Archive C i R) (hw : w ∈ D.fields i) (j : ι) :
    ∃ E : Descent, E.Laws D.G.l ∧ Reading E D.G.l (D.kind j) (D.stat i w j) ∧
      D.rank i w j = E.r := by
  rw [← a.fields] at hw
  obtain ⟨u,hu,x,hx,rfl⟩ := a.gen.cover hw
  obtain ⟨E,_,_,_,h₁,h₂,h₃,_⟩ := a.localGroups u hu x hx j
  exact ⟨E,h₁,h₂,h₃⟩

theorem Archive.periods (a : D.Archive C i R) (hw : w ∈ D.fields i) (hj : D.kind j = .Z)
    (hx : 1 < D.X i) {q : ℝ} (he : q*D.T i ≤ D.stat i w j) :
    ∃ E : Descent, E.Laws D.G.l ∧ D.stat i w j = E.Z D.G.l ∧
      (log (D.X i)) ^ (q * D.G.L) - 1 ≤ (periodCount D.G.l E.V : ℝ) := by
  obtain ⟨E,hv,hr,_⟩ := a.actual hw j
  rw [hj] at hr
  change D.stat i w j = (E.Z D.G.l : ℝ) at hr
  exact ⟨E,hv,hr,Descent.many hv hx (he.trans_eq hr)⟩

end Family

end Relative
