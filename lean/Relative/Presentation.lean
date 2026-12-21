import Relative.Restriction
import Relative.Sheet

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Sheet
variable {P Q κ F χ : Type} [AddCommGroup F] (S : Sheet P Q κ F χ)

/-- Class field coordinates. U is the open subgroup modulo powers,
V the idèle class quotient. The last equivalence indexes the nonzero
global characters with prescribed restriction and conductor. It does
not assert that any such character exists. -/
structure Presentation (M : ℝ) where
  k : Type
  [field : Field k]
  U : Type
  V : Type
  [uAdd : AddCommGroup U]
  [vAdd : AddCommGroup V]
  [uMod : Module k U]
  [vMod : Module k V]
  f : U →ₗ[k] V
  [finite : Finite (Idele.residual f)]
  classBound : (Nat.card (Idele.residual f) : ℝ) ≤ M
  ρ : (U →ₗ[k] k) →+ F
  origin : U →ₗ[k] k
  unit : P → U →ₗ[k] k
  character : χ → V →ₗ[k] k
  kernel : ∀ η, ρ η = 0 ↔ LinearMap.ker f ≤ LinearMap.ker η
  fixed : ρ origin = -S.t
  marked : ∀ p ∈ S.A.all, ρ (unit p) = S.A.value p
  nonzero : ∀ s ∈ S.A.pool.sets, s.Nonempty → origin + ∑ p ∈ s, unit p ≠ 0
  unique : Set.InjOn character ↑S.chars
  graph : ∀ s g, (∃ x ∈ S.chars, S.support x = s ∧ character x = g) ↔
    s ∈ S.A.pool.sets ∧ charge S.A.g s ≤ S.z ∧ g ≠ 0 ∧
      g.comp f = origin + ∑ p ∈ s, unit p

attribute [instance] Presentation.field Presentation.uAdd Presentation.vAdd
  Presentation.uMod Presentation.vMod Presentation.finite

namespace Presentation
variable {S} {M : ℝ} (a : S.Presentation M)

def target (s : Finset P) := a.origin + ∑ p ∈ s, a.unit p

theorem compatible {s : Finset P} (hs : s ∈ S.A.pool.sets) :
    (∃ g : a.V →ₗ[a.k] a.k, g.comp a.f = a.target s) ↔ S.A.sumVal s = S.t := by
  have hh := (Pool.mem_sets.mp hs).1
  rw [Idele.restriction,← a.kernel,target,map_add,map_sum,a.fixed]
  have he : ∑ p ∈ s, a.ρ (a.unit p) = S.A.sumVal s :=
    sum_congr rfl fun p hp => a.marked p (hh hp)
  rw [he,add_comm,← sub_eq_add_neg,sub_eq_zero]

theorem facts (x : χ) (hx : x ∈ S.chars) :
    S.support x ∈ S.A.pool.sets ∧ charge S.A.g (S.support x) ≤ S.z ∧
      a.character x ≠ 0 ∧ (a.character x).comp a.f = a.target (S.support x) :=
  (a.graph _ _).mp ⟨x,hx,rfl,rfl⟩

end Presentation
end Sheet

end Relative
