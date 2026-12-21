import Relative.Unspecified
import Relative.Favored

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Smith

/-- The finite list is fixed before choosing the cutoff or the local pattern. -/
structure Layout (β Ω ι κ Q : Type) where
  χ : Type
  J : Type
  [finite : Fintype J]
  P : Type
  F : Type
  [add : AddCommGroup F]
  symbols : β → Finset χ
  alphabet : β → Letters P Q κ F
  lift : Ω → χ
  quot : Quotients χ J
  baseRank : ι → ℝ
  topRank : Ω → ι → ℝ
  fibre : ℝ
  prime : ℝ
  layerSize : ℝ
  selCost : ℝ

attribute [instance] Layout.finite Layout.add

def Layout.record {β Ω ι κ Q : Type} (S : Layout β Ω ι κ Q) (i : β) :
    Record Ω ι S.χ S.J S.P Q κ S.F :=
  ⟨S.symbols i,S.lift,S.alphabet i,S.quot,S.baseRank,S.topRank,
    S.fibre,S.prime,S.layerSize,S.selCost⟩

end Smith

namespace Family
variable {β Ω Γ κ ι Q : Type} [Fintype Γ] [Fintype κ] [Fintype ι]
    (D : Family β Ω Γ κ ι Q)

variable (S : Smith.Layout β Ω ι κ Q) (f : Filter β)

/-- Restricted precisely to the integer Selmer moments and the
fixed-space products and the rank bound from the twist construction. The Smith character universe has no
pattern restrictions. -/
structure SmithInputs : Prop where
  layerPos : 0 < S.layerSize
  layers : ∀ j, log (S.quot.layer j : ℝ) ≤ S.layerSize
  selBound : 0 ≤ S.selCost
  base : ∀ j, 0 ≤ S.baseRank j
  extension : ∀ᶠ i in f, ∀ x ∈ D.fields i, ∀ j, S.baseRank j ≤ S.topRank x j
  ranks : ∀ᶠ i in f, ∀ x ∈ D.fields i, ∀ j,
    D.G.k * D.rank i x j = S.topRank x j - S.baseRank j
  alphabet : ∀ᶠ i in f, (D.original D.fields).Marks i (S.alphabet i)
  height : ∀ᶠ i in f, Smith.Height (S.alphabet i) (D.fields i) (S.symbols i)
    S.lift (D.Z i) S.fibre S.prime
  selmer : ∀ᶠ i in f, S.quot.IntegerMoments (S.symbols i) (D.Z i) S.selCost
  layersClosed : S.quot.ClosedList
  rankBound : ∀ᶠ i in f, ∀ x ∈ D.fields i, ∀ a,
    (∑ j, S.topRank x j) - (∑ j, S.baseRank j) ≤
      D.G.k * log (S.quot.sel a (S.lift x)) / D.G.L

variable {D f S} {C : Constants}

theorem SmithInputs.input (s : D.SmithInputs S f) (e : D.Evidence C f) (F G : ℝ) :
    ∀ᶠ i in f, (S.record i).Input (D.fields i) (D.rank i) (D.a i) (D.panel C F G i) := by
  obtain ⟨_,p⟩ := e.parameters
  filter_upwards [s.extension,s.ranks,s.alphabet,s.height,s.selmer,s.rankBound,p.allowed]
    with i he hr ha hh hq hv hx
  refine ⟨hh,hq,s.layersClosed.favored hv,s.base,he,hr,s.layerPos,s.layers,s.selBound,
    D.places i,D.w,D.g,D.colour,rfl,fun v _ => D.weights_le _ (p.base.norms v),?_⟩
  intro c
  have hm := ha.rates
  rw [D.original_a] at hm
  exact (congrFun hm c).trans (D.loss hx.segment c)

end Family

end Relative
