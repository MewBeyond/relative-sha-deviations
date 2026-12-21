import Relative.Kummer
import Relative.Remainder
import Relative.FullOrder

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Cohomology

/-- An abelian group, with no finiteness convention. -/
structure Ab where
  grp : Type
  [add : AddCommGroup grp]

attribute [instance] Ab.add
instance : CoeSort Ab Type := ⟨Ab.grp⟩

/-- Local Kummer maps. Only finitely many varying local dimensions are needed. -/
structure Place where
  classes : Ab
  localH : Ab
  kummer : classes →+ localH
  defect : AddSubgroup localH

def Place.loose (p : Place) := p.defect.comap p.kummer

/-- Data on the base and the extension. W is the relaxed group of classes,
V is the invariant group, H2 is the norm quotient. -/
structure Descent where
  classes : Ab
  base : Ab
  W : Ab
  V : Ab
  localBase : Ab
  H2 : Ab
  dualSel : Ab
  q : classes →+ base
  inc : W →+ base
  loc : W →+ localBase
  res : W →+ V
  obs : V →+ H2
  strict : AddSubgroup dualSel
  normQuot : q.ker →+ H2
  places : Type
  finiteSet : Finset places
  data : places → Place
  r₀ : ℕ
  r : ℕ
  numer : ℕ
  denom : ℕ

namespace Descent
variable (E : Descent)

def baseIn := E.inc.comp E.loc.ker.subtype
def F := sel E.q E.baseIn
def H := sel E.q E.inc

def deltaAll (l : ℕ) : ℕ := ∑ p ∈ E.finiteSet, v l (E.data p).defect

def d (l : ℕ) : ℕ := v l (onTor l E.res).range
def Z (l : ℕ) : ℕ := v l (tor l E.V)
def U (l : ℕ) : ℕ := v l E.V
def fC (l : ℕ) : ℕ := v l (tor l E.loc.ker)
def hC (l : ℕ) : ℕ := v l E.H2
def sA (l : ℕ) : ℕ := v l E.dualSel
def sC (l : ℕ) : ℕ := v l E.F

/-- Classical inputs, with the two global dimension formulas *before*
subtraction. The local terms at the archimedean places use the same denominators. -/
structure Laws (l : ℕ) : Prop where
  prime : l.Prime
  kummer : E.q.range = tor l E.base
  emb : Function.Injective E.inc
  localTorsion : ∀ x, l • E.loc x = 0
  localLift : ∀ p ∈ E.finiteSet, (E.data p).defect ≤ (E.data p).kummer.range
  localFinite : ∀ p ∈ E.finiteSet, Finite (E.data p).loose
  finF : Finite E.F
  finH : Finite E.H
  finDual : Finite E.dualSel
  finV : Finite (tor l E.V)
  gwF : v l E.F + E.denom =
    v l E.dualSel + E.numer + ∑ p ∈ E.finiteSet, v l (E.data p).kummer.ker
  gwH : v l E.H + E.denom =
    v l E.strict + E.numer + ∑ p ∈ E.finiteSet, v l (E.data p).loose
  infRes : E.res.range = E.obs.ker
  groupTorsion : ∀ x, E.res x = 0 → l • x = 0
  normOnto : Function.Surjective E.normQuot
  rankBound : E.r₀ ≤ v l E.q.ker
  lattice : Nat.card E.H2 * l ^ E.r = Nat.card E.res.ker * l ^ E.r₀

end Descent
end Cohomology

end Relative
