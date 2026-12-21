import Relative.DualSquare
import Relative.Isogeny

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Cohomology
namespace Descent

/-- Point terms are modulo l. The domain of the local norm is the full
local product. The right factor for the pairing is local cohomology at the base. -/
structure NormPlace where
  above : Ab
  below : Ab
  right : Ab
  localNorm : above →+ below
  localPair : below → right → ℂ
  defect : AddSubgroup right

variable (E : Descent)

structure Isogeny where
  A : Ab
  B : Ab
  over : Ab
  points : Ab
  normImage : AddSubgroup points
  phi : A × B →+ over
  dual : E.Dual
  ct1 : A × B → dual.other → ℂ
  ct2 : over → dual.full → ℂ
  ctBase : A → E.loc.ker → ℂ
  includePoints : points →+ E.dualSel
  places : E.places → NormPlace
  locate : (v : E.places) → E.dualSel →+ (places v).below

namespace Isogeny
variable {E} (P : E.Isogeny)

/-- Local condition from the norm square. -/
def phiSel : AddSubgroup E.dualSel :=
  ⨅ v, (P.places v).localNorm.range.comap (P.locate v)

theorem phiSel_iff (u : E.dualSel) :
    u ∈ P.phiSel ↔ ∀ v, P.locate v u ∈ (P.places v).localNorm.range :=
  AddSubgroup.mem_iInf

def D (l : ℕ) : ℕ := v l (P.over ⧸ P.phi.range)
def k (l : ℕ) : ℕ := v l P.phi.ker
def hA (l : ℕ) : ℕ := v l (P.points ⧸ P.normImage)

def Y (l : ℕ) : ℝ :=
  log ((Nat.card P.over : ℝ) / (Nat.card P.A * (Nat.card P.B : ℝ))) / log l

/-- Base Kummer projection and maps in the global sequence of the isogeny. -/
structure Kummer (l : ℕ) where
  project : E.dualSel →+ tor l P.A
  injectNorm : P.normImage →+ P.phiSel
  projectPhi : P.phiSel →+ P.phi.ker

structure Laws (l : ℕ) (K : P.Kummer l) : Prop where
  square : P.dual.Square
  finiteA : Finite P.A
  finiteB : Finite P.B
  finiteC : Finite E.loc.ker
  finiteOver : Finite P.over
  finiteOther : Finite P.dual.full
  pair1 : Perfect P.ct1
  pair2 : Perfect P.ct2
  pairBase : Perfect P.ctBase
  adjoint : ∀ x y, P.ct2 (P.phi x) y = P.ct1 x (P.dual.phiT y)
  killed : ∀ x : E.dualSel, l • x = 0
  ordinary : Function.Injective P.includePoints
  baseExact : P.includePoints.range = K.project.ker
  baseOnto : Function.Surjective K.project
  pointSquare : ∀ x, (K.injectNorm x).val = P.includePoints x.val
  isoExact : K.injectNorm.range = K.projectPhi.ker
  isoOnto : Function.Surjective K.projectPhi
  perp : ∀ u, u ∈ E.strict ↔ ∀ v, ∀ z ∈ (P.places v).defect,
    (P.places v).localPair (P.locate v u) z = 1
  localDuality : ∀ v y, (∀ z ∈ (P.places v).defect, (P.places v).localPair y z = 1) ↔
    y ∈ (P.places v).localNorm.range

end Isogeny
end Descent
end Cohomology

end Relative
