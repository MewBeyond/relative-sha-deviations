import Relative.Exceptional
import Relative.Dyadic

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Letters
variable {P Q κ F : Type*} [AddCommGroup F] (A : Letters P Q κ F)

open Completion

/-- Intermediate bounds in one dyadic shell. L and U are fixed positive constants. -/
def Shells (y z B L U : ℝ) : Prop :=
  ∀ v : F, ∀ a ∈ Set.Icc (y + log 2) z,
    L * exp (-B) * exp a ≤ rough (A.aim v) A.g a ∧
    rough (A.aim v) A.g a ≤ U * exp (-B) * exp a

/-- The arithmetic description of the Chebotarev alphabet, for one target. -/
structure PrimeModel (P : Type*) where
  rational : P → ℕ
  targets : Finset P
  classes : Classes P
  omitted : Finset ℕ
  disc : ℝ

/-- Inputs to the moving estimate. Degree and discriminant envelopes are
provided separately by the unit and relative different calculations. -/
def PrimeLaws (R : PrimeModel (P := P)) (v : F) (w : Bump)
    (b B T y z C m M : ℝ) : Prop :=
  m * exp (-B) ≤ R.classes.d ∧ R.classes.d ≤ M * exp (-B) ∧ 0 ≤ R.disc ∧
  R.disc ≤ C * exp (2*(b+B+T)) ∧
  (∑ i ∈ R.omitted, log (i : ℝ)) ≤ C * exp (2*(b+B+T)) ∧
  ∀ a ∈ Set.Icc (y + log 2) z,
    R.classes.R w R.targets A.g a R.disc C ∧
    Gap R.rational A.g (diff R.targets (A.aim v) A.g a) R.omitted a C

theorem shells_of_R {k L b T Z z C m M : ℝ} (h : Scale.Range k L b T Z z)
    (w : Bump) (hm : 0 < m) (hc : 0 ≤ C) (hC : C ≤ exp T)
    (hi : 8 ≤ w.I * exp T) (hi' : 16 ≤ m * w.I * exp T)
    (hr : ∀ v, ∃ R, A.PrimeLaws R v w b (b*L) T (Scale.cut L b T) z C m M) :
    A.Shells (Scale.cut L b T) z (b*L) (m*w.I/8) (4*M + m*w.I/8) := by
  intro v a ha
  obtain ⟨R,hl,hu,hd,hD,hL,hs⟩ := hr v
  have hy := Scale.cut_bound b h.L0 h.Tpos.le
  have he : 16 * (b+b*L+T) ≤ a := by
    linarith [ha.1, log_pos (show (1:ℝ)<2 by norm_num)]
  exact supply R.rational A.nn h.b0 (mul_nonneg h.b0 h.L0) h.time he hm hl hu
    hc hC hi hi' hd hD hL (hs a ha).1 (hs a ha).2

variable {A} {y z B L U : ℝ}

theorem Shells.cumulative (h : A.Shells y z B L U) (hy : y + log 2 ≤ z) (hu : 0 ≤ U)
    (v : F) {a : ℝ} (ha : a ≤ z) :
    ∑ p ∈ band (A.aim v) A.g y a, A.g p ≤ 2 * (U * exp (-B)) * exp a :=
  dyadic _ _ _ A.nn hy (mul_nonneg hu (exp_pos _).le) (fun u h' => (h v u h').2) a ha

end Letters

end Relative
