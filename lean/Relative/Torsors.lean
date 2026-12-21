import Relative.RankTransfer
import Relative.ScalarProbability
import Relative.Witness

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

open Cohomology
namespace Family
variable {β Ω Γ κ ι Q : Type} [Fintype Γ] [Fintype κ] [Fintype ι]
    (D : Family β Ω Γ κ ι Q)

def below (j : ι) (q : ℝ) (i : β) := freq (D.fields i) (fun w => D.stat i w j < q*D.T i)

variable {D} {C : Constants} {f : Filter β} {S : Smith.Layout β Ω ι κ Q}
    {j : ι} {q : ℝ}

omit [Fintype Γ] [Fintype κ] [Fintype ι] in
theorem below_eq {i} (ht : 0 < D.T i) :
    D.below j q i = (large D.fields D.stat D.T).prob i {x | x j < q} := by
  change freq (D.fields i) _ = freq (D.fields i)
    (fun w => ((D.T i)⁻¹ • (D.stat i w - 0)) j < q)
  simp only [sub_zero,Pi.smul_apply,smul_eq_mul,inv_mul_lt_iff₀ ht,mul_comm (D.T i)]

namespace Evidence
variable (e : D.Evidence C f) (s : D.SmithInputs S f)
include e s

theorem strict_tail (g : D.Fixed) (hq : 0 < q) (hu : q < D.G.μ j) :
    ∃ I : ℝ, 0 < I ∧ Scalar.least D.G.cols (fun _ => D.G.u) j q I ∧
    (∀ᶠ i in f, 0 < D.below j q i) ∧
    Tendsto (fun i => log (D.below j q i) / D.T i) f (𝓝 (-I)) := by
  have nn : ∀ c, 0 ≤ D.G.cols c j := fun c => D.G.B_nn (D.G.cl c) j
  have hp := D.G.id_pos j
  obtain ⟨t,ht,he⟩ := Scalar.solve nn hq hu
  have ha : ∀ _ : Γ, 0 < D.G.u := fun _ => D.G.u_pos
  obtain ⟨hm,hl⟩ := Scalar.exact_log (e.fixed_ldp s g) ha he nn ⟨_,hp⟩ ht
  refine ⟨_,Scalar.positive ha (he.trans_lt hu),Scalar.optimal ha he,?_,?_⟩
  · filter_upwards [hm,e.time.eventually_gt_atTop 0] with i hi hv
    rw [below_eq hv]
    exact hi
  refine hl.congr' ?_
  filter_upwards [e.time.eventually_gt_atTop 0] with i hi
  rw [below_eq hi]
  rfl

theorem torsors (g : D.Fixed) (hj : D.kind j = .Z) (hq : 0 < q) (hu : q < D.G.μ j) :
    ∃ I : ℝ, 0 < I ∧ Scalar.least D.G.cols (fun _ => D.G.u) j q I ∧
    (∀ᶠ i in f, 0 < D.below j q i) ∧
    Tendsto (fun i => log (D.below j q i) / D.T i) f (𝓝 (-I)) ∧
    ∀ᶠ i in f, ∀ w ∈ D.fields i, ¬D.stat i w j < q*D.T i →
      ∃ E : Descent, E.Laws D.G.l ∧ D.stat i w j = E.Z D.G.l ∧
      (log (D.X i)) ^ (q * D.G.L) - 1 ≤ (periodCount D.G.l E.V : ℝ) := by
  obtain ⟨I,hi,hl,hn,ht⟩ := e.strict_tail s g hq hu
  refine ⟨I,hi,hl,hn,ht,?_⟩
  filter_upwards [e.records,e.size.eventually_gt_atTop 1] with i a hx w hw hh
  obtain ⟨_,o⟩ := a
  exact o.periods hw hj hx (le_of_not_gt hh)

end Evidence
end Family

end Relative
