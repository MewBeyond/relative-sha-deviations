import Relative.Enlargement
import Relative.GartnerEllis

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {β Ω ι : Type*} [Fintype ι] {f : Filter β} {H : (ι → ℝ) → ℝ}
  {g : (ι → ℝ) → (ι → ℝ)} {R : (ι → ℝ) → ℝ → Prop}

namespace Trial
variable {P Q : Trial β Ω ι}

theorem Principle.transfer (hp : P.Principle f R) (h : P.Equivalent Q f) :
    Q.Principle f R := by
  refine ⟨h.speed ▸ hp.speed,h.draws ▸ hp.populated,hp.good,?_,?_⟩
  · intro E he L A ha hx
    obtain ⟨V,hv,hd,ε,hε,hs⟩ := enlarge he (hp.good L) hx
    obtain ⟨D,ha',hd'⟩ := exists_between ha
    filter_upwards [hp.closed V hv L D hd' hd,h.rare ε hε D,beat_constant hp.speed ha' 2]
      with i hi hh hc
    rw [← h.speed]
    linarith only [h.prob i hs,hi,hh,hc]
  intro O ho x hx L A ha he
  obtain ⟨V,hv,hd,ε,hε,hs⟩ := shrink ho hx
  obtain ⟨D,ha',hd'⟩ := exists_between ha
  have he' (y z) (hz : z ∈ V) (hh : dist y z ≤ ε) : y ∈ O :=
    hs z y hz (by rw [dist_comm]; exact hh)
  filter_upwards [hp.lower V hv x hd L D ha' he,h.symm.rare ε hε A,beat_constant hp.speed hd' 2]
    with i hi hh hc
  rw [← h.speed] at hh ⊢
  linarith only [h.symm.prob i he',hi,hh,hc]

end Trial

end Relative
