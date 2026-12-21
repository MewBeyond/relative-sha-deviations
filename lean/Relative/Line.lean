import Relative.Window

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {Ω κ : Type*} [Fintype κ]
    {s : Finset Ω} {X : Ω → Unit → ℝ} {B : κ → Unit → ℝ} {a : κ → ℝ}
    {H K U Y c C F J A R L : ℝ} {I : Finset κ} {t y : Unit → ℝ} {σ : ℝ}

def line (z : ℝ) : Unit → ℝ := fun _ => z

theorem pair_line (t x : Unit → ℝ) : pair t x = t () * x () := by simp [pair]

theorem l1_line (t : Unit → ℝ) : l1 t = |t ()| := by simp [l1]

theorem dist_line (x y : Unit → ℝ) : dist x y = |x () - y ()| := by
  rw [dist_eq_norm]
  exact le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    (by rintro ⟨⟩; simp)) (coord_le (x-y) ())

def along (i : κ) (x : κ → ℝ) := line (x i)

theorem line_surj (hb : ∃ i, B i () ≠ 0) : LinearMap.range (project B) = ⊤ := by
  obtain ⟨i,hi⟩ := hb
  apply LinearMap.range_eq_top.mpr
  intro z
  refine ⟨fun j => if j = i then z () / B i () else 0,?_⟩
  funext u
  cases u
  rw [project_apply]
  simp [ite_mul,div_mul_cancel₀ _ hi]

theorem dimension_one (hb : ∃ i, B i () ≠ 0) : dimension B = 1 := by
  rw [dimension,line_surj hb,finrank_top,Module.finrank_pi,Fintype.card_unit]

theorem in_line (hb : ∃ i, B i () ≠ 0) (y) : y ∈ LinearMap.range (project B) := by
  rw [line_surj hb]
  exact Submodule.mem_top

variable {ι : Type*} [Fintype ι]

theorem along_compatible (Q : κ → ι → ℝ) (i : ι) (x : ι → ℝ) (n) :
    dist (along i x) (grid (along i ∘ Q) n) ≤ dist x (grid Q n) := by
  rw [dist_line,dist_eq_norm]
  simpa only [along,line,grid,Pi.sub_apply,Function.comp_apply,project_apply] using
    (coord_le (x-grid Q n) i)

theorem Comparison.along_coord {Z : Ω → ι → ℝ} {Q : κ → ι → ℝ}
    (h : Comparison s Z Q a H K U Y c C) (i : ι) :
    Comparison s (along i ∘ Z) (along i ∘ Q) a H K U Y c C := by
  refine ⟨h.radius,h.scale,h.lo,h.hi,h.rates,?_,?_⟩
  · intro f g hf hg W hw he
    exact h.lower (f ∘ along i) g (fun x => hf _) hg W hw
      (fun n hn x hx => he n hn _ ((along_compatible _ _ _ _).trans hx))
  intro f g u R D hf hg he hm
  have he' : Envelope Q (f ∘ along i) H U R u :=
    ⟨fun _ => hf.nn _,hf.positive,hf.cap,fun n x hx =>
      hf.bound n _ ((along_compatible _ _ _ _).trans hx)⟩
  exact h.upper _ _ _ _ _ he' hg (fun n x hx =>
    he n _ ((along_compatible _ _ _ _).trans hx)) hm

end Relative
