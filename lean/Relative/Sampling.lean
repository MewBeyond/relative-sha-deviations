import Relative.Law

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {β Ω ι : Type*} [Fintype ι] {f : Filter β}
  {s : β → Finset Ω} {X : β → Ω → ι → ℝ} {T h b : β → ℝ}

def sample (s : β → Finset Ω) (X : β → Ω → ι → ℝ)
    (μ : β → ι → ℝ) (y v : β → ℝ) : Trial β Ω ι where
  draws := s
  value i w := (y i)⁻¹ • (X i w - μ i)
  speed := v

def large (s : β → Finset Ω) (X : β → Ω → ι → ℝ) (T : β → ℝ) :=
  sample s X 0 T T

def moderate (s : β → Finset Ω) (X : β → Ω → ι → ℝ) (T h : β → ℝ) (μ : ι → ℝ) :=
  sample s X (fun i => T i • μ) (fun i => h i * √(T i)) (fun i => h i ^ 2)

theorem sample_log {i : β} (hs : (s i).Nonempty)
    (X : β → Ω → ι → ℝ) (μ : β → ι → ℝ) (y v : β → ℝ) (t : ι → ℝ) :
    (sample s X μ y v).logZ i t =
    logMoment (s i) (X i) ((v i/y i) • t) - (v i/y i) * pair t (μ i) := by
  apply Real.exp_injective
  simp only [Trial.logZ,sample]
  rw [exp_logMoment hs,sub_eq_neg_add,exp_add,exp_logMoment hs,
    moment,moment,← avg_mul]
  unfold avg
  congr 1
  refine sum_congr rfl fun w _ => ?_
  simp only [expo,pair_smul_left,pair_smul,pair_sub,← exp_add,div_eq_mul_inv]
  congr 1
  ring

theorem large_log {i : β} (hs : (s i).Nonempty)
    (X : β → Ω → ι → ℝ) (ht : 0 < T i) (t : ι → ℝ) :
    (large s X T).logZ i t = logMoment (s i) (X i) t := by
  rw [large,sample_log hs,div_self ht.ne',one_smul,Pi.zero_apply,pair_zero,mul_zero,sub_zero]

theorem moderate_log {i : β} (hs : (s i).Nonempty)
    (X : β → Ω → ι → ℝ) (μ : ι → ℝ) (ht : 0 < T i) (hh : 0 < h i) (t : ι → ℝ) :
    (moderate s X T h μ).logZ i t =
      logMoment (s i) (X i) ((h i/√(T i)) • t) - (h i/√(T i))*T i*pair t μ := by
  have he : h i ^ 2 / (h i * √(T i)) = h i / √(T i) := by field_simp
  rw [moderate,sample_log hs,he,pair_smul,mul_assoc]

end Relative
