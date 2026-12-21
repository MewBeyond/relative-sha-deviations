import Relative.Vectors
import Relative.FiniteSums

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {Ω ι : Type*}

def avg (s : Finset Ω) (f : Ω → ℝ) := (∑ w ∈ s, f w) / (s.card : ℝ)

def flag (e : Prop) : ℝ := if e then 1 else 0

theorem flag_eq {p : Prop} (h : p) : flag p = 1 := if_pos h
theorem flag_off {p : Prop} (h : ¬p) : flag p = 0 := if_neg h
theorem flag_nn (p) : 0 ≤ flag p := by unfold flag; split <;> norm_num
theorem flag_le (p) : flag p ≤ 1 := by unfold flag; split <;> norm_num
theorem flag_mono {p q : Prop} (h : p → q) : flag p ≤ flag q := by
  by_cases hp : p
  · rw [flag_eq hp,flag_eq (h hp)]
  · rw [flag_off hp]; exact flag_nn _

def freq (s : Finset Ω) (p : Ω → Prop) := avg s (fun i => flag (p i))

theorem freq_eq (s : Finset Ω) (p : Ω → Prop) :
    freq s p = (s.filter p).card / (s.card : ℝ) := by
  simp only [freq,avg,flag,sum_boole]

theorem avg_mono {s : Finset Ω} {f g : Ω → ℝ} (h : ∀ i ∈ s, f i ≤ g i) :
    avg s f ≤ avg s g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem avg_add (s : Finset Ω) (f g : Ω → ℝ) :
    avg s (fun x => f x + g x) = avg s f + avg s g := by rw [avg,sum_add_distrib,add_div]; rfl

theorem avg_mul (s : Finset Ω) (a : ℝ) (f : Ω → ℝ) :
    avg s (fun x => a * f x) = a * avg s f := by rw [avg,← mul_sum,mul_div_assoc]; rfl

theorem avg_nn {s : Finset Ω} {f : Ω → ℝ} (h : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ avg s f :=
  div_nonneg (sum_nonneg h) (Nat.cast_nonneg _)

theorem avg_pos {s : Finset Ω} (hs : s.Nonempty) {f : Ω → ℝ} (h : ∀ x ∈ s, 0 < f x) :
    0 < avg s f :=
  div_pos (sum_pos h hs) (Nat.cast_pos.mpr (card_pos.mpr hs))

theorem avg_const {s : Finset Ω} (hs : s.Nonempty) (a : ℝ) : avg s (fun _ => a) = a := by
  have h : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  rw [avg,sum_const,nsmul_eq_mul]
  field_simp

variable [Fintype ι]
def expo (x t : ι → ℝ) := exp (pair t x)
def moment (s : Finset Ω) (V : Ω → ι → ℝ) (t : ι → ℝ) := avg s (fun i => expo (V i) t)
def logMoment (s : Finset Ω) (V : Ω → ι → ℝ) (t : ι → ℝ) := log (moment s V t)
def markedSum (s : Finset Ω) (V : Ω → ι → ℝ) (t : ι → ℝ) (f : (ι → ℝ) → ℝ) :=
  ∑ x ∈ s, expo (V x) t * f (V x)

theorem moment_pos {s : Finset Ω} (hs : s.Nonempty) (V : Ω → ι → ℝ) (t) :
    0 < moment s V t := avg_pos hs (fun _ _ => exp_pos _)

theorem exp_logMoment {s : Finset Ω} (hs : s.Nonempty) (V : Ω → ι → ℝ) (t) :
    exp (logMoment s V t) = moment s V t := exp_log (moment_pos hs V t)

theorem expo_shift (x y t : ι → ℝ) : expo (x+y) t = expo x t * expo y t := by
  simp only [expo,pair_add,exp_add]

theorem expo_compare {x y : ι → ℝ} (t : ι → ℝ) {H : ℝ} (hxy : dist x y ≤ H) :
    expo x t ≤ exp (l1 t * H) * expo y t := by
  unfold expo
  rw [← exp_add,exp_le_exp]
  linarith [(abs_le.mp (pair_dist t le_rfl hxy)).2]

end Relative
