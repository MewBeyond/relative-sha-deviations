import Relative.ClassRates

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

/-- Γ indexes the subgroup fixing the roots of unity, κ the full-group
classes contained in it. The full group has order cyc times card Γ. -/
structure Frobenius (Γ κ ι : Type*) where
  l : ℕ
  prime : l.Prime
  base : ℕ
  base_pos : 1 ≤ base
  cyc : ℕ
  cyc_pos : 1 ≤ cyc
  cl : Γ → κ
  onto : Function.Surjective cl
  dim : κ → ι → ℕ
  identity : Γ
  nonzero : ∀ i, 0 < dim (cl identity) i

namespace Frobenius
variable {Γ κ ι : Type*} (G : Frobenius Γ κ ι)

def k : ℝ := ((G.l-1 : ℕ) : ℝ)
def L : ℝ := log (G.l:ℝ)
def B (c : κ) (i : ι) : ℝ := G.dim c i
def cols := G.B ∘ G.cl

theorem k_one : 1 ≤ G.k := by
  unfold k
  have := G.prime.one_lt
  exact_mod_cast (show 1 ≤ G.l - 1 by omega)

theorem k_pos : 0 < G.k := zero_lt_one.trans_le G.k_one
theorem L_pos : 0 < G.L := log_pos (by exact_mod_cast G.prime.one_lt)
theorem B_nn (c i) : 0 ≤ G.B c i := Nat.cast_nonneg _
theorem id_pos (i) : 0 < G.cols G.identity i := Nat.cast_pos.mpr (G.nonzero i)

variable [Fintype Γ]
def u := G.k / (G.cyc * (Fintype.card Γ : ℝ))
def α := classRate G.cl G.u
def μ := project G.cols (fun _ => G.u)

theorem u_pos : 0 < G.u := by
  haveI : Nonempty Γ := ⟨G.identity⟩
  have : 0 < G.cyc := G.cyc_pos
  exact div_pos G.k_pos (by positivity)

theorem α_pos (i) : 0 < G.α i := class_pos G.cl G.onto G.u_pos i

theorem μ_pos (i) : 0 < G.μ i := by
  unfold μ
  rw [project_apply]
  exact (mul_pos G.u_pos (G.id_pos i)).trans_le
    (single_le_sum (fun j _ => mul_nonneg G.u_pos.le (G.B_nn (G.cl j) i))
      (mem_univ G.identity))

variable [Fintype κ]

theorem sum_rate : ∑ i, G.α i = G.k / G.cyc := by
  haveI : Nonempty Γ := ⟨G.identity⟩
  have : 0 < G.cyc := G.cyc_pos
  have h := class_sum G.cl G.u (fun _ => 1)
  simp only [mul_one,sum_const,card_univ,nsmul_eq_mul] at h
  apply h.trans
  unfold u
  field_simp

def A := 1 + ∑ i, (2 / G.α i + 2*G.α i)

theorem A_one : 1 ≤ G.A := by
  refine le_add_of_nonneg_right (sum_nonneg (fun i _ => ?_))
  have := G.α_pos i
  positivity

theorem A_pos : 0 < G.A := zero_lt_one.trans_le G.A_one

theorem bands (i) : 2 ≤ G.A * G.α i ∧ 2 * G.α i ≤ G.A := by
  have hp := G.α_pos i
  have h : 2 / G.α i + 2*G.α i ≤ ∑ j, (2 / G.α j + 2*G.α j) := by
    apply single_le_sum _ (mem_univ i)
    intro j _
    have := G.α_pos j
    positivity
  unfold A
  exact ⟨(div_le_iff₀ hp).mp (by linarith), by linarith [div_pos (by norm_num : (0:ℝ)<2) hp]⟩

end Frobenius

end Relative
