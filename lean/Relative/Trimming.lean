import Relative.Marks

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Family
variable {β Ω Γ κ ι Q : Type}
    (D : Family β Ω Γ κ ι Q)

/-- Only sums over individual primes, with no conditions from the moving set.
R is a fixed lower truncation and a small-power upper truncation. -/
structure Trim (i : β) (R : Finset Q) (M G : ℝ) : Prop where
  loss : 0 ≤ G
  nonneg : ∀ v ∈ R, 0 ≤ D.g v
  harmonic : ∑ v ∈ D.primes i \ R, D.w v ≤ G
  square : 4*M^2 * (D.G.k * ∑ v ∈ R, D.w v * exp (-D.g v)) ≤ 1
  logarithmic : 4*M * (∑ v ∈ R, D.w v * D.g v) ≤ D.Z i/8

variable {D} {P F : Type} [AddCommGroup F] {A : Letters P Q κ F}
    {i : β} {M G α z : ℝ} {R : Finset Q}

theorem Marks.truncate (h : D.Marks i A) (e : D.Trim i R M G)
    (hp : 0 < α) (hm : 0 ≤ M) (ha : ∀ c, α + G ≤ D.a i c)
    (hz : D.Z i ≤ 2*z) : ∃ V, A.PrimeSums V z α M G := by
  let V := A.all.filter fun p => A.base p ∈ R
  have hv : V ⊆ A.all := filter_subset _ _
  have hr : (D.usable i).filter (fun v => v ∈ R) ⊆ R :=
    fun _ hx => (mem_filter.mp hx).2
  refine ⟨V,hv,hp,hm,e.loss,by rw [h.rates]; exact ha,?_,⟨D.G.k,h.fibre V hv,?_⟩,?_⟩
  · intro c
    have he := h.restrict (fun v => v ∉ R) (fun _ => 1)
    simp only [mul_one] at he
    apply le_trans _ (le_trans he.le (le_trans _ e.harmonic))
    · apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
      intro p hp'
      obtain ⟨⟨h₁,h₂⟩,_⟩ := mem_filter.mp hp' |>.imp_left mem_sdiff.mp
      exact mem_filter.mpr ⟨h₁,fun ht => h₂ (mem_filter.mpr ⟨h₁,ht⟩)⟩
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ => (D.weights v).1)
    intro v hv'
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_filter.mp hv').1).1,(mem_filter.mp hv').2⟩
  · have he : ∑ p ∈ V, exp (-A.g p)^2 ≤ ∑ v ∈ R, D.w v * exp (-D.g v) := by
      refine le_trans ?_ ((h.restrict (fun v => v ∈ R) (fun v => exp (-D.g v))).le.trans ?_)
      · refine sum_le_sum fun p hp' => ?_
        rw [sq,h.logNorm p (hv hp')]
      exact sum_le_sum_of_subset_of_nonneg hr fun v _ _ =>
        mul_nonneg (D.weights v).1 (exp_pos _).le
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he D.G.k_pos.le)
      (by positivity : 0 ≤ 4*M^2)).trans e.square
  have he : ∑ p ∈ V, exp (-A.g p)*A.g p ≤ ∑ v ∈ R, D.w v * D.g v := by
    refine le_trans ?_ ((h.restrict (fun v => v ∈ R) D.g).le.trans ?_)
    · refine sum_le_sum fun p hp' => ?_
      rw [h.logNorm p (hv hp')]
    exact sum_le_sum_of_subset_of_nonneg hr fun v hx _ =>
      mul_nonneg (D.weights v).1 (e.nonneg v hx)
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*M)).trans
    (e.logarithmic.trans (by linarith))

end Family

end Relative
