import Relative.RankTransfer
import Relative.Renorm

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

/-- Repeated input coordinates permit joint readings on a single family.
The map ρ records which copy belongs to which variety. -/
def collect {ι σ : Type*} [Fintype ι] (ρ : ι → σ) (t : ι → ℝ) (j : σ) :=
  ∑ i with ρ i = j, t i

theorem pair_collect {ι σ : Type*} [Fintype ι] [Fintype σ] (ρ : ι → σ)
    (t : ι → ℝ) (x : σ → ℝ) :
    pair t (x ∘ ρ) = pair (collect ρ t) x := by
  unfold pair
  rw [← sum_fiberwise univ ρ (fun i => t i * (x ∘ ρ) i)]
  refine sum_congr rfl fun j _ => ?_
  rw [collect,sum_mul]
  exact sum_congr rfl (fun i hi => by rw [Function.comp_apply,(mem_filter.mp hi).2])

theorem lap_collect {ι σ κ : Type*} [Fintype ι] [Fintype σ] [Fintype κ] (ρ : ι → σ)
    (t : ι → ℝ) (B : κ → ι → ℝ) (H : κ → σ → ℝ) (a : κ → ℝ)
    (same : ∀ c i, B c i = H c (ρ i)) :
    lap B a t = lap H a (collect ρ t) := by
  refine sum_congr rfl fun c _ => ?_
  have he : B c = H c ∘ ρ := funext (same c)
  simp only [test,he,pair_collect]

namespace Family
variable {β Ω Γ κ ι Q : Type} [Fintype Γ] [Fintype κ] [Fintype ι]
    {D : Family β Ω Γ κ ι Q} {C : Constants} {f : Filter β}
    {i : β} {F G : ℝ}
    {S : Smith.Layout β Ω ι κ Q} {h : β → ℝ}

namespace Evidence
variable (e : D.Evidence C f) (s : D.SmithInputs S f)
include e s

theorem joint (g : D.Fixed) {σ : Type*} [Fintype σ] (ρ : ι → σ)
    (H : Γ → σ → ℝ) (same : ∀ c i, D.G.cols c i = H c (ρ i))
    {K : Set (ι → ℝ)} (hc : IsCompact K) :
    ∃ M N, ∀ᶠ i in f, ∀ t ∈ K,
      let y := D.T i * lap H (fun _ => D.G.u) (collect ρ t)
      |logMoment (D.fields i) (D.plus i) t - y| ≤ M ∧
      |logMoment (D.fields i) (D.stat i) t - y| ≤ N * D.T i / log (D.T i) := by
  obtain ⟨F,hf,hk⟩ := compact_tilts hc
  obtain ⟨M,hm⟩ := e.fixed_mgf g F hf
  obtain ⟨N,hn⟩ := e.fixed_rank_mgf s g F hf
  refine ⟨M,N,?_⟩
  filter_upwards [hm,hn] with i hi hj t ht
  rw [← lap_collect ρ t D.G.cols H _ same]
  exact ⟨hi t (hk t ht),hj t (hk t ht)⟩

end Evidence
end Family

end Relative
