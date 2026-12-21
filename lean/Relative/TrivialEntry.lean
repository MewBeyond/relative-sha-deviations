import Relative.TupleEstimates

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Family

open Orbits
variable {β Ω Γ κ ι Q : Type} [Group Γ] [Fintype Γ] [Fintype κ] [Fintype ι]
    {D : Family β Ω Γ κ ι Q} {C : Constants} {f : Filter β}
    {S : Smith.Layout β Ω ι κ Q}

/-- Count ordered tuples in the fixed groups with at least one zero entry.
Division is by the total number of ordered tuples over all fields. -/
theorem Evidence.trivial_entry (e : D.Evidence C f) (s : D.SmithInputs S f)
    {b₀ : ℝ} (hb : ∀ᶠ i in f, D.b i ≤ b₀ * D.T i) (hz : ∀ j, D.kind j = .Z)
    (V : ι → Type) [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] [∀ j, MulAction Γ (V j)]
    (rep : Representation D.G V) (hc : D.G.cyc ∣ D.G.l-1)
    (n : ι → ℕ) (hn : (used n).Nonempty) :
    ∃ j ∈ used n,
      (∀ k ∈ used n, index D.G V (Orbits.drop n k) ≤ index D.G V (Orbits.drop n j)) ∧
      ∃ d : ℕ, 1 ≤ d ∧ index D.G V (Orbits.drop n j) + d = index D.G V n ∧
      ∃ M : ℝ, ∀ᶠ i in f, 0 < D.trivialMass n i ∧ 0 < D.mass n i ∧
        |log (D.trivialMass n i / D.mass n i) + D.T i * d| ≤
          M * D.T i / log (D.T i) + log (Orbits.length n) := by
  let a := fun j => index D.G V (Orbits.drop n j)
  obtain ⟨j,hj,hm⟩ := exists_max_image (used n) a hn
  have hs : a j < index D.G V n := smaller D.G V n rep hc hj
  let d := index D.G V n - a j
  have hd : a j + d = index D.G V n := Nat.add_sub_of_le hs.le
  let J := insert n ((used n).image (Orbits.drop n))
  obtain ⟨M,hM⟩ := e.monomials s hb V rep hc J
  refine ⟨j,hj,hm,d,by omega,hd,2*M,?_⟩
  filter_upwards [hM,e.realized,e.torsor_size hz,e.time.eventually_ge_atTop 0]
    with i hi h0 hw ht
  have h₁ : ∀ w ∈ D.fields i, ∀ k, 1 ≤ D.sizeAt i w k := fun w h k => (hw w h k).1
  have h₂ := all_pos n (D.sizeAt i) h0 h₁
  obtain ⟨h₃,h₄⟩ := marked_scale n (D.sizeAt i) h0 h₁ a hj hm ht (E := M * D.T i / log (D.T i))
    (fun k h => hi _ (mem_insert_of_mem (mem_image_of_mem (Orbits.drop n) h)))
  change 0 < D.mass n i at h₂
  change 0 < D.trivialMass n i at h₃
  change |log (D.trivialMass n i) - D.T i * a j| ≤ _ at h₄
  refine ⟨h₃,h₂,?_⟩
  rw [log_div h₃.ne' h₂.ne']
  have h₅ := hi n (mem_insert_self _ _)
  rw [← hd,Nat.cast_add] at h₅
  obtain ⟨h₆,h₇⟩ := abs_le.mp h₄
  obtain ⟨h₈,h₉⟩ := abs_le.mp h₅
  rw [mul_assoc (2:ℝ) M, mul_div_assoc (2:ℝ)]
  apply abs_le.mpr
  constructor <;> linarith only [h₆,h₇,h₈,h₉]

end Family

end Relative
