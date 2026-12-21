import Relative.TailScale
import Relative.Directed

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {Ω κ : Type*} [Fintype κ]
    {s : Finset Ω} {X : Ω → Unit → ℝ} {B : κ → Unit → ℝ} {a : κ → ℝ}
    {H K U Y c C F J A R L : ℝ} {I : Finset κ} {t y : Unit → ℝ} {σ : ℝ}

namespace Tail
variable (e : Directed σ t)
include e

theorem cover (s : Finset Ω) (X : Ω → Unit → ℝ) (y) :
    ∃ N, freq s (half σ y ∘ X) ≤
      ∑ j ∈ range N, freq s (ballTest (advance σ y j) 1 ∘ X) := by
  let f := fun w => ⌊coordinate σ y (X w)⌋₊
  refine ⟨s.sup f + 1, freq_union _ _ ?_⟩
  intro w hw he
  have hx : 0 ≤ coordinate σ y (X w) := he
  refine ⟨f w,mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := f) hw)),?_⟩
  rw [Function.comp_apply,ballTest,e.position,abs_le]
  unfold f
  constructor <;> linarith [Nat.floor_le hx,Nat.lt_floor_add_one (coordinate σ y (X w))]

theorem unique (x y) {i j : ℕ} (hj : 0 ≤ J)
    (hi : ballTest (advance σ y (step J i)) J x)
    (hk : ballTest (advance σ y (step J j)) J x) : i = j := by
  have he := (dist_triangle (advance σ y (step J i)) x (advance σ y (step J j))).trans
    (add_le_add (le_trans (dist_comm _ _).le hi) hk)
  rw [e.separation,abs_le] at he
  rcases lt_trichotomy i j with h|h|h
  · linarith [step_sep hj h]
  · exact h
  · linarith [step_sep hj h]

theorem pack (s : Finset Ω) (X : Ω → Unit → ℝ) (y)
    (hj : 0 ≤ J) (hr : 1 ≤ R) :
    (∑ j ∈ range (⌊length |t ()| R⌋₊+1),
      freq s (ballTest (advance σ y (step J j)) J ∘ X)) ≤ freq s (half σ y ∘ X) := by
  refine freq_packing _ _ ?_ (fun _ _ _ _ _ _ => unique e _ _ hj)
  intro w _ i hi hx
  change dist (X w) (advance σ y (step J i)) ≤ J at hx
  rw [e.position,abs_le] at hx
  change 0 ≤ coordinate σ y (X w)
  linarith [(step_size hj hr (abs_nonneg (t ())) le_rfl hi).1]

end Tail

end Relative
