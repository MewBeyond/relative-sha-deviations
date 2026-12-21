import Relative.Frobenius
import Relative.Reading
import Relative.Sourcing

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

/-- β can index discriminant bounds and all admissible patterns at once.
Q is the set of primes outside the fixed exceptional set. -/
structure Family (β Ω Γ κ ι Q : Type) where
  G : Frobenius Γ κ ι
  X : β → ℝ
  A₀ : ℝ
  norm : Q → ℕ
  colour : Q → κ
  primes : β → Finset Q
  places : β → Finset Q
  inert : β → Q → Prop
  fields : β → Finset Ω
  kind : ι → Kind
  stat : β → Ω → ι → ℝ
  rank : β → Ω → ι → ℝ

namespace Family
variable {β Ω Γ κ ι Q : Type} [Fintype Γ] [Fintype κ] [Fintype ι]
    (D : Family β Ω Γ κ ι Q)

def plus := D.stat + D.rank
def T (i) := log (log (D.X i))
def Z (i) := log (D.X i) / D.G.k
def b (i : β) : ℝ := (D.places i).card
def j (i) := #{v ∈ D.places i | D.inert i v}
def g (v) := log (D.norm v:ℝ)
def w (v) := if D.norm v % D.G.l = 1 then D.G.k * exp (-D.g v) else 0
def full (i) (c) := ∑ v ∈ D.primes i with D.colour v = c, D.w v
def a (i) (c) := ∑ v ∈ D.primes i \ D.places i with D.colour v = c, D.w v
def K (i) := lap D.G.B (D.a i)
def Λ := lap D.G.cols (fun _ => D.G.u)
def price (i) := Pattern.factor (D.places i) D.w D.G.k D.G.L (D.b i) (D.j i)

omit [Fintype Γ] [Fintype κ] [Fintype ι] in
theorem weights (v) : 0 ≤ D.w v ∧ D.w v ≤ D.G.k * exp (-D.g v) := by
  have := D.G.k_pos
  unfold w
  split <;> constructor <;> first | exact le_rfl | positivity

omit [Fintype Γ] [Fintype κ] [Fintype ι] in
theorem loss {i} (h : ∀ v, v ∈ D.primes i ↔ D.g v ≤ D.Z i) (c) :
    D.full i c = D.a i c +
      ∑ v ∈ ((D.places i).filter fun v => D.g v ≤ D.Z i) with D.colour v = c, D.w v := by
  let s := (D.primes i).filter (fun v => D.colour v = c)
  let m := ((D.places i).filter fun v => D.g v ≤ D.Z i).filter (fun v => D.colour v = c)
  have hs : m ⊆ s := by
    intro v hv
    exact mem_filter.mpr ⟨(h v).mpr (mem_filter.mp (mem_filter.mp hv).1).2,
      (mem_filter.mp hv).2⟩
  have he : s \ m = (D.primes i \ D.places i).filter (fun v => D.colour v = c) := by
    ext v
    simp only [s,m,mem_sdiff,mem_filter,h]
    tauto
  have hu := sum_sdiff hs (f := D.w)
  rw [he] at hu
  exact hu.symm

end Family

end Relative
