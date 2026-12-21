import Relative.AnyWindow
import Relative.ArithmeticScope
import Relative.AuxiliaryCost
import Relative.EulerScale
import Relative.Marginals
import Relative.RankAtScale
import Relative.SetComparison
import Relative.Simultaneous
import Relative.SmallImages
import Relative.TrivialEntry

/-!
# A guide to the quantified statements

Fix a number field $K$, a prime $\ell$, $m\ge1$ nonzero abelian varieties $A_i/K$ and realizable local data on a fixed finite set $S$ containing the infinite, bad and $\ell$-adic places. Count cyclic degree-$\ell$ extensions once by absolute discriminant at most $X$, for all sufficiently large $X$. Put $T=\log\log X$. Use $Z$ unconditionally for fixed data and assume P2 for $U,D,Y$. For moving data assume R, Corollary A.1. Prescribe complete splitting or inertness without ramification at $b\le c_0\sqrt{T\log X}$ distinct primes outside $S$ of norm at most $X^{A_0}$, with $A_0>0$ fixed. Take $t$ in a fixed compact subset of $\mathbb R^m$, $D_0>0$ fixed, $y\in\mathrm{im}\,B$ with $\|y-\nabla K_{\mathcal P}(t)\|\le D_0\sqrt T$, and a sufficiently large fixed radius $R_0$. We claim no radius-zero or uncorrected $W$ window.

The local data may be empty. All fields are counted over K. The
arithmetic realization of the supplied groups, torsion representations,
prime estimates and class field coordinates is a mathematical input.
No assertion here constructs a number field from a tuple of groups.

D.G.l is the prime, ι indexes the varieties, Γ indexes the elements
fixing the roots of unity, and κ indexes the full-group classes in Γ.
The full group has order cyc times the size of Γ. Q indexes primes
outside S, Ω labels fields and the finite sets D.fields count them once.
The filter can range over all cutoffs and all patterns simultaneously.
All numerical constants in the input are fixed before that limit.

Use Kind.Z at finite level, or Kind.fullTwo
for the complete two-torsion in the quadratic case. Reading with
Kind.U uses base finiteness. Kind.D and Kind.Y use finiteness and
the adjoint pairings in Isogeny.Laws. In applications these facts
are supplied by P2 and classical duality. The branch for an empty
set of moving primes reduces to fixed-field Chebotarev by
Letters.fixed_source. In the other branch the smooth prime input
is Completion.Classes.R. SmithInputs is needed for rank removal
only. Evidence, Archive and SmithInputs contain no weighted extension
counts, distribution estimates for fields, or comparison of orders
with ramification statistics.

For the mixed-moment corollary equip Γ with its subgroup action on each
finite torsion set V j. Orbits.Representation identifies fixed-point
counts with the powers of the prime specified by the columns. The
cyclotomic degree divides the prime minus one. Evidence.orbit_moments
computes the exponent as a natural number. Evidence.trivial_entry
counts tuples containing a trivial class among all tuples over all
fields, with repetitions allowed, for Kind.Z and a nonzero shape.
-/

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Article
open Cohomology

theorem arithmetic {E : Descent} {l : ℕ} {w : ℝ} {k : Kind}
    (h : E.Laws l) (r : Reading E l k w) :
    |w + E.r - E.deltaAll l| ≤ E.budget l ∧
      (E.sA l = 0 → E.sC l = 0 → w + E.r = E.deltaAll l) :=
  ⟨r.observable.bound h, r.observable.exact_vanishing h⟩

theorem complete_orders {E : Descent} {l : ℕ} {P : E.Isogeny} {K : P.Kummer l}
    (h : E.Laws l) (p : P.Laws l K) :
    P.D l = E.d l ∧ (∀ x : P.over ⧸ P.phi.range, l • x = 0) ∧
    P.Y l = (E.deltaAll l:ℝ) - E.r + E.r₀ - P.hA l - E.hC l ∧
    ∃ n : ℤ, P.Y l = (n:ℝ) ∧
      (Nat.card P.over : ℝ) / (Nat.card P.A * (Nat.card P.B : ℝ)) = (l:ℝ)^n :=
  ⟨Descent.Isogeny.cokernel_dim h p, Descent.Isogeny.cokernel_killed h p,
    Descent.Isogeny.ratio_exact h p, Descent.Isogeny.power h p⟩

variable {β Ω Γ κ ι Q : Type} [Fintype Γ] [Fintype κ] [Fintype ι]
    {D : Family β Ω Γ κ ι Q} {C : Constants} {f : Filter β}
    {S : Smith.Layout β Ω ι κ Q} {h : β → ℝ}

variable (e : D.Evidence C f)
include e

theorem scale :
    D.G.l.Prime ∧ Nonempty ι ∧ 0 < D.A₀ ∧ Tendsto D.X f atTop ∧
    ∀ᶠ i in f, 1 < D.X i ∧
      D.b i ≤ Scale.c₀ D.G.k D.G.L * √(D.T i * log (D.X i)) ∧
      (∀ v ∈ D.places i, (D.norm v:ℝ) ≤ D.X i ^ D.A₀) ∧
      (∀ v, v ∈ D.primes i ↔ (D.norm v:ℝ) ≤ D.X i ^ (1 / D.G.k)) := by
  obtain ⟨_,p⟩ := e.parameters
  refine ⟨D.G.prime,e.coordinates,p.exponent,p.size,?_⟩
  filter_upwards [p.prescribed] with i a
  refine ⟨a.Xgt,a.bound,a.norm,fun v => ?_⟩
  have hx := zero_lt_one.trans a.Xgt
  rw [a.segment,Real.rpow_def_of_pos hx,mul_one_div]
  exact log_le_iff_le_exp (by exact_mod_cast Nat.zero_lt_of_lt (a.positive v))

theorem intensity :
    ∀ᶠ i in f, ∀ c, D.a i c =
      ∑ v ∈ D.primes i \ D.places i with D.colour v = c ∧ D.norm v % D.G.l = 1,
        D.G.k / (D.norm v:ℝ) := by
  obtain ⟨_,p⟩ := e.parameters
  refine .of_forall fun i c => ?_
  simp only [Family.a,sum_filter,Family.w]
  refine sum_congr rfl fun v _ => ?_
  rw [D.reciprocal v (Nat.zero_lt_of_lt (p.base.norms v))]
  simp only [← mul_div_assoc,mul_one]
  split_ifs <;> first | rfl | tauto

/-- The fixed family, with no invocation of the moving prime estimate. -/
theorem fixed (s : D.SmithInputs S f) (g : D.Fixed)
    {K : Set (ι → ℝ)} (hk : IsCompact K) :
    (∃ M N, ∀ᶠ i in f, ∀ t ∈ K,
      |logMoment (D.fields i) (D.plus i) t - D.T i * D.Λ t| ≤ M ∧
      |logMoment (D.fields i) (D.stat i) t - D.T i * D.Λ t| ≤ N * D.T i/log (D.T i)) ∧
    (large D.fields D.plus D.T).Principle f D.I ∧
    (large D.fields D.stat D.T).Principle f D.I ∧
    ∀ h, Moderate f D.T h →
      (moderate D.fields D.plus D.T h D.G.μ).Principle f D.II ∧
      (moderate D.fields D.stat D.T h D.G.μ).Principle f D.II := by
  obtain ⟨F,hf,ht⟩ := compact_tilts hk
  obtain ⟨M,hm⟩ := e.fixed_mgf g F hf
  obtain ⟨N,hn⟩ := e.fixed_rank_mgf s g F hf
  refine ⟨⟨M,N,?_⟩,e.adjusted_ldp,e.fixed_ldp s g,
    fun _ v => ⟨e.adjusted_mdp v,e.fixed_mdp s g v⟩⟩
  filter_upwards [hm,hn] with i a b t ht'
  exact ⟨a t (ht t ht'),b t (ht t ht')⟩

theorem configuration {s : β → Finset Ω} (h₀ : (D.original s).Evidence C f)
    (event : β → Ω → Prop) (hs : ∀ᶠ i in f, D.fields i = (s i).filter (event i)) :
    ∃ M, ∀ᶠ i in f,
      let u := ((D.G.l:ℝ)^(D.places i).card)⁻¹ * D.G.k ^ D.j i /
        ∏ v ∈ D.places i with D.norm v % D.G.l = 1, (1 + D.G.k/(D.norm v:ℝ))
      (D.fields i).Nonempty ∧ exp (-M) * u ≤ freq (s i) (event i) ∧
        freq (s i) (event i) ≤ exp M * u := by
  obtain ⟨M,h⟩ := e.density h₀ event hs
  refine ⟨M,?_⟩
  filter_upwards [h] with i hi
  simpa only [D.price_eq] using hi

/-- The center of the ball is allowed to move in the full real image.
The same comparison constants work for all t and y after the cutoff. -/
theorem windows {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u : (ι → ℝ) ≃ₗ[ℝ] V) {K : Set (ι → ℝ)} (hk : IsCompact K)
    {D₀ : ℝ} (hd : 0 < D₀) :
    (∃ M, ∀ᶠ i in f, ∀ t ∈ K,
      |logMoment (D.fields i) (D.plus i) t - D.K i t| ≤ M) ∧
    (∀ i t v, HasDerivAt (fun a : ℝ => D.K i (t+a • v))
      (pair v (centre D.G.B (D.a i) t)) 0) ∧
    ∃ r : ℝ, 0 < r ∧ ∀ R : ℝ, r ≤ R →
      ∃ c C' : ℝ, 0 < c ∧ 0 < C' ∧ ∀ᶠ i in f, ∀ t ∈ K,
        ∀ y ∈ LinearMap.range (project D.G.B),
        ‖u (y - centre D.G.B (D.a i) t)‖ ≤ D₀*√(D.T i) →
        let m := D.T i ^ (-(1/2:ℝ)*(dimension D.G.B : ℝ)) * exp (D.K i t - pair t y)
        let p := freq (D.fields i) (fun w => ‖u (D.plus i w - y)‖ ≤ R)
        c * m ≤ p ∧ p ≤ C' * m := by
  obtain ⟨F,hf,ht⟩ := compact_tilts hk
  obtain ⟨M,hm⟩ := e.compact F hf
  refine ⟨⟨M,?_⟩,fun i => (smooth_lap D.G.B (D.a i)).slope,e.any_window u K hk hd⟩
  filter_upwards [hm] with i a t htk
  exact a t (ht t htk)

theorem adjusted :
    (large D.fields D.plus D.T).Principle f D.I ∧
    ∀ h, Moderate f D.T h →
      (moderate D.fields D.plus D.T h D.G.μ).Principle f D.II :=
  ⟨e.adjusted_ldp,fun _ v => e.adjusted_mdp v⟩

theorem rank_removal (s : D.SmithInputs S f) :
    (∀ b₀, (∀ᶠ i in f, D.b i ≤ b₀ * D.T i) →
      ∀ K : Set (ι → ℝ), IsCompact K → ∃ M, ∀ᶠ i in f, ∀ t ∈ K,
        |logMoment (D.fields i) (D.stat i) t - D.T i * D.Λ t| ≤ M*D.T i/log (D.T i)) ∧
    (SmallAt f D.b D.T D.T → (large D.fields D.stat D.T).Principle f D.I) ∧
    ∀ h, Moderate f D.T h → SmallAt f D.b D.T (fun i => h i*√(D.T i)) →
      (moderate D.fields D.stat D.T h D.G.μ).Principle f D.II := by
  refine ⟨?_,e.rank_ldp s,fun _ v => e.rank_mdp s v⟩
  intro b₀ hb K hk
  obtain ⟨F,hf,ht⟩ := compact_tilts hk
  obtain ⟨M,hm⟩ := e.rank_mgf s F hf hb
  refine ⟨M,?_⟩
  filter_upwards [hm] with i a t htk
  exact a t (ht t htk)

end Article
end Relative
