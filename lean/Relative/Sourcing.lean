import Relative.BadSet

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Letters
open Completion

variable {P Q κ F : Type*} [AddCommGroup F] (A : Letters P Q κ F)
    (l d k : ℕ) (m : Finset Q) (g : Q → ℝ) (A₀ : ℝ) (p : Panel) (z : ℝ)

/-- Two disjoint sources for prime sums. In the moving case use the
S-unit sequence, the class group, Kummer duality, the local different
estimate, and the smooth prime sum at eta one, before sharp truncation. -/
def Sourcing : Prop :=
  (m = ∅ ∧ A.Fixed (Scale.cut p.L p.b p.T) z p.l₁ p.l₂) ∨
  (m ≠ ∅ ∧ ∃ (w : Bump) (c C : ℝ) (S : Relations l m.card),
    1 ≤ c ∧ A₀ ≤ c ∧ k * (d * (S.bound:ℝ)) ≤ c ∧
    4*c^2 ≤ C ∧ C ≤ exp p.T ∧ 8 ≤ w.I * exp p.T ∧ 16 ≤ (1/c)*w.I*exp p.T ∧
    p.l₁ = (1/c)*w.I/8 ∧ p.l₂ = 4*p.k + (1/c)*w.I/8 ∧
    ∀ v, ∃ R : PrimeModel P,
      Distribution R v (S.relative d) p.k ∧ BadSet R m g (S.absolute d k) c ∧
      ∀ a ∈ Set.Icc (Scale.cut p.L p.b p.T + log 2) z,
        R.classes.R w R.targets A.g a R.disc C ∧
        Gap R.rational A.g (diff R.targets (A.aim v) A.g a) R.omitted a C)

variable {A l d k m g A₀ p z}

theorem Sourcing.input (h : A.Sourcing l d k m g A₀ p z) (hl : 1 < l) (hd : 1 ≤ d)
    (hk : 1 ≤ k) (hb : p.b = m.card) (hL : p.L = log (l:ℝ))
    (hg : ∀ q ∈ m, g q ≤ A₀ * exp p.T) : A.PrimeInput p z := by
  rcases h with ⟨he,h⟩ | ⟨_,w,c,C,S,hc,ha,ho,hC,ht,hw,hw',h₁,h₂,hr⟩
  · exact Or.inl ⟨by simp [hb,he],h⟩
  right
  refine ⟨w,c,C,hc,hC,ht,hw,hw',h₁,h₂,fun v => ?_⟩
  obtain ⟨R,hv,hs,hr'⟩ := hr v
  have he := S.degree hl hk hd ho
  rw [← hL,← hb] at he
  have hn := ((exp_pos _).le.trans he.1).trans he.2.1
  have hD := hs.discBound hn (zero_le_one.trans hc) (T := p.T)
    (fun q hq => (hg q hq).trans (mul_le_mul_of_nonneg_right ha (exp_pos _).le))
  rw [← hb] at hD
  exact ⟨R,_,_,hv,he.1,he.2.1,he.2.2,hs.nonneg,hD.1,hD.2,hr'⟩

end Letters

end Relative
