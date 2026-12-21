import Relative.EulerUpper

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {P : Type*} {g : P → ℝ} {z : ℝ}

theorem charge_dominates (hg : ∀ p, 0 ≤ g p) {p : P} {s : Finset P} (h : p ∈ s) :
    g p ≤ charge g s := single_le_sum (fun x _ => hg x) h

def lastSet (x : (_ : Finset P) × P) : Finset P := insert x.2 x.1

theorem unique_large {s t : Finset P} {p q : P} (hg : ∀ p, 0 ≤ g p)
    (hs : charge g s ≤ z) (ht : charge g t ≤ z) (hp : z < g p) (hq : z < g q)
    (e : insert p s = insert q t) : p = q ∧ s = t := by
  have he : p ∈ insert q t := e ▸ mem_insert_self p s
  have ha : p = q := (mem_insert.mp he).resolve_right (fun h =>
    hp.not_ge ((charge_dominates hg h).trans ht))
  subst q
  have h1 : p ∉ s := fun h => hp.not_ge ((charge_dominates hg h).trans hs)
  have h2 : p ∉ t := fun h => hq.not_ge ((charge_dominates hg h).trans ht)
  have hb := congrArg (fun u : Finset P => u.erase p) e
  simp only [erase_insert h1, erase_insert h2] at hb
  exact ⟨rfl,hb⟩

theorem last_inj (s : Finset (Finset P)) (w : Finset P → Finset P)
    (hg : ∀ p, 0 ≤ g p) (hs : ∀ t ∈ s, charge g t ≤ z)
    (hw : ∀ t ∈ s, ∀ p ∈ w t, z < g p) :
    Set.InjOn (lastSet (P := P)) ↑(s.sigma w) := by
  rintro ⟨t,p⟩ ht ⟨u,q⟩ hu he
  obtain ⟨ht',hp⟩ := mem_sigma.mp ht
  obtain ⟨hu',hq⟩ := mem_sigma.mp hu
  obtain ⟨he1,he2⟩ : p = q ∧ t = u :=
    unique_large hg (hs t ht') (hs u hu') (hw t ht' p hp) (hw u hu' q hq) he
  subst p t
  rfl

/-- A dyadic interval for the logarithmic size of the completing prime. -/
def shell (s : Finset P) (g : P → ℝ) (a : ℝ) :=
  s.filter (fun p => a - log 2 < g p ∧ g p ≤ a)

@[simp] theorem mem_shell {p : P} {s : Finset P} {a : ℝ} :
    p ∈ shell s g a ↔ p ∈ s ∧ a - log 2 < g p ∧ g p ≤ a := mem_filter

theorem shell_large (hz : 4 * log 2 < z) {s t : Finset P} {p : P}
    (ht : charge g t ≤ z / 4) (hp : p ∈ shell s g (z - charge g t)) :
    z / 2 < g p := by
  have he := (mem_shell.mp hp).2.1
  linarith

theorem shell_append (hz : 4 * log 2 < z) (hg : ∀ p, 0 ≤ g p)
    {s t : Finset P} {p : P}
    (ht : charge g t ≤ z / 4) (hp : p ∈ shell s g (z - charge g t)) :
    p ∉ t ∧ charge g (insert p t) ≤ z ∧ g p ≤ z := by
  have h0 : 0 < log 2 := log_pos (by norm_num)
  have hn : p ∉ t := by
    intro hm
    have hu := charge_dominates hg hm
    have he := shell_large hz ht hp
    linarith
  have hh := (mem_shell.mp hp).2.2
  have ht0 : 0 ≤ charge g t := sum_nonneg (fun x _ => hg x)
  rw [charge_insert g hn]
  exact ⟨hn,by linarith,by linarith⟩

end Relative
