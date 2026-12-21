import Relative.PrimeBox

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

def Pool.only {P Q κ : Type*} (A : Pool P Q κ) (V : Finset P) : Pool P Q κ :=
  { A with all := V }

namespace Letters
variable {P Q κ F : Type*} [AddCommGroup F] (A : Letters P Q κ F)

def seeds (V : Finset P) (z : ℝ) (n : κ → ℕ) :=
  (A.pool.only V).light n A.g (z/4)

def last (t : F) (z : ℝ) (s : Finset P) :=
  shell (A.aim (t - A.sumVal s)) A.g (z - charge A.g s)

def grown (t : F) (V : Finset P) (z : ℝ) (n : κ → ℕ) :=
  ((A.seeds V z n).sigma (A.last t z)).image lastSet

def initial (z : ℝ) (s : Finset P) := A.pool.count (A.small (z/2) s)

variable {A} {t : F} {V s : Finset P} {z : ℝ} {n : κ → ℕ} {p : P}

theorem seed_facts (hv : V ⊆ A.all) (hs : s ∈ A.seeds V z n) :
    s ∈ A.pool.fibre n ∧ charge A.g s ≤ z/4 := by
  obtain ⟨hh,hc⟩ := mem_filter.mp hs
  obtain ⟨he,hn⟩ := Pool.mem_fibre.mp hh
  obtain ⟨h1,h2⟩ := Pool.mem_sets.mp he
  exact ⟨Pool.mem_fibre.mpr ⟨Pool.mem_sets.mpr ⟨h1.trans hv,h2⟩,hn⟩,hc⟩

theorem last_fresh (hz : 4 * log 2 < z)
    (hc : charge A.g s ≤ z/4) (hp : p ∈ A.last t z s) :
    p ∈ A.pool.avail s := by
  have he := shell_large hz hc hp
  refine Pool.mem_avail.mpr ⟨(mem_filter.mp (mem_shell.mp hp).1).1,?_⟩
  rintro ⟨q,hq,hb⟩
  have hq' := charge_dominates A.nn hq
  rw [A.same q p hb] at hq'
  linarith [log_pos (by norm_num : (1:ℝ)<2)]

theorem initial_insert (hz : 4 * log 2 < z)
    (hc : charge A.g s ≤ z/4) (hp : p ∈ A.last t z s) :
    A.initial z (insert p s) = A.pool.count s := by
  have he := shell_large hz hc hp
  unfold initial small
  rw [filter_insert,if_neg he.not_ge,filter_true_of_mem]
  intro q hq
  linarith [charge_dominates A.nn hq,log_pos (by norm_num : (1:ℝ)<2)]

theorem grown_facts (hz : 4 * log 2 < z) (hv : V ⊆ A.all) (h : s ∈ A.grown t V z n) :
    s ∈ A.feasible t z ∧ s.Nonempty ∧ A.initial z s = n ∧
    ∃ c, A.pool.count s = bump c n := by
  obtain ⟨⟨u,q⟩,hx,rfl⟩ := mem_image.mp h
  have hu : u ∈ A.seeds V z n := (mem_sigma.mp hx).1
  have hq : q ∈ A.last t z u := (mem_sigma.mp hx).2
  obtain ⟨he,hc⟩ := seed_facts hv hu
  obtain ⟨hm,hn⟩ := Pool.mem_fibre.mp he
  have hf := last_fresh hz hc hq
  have hi := Pool.not_mem_of_avail hf
  have hr : A.value q = t - A.sumVal u := (mem_filter.mp (mem_shell.mp hq).1).2
  refine ⟨mem_feasible.mpr ⟨Pool.insert_sets hm hf,?_,(shell_append hz A.nn hc hq).2.1⟩,
    insert_nonempty _ _,(initial_insert hz hc hq).trans hn, A.pool.color q,?_⟩
  · change (∑ p ∈ insert q u, A.value p) = t
    rw [sum_insert hi,hr]
    exact sub_add_cancel _ _
  · exact (A.pool.count_insert hi).trans (congrArg (bump (A.pool.color q)) hn)

end Letters

end Relative
