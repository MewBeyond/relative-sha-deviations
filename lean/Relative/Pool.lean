import Relative.Counts

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

/-- A finite alphabet of marked primes. Two different letters may name
the same prime. Such letters may not occur together. -/
structure Pool (P Q κ : Type*) where
  all : Finset P
  base : P → Q
  color : P → κ
  w : P → ℝ
  nn : ∀ p, 0 ≤ w p

namespace Pool
variable {P Q κ : Type*} (A : Pool P Q κ)

def sets : Finset (Finset P) := A.all.powerset.filter (fun s => Set.InjOn A.base ↑s)
def fresh (s : Finset P) (p : P) : Prop := A.base p ∉ A.base '' (s : Set P)
def avail (s : Finset P) : Finset P := A.all.filter (A.fresh s)
def count (s : Finset P) : κ → ℕ := fun c => #{p ∈ s | A.color p = c}
def fibre (n : κ → ℕ) : Finset (Finset P) := A.sets.filter (fun s => A.count s = n)
def batch (c : κ) : Finset P := A.all.filter (fun p => A.color p = c)
def next (s : Finset P) (c : κ) : Finset P := (A.avail s).filter (fun p => A.color p = c)
def weight (s : Finset P) : ℝ := ∏ p ∈ s, A.w p
def rates (c : κ) : ℝ := ∑ p ∈ A.batch c, A.w p
def mass (n : κ → ℕ) : ℝ := ∑ s ∈ A.fibre n, A.weight s

theorem weight_nn (s : Finset P) : 0 ≤ A.weight s := prod_nonneg (fun p _ => A.nn p)
theorem rates_nn (c : κ) : 0 ≤ A.rates c := sum_nonneg (fun p _ => A.nn p)
theorem mass_nn (n) : 0 ≤ A.mass n := sum_nonneg (fun s _ => A.weight_nn s)

variable {A} {s : Finset P} {p : P} {c : κ} {n : κ → ℕ}

@[simp] theorem mem_sets : s ∈ A.sets ↔ s ⊆ A.all ∧ Set.InjOn A.base ↑s := by
  simp only [sets,mem_filter,mem_powerset]

@[simp] theorem mem_avail : p ∈ A.avail s ↔ p ∈ A.all ∧ A.fresh s p := mem_filter

@[simp] theorem mem_fibre : s ∈ A.fibre n ↔ s ∈ A.sets ∧ A.count s = n := mem_filter

@[simp] theorem mem_batch : p ∈ A.batch c ↔ p ∈ A.all ∧ A.color p = c := mem_filter

@[simp] theorem mem_next : p ∈ A.next s c ↔ p ∈ A.avail s ∧ A.color p = c := mem_filter

theorem fresh.notMem (h : A.fresh s p) : p ∉ s :=
  fun hp => h ⟨p,hp,rfl⟩

theorem not_mem_of_avail (h : p ∈ A.avail s) : p ∉ s := (mem_avail.mp h).2.notMem

theorem next_sub (A : Pool P Q κ) (s : Finset P) (c : κ) : A.next s c ⊆ A.batch c := by
  intro p hp
  obtain ⟨hp,hc⟩ := mem_next.mp hp
  exact mem_batch.mpr ⟨(mem_avail.mp hp).1,hc⟩

theorem insert_sets (hs : s ∈ A.sets) (hp : p ∈ A.avail s) : insert p s ∈ A.sets := by
  obtain ⟨hs,hi⟩ := mem_sets.mp hs
  obtain ⟨hp,hf⟩ := mem_avail.mp hp
  refine mem_sets.mpr ⟨insert_subset hp hs,?_⟩
  rw [coe_insert,Set.injOn_insert (show p ∉ (s : Set P) from hf.notMem)]
  exact ⟨hi,hf⟩

theorem erase_sets (hs : s ∈ A.sets) (hp : p ∈ s) :
    s.erase p ∈ A.sets ∧ p ∈ A.avail (s.erase p) := by
  obtain ⟨hs,hi⟩ := mem_sets.mp hs
  refine ⟨mem_sets.mpr ⟨(erase_subset _ _).trans hs,hi.mono (erase_subset p s)⟩,
    mem_avail.mpr ⟨hs hp,?_⟩⟩
  rintro ⟨x,hx,he⟩
  exact (mem_erase.mp hx).1 (hi (mem_erase.mp hx).2 hp he)

theorem count_insert (A : Pool P Q κ) (hp : p ∉ s) :
    A.count (insert p s) = bump (A.color p) (A.count s) := by
  funext i
  unfold count bump
  rw [filter_insert]
  by_cases he : i = A.color p
  · subst i
    rw [if_pos rfl,if_pos rfl,card_insert_of_notMem]
    exact fun hm => hp (mem_filter.mp hm).1
  · simp [he, Ne.symm he]

theorem erase_fibre (hs : s ∈ A.fibre (bump c n)) (hp : p ∈ s) (hc : A.color p = c) :
    s.erase p ∈ A.fibre n ∧ p ∈ A.next (s.erase p) c := by
  obtain ⟨hs,he⟩ := mem_fibre.mp hs
  obtain ⟨ht,ha⟩ := erase_sets hs hp
  refine ⟨mem_fibre.mpr ⟨ht,bump_inj c ?_⟩,mem_next.mpr ⟨ha,hc⟩⟩
  have hi := A.count_insert (notMem_erase p s)
  rw [insert_erase hp,hc,he] at hi
  exact hi.symm

theorem insert_fibre (hs : s ∈ A.fibre n) (hp : p ∈ A.next s c) :
    insert p s ∈ A.fibre (bump c n) := by
  obtain ⟨hs,he⟩ := mem_fibre.mp hs
  obtain ⟨hp,hc⟩ := mem_next.mp hp
  refine mem_fibre.mpr ⟨insert_sets hs hp,?_⟩
  rw [A.count_insert (not_mem_of_avail hp),he,hc]

end Pool

end Relative
