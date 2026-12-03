import Pcp5Lean.Stage3

/-! Isolation of the initial clockwise head by the checked Stage 1/2 loop. -/
namespace Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1

/-- Erase the mark but retain the tape symbol. -/
def keySymbol (k : ℕ) : Bool := k = 2 || k = 4

theorem markedKeys_symbols (ks : List ℕ) (phase : Bool)
    (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 4) :
    (markedKeys ks phase).map keySymbol = ks.map keySymbol := by
  induction ks generalizing phase with
  | nil => rfl
  | cons k ks ih =>
    have hb := hk k (by simp)
    have ht : ∀ x ∈ ks, 1 ≤ x ∧ x ≤ 4 := by
      intro x hx; exact hk x (by simp [hx])
    rcases hb with ⟨h1,h2⟩
    interval_cases k <;> cases phase <;> simp [markedKeys, next, keySymbol, ih _ ht]

theorem markedKeys_count (ks : List ℕ) :
    unmarkedCount (markedKeys ks false) = (unmarkedCount ks + 1) / 2 ∧
    unmarkedCount (markedKeys ks true) = unmarkedCount ks / 2 := by
  induction ks with
  | nil => simp [markedKeys, unmarkedCount]
  | cons k ks ih =>
    by_cases h1 : k = 1
    · subst k; simp [markedKeys, next, unmarkedCount, ih]; omega
    · by_cases h2 : k = 2
      · subst k; simp [markedKeys, next, unmarkedCount, ih]; omega
      · simp [markedKeys, next, unmarkedCount, h1, h2, ih]

theorem reentries_symbols (N : ℕ) (d e : LoopData) (t : ℕ)
    (hk : ∀ k ∈ d.keys, 1 ≤ k ∧ k ≤ 4) (hr : Reentries N d t e) :
    e.keys.map keySymbol = d.keys.map keySymbol := by
  induction hr with
  | refl => rfl
  | @step d e t he hr ih =>
    have hk' := markedKeys_valid d.keys false hk
    rw [ih hk']
    exact markedKeys_symbols d.keys false hk

theorem reentries_count_bound (N : ℕ) (d e : LoopData) (t : ℕ)
    (hb : unmarkedCount d.keys ≤ liveCount d.counters)
    (hr : Reentries N d t e) : unmarkedCount e.keys ≤ liveCount e.counters := by
  induction hr with
  | refl => exact hb
  | @step d e t he hr ih =>
    apply ih
    change unmarkedCount (markedKeys d.keys false) ≤ liveCount (nextCounters d.counters d.phase)
    rw [(markedKeys_count d.keys).1, nextCounters_even_count d.counters d.phase he]
    omega

theorem markedKeys_head (k : ℕ) (ks : List ℕ) (hk : k = 1 ∨ k = 2) :
    markedKeys (k :: ks) false = k :: markedKeys ks true := by
  rcases hk with rfl | rfl <;> simp [markedKeys, next]

theorem reentries_head (N : ℕ) (d e : LoopData) (t k : ℕ) (ks : List ℕ)
    (hd : d.keys = k :: ks) (hk : k = 1 ∨ k = 2) (hr : Reentries N d t e) :
    ∃ tail, e.keys = k :: tail := by
  induction hr generalizing ks with
  | refl => exact ⟨ks, hd⟩
  | @step d e t he hr ih =>
    apply ih (markedKeys ks true)
    change markedKeys d.keys false = _
    rw [hd, markedKeys_head k ks hk]

theorem unmarked_tail (ks : List ℕ) (h : unmarkedCount ks = 0)
    (valid : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 4) :
    ∀ k ∈ ks, 3 ≤ k ∧ k ≤ 4 := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have hb := valid k (by simp)
    have ht : ∀ x ∈ ks, 1 ≤ x ∧ x ≤ 4 := by
      intro x hx; exact valid x (by simp [hx])
    have hn : k ≠ 1 ∧ k ≠ 2 := by
      by_contra bad
      have hh : k = 1 ∨ k = 2 := by omega
      simp [unmarkedCount, hh] at h
    have hc : unmarkedCount ks = 0 := by simpa [unmarkedCount, hn.1, hn.2] using h
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · exact ih hc ht x hx

theorem initialKeys_count (input : List Bool) :
    unmarkedCount (initialKeys input) = input.length := by
  induction input with
  | nil => rfl
  | cons b xs ih =>
    change unmarkedCount ((if b then 2 else 1) :: initialKeys xs) = xs.length + 1
    cases b <;> simp [unmarkedCount, ih, Nat.add_comm]

theorem initialKeys_symbols (input : List Bool) :
    (initialKeys input).map keySymbol = input := by
  induction input with
  | nil => rfl
  | cons b xs ih =>
    change keySymbol (if b then 2 else 1) :: (initialKeys xs).map keySymbol = b :: xs
    cases b <;> simp [keySymbol, ih]

/-- At the odd exit the original scanned symbol is the first and only
unmarked tape object; all other tape keys are marked and retain tape order. -/
theorem initial_head_isolated (N : ℕ) (head : Bool) (tail : List Bool)
    (t : ℕ) (e : LoopData)
    (hr : Reentries N (initialData (head :: tail) (initialCapacity (head :: tail))) t e)
    (one : liveCount e.counters = 1) :
    ∃ rest, e.keys = (if head then 2 else 1) :: rest ∧
      (∀ k ∈ rest, 3 ≤ k ∧ k ≤ 4) ∧
      rest.map keySymbol = tail := by
  let d := initialData (head :: tail) (initialCapacity (head :: tail))
  let k := if head then 2 else 1
  have hk : k = 1 ∨ k = 2 := by cases head <;> simp [k]
  have hd : d.keys = k :: initialKeys tail := by simp [d, k, initialData, initialKeys]
  obtain ⟨rest, he⟩ := reentries_head N d e t k (initialKeys tail) hd hk hr
  have valid := reentries_valid N d e t (initial_admissible (head :: tail) _).1 hr
  have hcount : unmarkedCount d.keys ≤ liveCount d.counters := by
    change unmarkedCount (initialKeys (head :: tail)) ≤
      liveCount (initialData (head :: tail) (initialCapacity (head :: tail))).counters
    rw [initialKeys_count, (initial_admissible (head :: tail) _).2]
    exact (initialCapacity_spec (head :: tail)).1
  have bound := reentries_count_bound N d e t hcount hr
  rw [one, he] at bound
  have hc : unmarkedCount rest = 0 := by
    simp [unmarkedCount, hk] at bound
    omega
  have hv : ∀ x ∈ rest, 1 ≤ x ∧ x ≤ 4 := by
    intro x hx; apply valid x; rw [he]; simp [hx]
  have sym := reentries_symbols N d e t (initial_admissible (head :: tail) _).1 hr
  rw [he, hd] at sym
  have initialSym := initialKeys_symbols tail
  refine ⟨rest, he, unmarked_tail rest hc hv, ?_⟩
  simpa [initialSym] using congrArg List.tail sym

#print axioms initial_head_isolated
end Pcp5Lean.Simulation.Stage2
