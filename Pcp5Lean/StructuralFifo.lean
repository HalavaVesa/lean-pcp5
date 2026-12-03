import Pcp5Lean.Section2StructuralNumbered
import Pcp5Lean.Stage3Boundary
import Pcp5Lean.CapacityInvariant
import Pcp5Lean.Stage32Loop

/-! FIFO boundary for the structural compiler and the literal five-table CTS.
The physical cut is significant: no queue rotation is performed implicitly. -/
namespace Pcp5Lean.Simulation.StructuralFifo
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3 Pcp5Lean.Simulation.Stage32
open Section2StructuralNumbered Section2Halting

abbrev N (m k : ℕ) := count m k + 2

/-- A boundary object is either a tape bit or a live short counter. -/
inductive Object where
  | cell (b : Bool)
  | counter
  deriving DecidableEq

def word (n : ℕ) : Object → List Bool
  | .cell b => symbol n b
  | .counter => mu n

def words (n : ℕ) (xs : List Object) : List Bool := xs.flatMap (word n)
def bits (xs : List Object) : List Bool := xs.filterMap fun x => match x with
  | .cell b => some b
  | .counter => none

def counterCount (xs : List Object) : ℕ := (xs.filter (· == .counter)).length

/-- Program-independent version, so it applies to the actual compiled rule. -/
def Represents {m k : ℕ} (rules : Rules) (q : Number m k) (tape : List Bool)
    (capacity : ℕ) (c : CyclicConfig (Stage32.program (N m k) rules)) : Prop :=
  ∃ before after : List Object,
    c.pc = Stage1.marker (N m k) false ∧
    c.queue = words (N m k) before ++ state1 (N m k) (number q) false ++ words (N m k) after ∧
    tape = bits after ++ bits before ∧
    counterCount (before ++ after) = capacity ∧
    tape ≠ [] ∧ 0 < capacity ∧ tape.length ≤ capacity ∧ capacity < 2 * tape.length

@[simp] theorem words_cells (n : ℕ) (xs : List Bool) :
    words n (xs.map Object.cell) = symbols n xs := by
  simp [words, word, symbols, List.flatMap_map]

@[simp] theorem bits_cells (xs : List Bool) : bits (xs.map Object.cell) = xs := by
  induction xs <;> simp_all [bits]

@[simp] theorem bits_counters (n : ℕ) : bits (List.replicate n Object.counter) = [] := by
  induction n <;> simp_all [bits, List.replicate_succ]

@[simp] theorem words_counters (n c : ℕ) :
    words n (List.replicate c Object.counter) = counters n c := by
  simp [words, word, counters, List.flatMap_replicate]

@[simp] theorem count_cells_counters (xs : List Bool) (c : ℕ) :
    counterCount (xs.map Object.cell ++ List.replicate c Object.counter) = c := by
  induction xs <;> simp_all [counterCount, List.filter_append]

/-- Genuine initialization is a FIFO boundary, for every symbolic state index. -/
theorem initialization {m k : ℕ} (rules : Rules) (q : Number m k) (head : Bool)
    (tail : List Bool) :
    Represents rules q (head :: tail) (initialCapacity (head :: tail))
      ⟨Stage1.marker (N m k) false,
        state1 (N m k) (number q) false ++ symbols (N m k) (head :: tail) ++
          counters (N m k) (initialCapacity (head :: tail))⟩ := by
  have h := initialCapacity_spec (head :: tail)
  have inv := initial_capacity_loop_invariant (head :: tail) (by simp)
  have strict : initialCapacity (head :: tail) < 2 * (head :: tail).length := by
    simpa [CapacityLoopInvariant, initialData, initialKeys_count, liveCount] using inv.2.2.1
  refine ⟨[], (head :: tail).map Object.cell ++
    List.replicate (initialCapacity (head :: tail)) Object.counter, ?_⟩
  have wb : words (N m k) ((head :: tail).map Object.cell ++
      List.replicate (initialCapacity (head :: tail)) Object.counter) =
      symbols (N m k) (head :: tail) ++ counters (N m k) (initialCapacity (head :: tail)) := by
    simp [words, List.flatMap_append, ← words_cells, ← words_counters]
  have bb : bits ((head :: tail).map Object.cell ++
      List.replicate (initialCapacity (head :: tail)) Object.counter) = head :: tail := by
    simpa [bits, List.filterMap_append] using bits_cells (head :: tail)
  refine ⟨rfl, ?_, ?_, ?_, by simp, h.2.1, h.1, strict⟩
  · simpa [words, List.append_assoc] using congrArg (fun x => state1 (N m k) (number q) false ++ x) wb.symm
  · simpa [bits] using bb.symm
  · simpa using count_cells_counters (head :: tail) (initialCapacity (head :: tail))

/-- Structural rows are compiled directly, without enumerating the state space. -/
def encodeWrite (xs : List Bool) : Write :=
  match xs with
  | [a] => .one a
  | [a,b] => .two a b
  | _ => .one false

def rulesOf {m k : ℕ} (H : HaltingMachine m k) : Rules := fun i b =>
  if h : 1 ≤ i ∧ i ≤ N m k then
    let q : Number m k := ⟨i - 1, by dsimp [N] at h; omega⟩
    ⟨encodeWrite (row H q b).2, number (row H q b).1⟩
  else ⟨.one false, 1⟩

theorem compiled_row {m k : ℕ} (H : HaltingMachine m k) (q : Number m k) (b : Bool) :
    (rulesOf H (number q) b).target = number (row H q b).1 ∧
    (rulesOf H (number q) b).write = encodeWrite (row H q b).2 := by
  have h := numbering q
  have he : (⟨number q - 1, by have := q.isLt; simp [number]⟩ : Number m k) = q := by
    apply Fin.ext
    simp [number]
  simp [rulesOf, N, h, he]

/-- Every compiled row's write word is exactly its output list, not a fallback. -/
theorem encoded_write {m k : ℕ} (H : HaltingMachine m k) (q : Number m k) (b : Bool) :
    writeWord (N m k) (rulesOf H (number q) b).write = symbols (N m k) (row H q b).2 := by
  rw [(compiled_row H q b).2]
  have h := row_lawful H q b
  cases hw : (row H q b).2 with
  | nil => simp [hw] at h
  | cons a xs =>
    cases xs with
    | nil => simp [encodeWrite, writeWord, symbols]
    | cons c xs =>
      cases xs with
      | nil => simp [encodeWrite, writeWord, symbols]
      | cons d xs => simp [hw] at h

def loopConfig32 (n i : ℕ) (rules : Rules) (d : LoopData) : CyclicConfig (Stage32.program n rules) :=
  ⟨Stage1.marker n d.phase, state1 n i d.flag ++ tapes n d.keys ++ mixedWords n d.counters⟩

/-- Re-entry traces are transported all the way to the combined five-table program. -/
theorem reentries32 (n i : ℕ) (rules : Rules) (d e : LoopData) (t : ℕ)
    (hi : 1 ≤ i ∧ i ≤ n) (hn : i ≠ n)
    (hk : ∀ k ∈ d.keys, 1 ≤ k ∧ k ≤ 4) (hr : Reentries n d t e) :
    SafeRun (Stage32.program n rules) (Stage32.halt n rules) t
      (loopConfig32 n i rules d) (loopConfig32 n i rules e) := by
  induction hr with
  | refl => exact SafeRun.zero _
  | @step d e t he hr ih =>
    have h1 := Stage32.extended_mixed_even_iteration n i rules d.flag d.phase d.keys d.counters hi hn hk he
    have h2 := ih (markedKeys_valid d.keys false hk)
    exact safe_append _ _ (by simpa [loopConfig32, advance] using h1) h2

/-- The complete initialized Stage 1/2 run reaches an isolated read and retains
exactly the least-capacity counter block in the literal five-table program. -/
theorem initial_isolated32 (n i : ℕ) (rules : Rules) (head : Bool) (tail : List Bool)
    (hi : 1 ≤ i ∧ i ≤ n) (hn : i ≠ n) :
    ∃ t e rest, Reentries n (initialData (head :: tail) (initialCapacity (head :: tail))) t e ∧
      liveCount e.counters = 1 ∧ e.keys = (if head then 2 else 1) :: rest ∧
      (∀ k ∈ rest, 3 ≤ k ∧ k ≤ 4) ∧ rest.map keySymbol = tail ∧
      mixedKeys e.counters e.phase = List.replicate (initialCapacity (head :: tail)) 5 ∧
      SafeRun (Stage32.program n rules) (Stage32.halt n rules) (t + passTime n e.keys e.counters e.phase)
        ⟨Stage1.marker n false, state1 n i false ++ tapes n (initialKeys (head :: tail)) ++
          counters n (initialCapacity (head :: tail))⟩
        ⟨Stage1.marker10 n true, state3 n i (reentryFlag e.flag e.phase) ++
          testObjects n (e.keys ++ mixedKeys e.counters e.phase) true⟩ := by
  obtain ⟨t, e, hr, one, _⟩ := actual_initial_stage3 n i (head :: tail) hi hn
  obtain ⟨rest, he, valid, order⟩ := initial_head_isolated n head tail t e hr one
  have no := initial_least_capacity_no_muprime n (head :: tail) (by simp) t e hr one
  have hk := (initial_admissible (head :: tail) (initialCapacity (head :: tail))).1
  have hv := reentries_valid n _ _ _ hk hr
  have hv6 : ∀ k ∈ e.keys, 1 ≤ k ∧ k ≤ 6 := by
    intro k h; have := hv k h; omega
  have h1 := reentries32 n i rules _ _ _ hi hn hk hr
  have h2 := Stage32.extended_mixed_odd_stage3 n i rules e.flag e.phase e.keys e.counters hi hn hv6 (by rw [one]; decide)
  refine ⟨t, e, rest, hr, one, he, valid, order, no.2.1, ?_⟩
  simpa [loopConfig32, initialData, mixedWords, counters, List.flatMap_replicate] using safe_append _ _ h1 h2

/-- One-cell replacement preserves the FIFO representation at the physical
cut immediately after the written symbol, without rotating the queue. -/
theorem one_write_boundary {m k : ℕ} (rules : Rules) (q : Number m k)
    (head a : Bool) (tail : List Bool) :
    Represents rules q (tail ++ [a]) (initialCapacity (head :: tail))
      ⟨Stage1.marker (N m k) false,
        symbol (N m k) a ++ state1 (N m k) (number q) false ++ symbols (N m k) tail ++
          counters (N m k) (initialCapacity (head :: tail))⟩ := by
  have spec := initialCapacity_spec (head :: tail)
  have inv := initial_capacity_loop_invariant (head :: tail) (by simp)
  have strict : initialCapacity (head :: tail) < 2 * (head :: tail).length := by
    simpa [CapacityLoopInvariant, initialData, initialKeys_count, liveCount] using inv.2.2.1
  refine ⟨[.cell a], tail.map Object.cell ++
    List.replicate (initialCapacity (head :: tail)) Object.counter, ?_⟩
  have wb : words (N m k) (tail.map Object.cell ++
      List.replicate (initialCapacity (head :: tail)) Object.counter) =
      symbols (N m k) tail ++ counters (N m k) (initialCapacity (head :: tail)) := by
    simp [words, List.flatMap_append, ← words_cells, ← words_counters]
  have bb : bits (tail.map Object.cell ++
      List.replicate (initialCapacity (head :: tail)) Object.counter) = tail := by
    simp [bits, List.filterMap_append]
  refine ⟨rfl, ?_, ?_, ?_, by simp, spec.2.1, ?_, ?_⟩
  · simpa [words, word, List.append_assoc] using congrArg
      (fun x => symbol (N m k) a ++ state1 (N m k) (number q) false ++ x) wb.symm
  · simpa [bits] using bb.symm
  · simpa [counterCount] using count_cells_counters tail (initialCapacity (head :: tail))
  · simpa using spec.1
  · simpa using strict

/-- For any physical cut, inserting a single written cell immediately before
    the state implements FIFO rotation and leaves every counter in place. This
    is an algebraic boundary lemma; it does not assume that a table run reaches
    the displayed queue. -/
theorem rotated_one_boundary {m k : ℕ} (rules : Rules) (q : Number m k)
    (before after : List Object) (a : Bool) (capacity : ℕ)
    (pos : 0 < capacity) (counted : counterCount (before ++ after) = capacity)
    (lo : (bits after ++ bits before).length + 1 ≤ capacity)
    (hi : capacity < 2 * ((bits after ++ bits before).length + 1)) :
    Represents rules q (bits after ++ bits before ++ [a]) capacity
      ⟨Stage1.marker (N m k) false,
        words (N m k) before ++ symbol (N m k) a ++ state1 (N m k) (number q) false ++
          words (N m k) after⟩ := by
  refine ⟨before ++ [.cell a], after, rfl, ?_, ?_, ?_, ?_, pos, ?_, ?_⟩
  · simp [words, word, List.flatMap_append, List.append_assoc]
  · simp [bits, List.filterMap_append, List.append_assoc]
  · simpa [counterCount, List.filter_append, List.append_assoc] using counted
  · simp
  · simp only [List.length_append, List.length_cons, List.length_nil] at lo ⊢; omega
  · simp only [List.length_append, List.length_cons, List.length_nil] at hi ⊢; omega

/-- Actual five-table execution of a one-symbol first row of the structural
compiler, followed by the exact FIFO boundary of `next`. -/
theorem initial_one_write32 {m k : ℕ} (H : HaltingMachine m k) (q : Number m k)
    (head a : Bool) (tail : List Bool) (hn : q ≠ final)
    (hw : (row H q head).2 = [a]) :
    ∃ t, SafeRun (Stage32.program (N m k) (rulesOf H))
      (Stage32.halt (N m k) (rulesOf H)) t
      ⟨Stage1.marker (N m k) false, state1 (N m k) (number q) false ++
        symbols (N m k) (head :: tail) ++ counters (N m k) (initialCapacity (head :: tail))⟩
      ⟨Stage1.marker (N m k) false, symbol (N m k) a ++
        state1 (N m k) (number (row H q head).1) false ++ symbols (N m k) tail ++
        counters (N m k) (initialCapacity (head :: tail))⟩ ∧
      next H (q, head :: tail) = some ((row H q head).1, tail ++ [a]) ∧
      Represents (rulesOf H) (row H q head).1 (tail ++ [a]) (initialCapacity (head :: tail))
        ⟨Stage1.marker (N m k) false, symbol (N m k) a ++
          state1 (N m k) (number (row H q head).1) false ++ symbols (N m k) tail ++
          counters (N m k) (initialCapacity (head :: tail))⟩ := by
  let n := N m k
  let r := rulesOf H
  have hi : 1 ≤ number q ∧ number q ≤ n := numbering q
  have hne : number q ≠ n := by
    intro he
    apply hn
    apply number_injective
    simpa [n, N] using he
  obtain ⟨t,e,rest,hr,one,keys,valid,order,countersKey,run⟩ :=
    initial_isolated32 n (number q) r head tail hi hne
  have hc : ∀ x ∈ List.replicate (initialCapacity (head :: tail)) 5, 5 ≤ x ∧ x ≤ 6 := by
    intro x hx; simp only [List.mem_replicate] at hx; omega
  have write : (r (number q) head).write = .one a := by
    rw [(compiled_row H q head).2, hw]; rfl
  have out := table31_rotated_one n (number q) r (reentryFlag e.flag e.phase) head a
    [] rest (List.replicate (initialCapacity (head :: tail)) 5) hi (by simp) valid hc write
  have restored : restoredObjects n (List.replicate (initialCapacity (head :: tail)) 5) =
      counters n (initialCapacity (head :: tail)) := by
    simp [restoredObjects, restoredObject, counters, List.flatMap_replicate]
  have output := safe_append _ _ run (by simpa [keys, countersKey] using out)
  have tapeEq : tapes n (initialKeys (head :: tail)) = symbols n (head :: tail) := by
    simp only [tapes, initialKeys, symbols, List.flatMap_map]
    rfl
  refine ⟨t + passTime n e.keys e.counters e.phase +
    (stateLen n (number q) (reentryFlag e.flag e.phase) +
      (rest.length + initialCapacity (head :: tail) + 1) * p n +
        padding n (number q) (reentryFlag e.flag e.phase)), ?_, ?_, ?_⟩
  · simpa [tapeEq, order, restored, (compiled_row H q head).1, n, r,
      symbols, List.append_assoc] using output
  · simp [Section2StructuralNumbered.next, hn, hw]
  · exact one_write_boundary (rulesOf H) (row H q head).1 head a tail

/-- A rotated isolated Stage 3 one-write is an actual safe FIFO run for a
symbolic structural row. The read position may occur anywhere in the ordered
marked tape. Its counter test objects are required to be exactly key 5, so the
literal table restores every short counter. This starts at the isolated Stage 3
configuration, not at an arbitrary `Represents` boundary. -/
theorem isolated_rotated_one_write32 {m k : ℕ} (H : HaltingMachine m k)
    (q : Number m k) (head a flag : Bool) (before after : List ℕ) (capacity : ℕ)
    (hn : q ≠ final) (hw : (row H q head).2 = [a])
    (hb : ∀ x ∈ before, 3 ≤ x ∧ x ≤ 4)
    (ha : ∀ x ∈ after, 3 ≤ x ∧ x ≤ 4)
    (pos : 0 < capacity)
    (lo : (head :: (after.map keySymbol ++ before.map keySymbol)).length ≤ capacity)
    (hi : capacity < 2 * (head :: (after.map keySymbol ++ before.map keySymbol)).length) :
    SafeRun (Stage32.program (N m k) (rulesOf H))
      (Stage32.halt (N m k) (rulesOf H))
      (stateLen (N m k) (number q) flag + (before ++ (if head then 2 else 1) ::
        (after ++ List.replicate capacity 5)).length * p (N m k) +
          padding (N m k) (number q) flag)
      ⟨Stage1.marker10 (N m k) true, state3 (N m k) (number q) flag ++
        testObjects (N m k) (before ++ (if head then 2 else 1) ::
          (after ++ List.replicate capacity 5)) true⟩
      ⟨Stage1.marker (N m k) false, symbols (N m k) (before.map keySymbol) ++
        symbol (N m k) a ++ state1 (N m k) (number (row H q head).1) false ++
        symbols (N m k) (after.map keySymbol) ++ counters (N m k) capacity⟩ ∧
    next H (q, head :: (after.map keySymbol ++ before.map keySymbol)) =
      some ((row H q head).1, after.map keySymbol ++ before.map keySymbol ++ [a]) ∧
    Represents (rulesOf H) (row H q head).1
      (after.map keySymbol ++ before.map keySymbol ++ [a]) capacity
      ⟨Stage1.marker (N m k) false, symbols (N m k) (before.map keySymbol) ++
        symbol (N m k) a ++ state1 (N m k) (number (row H q head).1) false ++
        symbols (N m k) (after.map keySymbol) ++ counters (N m k) capacity⟩ := by
  have hc : ∀ x ∈ List.replicate capacity 5, 5 ≤ x ∧ x ≤ 6 := by
    intro x hx; simp only [List.mem_replicate] at hx; omega
  have wr : (rulesOf H (number q) head).write = .one a := by
    rw [(compiled_row H q head).2, hw]; rfl
  have run := table31_rotated_one (N m k) (number q) (rulesOf H) flag head a
    before after (List.replicate capacity 5) (numbering q) hb ha hc wr
  have restored : restoredObjects (N m k) (List.replicate capacity 5) =
      counters (N m k) capacity := by
    simp [restoredObjects, restoredObject, counters, List.flatMap_replicate]
  refine ⟨?_, ?_, ?_⟩
  · simpa [restored, (compiled_row H q head).1, List.append_assoc] using run
  · simp [Section2StructuralNumbered.next, hn, hw]
  · let bs := (before.map keySymbol).map Object.cell
    let as := (after.map keySymbol).map Object.cell ++ List.replicate capacity Object.counter
    have count : counterCount (bs ++ as) = capacity := by
      simpa [bs, as, List.map_append, List.append_assoc] using
        count_cells_counters (before.map keySymbol ++ after.map keySymbol) capacity
    have ba : bits as = after.map keySymbol := by
      simp [as, bits, List.filterMap_append]
    have bb : bits bs = before.map keySymbol := by
      exact bits_cells (before.map keySymbol)
    have low : (bits as ++ bits bs).length + 1 ≤ capacity := by
      simpa [ba, bb] using lo
    have high : capacity < 2 * ((bits as ++ bits bs).length + 1) := by
      simpa [ba, bb] using hi
    have rep := rotated_one_boundary (rulesOf H) (row H q head).1 bs as a capacity
      pos count low high
    rw [ba, bb] at rep
    have wbs : words (N m k) bs = symbols (N m k) (before.map keySymbol) :=
      words_cells _ _
    have was : words (N m k) as = symbols (N m k) (after.map keySymbol) ++
        counters (N m k) capacity := by
      change words (N m k) ((after.map keySymbol).map Object.cell ++
        List.replicate capacity Object.counter) = _
      rw [show words (N m k) ((after.map keySymbol).map Object.cell ++
        List.replicate capacity Object.counter) =
        words (N m k) ((after.map keySymbol).map Object.cell) ++
          words (N m k) (List.replicate capacity Object.counter) by
            simp [words, List.flatMap_append], words_cells, words_counters]
    rw [wbs, was] at rep
    simpa [List.append_assoc] using rep

end Pcp5Lean.Simulation.StructuralFifo
