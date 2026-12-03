import Pcp5Lean.Section2Structural

set_option maxRecDepth 16384
/-! Efficient structural positive numbering and unique-final-state packaging for the
Section 2 binary controller. This file proves no cyclic-tag simulation claim. -/
namespace Section2StructuralNumbered
open Section2GlobalHalting Section2Halting Section2Initialization Section2LeftHandoff

open Section2StatefulWrites Section2Controller Section2TerminalReachability

abbrev Control (m k : ℕ) := Unified m (k + 2)
/-- There are `count + 2` states: q1, one slot per controller state, qN. -/
def count (m k : ℕ) := (inferInstance : Section2Structural.Code (Control m k)).size
def index {m k : ℕ} : Control m k ≃ Fin (count m k) := (inferInstance : Section2Structural.Code (Control m k)).equiv
/-- The printed number is the underlying `Fin` value plus one. -/
abbrev Number (m k : ℕ) := Fin (count m k + 2)
def entry {m k : ℕ} : Number m k := 0
def final {m k : ℕ} : Number m k := Fin.last (count m k + 1)
def middle {m k : ℕ} (s : Control m k) : Number m k := (index s).castSucc.succ

def number {m k : ℕ} (q : Number m k) : ℕ := q.val + 1

theorem numbering {m k : ℕ} (q : Number m k) :
    1 ≤ number q ∧ number q ≤ count m k + 2 := by
  have h := q.isLt
  simp only [number]
  omega

theorem number_injective {m k : ℕ} : Function.Injective (@number m k) := by
  intro x y h
  apply Fin.ext
  simp only [number] at h
  omega

theorem number_surjective {m k : ℕ} (i : ℕ) (hi : 1 ≤ i ∧ i ≤ count m k + 2) :
    ∃ q : Number m k, number q = i := by
  have h : i - 1 < count m k + 2 := by omega
  refine ⟨⟨i - 1, h⟩, ?_⟩
  simp only [number]
  omega

@[simp] theorem number_entry {m k : ℕ} : number (entry : Number m k) = 1 := rfl
@[simp] theorem number_final {m k : ℕ} : number (final : Number m k) = count m k + 2 := by
  simp [number, final]

def encodeState {m k : ℕ} (H : HaltingMachine m k) (s : Control m k) : Number m k :=
  if binaryTerminal H s then final else middle s

def encodeConfig {m k : ℕ} (H : HaltingMachine m k) (c : Control m k × List Bool) :
    Number m k × List Bool := (encodeState H c.1, c.2)

/-- Every row in a nonfinal state is total and writes one or two bits. -/
def rowSpec {m k : ℕ} (H : HaltingMachine m k) (q : Number m k) (b : Bool) : Number m k × List Bool :=
  let transition := fun s =>
    if binaryTerminal H s then (final, [b])
    else let p := unifiedTable (liftRule H.machine.rule) H.machine.blank s b
         (encodeState H p.1, p.2)
  Fin.cases (transition (.handoff (.ready H.machine.start)))
    (Fin.lastCases (final, [b]) (fun i => transition (index.symm i))) q

/-- Constant-time branch selection, avoiding `Fin.lastCases` recursion over N. -/
def row {m k : ℕ} (H : HaltingMachine m k) (q : Number m k) (b : Bool) : Number m k × List Bool :=
  let transition := fun s =>
    if binaryTerminal H s then (final, [b])
    else let p := unifiedTable (liftRule H.machine.rule) H.machine.blank s b
         (encodeState H p.1, p.2)
  if h0 : q.val = 0 then transition (.handoff (.ready H.machine.start))
  else if hf : q.val = count m k + 1 then (final, [b])
  else transition (index.symm ⟨q.val - 1, by have := q.isLt; omega⟩)

theorem row_eq_spec {m k : ℕ} (H : HaltingMachine m k) (q : Number m k) (b : Bool) :
    row H q b = rowSpec H q b := by
  refine Fin.cases ?_ (fun i => ?_) q
  · simp [row, rowSpec]
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · have he : (Fin.last (count m k)).succ = (Fin.last (count m k + 1)) := by
        apply Fin.ext; simp
      have hv : (Fin.last (count m k)).succ.val = count m k + 1 := by simp
      have hz : count m k + 1 ≠ 0 := by omega
      simp only [row, hv, hz, ↓reduceDIte]
      unfold rowSpec
      rw [Fin.cases_succ, Fin.lastCases_last]
    · have hn : i.val ≠ count m k := by have := i.isLt; omega
      simp [row, rowSpec, Fin.val_succ, Fin.val_castSucc, hn]


def start {m k : ℕ} (H : HaltingMachine m k) (input : List (Fin (k + 1))) : Number m k × List Bool :=
  (entry, (binaryStart H.machine input).2)

def next {m k : ℕ} (H : HaltingMachine m k) (c : Number m k × List Bool) : Option (Number m k × List Bool) :=
  if c.1 = final then none else
    match c.2 with
    | [] => none
    | b :: tail => let p := row H c.1 b; some (p.1, tail ++ p.2)

def run {m k : ℕ} (H : HaltingMachine m k) : ℕ → Number m k × List Bool → Option (Number m k × List Bool)
  | 0, c => some c
  | n + 1, c => (next H c).bind (run H n)

@[simp] theorem middle_ne_final {m k : ℕ} (s : Control m k) : middle s ≠ (final : Number m k) := by
  intro h
  have := congrArg Fin.val h
  simp [middle, final] at this
  have := (index s).isLt
  omega

@[simp] theorem entry_ne_final {m k : ℕ} : (entry : Number m k) ≠ final := by
  intro h
  have := congrArg Fin.val h
  simp [entry, final] at this

@[simp] theorem row_middle {m k : ℕ} (H : HaltingMachine m k) (s : Control m k) (b : Bool) :
    row H (middle s) b =
      if binaryTerminal H s then (final, [b])
      else let p := unifiedTable (liftRule H.machine.rule) H.machine.blank s b
           (encodeState H p.1, p.2) := by
  simp [row_eq_spec, rowSpec, middle]

@[simp] theorem row_entry {m k : ℕ} (H : HaltingMachine m k) (b : Bool) :
    row H entry b =
      if binaryTerminal H (.handoff (.ready H.machine.start)) then (final, [b])
      else let p := unifiedTable (liftRule H.machine.rule) H.machine.blank (.handoff (.ready H.machine.start)) b
           (encodeState H p.1, p.2) := by
  simp [row_eq_spec, rowSpec, entry]


theorem binary_next_nonempty {m k : ℕ} (H : HaltingMachine m k)
    (c d : Control m k × List Bool) (hc : c.2 ≠ []) (h : binaryNext H c = some d) : d.2 ≠ [] := by
  rcases c with ⟨s, _ | ⟨b, tail⟩⟩
  · contradiction
  · rw [binaryNext_cons] at h
    cases ht : binaryTable H s b with
    | none => simp [ht] at h
    | some p =>
      simp [ht] at h
      subst d
      have hl := binaryTable_lawful H s b p ht
      intro he
      have hp : p.2 = [] := (show tail = [] ∧ p.2 = [] by simpa using he).2
      simp [hp] at hl

theorem encoded_next {m k : ℕ} (H : HaltingMachine m k)
    (c : Control m k × List Bool) (hc : c.2 ≠ []) :
    next H (encodeConfig H c) = (binaryNext H c).map (encodeConfig H) := by
  rcases c with ⟨s, _ | ⟨b, tail⟩⟩
  · contradiction
  · cases ht : binaryTerminal H s with
    | true => simp [next, encodeConfig, encodeState, ht, binaryNext]
    | false =>
      simp [next, encodeConfig, encodeState, ht, binaryNext, unifiedStep, row_middle]

theorem encoded_run {m k : ℕ} (H : HaltingMachine m k) (n : ℕ)
    (c : Control m k × List Bool) (hc : c.2 ≠ []) :
    run H n (encodeConfig H c) = (binaryRun H n c).map (encodeConfig H) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [run, binaryRun, encoded_next H c hc]
    cases h : binaryNext H c with
    | none => simp
    | some d =>
      have hd := binary_next_nonempty H c d hc h
      simpa using ih d hd

theorem encoded_final_iff {m k : ℕ} (H : HaltingMachine m k)
    (c : Control m k × List Bool) : (encodeConfig H c).1 = final ↔ binaryTerminal H c.1 = true := by
  cases h : binaryTerminal H c.1 <;> simp [encodeConfig, encodeState, h]

theorem binary_next_none_iff {m k : ℕ} (H : HaltingMachine m k)
    (c : Control m k × List Bool) : binaryNext H c = none ↔ binaryTerminal H c.1 = true := by
  cases h : binaryTerminal H c.1 <;> simp [binaryNext, h]

theorem binary_run_nonempty {m k : ℕ} (H : HaltingMachine m k) (n : ℕ)
    (c d : Control m k × List Bool) (hc : c.2 ≠ []) (h : binaryRun H n c = some d) : d.2 ≠ [] := by
  induction n generalizing c with
  | zero =>
    simp only [binaryRun, Option.some.injEq] at h
    simpa [← h] using hc
  | succ n ih =>
    simp only [binaryRun] at h
    cases he : binaryNext H c with
    | none => simp [he] at h
    | some e =>
      simp only [he, Option.bind_some] at h
      exact ih e (binary_next_nonempty H c e hc he) h

theorem next_none_iff {m k : ℕ} (H : HaltingMachine m k) (c : Number m k × List Bool)
    (hc : c.2 ≠ []) : next H c = none ↔ c.1 = final := by
  rcases c with ⟨s, _ | ⟨b, tail⟩⟩
  · contradiction
  · simp [next]


theorem row_lawful {m k : ℕ} (H : HaltingMachine m k) (q : Number m k) (b : Bool) :
    (row H q b).2.length = 1 ∨ (row H q b).2.length = 2 := by
  let trans := fun s : Control m k =>
    if binaryTerminal H s then (final, [b])
    else let p := unifiedTable (liftRule H.machine.rule) H.machine.blank s b
         (encodeState H p.1, p.2)
  have ht : ∀ s, (trans s).2.length = 1 ∨ (trans s).2.length = 2 := by
    intro s
    cases hs : binaryTerminal H s with
    | true => simp [trans, hs]
    | false =>
      simpa [trans, hs] using compiled_rows_lawful H.machine s b
  refine Fin.cases ?_ (fun i => ?_) q
  · change (trans (.handoff (.ready H.machine.start))).2.length = 1 ∨ _
    exact ht _
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · change (row H (Fin.last (count m k)).succ b).2.length = 1 ∨ _
      rw [row_eq_spec]
      unfold rowSpec
      simp only [Fin.cases_succ, Fin.lastCases_last]
      simp
    · have hx := ht (index.symm i)
      simpa [row_eq_spec, rowSpec, trans] using hx

theorem start_nonempty {m k : ℕ} (H : HaltingMachine m k) (input : List (Fin (k + 1))) :
    (start H input).2 ≠ [] := seed_nonempty H.machine input

theorem entry_step_nonterminal {m k : ℕ} (H : HaltingMachine m k) (w : List Bool)
    (hw : w ≠ []) (h : binaryTerminal H (.handoff (.ready H.machine.start)) = false) :
    next H (entry, w) = (binaryNext H (.handoff (.ready H.machine.start), w)).map (encodeConfig H) := by
  cases w with
  | nil => contradiction
  | cons b tail => simp [next, row_entry, h, binaryNext, unifiedStep, encodeConfig]

theorem entry_step_terminal {m k : ℕ} (H : HaltingMachine m k) (b : Bool) (tail : List Bool)
    (h : binaryTerminal H (.handoff (.ready H.machine.start)) = true) :
    next H (entry, b :: tail) = some (final, tail ++ [b]) := by
  simp [next, row_entry, h]

theorem entry_run_nonterminal {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) (n : ℕ)
    (h : binaryTerminal H (binaryStart H.machine input).1 = false) :
    run H (n + 1) (start H input) =
      (binaryRun H (n + 1) (binaryStart H.machine input)).map (encodeConfig H) := by
  have hw := seed_nonempty H.machine input
  have hs : (binaryStart H.machine input).1 = .handoff (.ready H.machine.start) := rfl
  have he : next H (start H input) =
      (binaryNext H (binaryStart H.machine input)).map (encodeConfig H) := by
    rw [hs] at h
    have hp := entry_step_nonterminal H (binaryStart H.machine input).2 hw h
    simpa [start, ← hs, Prod.mk.eta] using hp
  simp only [run, binaryRun, he]
  cases hd : binaryNext H (binaryStart H.machine input) with
  | none => simp
  | some d =>
    have hh := binary_next_nonempty H _ _ hw hd
    simpa using encoded_run H n d hh


theorem adapter_halts_iff {m k : ℕ} (H : HaltingMachine m k) (input : List (Fin (k + 1))) :
    (∃ n d, binaryRun H n (binaryStart H.machine input) = some d ∧ binaryNext H d = none) ↔
    (∃ n d, run H n (start H input) = some d ∧ next H d = none) := by
  let c := binaryStart H.machine input
  have hc : c.2 ≠ [] := seed_nonempty H.machine input
  by_cases ht : binaryTerminal H c.1 = true
  · constructor
    · intro _
      have hs : c.1 = .handoff (.ready H.machine.start) := rfl
      have hst : binaryTerminal H (.handoff (.ready H.machine.start)) = true := by simpa [hs] using ht
      cases hw : c.2 with
      | nil => contradiction
      | cons b tail =>
        refine ⟨1, (final, tail ++ [b]), ?_, ?_⟩
        · change (next H (entry, c.2)).bind (run H 0) = _
          rw [hw, entry_step_terminal H b tail hst]
          rfl
        · simp [next]
    · intro _
      exact ⟨0, c, rfl, (binary_next_none_iff H c).2 ht⟩
  · have ht0 : binaryTerminal H c.1 = false := by cases h : binaryTerminal H c.1 <;> simp_all
    constructor
    · rintro ⟨n,d,hr,hn⟩
      cases n with
      | zero =>
        simp only [binaryRun, Option.some.injEq] at hr
        subst d
        exact (ht ((binary_next_none_iff H c).1 hn)).elim
      | succ n =>
        refine ⟨n+1, encodeConfig H d, ?_, ?_⟩
        · rw [entry_run_nonterminal H input n ht0, hr]; rfl
        · have hd := binary_run_nonempty H (n+1) c d hc hr
          apply (next_none_iff H _ hd).2
          exact (encoded_final_iff H d).2 ((binary_next_none_iff H d).1 hn)
    · rintro ⟨n,d,hr,hn⟩
      cases n with
      | zero =>
        simp only [run, Option.some.injEq] at hr
        subst d
        have he := (next_none_iff H (start H input) (start_nonempty H input)).1 hn
        exact (entry_ne_final he).elim
      | succ n =>
        rw [entry_run_nonterminal H input n ht0] at hr
        change (binaryRun H (n+1) c).map (encodeConfig H) = some d at hr
        cases he : binaryRun H (n+1) c with
        | none => simp [he] at hr
        | some e =>
          simp only [he, Option.map_some, Option.some.injEq] at hr
          subst d
          have hd := binary_run_nonempty H (n+1) c e hc he
          have hf := (next_none_iff H (encodeConfig H e) hd).1 hn
          exact ⟨n+1, e, he, (binary_next_none_iff H e).2 ((encoded_final_iff H e).1 hf)⟩


theorem next_nonempty {m k : ℕ} (H : HaltingMachine m k) (c d : Number m k × List Bool)
    (h : next H c = some d) : d.2 ≠ [] := by
  rcases c with ⟨q, _ | ⟨b, tail⟩⟩
  · simp [next] at h
  · by_cases hf : q = final
    · simp [next, hf] at h
    · simp [next, hf] at h
      subst d
      have hl := row_lawful H q b
      intro he
      have hp : (row H q b).2 = [] := (show tail = [] ∧ (row H q b).2 = [] by simpa using he).2
      simp [hp] at hl

theorem run_nonempty {m k : ℕ} (H : HaltingMachine m k) (n : ℕ)
    (c d : Number m k × List Bool) (hc : c.2 ≠ []) (h : run H n c = some d) : d.2 ≠ [] := by
  induction n generalizing c with
  | zero =>
    simp only [run, Option.some.injEq] at h
    simpa [← h] using hc
  | succ n ih =>
    simp only [run] at h
    cases he : next H c with
    | none => simp [he] at h
    | some e =>
      simp only [he, Option.bind_some] at h
      exact ih e (next_nonempty H c e he) h

theorem all_prefixes_iff_no_halt {m k : ℕ} (H : HaltingMachine m k) (c : Number m k × List Bool) :
    (∀ n, ∃ d, run H n c = some d) ↔ ¬ ∃ n d, run H n c = some d ∧ next H d = none := by
  have add : ∀ u v c, run H (u+v) c = (run H u c).bind (run H v) := by
    intro u
    induction u with
    | zero => intro v c; simp [run]
    | succ u ih => intro v c; simp [Nat.succ_add, run, ih, Option.bind_assoc]
  constructor
  · intro hall ⟨n,d,hr,hn⟩
    obtain ⟨e, he⟩ := hall (n+1)
    rw [add, hr] at he
    simp [run, hn] at he
  · intro h n
    induction n with
    | zero => exact ⟨c, rfl⟩
    | succ n ih =>
      obtain ⟨d, hd⟩ := ih
      have hn : next H d ≠ none := by
        intro he
        exact h ⟨n,d,hd,he⟩
      cases he : next H d with
      | none => exact (hn he).elim
      | some e =>
        refine ⟨e, ?_⟩
        rw [show n+1 = n + 1 by rfl, add, hd]
        simpa [run] using he

theorem adapter_infinite_iff {m k : ℕ} (H : HaltingMachine m k) (input : List (Fin (k + 1))) :
    (∀ n, ∃ d, binaryRun H n (binaryStart H.machine input) = some d) ↔
    (∀ n, ∃ d, run H n (start H input) = some d) := by
  rw [binary_all_prefixes_iff_no_halt, all_prefixes_iff_no_halt, adapter_halts_iff]

theorem compiler_correct {m k : ℕ} (H : HaltingMachine m k) (input : List (Fin (k + 1))) :
    (∀ q b, (row H q b).2.length = 1 ∨ (row H q b).2.length = 2) ∧
    (start H input).2 ≠ [] ∧
    ((∃ n d, sourceRun H n (ordinaryStart H.machine input) = some d ∧ sourceNext H d = none) ↔
      ∃ n d, run H n (start H input) = some d ∧ next H d = none) ∧
    ((∀ n, ∃ d, sourceRun H n (ordinaryStart H.machine input) = some d) ↔
      ∀ n, ∃ d, run H n (start H input) = some d) := by
  exact ⟨row_lawful H, start_nonempty H input,
    (halting_iff H input).trans (adapter_halts_iff H input),
    (infinite_run_iff H input).trans (adapter_infinite_iff H input)⟩


/-- Executable bundled output of the source-to-numbered adapter. The table
function is total for all numbered states; the qN row is never executed. -/
structure Program (m k : ℕ) where
  table : Number m k → Bool → Number m k × List Bool
  seed : List Bool

def compile {m k : ℕ} (H : HaltingMachine m k) (input : List (Fin (k + 1))) : Program m k :=
  ⟨row H, (binaryStart H.machine input).2⟩

/-- Explicit finite table serialization in q1,...,qN order. Each list item
contains the false and true input rows, respectively. The qN pair is ignored
by `next`, which checks the final state first. -/
def serialize {m k : ℕ} (H : HaltingMachine m k) : List ((Number m k × List Bool) × (Number m k × List Bool)) :=
  List.ofFn (fun q => (row H q false, row H q true))

@[simp] theorem serialize_length {m k : ℕ} (H : HaltingMachine m k) :
    (serialize H).length = count m k + 2 := by simp [serialize]

theorem serialize_get {m k : ℕ} (H : HaltingMachine m k) (q : Number m k) :
    (serialize H)[q.val]'(by rw [serialize_length]; exact q.isLt) = (row H q false, row H q true) := by
  unfold serialize
  rw [List.getElem_ofFn]

/-- Portable numeric serialization: each row's destination is a positive
printed state number, and the seed is emitted literally. -/
def serializeNumeric {m k : ℕ} (H : HaltingMachine m k) (input : List (Fin (k + 1))) :
    List ((ℕ × List Bool) × (ℕ × List Bool)) × List Bool :=
  ((serialize H).map (fun p => ((number p.1.1, p.1.2), (number p.2.1, p.2.2))),
    (compile H input).seed)

theorem serializeNumeric_length {m k : ℕ} (H : HaltingMachine m k) (input : List (Fin (k + 1))) :
    (serializeNumeric H input).1.length = count m k + 2 ∧
      (serializeNumeric H input).2 ≠ [] := by
  constructor
  · simp [serializeNumeric, serialize_length]
  · exact seed_nonempty H.machine input

theorem serializeNumeric_get {m k : ℕ} (H : HaltingMachine m k) (input : List (Fin (k + 1)))
    (q : Number m k) :
    (serializeNumeric H input).1[q.val]'(by
      rw [(serializeNumeric_length H input).1]; exact q.isLt) =
      ((number (row H q false).1, (row H q false).2),
       (number (row H q true).1, (row H q true).2)) := by
  unfold serializeNumeric
  rw [List.getElem_map, serialize_get]

theorem only_final_stops {m k : ℕ} (H : HaltingMachine m k) (c : Number m k × List Bool)
    (hc : c.2 ≠ []) : next H c = none ↔ number c.1 = count m k + 2 := by
  rw [next_none_iff H c hc]
  constructor
  · intro h; rw [h, number_final]
  · intro h; apply number_injective; simpa using h

#print axioms compiler_correct
#print axioms serializeNumeric_get
end Section2StructuralNumbered
