import Pcp5Lean.Section2StrictPrefix

/-! Deterministic positive segment composition for the actual controller. -/
namespace Section2GlobalHalting
open Section2TerminalReachability Section2StrictPrefix Section2Halting
open Section2Initialization Section2Controller Section2LeftHandoff
open Section2StatefulWrites

/-- A concrete strictly increasing schedule of physical source-step boundaries. -/
noncomputable def stepDuration {m k : ℕ} (M : Machine m k) (c : Config m k) : ℕ :=
  Classical.choose (ordinary_ready_to_ready_strict M.rule M.blank c)

theorem stepDuration_spec {m k : ℕ} (M : Machine m k) (c : Config m k) :
    0 < stepDuration M c ∧
    unifiedRun (liftRule M.rule) M.blank (stepDuration M c) (encode c) = encode (finiteStep M c) ∧
    ∀ j, 0 < j → j < stepDuration M c → ∀ q',
      (unifiedRun (liftRule M.rule) M.blank j (encode c)).1 ≠ .handoff (.ready q') := by
  exact Classical.choose_spec (ordinary_ready_to_ready_strict M.rule M.blank c)

noncomputable def schedule {m k : ℕ} (M : Machine m k) (c : Config m k) : ℕ → ℕ
  | 0 => 0
  | n+1 => schedule M c n + stepDuration M (finiteIter M n c)

theorem finiteIter_succ_end {m k : ℕ} (M : Machine m k) (c : Config m k) (n : ℕ) :
    finiteIter M (n+1) c = finiteStep M (finiteIter M n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simpa [finiteIter] using ih (finiteStep M c)

theorem schedule_lower {m k : ℕ} (M : Machine m k) (c : Config m k) (n : ℕ) :
    n ≤ schedule M c n := by
  induction n with
  | zero => simp [schedule]
  | succ n ih =>
    have hp := (stepDuration_spec M (finiteIter M n c)).1
    simp only [schedule]; omega

theorem schedule_strict {m k : ℕ} (M : Machine m k) (c : Config m k) (n : ℕ) :
    schedule M c n < schedule M c (n+1) := by
  have hp := (stepDuration_spec M (finiteIter M n c)).1
  simp only [schedule]; omega

theorem schedule_endpoint {m k : ℕ} (M : Machine m k) (c : Config m k) (n : ℕ) :
    unifiedRun (liftRule M.rule) M.blank (schedule M c n) (encode c) = encode (finiteIter M n c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [schedule, unifiedRun_add, ih, (stepDuration_spec M _).2.1, finiteIter_succ_end]

/-- Every physical Ready encountered from a genuine encoded configuration is
    exactly a scheduled ordinary step boundary, with the same queue. -/
theorem ready_is_scheduled {m k : ℕ} (M : Machine m k) (c : Config m k) (t : ℕ)
    (q : SourceState m)
    (h : (unifiedRun (liftRule M.rule) M.blank t (encode c)).1 = .handoff (.ready q)) :
    ∃ n, schedule M c n = t ∧ (finiteIter M n c).state = q := by
  let p := fun n => t < schedule M c (n+1)
  have hp : ∃ n, p n := ⟨t, by dsimp [p]; have h := schedule_lower M c (t+1); omega⟩
  let n := Nat.find hp
  have hn : t < schedule M c (n+1) := Nat.find_spec hp
  have hlo : schedule M c n ≤ t := by
    by_cases hzero : n = 0
    · simp [hzero, schedule]
    · have hm := Nat.find_min hp (show n-1 < Nat.find hp by dsimp [n]; omega)
      dsimp [p] at hm
      have he : n-1+1=n := by omega
      rw [he] at hm
      omega
  by_cases he : t = schedule M c n
  · refine ⟨n, he.symm, ?_⟩
    rw [he, schedule_endpoint] at h
    simpa [encode] using h
  · have hj : 0 < t - schedule M c n := by omega
    have hlt : t-schedule M c n < stepDuration M (finiteIter M n c) := by
      simp only [schedule] at hn
      omega
    have heq : unifiedRun (liftRule M.rule) M.blank t (encode c) =
        unifiedRun (liftRule M.rule) M.blank (t-schedule M c n) (encode (finiteIter M n c)) := by
      conv_lhs => rw [show t = schedule M c n + (t-schedule M c n) by omega]
      rw [unifiedRun_add, schedule_endpoint]
    have hbad := (stepDuration_spec M (finiteIter M n c)).2.2 _ hj hlt q
    rw [← heq] at hbad
    exact (hbad h).elim

/-- Any actual binary terminal configuration corresponds to an ordinary
    terminal state, not merely to a successful simulation endpoint. -/
theorem binary_halts_implies_source_final {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k+1)))
    (h : ∃ t d, binaryRun H t (binaryStart H.machine input) = some d ∧ binaryNext H d = none) :
    ∃ n, sourceTerminal H (ordinaryIter H.machine n (ordinaryStart H.machine input)) = true := by
  obtain ⟨t, ht⟩ := (binary_halts_iff_total_reaches_final H _).1 h
  rw [seed_exact_ready H.machine input] at ht
  cases hs : (unifiedRun (liftRule H.machine.rule) H.machine.blank t
      (encode (initialConfig H.machine input))).1 with
  | dispatch s => simp [hs, binaryTerminal] at ht
  | rightMove b s => simp [hs, binaryTerminal] at ht
  | restart s => simp [hs, binaryTerminal] at ht
  | handoff s =>
    cases s with
    | classified | position | growing | landing => simp [hs, binaryTerminal] at ht
    | ready q =>
      obtain ⟨n, _, hq⟩ := ready_is_scheduled H.machine _ t q hs
      refine ⟨n, ?_⟩
      have hrep := finiteIter_represents H.machine n _ _ (initial_represents_start H.machine input)
      have ht' := encoded_terminal_iff H (finiteIter H.machine n (initialConfig H.machine input)) _ hrep
      rw [hs] at ht
      simp only [binaryTerminal] at ht
      simp only [binaryTerminal, encode, hq] at ht'
      rw [← ht']
      exact ht

/-- Any final point of the total source continuation is reached by the partial
    source run at its first final time. -/
theorem source_final_implies_source_halts {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k+1)))
    (h : ∃ n, sourceTerminal H (ordinaryIter H.machine n (ordinaryStart H.machine input)) = true) :
    ∃ n d, sourceRun H n (ordinaryStart H.machine input) = some d ∧ sourceNext H d = none := by
  let p := fun n => sourceTerminal H (ordinaryIter H.machine n (ordinaryStart H.machine input)) = true
  have hp : ∃ n, p n := h
  let n := Nat.find hp
  have hn : p n := Nat.find_spec hp
  have pre : ∀ j, j < n → sourceTerminal H (ordinaryIter H.machine j (ordinaryStart H.machine input)) = false := by
    intro j hj
    have hh := Nat.find_min hp hj
    cases he : sourceTerminal H (ordinaryIter H.machine j (ordinaryStart H.machine input)) with
    | false => rfl
    | true => exact (hh he).elim
  have run_preserves : ∀ t c, (∀ j, j < t → sourceTerminal H (ordinaryIter H.machine j c) = false) →
      sourceRun H t c = some (ordinaryIter H.machine t c) := by
    intro t
    induction t with
    | zero => intro c h; rfl
    | succ t ih =>
      intro c h
      have h0 := h 0 (by omega)
      have ht : ∀ j, j < t → sourceTerminal H (ordinaryIter H.machine j (ordinaryStep H.machine c)) = false := by
        intro j hj; exact h (j+1) (by omega)
      simp only [sourceRun, sourceNext_nonterminal H c h0, Option.bind_some, ordinaryIter]
      exact ih _ ht
  refine ⟨n, ordinaryIter H.machine n (ordinaryStart H.machine input), run_preserves n _ pre, ?_⟩
  simp [sourceNext, hn, p]

/-- Genuine partial ordinary and binary machines halt on exactly the same inputs. -/
theorem halting_iff {m k : ℕ} (H : HaltingMachine m k) (input : List (Fin (k+1))) :
    (∃ n d, sourceRun H n (ordinaryStart H.machine input) = some d ∧ sourceNext H d = none) ↔
    (∃ t d, binaryRun H t (binaryStart H.machine input) = some d ∧ binaryNext H d = none) := by
  constructor
  · exact source_halts_implies_binary_halts H input
  · intro h
    exact source_final_implies_source_halts H input (binary_halts_implies_source_final H input h)

/-- Successful runs of every finite length are exactly the absence of a
    terminal configuration for a deterministic partial machine. -/
theorem binary_all_prefixes_iff_no_halt {m k : ℕ} (H : HaltingMachine m k)
    (c : Unified m (k+2) × List Bool) :
    (∀ t, ∃ d, binaryRun H t c = some d) ↔
      ¬ ∃ t d, binaryRun H t c = some d ∧ binaryNext H d = none := by
  constructor
  · intro hall ⟨t,d,hr,hn⟩
    have add : ∀ u v c, binaryRun H (u+v) c = (binaryRun H u c).bind (binaryRun H v) := by
      intro u
      induction u with
      | zero => intro v c; simp [binaryRun]
      | succ u ih => intro v c; simp [Nat.succ_add, binaryRun, ih, Option.bind_assoc]
    obtain ⟨e, he⟩ := hall (t+1)
    rw [add, hr] at he
    simp [binaryRun, hn] at he
  · intro h t
    have ht : ∀ j, binaryTerminal H (unifiedRun (liftRule H.machine.rule) H.machine.blank j c).1 = false := by
      intro j
      cases he : binaryTerminal H (unifiedRun (liftRule H.machine.rule) H.machine.blank j c).1 with
      | false => rfl
      | true => exact (h ((binary_halts_iff_total_reaches_final H c).2 ⟨j, he⟩)).elim
    exact ⟨_, binary_nonterminal_all_prefixes H c ht t⟩

theorem source_all_prefixes_iff_no_halt {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k+1))) :
    (∀ n, ∃ d, sourceRun H n (ordinaryStart H.machine input) = some d) ↔
      ¬ ∃ n d, sourceRun H n (ordinaryStart H.machine input) = some d ∧ sourceNext H d = none := by
  constructor
  · intro hall ⟨n,d,hr,hn⟩
    have add : ∀ u v c, sourceRun H (u+v) c = (sourceRun H u c).bind (sourceRun H v) := by
      intro u
      induction u with
      | zero => intro v c; simp [sourceRun]
      | succ u ih => intro v c; simp [Nat.succ_add, sourceRun, ih, Option.bind_assoc]
    obtain ⟨e, he⟩ := hall (n+1)
    rw [add, hr] at he
    simp [sourceRun, hn] at he
  · intro h n
    have pre : ∀ j, j < n → sourceTerminal H (ordinaryIter H.machine j (ordinaryStart H.machine input)) = false := by
      intro j hj
      cases he : sourceTerminal H (ordinaryIter H.machine j (ordinaryStart H.machine input)) with
      | false => rfl
      | true => exact (h (source_final_implies_source_halts H input ⟨j, he⟩)).elim
    have run_preserves : ∀ t c, (∀ j, j < t → sourceTerminal H (ordinaryIter H.machine j c) = false) →
        sourceRun H t c = some (ordinaryIter H.machine t c) := by
      intro t
      induction t with
      | zero => intro c h; rfl
      | succ t ih =>
        intro c h
        have h0 := h 0 (by omega)
        have ht : ∀ j, j < t → sourceTerminal H (ordinaryIter H.machine j (ordinaryStep H.machine c)) = false := by
          intro j hj; exact h (j+1) (by omega)
        simp only [sourceRun, sourceNext_nonterminal H c h0, Option.bind_some, ordinaryIter]
        exact ih _ ht
    exact ⟨_, run_preserves n _ pre⟩

/-- Infinite execution means that the actual partial run exists at every
    finite time; equivalence also rules out auxiliary-phase divergence. -/
theorem infinite_run_iff {m k : ℕ} (H : HaltingMachine m k) (input : List (Fin (k+1))) :
    (∀ n, ∃ d, sourceRun H n (ordinaryStart H.machine input) = some d) ↔
    (∀ t, ∃ d, binaryRun H t (binaryStart H.machine input) = some d) := by
  rw [source_all_prefixes_iff_no_halt, binary_all_prefixes_iff_no_halt, halting_iff]

/-- Every binary prefix exists in a nonhalting run, while scheduled endpoints
    reproduce the exact source tape at arbitrarily large physical times. -/
theorem infinite_run_correspondence {m k : ℕ} (H : HaltingMachine m k) (input : List (Fin (k+1)))
    (h : ∀ n, ∃ d, sourceRun H n (ordinaryStart H.machine input) = some d) :
    (∀ t, ∃ d, binaryRun H t (binaryStart H.machine input) = some d) ∧
    ∀ n, ∃ t c, n ≤ t ∧ binaryRun H t (binaryStart H.machine input) = some (encode c) ∧
      represents H.machine c (ordinaryIter H.machine n (ordinaryStart H.machine input)) := by
  have hb := (infinite_run_iff H input).1 h
  refine ⟨hb, ?_⟩
  intro n
  let c := initialConfig H.machine input
  let t := schedule H.machine c n
  refine ⟨t, finiteIter H.machine n c, schedule_lower H.machine c n, ?_,
    finiteIter_represents H.machine n _ _ (initial_represents_start H.machine input)⟩
  obtain ⟨d, hd⟩ := hb t
  have he := binaryRun_some_eq H t _ _ hd
  rw [seed_exact_ready] at he
  rw [schedule_endpoint] at he
  rw [he]
  exact hd

/-- A finite binary clockwise partial transition table and its literal seed. -/
structure BinaryProgram (m k : ℕ) where
  final : Unified m (k+2) → Bool
  table : Unified m (k+2) → Bool → Option (Unified m (k+2) × List Bool)
  start : Unified m (k+2)
  seed : List Bool

/-- Executable compiler: all output fields are defined directly from finite
    source data; the noncomputable boundary schedule is proof-only. -/
def compile {m k : ℕ} (H : HaltingMachine m k) (input : List (Fin (k+1))) : BinaryProgram m k :=
  ⟨binaryTerminal H, binaryTable H, (binaryStart H.machine input).1, (binaryStart H.machine input).2⟩

def programStart {m k : ℕ} (P : BinaryProgram m k) : Unified m (k+2) × List Bool :=
  (P.start, P.seed)

def programNext {m k : ℕ} (P : BinaryProgram m k)
    (c : Unified m (k+2) × List Bool) : Option (Unified m (k+2) × List Bool) :=
  match c.2 with
  | [] => if P.final c.1 then none else some c
  | b::tail => (P.table c.1 b).map (fun p => (p.1, tail ++ p.2))

def programRun {m k : ℕ} (P : BinaryProgram m k) : ℕ →
    (Unified m (k+2) × List Bool) → Option (Unified m (k+2) × List Bool)
  | 0, c => some c
  | n+1, c => (programNext P c).bind (programRun P n)

theorem compiled_next {m k : ℕ} (H : HaltingMachine m k) (input : List (Fin (k+1)))
    (c : Unified m (k+2) × List Bool) : programNext (compile H input) c = binaryNext H c := by
  rcases c with ⟨s,w⟩
  cases w with
  | nil => cases h : binaryTerminal H s <;> simp [programNext, compile, binaryNext, unifiedStep, h]
  | cons b tail => exact (binaryNext_cons H s b tail).symm

theorem compiled_run {m k : ℕ} (H : HaltingMachine m k) (input : List (Fin (k+1)))
    (n : ℕ) (c : Unified m (k+2) × List Bool) :
    programRun (compile H input) n c = binaryRun H n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp [programRun, binaryRun, compiled_next, ih]

/-- The finite compiler produces lawful rows, a nonempty physical seed, and
    preserves both halting and infinite partial execution. -/
theorem compiler_correct {m k : ℕ} (H : HaltingMachine m k) (input : List (Fin (k+1))) :
    (∀ s b p, (compile H input).table s b = some p → p.2.length = 1 ∨ p.2.length = 2) ∧
    (compile H input).seed ≠ [] ∧
    ((∃ n d, sourceRun H n (ordinaryStart H.machine input) = some d ∧ sourceNext H d = none) ↔
      ∃ t d, programRun (compile H input) t (programStart (compile H input)) = some d ∧
        programNext (compile H input) d = none) ∧
    ((∀ n, ∃ d, sourceRun H n (ordinaryStart H.machine input) = some d) ↔
      ∀ t, ∃ d, programRun (compile H input) t (programStart (compile H input)) = some d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s b p hp
    exact binaryTable_lawful H s b p hp
  · exact seed_nonempty H.machine input
  · have hs : programStart (compile H input) = binaryStart H.machine input := by
      simp [programStart, compile]
    simp only [hs, compiled_run, compiled_next]
    exact halting_iff H input
  · have hs : programStart (compile H input) = binaryStart H.machine input := by
      simp [programStart, compile]
    simp only [hs, compiled_run]
    exact infinite_run_iff H input

#print axioms compiler_correct
#print axioms infinite_run_iff
#print axioms infinite_run_correspondence
#print axioms binary_halts_implies_source_final
#print axioms source_final_implies_source_halts
#print axioms halting_iff
#print axioms ready_is_scheduled
end Section2GlobalHalting
