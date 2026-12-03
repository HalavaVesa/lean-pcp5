import Pcp5Lean.Stage12Loop

/-! Ordered counter objects and upper-marker re-entry for the Stage 1/2 loop. -/
namespace Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1

/-- False is an inert full-size counter, true is a live half-size counter. -/
def mixedWords (N : ℕ) (cs : List Bool) : List Bool :=
  cs.flatMap (fun live => if live then mu N else tape N 5)

def liveCount (cs : List Bool) : ℕ := (cs.filter id).length

def mixedPhase : List Bool → Bool → Bool
  | [], phase => phase
  | live :: cs, phase => mixedPhase cs (if live then !phase else phase)

def mixedKeys : List Bool → Bool → List ℕ
  | [], _ => []
  | live :: cs, phase =>
      (if live then (if phase then 6 else 5) else 5) ::
        mixedKeys cs (if live then !phase else phase)

def mixedTime (N : ℕ) : List Bool → ℕ
  | [] => 0
  | live :: cs => (if live then z N else p N) + mixedTime N cs

def nextCounters : List Bool → Bool → List Bool
  | [], _ => []
  | live :: cs, phase => (live && phase) ::
      nextCounters cs (if live then !phase else phase)

theorem mixedKeys_valid (cs : List Bool) (phase : Bool) :
    ∀ k ∈ mixedKeys cs phase, 1 ≤ k ∧ k ≤ 6 := by
  induction cs generalizing phase with
  | nil => simp [mixedKeys]
  | cons b cs ih =>
    cases b <;> cases phase <;> simpa [mixedKeys] using ih _

theorem mixedPhase_parity (cs : List Bool) (phase : Bool) :
    mixedPhase cs phase = if liveCount cs % 2 = 0 then phase else !phase := by
  induction cs generalizing phase with
  | nil => simp [mixedPhase, liveCount]
  | cons b cs ih =>
    cases b with
    | false =>
      have hc : liveCount (false :: cs) = liveCount cs := by simp [liveCount]
      rw [mixedPhase, ih, hc]
      rfl
    | true =>
      have hc : liveCount (true :: cs) = liveCount cs + 1 := by simp [liveCount]
      rw [mixedPhase, ih, hc]
      have hflip : ((liveCount cs + 1) % 2 = 0) ↔ ¬ liveCount cs % 2 = 0 := by omega
      by_cases h : liveCount cs % 2 = 0 <;> cases phase <;> simp [h, hflip]

theorem mixed_traverse (N : ℕ) (cs : List Bool) (phase : Bool) (waiting : List Bool) :
    SafeRun (program N) (halt N) (mixedTime N cs)
      ⟨marker N phase, mixedWords N cs ++ waiting⟩
      ⟨marker N (mixedPhase cs phase), waiting ++ tapes N (mixedKeys cs phase)⟩ := by
  induction cs generalizing phase waiting with
  | nil => simpa [mixedTime, mixedWords, mixedPhase, mixedKeys, tapes] using
      (SafeRun.zero ⟨marker N phase, waiting⟩ : SafeRun (program N) (halt N) 0 _ _)
  | cons b cs ih =>
    cases b with
    | false =>
      have hf := transport_fixed N 5 phase (mixedWords N cs ++ waiting) (by omega)
      have ht := ih phase (waiting ++ tape N 5)
      have hall := safe_append _ _ hf (by simpa [List.append_assoc] using ht)
      simpa [mixedTime, mixedWords, mixedPhase, mixedKeys, tapes, List.flatMap_cons,
        List.append_assoc] using hall
    | true =>
      have hf := transport_mu N phase (mixedWords N cs ++ waiting)
      have ht := ih (!phase) (waiting ++ tape N (if phase then 6 else 5))
      have hall := safe_append _ _ hf (by simpa [List.append_assoc] using ht)
      simpa [mixedTime, mixedWords, mixedPhase, mixedKeys, tapes, List.flatMap_cons,
        List.append_assoc] using hall

/-- Counter codes remain in their original positions during the Table 2.1 sweep. -/
theorem restore_mixed (N : ℕ) (cs : List Bool) (sourcePhase phase : Bool) :
    outputs N (mixedKeys cs sourcePhase) phase = mixedWords N (nextCounters cs sourcePhase) ∧
    endPhase (mixedKeys cs sourcePhase) phase = phase := by
  induction cs generalizing sourcePhase with
  | nil => simp [mixedKeys, outputs, mixedWords, nextCounters, endPhase]
  | cons b cs ih =>
    cases b <;> cases sourcePhase <;>
      simp [mixedKeys, outputs, mixedWords, nextCounters, endPhase, next, objectOut,
        List.flatMap_cons, ih]

/-- Safely consume the half-period prefix emitted by the upper state row. -/
theorem consume_half_zeros (N : ℕ) (phase : Bool) (waiting : List Bool) :
    SafeRun (program N) (halt N) (z N)
      ⟨marker N phase, List.replicate (z N) false ++ waiting⟩
      ⟨marker N (!phase), waiting⟩ := by
  apply safe_of_prefix
  · have hm : shiftPC (program N) (marker N phase) (z N) = marker N (!phase) := by
      change shiftPC (Stage1.program N) (Stage1.marker N phase) (z N) = _
      exact Stage1.marker_half N phase
    simpa [hm] using cyclic_consume_zeros (program N) (marker N phase) (z N) waiting
  · intro k hk c run
    apply no_firing_while_consuming (program N) (halt N) (marker N phase)
      (List.replicate (z N) false) waiting ?_ run (by simpa using hk)
    intro j hj t ht
    simp only [List.drop_replicate] at ht
    cases h : z N - j with
    | zero => simp [h] at ht
    | succ n => simp [h, List.replicate_succ] at ht

def reentryFlag (flag phase : Bool) : Bool := if phase then true else flag

def testPhase (cs : List Bool) (phase : Bool) : Bool :=
  if phase then !(mixedPhase cs phase) else mixedPhase cs phase

def prefixTime (N : ℕ) (phase : Bool) : ℕ := if phase then z N else 0

theorem testPhase_parity (cs : List Bool) (phase : Bool) :
    testPhase cs phase = if liveCount cs % 2 = 0 then false else true := by
  rw [testPhase, mixedPhase_parity]
  by_cases h : liveCount cs % 2 = 0 <;> cases phase <;> simp [h]

/-- The state and ordered mixed objects are rotated, then the upper-row zero
prefix is actually consumed, yielding the exact test marker and state flag. -/
theorem mixed_table11 (N i : ℕ) (flag phase : Bool) (ks : List ℕ) (cs : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N) (halt N)
      (p N + ks.length * p N + mixedTime N cs + prefixTime N phase)
      ⟨marker N phase, state1 N i flag ++ tapes N ks ++ mixedWords N cs⟩
      ⟨marker N (testPhase cs phase), state1prime N i (reentryFlag flag phase) ++
        tapes N (ks ++ mixedKeys cs phase)⟩ := by
  let pref := if phase then List.replicate (z N) false else []
  let f := reentryFlag flag phase
  have hs := transport_state1 N i flag phase (tapes N ks ++ mixedWords N cs) hi hn
  have hs' : SafeRun (program N) (halt N) (p N)
      ⟨marker N phase, state1 N i flag ++ (tapes N ks ++ mixedWords N cs)⟩
      ⟨marker N phase, tapes N ks ++ mixedWords N cs ++ (pref ++ state1prime N i f)⟩ := by
    cases phase <;> simpa [pref, f, reentryFlag, List.append_assoc] using hs
  have ht := extended_fixed_many N ks phase (mixedWords N cs ++ (pref ++ state1prime N i f)) hk
  have hm := mixed_traverse N cs phase (pref ++ state1prime N i f ++ tapes N ks)
  have hall := safe_append _ _ (safe_append _ _ hs' (by simpa [List.append_assoc] using ht))
    (by simpa [List.append_assoc] using hm)
  cases phase with
  | false =>
    simpa [pref, f, reentryFlag, testPhase, prefixTime, tapes, List.flatMap_append,
      List.append_assoc] using hall
  | true =>
    have hz := consume_half_zeros N (mixedPhase cs true)
      (state1prime N i f ++ tapes N ks ++ tapes N (mixedKeys cs true))
    have all := safe_append _ _ hall (by simpa [pref, List.append_assoc] using hz)
    simpa [pref, f, reentryFlag, testPhase, prefixTime, tapes, List.flatMap_append,
      List.append_assoc] using all

/-- General Table 1.1–1.2 pass at either re-entry marker. -/
theorem mixed_table12 (N i : ℕ) (flag phase : Bool) (ks : List ℕ) (cs : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N) (halt N)
      (p N + ks.length * p N + mixedTime N cs + prefixTime N phase +
        (p N + 10 + (ks ++ mixedKeys cs phase).length * p N))
      ⟨marker N phase, state1 N i flag ++ tapes N ks ++ mixedWords N cs⟩
      ⟨marker10 N (testPhase cs phase),
        (if testPhase cs phase then state3 N i (reentryFlag flag phase)
         else state2 N i (reentryFlag flag phase)) ++
          testObjects N (ks ++ mixedKeys cs phase) (testPhase cs phase)⟩ := by
  have hv : ∀ k ∈ ks ++ mixedKeys cs phase, 1 ≤ k ∧ k ≤ 6 := by
    intro k h
    rcases List.mem_append.mp h with h | h
    · exact hk k h
    · exact mixedKeys_valid cs phase k h
  exact safe_append _ _ (mixed_table11 N i flag phase ks cs hi hn hk)
    (extended_table12 N i (reentryFlag flag phase) (testPhase cs phase)
      (ks ++ mixedKeys cs phase) hi.1 hi.2 hn hv)

def passTime (N : ℕ) (ks : List ℕ) (cs : List Bool) (phase : Bool) : ℕ :=
  p N + ks.length * p N + mixedTime N cs + prefixTime N phase +
    (p N + 10 + (ks ++ mixedKeys cs phase).length * p N)

def iterationTime (N : ℕ) (ks : List ℕ) (cs : List Bool) (phase : Bool) : ℕ :=
  passTime N ks cs phase +
    (p N + 10 + totalSize N (ks ++ mixedKeys cs phase) + (p N - 20))

/-- Even live parity gives the exact re-entry queue and marker. -/
theorem mixed_even_iteration (N i : ℕ) (flag phase : Bool) (ks : List ℕ) (cs : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 4) (he : liveCount cs % 2 = 0) :
    SafeRun (program N) (halt N) (iterationTime N ks cs phase)
      ⟨marker N phase, state1 N i flag ++ tapes N ks ++ mixedWords N cs⟩
      ⟨marker N (endPhase ks false),
        state1 N i (reentryFlag flag phase) ++ tapes N (markedKeys ks false) ++
          mixedWords N (nextCounters cs phase)⟩ := by
  have hk6 : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6 := by
    intro k h; have := hk k h; omega
  have hv : ∀ k ∈ ks ++ mixedKeys cs phase, 1 ≤ k ∧ k ≤ 6 := by
    intro k h
    rcases List.mem_append.mp h with h | h
    · exact hk6 k h
    · exact mixedKeys_valid cs phase k h
  have h1 := mixed_table12 N i flag phase ks cs hi hn hk6
  simp only [testPhase_parity, he, ↓reduceIte] at h1
  have h2 := table21_sweep N i (reentryFlag flag phase) (ks ++ mixedKeys cs phase) hi hv
  have hall := safe_append _ _ h1 h2
  simpa [iterationTime, passTime, outputs_append, endPhase_append,
    (restore_mixed N cs phase (endPhase ks false)).1,
    (restore_mixed N cs phase (endPhase ks false)).2,
    outputs_markedKeys N ks false hk, List.append_assoc] using hall

/-- Odd live parity is the exact Stage 3 entrance; no Stage 3 execution is assumed. -/
theorem mixed_odd_stage3 (N i : ℕ) (flag phase : Bool) (ks : List ℕ) (cs : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) (ho : liveCount cs % 2 ≠ 0) :
    SafeRun (program N) (halt N) (passTime N ks cs phase)
      ⟨marker N phase, state1 N i flag ++ tapes N ks ++ mixedWords N cs⟩
      ⟨marker10 N true, state3 N i (reentryFlag flag phase) ++
        testObjects N (ks ++ mixedKeys cs phase) true⟩ := by
  simpa [passTime, testPhase_parity, ho] using mixed_table12 N i flag phase ks cs hi hn hk


theorem nextCounters_count (cs : List Bool) :
    liveCount (nextCounters cs false) = liveCount cs / 2 ∧
    liveCount (nextCounters cs true) = (liveCount cs + 1) / 2 := by
  induction cs with
  | nil => simp [nextCounters, liveCount]
  | cons b cs ih =>
    have hfalse : ∀ xs, liveCount (false :: xs) = liveCount xs := by intro xs; simp [liveCount]
    have htrue : ∀ xs, liveCount (true :: xs) = liveCount xs + 1 := by intro xs; simp [liveCount]
    cases b with
    | false => simpa [nextCounters, hfalse] using ih
    | true =>
      simp only [nextCounters, Bool.true_and, Bool.not_false, Bool.not_true, ↓reduceIte]
      simp only [hfalse, htrue, ih.1, ih.2]
      constructor
      · trivial
      · omega

theorem nextCounters_even_count (cs : List Bool) (phase : Bool)
    (he : liveCount cs % 2 = 0) :
    liveCount (nextCounters cs phase) = liveCount cs / 2 := by
  cases phase with
  | false => exact (nextCounters_count cs).1
  | true =>
    rw [(nextCounters_count cs).2]
    omega

theorem nextCounters_decreases (cs : List Bool) (phase : Bool)
    (hp : 0 < liveCount cs) (he : liveCount cs % 2 = 0) :
    liveCount (nextCounters cs phase) < liveCount cs := by
  rw [nextCounters_even_count cs phase he]
  omega

/-- A re-entry records the entire ordered queue, marker half, and state flag. -/
structure LoopData where
  flag : Bool
  phase : Bool
  keys : List ℕ
  counters : List Bool

def advance (d : LoopData) : LoopData :=
  ⟨reentryFlag d.flag d.phase, endPhase d.keys false,
    markedKeys d.keys false, nextCounters d.counters d.phase⟩

def loopConfig (N i : ℕ) (d : LoopData) : CyclicConfig (program N) :=
  ⟨marker N d.phase, state1 N i d.flag ++ tapes N d.keys ++ mixedWords N d.counters⟩

/-- The transition trace records every actual even-parity re-entry. -/
inductive Reentries (N : ℕ) : LoopData → ℕ → LoopData → Prop
  | refl (d) : Reentries N d 0 d
  | step {d e t} : liveCount d.counters % 2 = 0 →
      Reentries N (advance d) t e →
      Reentries N d (iterationTime N d.keys d.counters d.phase + t) e

theorem reentries_run (N i : ℕ) (d e : LoopData) (t : ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hk : ∀ k ∈ d.keys, 1 ≤ k ∧ k ≤ 4) (hr : Reentries N d t e) :
    SafeRun (program N) (halt N) t (loopConfig N i d) (loopConfig N i e) := by
  induction hr with
  | refl => exact SafeRun.zero _
  | @step d e t he hr ih =>
    have hk' : ∀ k ∈ (advance d).keys, 1 ≤ k ∧ k ≤ 4 :=
      markedKeys_valid d.keys false hk
    have h1 := mixed_even_iteration N i d.flag d.phase d.keys d.counters hi hn hk he
    have h2 := ih hk'
    exact safe_append _ _ (by simpa [loopConfig, advance] using h1) h2

/-- Every positive live count reaches an odd live count, with no reordering. -/
theorem reentries_terminate (N : ℕ) (d : LoopData) (hp : 0 < liveCount d.counters) :
    ∃ t e, Reentries N d t e ∧ 0 < liveCount e.counters ∧ liveCount e.counters % 2 ≠ 0 := by
  have aux : ∀ n : ℕ, ∀ d : LoopData, liveCount d.counters = n → 0 < n →
      ∃ t e, Reentries N d t e ∧ 0 < liveCount e.counters ∧ liveCount e.counters % 2 ≠ 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro d hc hp
      by_cases ho : liveCount d.counters % 2 ≠ 0
      · exact ⟨0, d, Reentries.refl d, by omega, ho⟩
      · have he : liveCount d.counters % 2 = 0 := by omega
        have hd : liveCount (advance d).counters < n := by
          simpa [advance, hc] using nextCounters_decreases d.counters d.phase (by omega) he
        have hn : 0 < liveCount (advance d).counters := by
          simp only [advance, nextCounters_even_count d.counters d.phase he]
          omega
        obtain ⟨t, e, hr, hp', ho'⟩ := ih _ hd (advance d) rfl hn
        exact ⟨iterationTime N d.keys d.counters d.phase + t, e,
          Reentries.step he hr, hp', ho'⟩
  exact aux _ d rfl hp

theorem reentries_valid (N : ℕ) (d e : LoopData) (t : ℕ)
    (hk : ∀ k ∈ d.keys, 1 ≤ k ∧ k ≤ 4) (hr : Reentries N d t e) :
    ∀ k ∈ e.keys, 1 ≤ k ∧ k ≤ 4 := by
  induction hr with
  | refl => exact hk
  | step he hr ih => exact ih (markedKeys_valid _ _ hk)

/-- Finite actual safe execution to the exact first odd-counter Stage 3 entry. -/
theorem stage12_to_stage3 (N i : ℕ) (d : LoopData)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hk : ∀ k ∈ d.keys, 1 ≤ k ∧ k ≤ 4) (hp : 0 < liveCount d.counters) :
    ∃ t e, Reentries N d t e ∧ 0 < liveCount e.counters ∧
      liveCount e.counters % 2 ≠ 0 ∧
      SafeRun (program N) (halt N) (t + passTime N e.keys e.counters e.phase)
        (loopConfig N i d)
        ⟨marker10 N true, state3 N i (reentryFlag e.flag e.phase) ++
          testObjects N (e.keys ++ mixedKeys e.counters e.phase) true⟩ := by
  obtain ⟨t, e, hr, hp', ho⟩ := reentries_terminate N d hp
  have hv := reentries_valid N d e t hk hr
  have hv6 : ∀ k ∈ e.keys, 1 ≤ k ∧ k ≤ 6 := by
    intro k h; have := hv k h; omega
  refine ⟨t, e, hr, hp', ho, ?_⟩
  exact safe_append _ _ (reentries_run N i d e t hi hn hk hr)
    (by simpa [loopConfig] using mixed_odd_stage3 N i e.flag e.phase e.keys e.counters hi hn hv6 ho)

theorem reentries_power (N : ℕ) (d e : LoopData) (t exponent : ℕ)
    (hr : Reentries N d t e) (hc : liveCount d.counters = 2 ^ exponent) :
    ∃ exponent', liveCount e.counters = 2 ^ exponent' := by
  induction hr generalizing exponent with
  | refl => exact ⟨exponent, hc⟩
  | @step d e t he hr ih =>
    cases exponent with
    | zero => simp at hc; omega
    | succ n =>
      have hnext : liveCount (advance d).counters = 2 ^ n := by
        simp only [advance, nextCounters_even_count d.counters d.phase he, hc, pow_succ]
        omega
      exact ih n hnext

theorem odd_power_is_one (n : ℕ) (h : 2 ^ n % 2 ≠ 0) : 2 ^ n = 1 := by
  cases n with
  | zero => simp
  | succ n => simp [pow_succ] at h

/-- Actual unmarked binary tape keys and its replicated initial counter. -/
def initialKeys (input : List Bool) : List ℕ := input.map (fun b => if b then 2 else 1)
def initialData (input : List Bool) (counter : ℕ) : LoopData :=
  ⟨false, false, initialKeys input, List.replicate counter true⟩

theorem initial_admissible (input : List Bool) (counter : ℕ) :
    (∀ k ∈ (initialData input counter).keys, 1 ≤ k ∧ k ≤ 4) ∧
    liveCount (initialData input counter).counters = counter := by
  constructor
  · intro k hk
    simp only [initialData, initialKeys, List.mem_map] at hk
    obtain ⟨b, _, rfl⟩ := hk
    cases b <;> simp
  · simp [initialData, liveCount]

theorem initial_config (N i counter : ℕ) (input : List Bool) :
    loopConfig N i (initialData input counter) =
      ⟨marker N false, state1 N i false ++ tapes N (initialKeys input) ++
        (List.replicate counter (mu N)).flatten⟩ := by
  simp [loopConfig, initialData, mixedWords, List.flatMap_replicate]

/-- Applies to the article's counter whenever it is presented as a power of two;
its least-bound property is not needed for Stage 1/2 admissibility. -/
theorem initial_power_stage3 (N i exponent : ℕ) (input : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) :
    ∃ t e, Reentries N (initialData input (2 ^ exponent)) t e ∧
      0 < liveCount e.counters ∧ liveCount e.counters % 2 ≠ 0 ∧
      SafeRun (program N) (halt N) (t + passTime N e.keys e.counters e.phase)
        ⟨marker N false, state1 N i false ++ tapes N (initialKeys input) ++
          (List.replicate (2 ^ exponent) (mu N)).flatten⟩
        ⟨marker10 N true, state3 N i (reentryFlag e.flag e.phase) ++
          testObjects N (e.keys ++ mixedKeys e.counters e.phase) true⟩ := by
  have hp : 0 < liveCount (initialData input (2 ^ exponent)).counters := by
    rw [(initial_admissible input (2 ^ exponent)).2]
    exact Nat.pow_pos (by omega)
  simpa [initial_config] using stage12_to_stage3 N i (initialData input (2 ^ exponent))
    hi hn (initial_admissible input (2 ^ exponent)).1 hp

/-- For the initial power-of-two counter, the odd exit has exactly one live
counter, not merely an unspecified odd number. -/
theorem initial_power_stage3_one (N i exponent : ℕ) (input : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) :
    ∃ t e, Reentries N (initialData input (2 ^ exponent)) t e ∧
      liveCount e.counters = 1 ∧
      SafeRun (program N) (halt N) (t + passTime N e.keys e.counters e.phase)
        ⟨marker N false, state1 N i false ++ tapes N (initialKeys input) ++
          (List.replicate (2 ^ exponent) (mu N)).flatten⟩
        ⟨marker10 N true, state3 N i (reentryFlag e.flag e.phase) ++
          testObjects N (e.keys ++ mixedKeys e.counters e.phase) true⟩ := by
  obtain ⟨t, e, hr, _, ho, run⟩ := initial_power_stage3 N i exponent input hi hn
  obtain ⟨n, hn⟩ := reentries_power N _ _ _ exponent hr (initial_admissible input _).2
  refine ⟨t, e, hr, ?_, run⟩
  rw [hn]
  exact odd_power_is_one n (by simpa [hn] using ho)

/-- The least power of two at least the input length, as in equation (3). -/
def initialCapacity (input : List Bool) : ℕ := 2 ^ Nat.clog 2 input.length

theorem initialCapacity_spec (input : List Bool) :
    input.length ≤ initialCapacity input ∧ 0 < initialCapacity input ∧
      ∀ n, input.length ≤ 2 ^ n → initialCapacity input ≤ 2 ^ n := by
  refine ⟨Nat.le_pow_clog (by omega) _, Nat.pow_pos (by omega), ?_⟩
  intro n hn
  exact Nat.pow_le_pow_right (by omega) (Nat.clog_le_of_le_pow hn)

theorem actual_initial_stage3 (N i : ℕ) (input : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N) :
    ∃ t e, Reentries N (initialData input (initialCapacity input)) t e ∧
      liveCount e.counters = 1 ∧
      SafeRun (program N) (halt N) (t + passTime N e.keys e.counters e.phase)
        ⟨marker N false, state1 N i false ++ tapes N (initialKeys input) ++
          (List.replicate (initialCapacity input) (mu N)).flatten⟩
        ⟨marker10 N true, state3 N i (reentryFlag e.flag e.phase) ++
          testObjects N (e.keys ++ mixedKeys e.counters e.phase) true⟩ := by
  exact initial_power_stage3_one N i (Nat.clog 2 input.length) input hi hn

/-- Safety also covers every deterministic strict prefix of the entire loop. -/
theorem stage12_no_firing (N i : ℕ) (d : LoopData)
    (hi : 1 ≤ i ∧ i ≤ N) (hn : i ≠ N)
    (hk : ∀ k ∈ d.keys, 1 ≤ k ∧ k ≤ 4) (hp : 0 < liveCount d.counters) :
    ∃ t e, Reentries N d t e ∧ liveCount e.counters % 2 ≠ 0 ∧
      ∀ j < t + passTime N e.keys e.counters e.phase, ∀ c,
        CyclicRun (program N) j (loopConfig N i d) c → ¬ Fires (program N) (halt N) c := by
  obtain ⟨t, e, hr, _, ho, run⟩ := stage12_to_stage3 N i d hi hn hk hp
  exact ⟨t, e, hr, ho, safe_prefix_no_firing _ _ run⟩

#print axioms mixed_traverse
#print axioms restore_mixed
#print axioms mixed_even_iteration
#print axioms nextCounters_decreases
#print axioms stage12_to_stage3
#print axioms initial_power_stage3_one
#print axioms initialCapacity_spec
#print axioms actual_initial_stage3
#print axioms stage12_no_firing
end Pcp5Lean.Simulation.Stage2
