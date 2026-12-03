import Pcp5Lean.DoublingRepair

/-! General finite FIFO sweeps for the diagnostic Table 3.2 repair.
These results do not assert that the compiler reaches the input layouts. -/
namespace Pcp5Lean.Simulation.DoublingRepair
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3 Pcp5Lean.Simulation.Stage32

/-- Short counters still take the original half-period rows in both phases. -/
theorem repaired_mu (N : ℕ) (rules : Rules) (phase : Bool) (waiting : List Bool) :
    SafeRun (program N rules) (halt N rules) (z N)
      ⟨marker40 N phase, mu N ++ waiting⟩
      ⟨marker40 N (!phase), waiting ++ (mu N ++ mu N)⟩ := by
  have hv : (shiftPC (program N rules) (marker40 N phase) 0).val =
      (if phase then z N else 0) + 40 := by
    change (shiftPC (Stage1.program N) (shiftPC (Stage1.program N)
      (Stage1.marker N phase) 40) 0).val = _
    rw [shift_add, selected_pc N 40 phase (by dsimp [z,nwZ]; omega)]
  have agree : (program N rules).appendant (shiftPC (program N rules) (marker40 N phase) 0) =
      (Stage32.program N rules).appendant
        (shiftPC (Stage32.program N rules) (marker40 N phase) 0) := by
    apply unchanged <;> rw [hv] <;> cases phase <;> simp [z,nwZ]
  have old := Stage32.traverse_mu N rules phase waiting
  exact transport_spike N 0 (z N) rules (marker40 N phase) waiting
    (by dsimp [z,nwZ]; omega) agree _ _ (by simpa [mu, word] using old)

theorem repaired_live_pair (N : ℕ) (rules : Rules) (waiting : List Bool) :
    SafeRun (program N rules) (halt N rules) (p N)
      ⟨marker40 N false, (mu N ++ mu N) ++ waiting⟩
      ⟨marker40 N false, waiting ++ counters N 4⟩ := by
  have a := repaired_mu N rules false (mu N ++ waiting)
  have b := repaired_mu N rules true (waiting ++ (mu N ++ mu N))
  simpa [p, two_mul, counters, List.append_assoc] using
    safe_append _ _ a (by simpa [List.append_assoc] using b)

def repairedBlockOutput (N : ℕ) (bs : List CounterBlock) : List Bool :=
  counters N (2 * totalBlockCount bs)

/-- Every full-period mixed block layout is traversed physically; marked
and live blocks alike produce twice their count as live counters. -/
theorem repaired_blocks (N : ℕ) (rules : Rules) (bs : List CounterBlock)
    (waiting : List Bool) :
    SafeRun (program N rules) (halt N rules) (bs.length * p N)
      ⟨marker40 N false, blockInput N bs ++ waiting⟩
      ⟨marker40 N false, waiting ++ repairedBlockOutput N bs⟩ := by
  induction bs generalizing waiting with
  | nil => simpa [blockInput, repairedBlockOutput, totalBlockCount, counters] using
      (SafeRun.zero (P := program N rules) (h := halt N rules) ⟨marker40 N false, waiting⟩)
  | cons b bs ih =>
    have h1 : SafeRun (program N rules) (halt N rules) (p N)
        ⟨marker40 N false, blockIn N b ++ (blockInput N bs ++ waiting)⟩
        ⟨marker40 N false, (blockInput N bs ++ waiting) ++ counters N (2 * blockCount b)⟩ := by
      cases b with
      | livePair => simpa [blockIn, blockCount] using
          repaired_live_pair N rules (blockInput N bs ++ waiting)
      | marked => simpa [blockIn, blockCount, counters, List.append_assoc] using
          traverse_repaired N rules 5 (blockInput N bs ++ waiting) (Or.inl rfl)
      | prime => simpa [blockIn, blockCount, counters, List.append_assoc] using
          traverse_repaired N rules 6 (blockInput N bs ++ waiting) (Or.inr rfl)
    have h2 := ih (waiting ++ counters N (2 * blockCount b))
    have h := safe_append _ _ h1 (by simpa [List.append_assoc] using h2)
    have hc : counters N (2 * blockCount b) ++ counters N (2 * totalBlockCount bs) =
        counters N (2 * (blockCount b + totalBlockCount bs)) := by
      unfold counters
      rw [Nat.mul_add, List.replicate_add, List.flatten_append]
    have hfinal := h
    rw [repairedBlockOutput, hc] at hfinal
    simpa [blockInput, repairedBlockOutput, totalBlockCount, List.flatMap_cons,
      List.append_assoc, Nat.succ_mul, Nat.add_comm] using hfinal

/-- The repaired D sweep works for arbitrary mixed block layouts and for
empty tape segments on either side of the state. -/
theorem repaired_block_sweep (N k : ℕ) (rules : Rules) (before after : List Bool)
    (bs : List CounterBlock) (hk : 1 ≤ k ∧ k ≤ N) :
    SafeRun (program N rules) (halt N rules)
      ((p N + 40) + before.length * p N + p N + after.length * p N +
        bs.length * p N + (p N - 40))
      ⟨Stage1.marker N false, doubleMarker N ++ symbols N before ++ state1 N k false ++
        symbols N after ++ blockInput N bs⟩
      ⟨Stage1.marker N false, symbols N before ++ state1 N k false ++
        symbols N after ++ repairedBlockOutput N bs⟩ := by
  let pad := List.replicate (p N - 40) false
  have d := repaired_D N rules (symbols N before ++ state1 N k false ++
    symbols N after ++ blockInput N bs)
  have b := repaired_symbols N rules before (state1 N k false ++ symbols N after ++
    blockInput N bs ++ pad)
  have st := repaired_state N k rules (symbols N after ++ blockInput N bs ++
    pad ++ symbols N before) hk
  have a := repaired_symbols N rules after (blockInput N bs ++ pad ++
    symbols N before ++ state1 N k false)
  have c := repaired_blocks N rules bs (pad ++ symbols N before ++ state1 N k false ++ symbols N after)
  have p := repaired_padding N rules (symbols N before ++ state1 N k false ++
    symbols N after ++ repairedBlockOutput N bs)
  have db := safe_append _ _ d (by simpa [pad, List.append_assoc] using b)
  have dbs := safe_append _ _ db (by simpa [pad, List.append_assoc] using st)
  have dbsa := safe_append _ _ dbs (by simpa [pad, List.append_assoc] using a)
  have dbsac := safe_append _ _ dbsa (by simpa [pad, List.append_assoc] using c)
  simpa [pad, List.append_assoc] using safe_append _ _ dbsac (by simpa [pad, List.append_assoc] using p)

/-- The alternating full-period keys emitted by an even pre-D live prefix. -/
def preDBlocks (n : ℕ) : List CounterBlock :=
  (List.replicate n [CounterBlock.marked, CounterBlock.prime]).flatten

lemma preDBlocks_succ (n : ℕ) :
    preDBlocks (n+1) = [CounterBlock.marked, CounterBlock.prime] ++ preDBlocks n := by
  simp [preDBlocks, List.replicate_succ]

lemma preDBlocks_count (n : ℕ) : totalBlockCount (preDBlocks n) = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [preDBlocks_succ]
    simp [totalBlockCount, blockCount] at *
    omega

/-- No free rotation: all 2*n short counters are consumed before D, emitting
alternating marked keys at the tail and returning to the lower marker. -/
theorem repaired_even_preD (N n : ℕ) (rules : Rules) (waiting : List Bool) :
    SafeRun (program N rules) (halt N rules) (n * p N)
      ⟨Stage1.marker N false, counters N (2*n) ++ waiting⟩
      ⟨Stage1.marker N false, waiting ++ blockInput N (preDBlocks n)⟩ := by
  induction n generalizing waiting with
  | zero => simpa [counters, preDBlocks, blockInput] using
      (SafeRun.zero (P := program N rules) (h := halt N rules) ⟨Stage1.marker N false, waiting⟩)
  | succ n ih =>
    have first := repaired_preD_mu N rules false (mu N ++ counters N (2*n) ++ waiting)
    have second := repaired_preD_mu N rules true (counters N (2*n) ++ waiting ++ tape N 5)
    have both := safe_append _ _ first (by simpa [List.append_assoc] using second)
    have rest := ih (waiting ++ tape N 5 ++ tape N 6)
    have all := safe_append _ _ both (by simpa [List.append_assoc] using rest)
    have hc : counters N (2*(n+1)) = mu N ++ mu N ++ counters N (2*n) := by
      simp [counters, show 2*(n+1) = 2+2*n by omega, List.replicate_add,
        List.append_assoc]
    rw [hc, preDBlocks_succ]
    simpa [blockInput, blockIn, List.append_assoc, Nat.succ_mul, p, two_mul, Nat.add_comm] using all

/-- Complete repaired FIFO execution for every even counter prefix before D.
The tape after the state may be empty; no compiler reachability is assumed. -/
theorem repaired_even_counters_before_D (N k n : ℕ) (rules : Rules)
    (before after : List Bool) (hk : 1 ≤ k ∧ k ≤ N) :
    ∃ time, SafeRun (program N rules) (halt N rules) time
      ⟨Stage1.marker N false, counters N (2*n) ++ doubleMarker N ++ symbols N before ++
        state1 N k false ++ symbols N after⟩
      ⟨Stage1.marker N false, symbols N before ++ state1 N k false ++
        symbols N after ++ counters N (2*(2*n))⟩ := by
  have preRun := repaired_even_preD N n rules (doubleMarker N ++ symbols N before ++
    state1 N k false ++ symbols N after)
  have sweep := repaired_block_sweep N k rules before after (preDBlocks n) hk
  have all := safe_append _ _ preRun (by simpa [List.append_assoc] using sweep)
  exact ⟨_, by simpa [repairedBlockOutput, preDBlocks_count, List.append_assoc] using all⟩

/-- Explicit no-firing guarantee throughout the actual finite repaired pass. -/
theorem repaired_even_counters_before_D_no_firing (N k n : ℕ) (rules : Rules)
    (before after : List Bool) (hk : 1 ≤ k ∧ k ≤ N) :
    ∃ time, ∃ final, SafeRun (program N rules) (halt N rules) time
      ⟨Stage1.marker N false, counters N (2*n) ++ doubleMarker N ++ symbols N before ++
        state1 N k false ++ symbols N after⟩ final ∧
      final.queue = symbols N before ++ state1 N k false ++ symbols N after ++ counters N (2*(2*n)) ∧
      ∀ j < time, ∀ c, CyclicRun (program N rules) j
        ⟨Stage1.marker N false, counters N (2*n) ++ doubleMarker N ++ symbols N before ++
          state1 N k false ++ symbols N after⟩ c → ¬ Fires (program N rules) (halt N rules) c := by
  obtain ⟨time, run⟩ := repaired_even_counters_before_D N k n rules before after hk
  exact ⟨time, _, run, rfl, safe_prefix_no_firing _ _ run⟩

/-- Encode an even tail of short counters as full-period live pairs. -/
lemma livePair_blocks (N n : ℕ) :
    blockInput N (List.replicate n CounterBlock.livePair) = counters N (2*n) := by
  induction n with
  | zero => simp [blockInput, counters]
  | succ n ih =>
    simp only [List.replicate_succ, blockInput, List.flatMap_cons, blockIn] at *
    rw [ih]
    simp [counters, show 2*(n+1) = 2+2*n by omega, List.replicate_add,
      List.append_assoc]

lemma livePair_blocks_count (n : ℕ) :
    totalBlockCount (List.replicate n CounterBlock.livePair) = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, totalBlockCount, List.map_cons, List.sum_cons,
      blockCount] at *
    omega

lemma blockInput_append (N : ℕ) (xs ys : List CounterBlock) :
    blockInput N (xs ++ ys) = blockInput N xs ++ blockInput N ys := by
  simp [blockInput]

lemma totalBlockCount_append (xs ys : List CounterBlock) :
    totalBlockCount (xs ++ ys) = totalBlockCount xs + totalBlockCount ys := by
  simp [totalBlockCount]

/-- A split even layout: the front counters are genuinely consumed before D;
then both the untouched back pairs and the resulting marked keys are swept.
The resulting count is exactly twice the sum, with no restriction on tape sides. -/
theorem repaired_split_counters_around_D (N k front back : ℕ) (rules : Rules)
    (before after : List Bool) (hk : 1 ≤ k ∧ k ≤ N) :
    ∃ time, SafeRun (program N rules) (halt N rules) time
      ⟨Stage1.marker N false, counters N (2*front) ++ doubleMarker N ++ symbols N before ++
        state1 N k false ++ symbols N after ++ counters N (2*back)⟩
      ⟨Stage1.marker N false, symbols N before ++ state1 N k false ++
        symbols N after ++ counters N (2*(2*back + 2*front))⟩ := by
  let blocks := List.replicate back CounterBlock.livePair ++ preDBlocks front
  have preRun := repaired_even_preD N front rules (doubleMarker N ++ symbols N before ++
    state1 N k false ++ symbols N after ++ counters N (2*back))
  have sweep := repaired_block_sweep N k rules before after blocks hk
  have blockEq : blockInput N blocks = counters N (2*back) ++ blockInput N (preDBlocks front) := by
    simp [blocks, blockInput_append, livePair_blocks]
  have countEq : totalBlockCount blocks = 2*back + 2*front := by
    simp [blocks, totalBlockCount_append, livePair_blocks_count, preDBlocks_count]
  have all := safe_append _ _ preRun (by simpa [blockEq, List.append_assoc] using sweep)
  exact ⟨_, by simpa [repairedBlockOutput, countEq, List.append_assoc] using all⟩

end Pcp5Lean.Simulation.DoublingRepair
