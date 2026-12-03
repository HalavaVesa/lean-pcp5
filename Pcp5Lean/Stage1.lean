import Pcp5Lean.Simulation

/-! Concrete Stage 1 table fragment and legal traversal of its one-hot words.
The remaining tables of the global program are not compiled here. -/

namespace Pcp5Lean.Simulation.Stage1

open Pcp5Lean.Simulation

def z (N : ℕ) : ℕ := nwZ N
def p (N : ℕ) : ℕ := 2 * z N

def word (N offset len : ℕ) : List Bool := spike offset len

def tape (N k : ℕ) : List Bool := word N k (p N)
def mu (N : ℕ) : List Bool := word N 0 (z N)
def state1 (N i : ℕ) (flag : Bool) : List Bool :=
  word N (30 * i + if flag then 25 else 20) (p N)
def state1prime (N i : ℕ) (flag : Bool) : List Bool :=
  word N (30 * i + if flag then 26 else 21) (p N + 10)
def state2 (N i : ℕ) (flag : Bool) : List Bool :=
  word N (30 * i + if flag then 17 else 12) (p N + 10)
def state3 (N i : ℕ) (flag : Bool) : List Bool :=
  if flag then word N (30 * i + 19) (z N + 30 * i + 30)
  else word N (30 * i + 14) (z N + 30 * i + 20)
def tapePrime (N k : ℕ) : List Bool := word N (k + 6) (z N)

/-- The lower-half Stage 1 assignments, including the reserved halt row.
All other entries are empty; later-stage entries are deliberately absent. -/
def lower (N k : ℕ) : List Bool :=
  if k = 0 then tape N 5 else
  if k = 1 then tape N 1 else if k = 2 then tape N 2 else
  if k = 3 then tape N 3 else if k = 4 then tape N 4 else
  if k = 5 then tape N 5 else if k = 6 then tape N 6 else
  if k = 11 then tapePrime N 1 else if k = 12 then tapePrime N 2 else
  if k = 13 then tape N 3 else if k = 14 then tape N 4 else
  if k = 15 then tape N 5 else if k = 16 then tape N 6 else
  if k = nwH N then state1 N N false else
  if k % 30 = 20 ∧ k / 30 ≤ N then state1prime N (k / 30) false else
  if k % 30 = 25 ∧ k / 30 ≤ N then state1prime N (k / 30) true else
  if k % 30 = 21 ∧ k / 30 ≤ N then state2 N (k / 30) false else
  if k % 30 = 26 ∧ k / 30 ≤ N then state2 N (k / 30) true else []

def upper (N k : ℕ) : List Bool :=
  if k = 0 then tape N 6 else
  if k = 1 then tape N 1 else if k = 2 then tape N 2 else
  if k = 3 then tape N 3 else if k = 4 then tape N 4 else
  if k = 5 then tape N 5 else if k = 6 then tape N 6 else
  if k = 11 then tape N 1 else if k = 12 then tape N 2 else
  if k = 13 then tape N 3 else if k = 14 then tape N 4 else
  if k = 15 then tape N 5 else if k = 16 then tape N 6 else
  if k % 30 = 20 ∧ k / 30 ≤ N then
    List.replicate (z N) false ++ state1prime N (k / 30) true else
  if k % 30 = 25 ∧ k / 30 ≤ N then
    List.replicate (z N) false ++ state1prime N (k / 30) true else
  if k % 30 = 21 ∧ k / 30 ≤ N then state3 N (k / 30) false else
  if k % 30 = 26 ∧ k / 30 ≤ N then state3 N (k / 30) true else []

def program (N : ℕ) : CyclicProgram where
  period := p N
  positive := by simp [p, z, nwZ]
  appendant pc := if pc.val < z N then lower N pc.val else upper N (pc.val - z N)

lemma shift_add (P : CyclicProgram) (i : Fin P.period) (a b : ℕ) :
    shiftPC P (shiftPC P i a) b = shiftPC P i (a + b) := by
  apply Fin.ext
  simp only [shiftPC]
  rw [Nat.mod_add_mod]
  simp [Nat.add_assoc]

lemma run_append (P : CyclicProgram) {n m : ℕ} {a b c : CyclicConfig P}
    (h : CyclicRun P n a b) (g : CyclicRun P m b c) : CyclicRun P (n + m) a c := by
  induction h with
  | zero => simpa using g
  | cons s r ih => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using CyclicRun.cons s (ih g)

/-- A one-hot word is read exactly once, and its actual appendant is put behind
all waiting material. The marker is advanced by the full word length. -/
theorem traverse_spike (P : CyclicProgram) (i : Fin P.period) (off len : ℕ)
    (hoff : off < len) (waiting : List Bool) :
    CyclicRun P len ⟨i, spike off len ++ waiting⟩
      ⟨shiftPC P i len, waiting ++ P.appendant (shiftPC P i off)⟩ := by
  let j := shiftPC P i off
  let n := len - off - 1
  have hlen : off + 1 + n = len := by dsimp [n]; omega
  have hzeros := cyclic_consume_zeros P i off (true :: List.replicate n false ++ waiting)
  have hone : CyclicStep P ⟨j, true :: (List.replicate n false ++ waiting)⟩
      ⟨advancePC P j, (List.replicate n false ++ waiting) ++ P.appendant j⟩ := by
    simpa using CyclicStep.read j true (List.replicate n false ++ waiting)
  have hlast := cyclic_consume_zeros P (advancePC P j) n (waiting ++ P.appendant j)
  have hlast' : CyclicRun P n ⟨advancePC P j, (List.replicate n false ++ waiting) ++ P.appendant j⟩
      ⟨shiftPC P (advancePC P j) n, waiting ++ P.appendant j⟩ := by
    simpa [List.append_assoc] using hlast
  have hrun := run_append P hzeros (CyclicRun.cons hone hlast')
  have hend : shiftPC P (advancePC P j) n = shiftPC P i len := by
    rw [shiftPC_advance, show n + 1 = 1 + n by omega, shift_add]
    congr 1
    omega
  have hcount : off + (n + 1) = len := by omega
  rw [hcount] at hrun
  simpa [spike, n, j, List.append_assoc, hend] using hrun

/-- The twelve fixed rows of Tables 1.1 and 1.2 in both halves. -/
theorem fixed_rows (N : ℕ) :
    lower N 0 = tape N 5 ∧ upper N 0 = tape N 6 ∧
    lower N 1 = tape N 1 ∧ upper N 1 = tape N 1 ∧
    lower N 2 = tape N 2 ∧ upper N 2 = tape N 2 ∧
    lower N 3 = tape N 3 ∧ upper N 3 = tape N 3 ∧
    lower N 4 = tape N 4 ∧ upper N 4 = tape N 4 ∧
    lower N 5 = tape N 5 ∧ upper N 5 = tape N 5 ∧
    lower N 6 = tape N 6 ∧ upper N 6 = tape N 6 ∧
    lower N 11 = tapePrime N 1 ∧ upper N 11 = tape N 1 ∧
    lower N 12 = tapePrime N 2 ∧ upper N 12 = tape N 2 ∧
    lower N 13 = tape N 3 ∧ upper N 13 = tape N 3 ∧
    lower N 14 = tape N 4 ∧ upper N 14 = tape N 4 ∧
    lower N 15 = tape N 5 ∧ upper N 15 = tape N 5 ∧
    lower N 16 = tape N 6 ∧ upper N 16 = tape N 6 := by
  simp [lower, upper]

theorem state_rows (N i : ℕ) (hi : i ≤ N) (hn : i ≠ N) :
    lower N (30 * i + 20) = state1prime N i false ∧
    upper N (30 * i + 20) = List.replicate (z N) false ++ state1prime N i true ∧
    lower N (30 * i + 25) = state1prime N i true ∧
    upper N (30 * i + 25) = List.replicate (z N) false ++ state1prime N i true ∧
    lower N (30 * i + 21) = state2 N i false ∧
    upper N (30 * i + 21) = state3 N i false ∧
    lower N (30 * i + 26) = state2 N i true ∧
    upper N (30 * i + 26) = state3 N i true := by
  have hd20 : (30 * i + 20) / 30 = i := by omega
  have hd25 : (30 * i + 25) / 30 = i := by omega
  have hd21 : (30 * i + 21) / 30 = i := by omega
  have hd26 : (30 * i + 26) / 30 = i := by omega
  have h25 : 30 * i + 5 ≠ 30 * N := by omega
  have h21 : 30 * i + 1 ≠ 30 * N := by omega
  have h26 : 30 * i + 6 ≠ 30 * N := by omega
  simp [lower, upper, nwH, Nat.add_mod, hd20, hd25, hd21, hd26, h25, h21, h26, hi, hn]

def marker (N : ℕ) (phase : Bool) : Fin (program N).period :=
  ⟨if phase then z N else 0, by
    dsimp [program, p, z, nwZ]; split <;> omega⟩

lemma marker_val (N : ℕ) (phase : Bool) :
    (marker N phase).val = if phase then z N else 0 := rfl

lemma selected_pc (N off : ℕ) (phase : Bool) (hoff : off < z N) :
    (shiftPC (program N) (marker N phase) off).val =
      (if phase then z N else 0) + off := by
  simp only [shiftPC, marker_val]
  apply Nat.mod_eq_of_lt
  dsimp [program, p]
  split <;> omega

lemma marker_full (N : ℕ) (phase : Bool) :
    shiftPC (program N) (marker N phase) (p N) = marker N phase := by
  apply Fin.ext
  cases phase <;> simp [shiftPC, marker_val, program, p, z, nwZ, Nat.mod_eq_of_lt,
    show 30 * N + 61 + (30 * N + 61) = 2 * (30 * N + 61) by omega]

lemma marker_half (N : ℕ) (phase : Bool) :
    shiftPC (program N) (marker N phase) (z N) = marker N (!phase) := by
  apply Fin.ext
  cases phase <;> simp [shiftPC, marker_val, program, p, z, nwZ, Nat.mod_eq_of_lt,
    show 30 * N + 61 + (30 * N + 61) = 2 * (30 * N + 61) by omega]

theorem selected_appendant (N off : ℕ) (phase : Bool) (hoff : off < z N) :
    (program N).appendant (shiftPC (program N) (marker N phase) off) =
      if phase then upper N off else lower N off := by
  change (if (shiftPC (program N) (marker N phase) off).val < z N then
    lower N (shiftPC (program N) (marker N phase) off).val else
    upper N ((shiftPC (program N) (marker N phase) off).val - z N)) = _
  rw [selected_pc N off phase hoff]
  cases phase <;> simp [hoff]

/-- Exact full-size Table 1.1 traversal, with an arbitrary waiting queue.
The input and output are the actual binary codewords, not abstract symbols. -/
theorem traverse_fixed_full (N k : ℕ) (phase : Bool) (waiting : List Bool)
    (hk : 1 ≤ k ∧ k ≤ 6) :
    CyclicRun (program N) (p N)
      ⟨marker N phase, tape N k ++ waiting⟩
      ⟨marker N phase, waiting ++ tape N k⟩ := by
  have hkz : k < z N := by dsimp [z, nwZ]; omega
  have hkp : k < p N := by dsimp [p, z, nwZ]; omega
  have ht := traverse_spike (program N) (marker N phase) k (p N) hkp waiting
  have he : (if phase then upper N k else lower N k) = tape N k := by
    rcases hk with ⟨ha, hb⟩
    interval_cases k <;> cases phase <;> simp [lower, upper]
  rw [selected_appendant N k phase hkz, he, marker_full] at ht
  exact ht

/-- The z-long counter toggles the marker and alternately emits the two
actual 2z-long marked counter codes. -/
theorem traverse_mu (N : ℕ) (phase : Bool) (waiting : List Bool) :
    CyclicRun (program N) (z N) ⟨marker N phase, mu N ++ waiting⟩
      ⟨marker N (!phase), waiting ++ tape N (if phase then 6 else 5)⟩ := by
  have hz : 0 < z N := by simp [z, nwZ]
  have ht := traverse_spike (program N) (marker N phase) 0 (z N) hz waiting
  rw [selected_appendant N 0 phase hz, marker_half] at ht
  cases phase <;> simpa [mu, word, lower, upper] using ht

def tapes (N : ℕ) (ks : List ℕ) : List Bool := ks.flatMap (tape N)

theorem traverse_fixed_many (N : ℕ) (ks : List ℕ) (phase : Bool)
    (waiting : List Bool) (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    CyclicRun (program N) (ks.length * p N)
      ⟨marker N phase, tapes N ks ++ waiting⟩
      ⟨marker N phase, waiting ++ tapes N ks⟩ := by
  induction ks generalizing waiting with
  | nil => simpa [tapes] using CyclicRun.zero (⟨marker N phase, waiting⟩ : CyclicConfig (program N))
  | cons k ks ih =>
    have hfirst := traverse_fixed_full N k phase (tapes N ks ++ waiting) (hk k (by simp))
    have htail := ih (waiting ++ tape N k) (by
      intro x hx; exact hk x (by simp [hx]))
    have htail' : CyclicRun (program N) (ks.length * p N)
      ⟨marker N phase, (tapes N ks ++ waiting) ++ tape N k⟩
      ⟨marker N phase, (waiting ++ tape N k) ++ tapes N ks⟩ := by
      simpa [List.append_assoc] using htail
    have hrun := run_append (program N) hfirst htail'
    simpa [tapes, List.flatMap_cons, List.append_assoc, Nat.succ_mul, Nat.add_comm] using hrun

/-- Table 1.1 state row, including its z-zero prefix in the second half. -/
theorem traverse_state1 (N i : ℕ) (flag phase : Bool) (waiting : List Bool)
    (hi : i ≤ N) (hn : i ≠ N) :
    CyclicRun (program N) (p N)
      ⟨marker N phase, state1 N i flag ++ waiting⟩
      ⟨marker N phase, waiting ++
        (if phase then List.replicate (z N) false ++ state1prime N i true
         else state1prime N i flag)⟩ := by
  let off := 30 * i + if flag then 25 else 20
  have hoff : off < z N := by dsimp [off, z, nwZ]; split <;> omega
  have hlen : off < p N := by dsimp [p]; omega
  have ht := traverse_spike (program N) (marker N phase) off (p N) hlen waiting
  rw [selected_appendant N off phase hoff, marker_full] at ht
  have hr := state_rows N i hi hn
  cases flag <;> cases phase <;>
    simpa [off, state1, word, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1] using ht

def counterOutput (N : ℕ) : ℕ → Bool → List Bool
  | 0, _ => []
  | n + 1, phase => tape N (if phase then 6 else 5) ++ counterOutput N n (!phase)

theorem traverse_counters (N n : ℕ) (phase : Bool) (waiting : List Bool) :
    CyclicRun (program N) (n * z N)
      ⟨marker N phase, (List.replicate n (mu N)).flatten ++ waiting⟩
      ⟨marker N (if n % 2 = 0 then phase else !phase), waiting ++ counterOutput N n phase⟩ := by
  induction n generalizing phase waiting with
  | zero => simp [counterOutput, CyclicRun.zero]
  | succ n ih =>
    have hfirst := traverse_mu N phase ((List.replicate n (mu N)).flatten ++ waiting)
    have htail := ih (!phase) (waiting ++ tape N (if phase then 6 else 5))
    have htail' : CyclicRun (program N) (n * z N)
      ⟨marker N (!phase), ((List.replicate n (mu N)).flatten ++ waiting) ++
        tape N (if phase then 6 else 5)⟩
      ⟨marker N (if n % 2 = 0 then !phase else !!phase),
        (waiting ++ tape N (if phase then 6 else 5)) ++ counterOutput N n (!phase)⟩ := by
      simpa [List.append_assoc] using htail
    have hrun := run_append (program N) hfirst htail'
    have hp : (if n % 2 = 0 then !phase else !!phase) =
        (if (n + 1) % 2 = 0 then phase else !phase) := by
      have h2 : ((n + 1) % 2 = 0) ↔ ¬ n % 2 = 0 := by omega
      by_cases h : n % 2 = 0 <;> cases phase <;> simp [h, h2]
    rw [hp] at hrun
    simpa [List.replicate_succ, counterOutput, Nat.succ_mul, List.append_assoc,
      Nat.add_comm] using hrun

/-- Complete first pass from a nonhalting ordinary state, followed by
arbitrary full-size Table 1.1 objects and n unmarked counter units. -/
theorem table11_pass (N i n : ℕ) (ks : List ℕ) (hi : i ≤ N) (hn : i ≠ N)
    (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    CyclicRun (program N) (p N + ks.length * p N + n * z N)
      ⟨marker N false, state1 N i false ++ tapes N ks ++
        (List.replicate n (mu N)).flatten⟩
      ⟨marker N (if n % 2 = 0 then false else true),
        state1prime N i false ++ tapes N ks ++ counterOutput N n false⟩ := by
  let counters := (List.replicate n (mu N)).flatten
  have hs := traverse_state1 N i false false (tapes N ks ++ counters) hi hn
  have hs' : CyclicRun (program N) (p N)
    ⟨marker N false, state1 N i false ++ (tapes N ks ++ counters)⟩
    ⟨marker N false, tapes N ks ++ (counters ++ state1prime N i false)⟩ := by
    simpa [List.append_assoc] using hs
  have ht := traverse_fixed_many N ks false (counters ++ state1prime N i false) hk
  have ht' : CyclicRun (program N) (ks.length * p N)
    ⟨marker N false, tapes N ks ++ (counters ++ state1prime N i false)⟩
    ⟨marker N false, counters ++ (state1prime N i false ++ tapes N ks)⟩ := by
    simpa [List.append_assoc] using ht
  have hc := traverse_counters N n false (state1prime N i false ++ tapes N ks)
  have hall := run_append (program N) (run_append (program N) hs' ht') hc
  simpa [counters, List.append_assoc] using hall

def marker10 (N : ℕ) (phase : Bool) : Fin (program N).period :=
  shiftPC (program N) (marker N phase) 10

lemma marker10_val (N : ℕ) (phase : Bool) :
    (marker10 N phase).val = (if phase then z N else 0) + 10 := by
  exact selected_pc N 10 phase (by simp [z, nwZ])

lemma selected10_appendant (N k : ℕ) (phase : Bool) (hk : k ≤ 6) :
    (program N).appendant (shiftPC (program N) (marker10 N phase) k) =
      if phase then upper N (k + 10) else lower N (k + 10) := by
  rw [marker10, shift_add, selected_appendant N (10 + k) phase (by
    dsimp [z, nwZ]; omega)]
  simp [Nat.add_comm]

lemma marker10_full (N : ℕ) (phase : Bool) :
    shiftPC (program N) (marker10 N phase) (p N) = marker10 N phase := by
  apply Fin.ext
  simp only [shiftPC, marker10_val, program]
  rw [Nat.add_mod_right]
  apply Nat.mod_eq_of_lt
  dsimp [p, z, nwZ]
  split <;> omega

/-- All six fixed rows of Table 1.2, including the shortening of a/b
at marker 10 and the unchanged marked codes in either half. -/
theorem traverse_test_fixed (N k : ℕ) (phase : Bool) (waiting : List Bool)
    (hk : 1 ≤ k ∧ k ≤ 6) :
    CyclicRun (program N) (p N)
      ⟨marker10 N phase, tape N k ++ waiting⟩
      ⟨marker10 N phase, waiting ++
        (if !phase && (k = 1 || k = 2) then tapePrime N k else tape N k)⟩ := by
  have hkp : k < p N := by dsimp [p, z, nwZ]; omega
  have ht := traverse_spike (program N) (marker10 N phase) k (p N) hkp waiting
  rw [selected10_appendant N k phase hk.2, marker10_full] at ht
  rcases hk with ⟨ha, hb⟩
  interval_cases k <;> cases phase <;>
    simpa [tape, word, lower, upper] using ht

/-- The counter test consumes a 2z+10 state code and enters Stage 2 or 3.
The latter word is the shorter Table 3.1 encoding, not a 2z code. -/
theorem traverse_state1prime (N i : ℕ) (flag phase : Bool) (waiting : List Bool)
    (hi : i ≤ N) (hn : i ≠ N) :
    CyclicRun (program N) (p N + 10)
      ⟨marker N phase, state1prime N i flag ++ waiting⟩
      ⟨shiftPC (program N) (marker N phase) 10,
        waiting ++ (if phase then state3 N i flag else state2 N i flag)⟩ := by
  let off := 30 * i + if flag then 26 else 21
  have hoff : off < z N := by dsimp [off, z, nwZ]; split <;> omega
  have hlen : off < p N + 10 := by dsimp [p]; omega
  have ht := traverse_spike (program N) (marker N phase) off (p N + 10) hlen waiting
  rw [selected_appendant N off phase hoff, ← shift_add, marker_full] at ht
  have hr := state_rows N i hi hn
  cases flag <;> cases phase <;>
    simpa [off, state1prime, word, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
      hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2] using ht

/-- If the one selected position is not the distinguished instruction, no
strict prefix of the legal one-hot traversal fires it. -/
theorem spike_no_halt (P : CyclicProgram) (i h : Fin P.period) (off len : ℕ)
    (hoff : off < len) (waiting : List Bool)
    (hsafe : shiftPC P i off ≠ h) :
    ∀ k < len, ∀ c, CyclicRun P k ⟨i, spike off len ++ waiting⟩ c → ¬ Fires P h c := by
  intro k hk c run
  apply no_firing_while_consuming P h i (spike off len) waiting _ run
  · simpa [spike_length off len hoff] using hk
  · intro j hj t hjt
    have hjlen : j < len := by simpa [spike_length off len hoff] using hj
    have htrue : (spike off len)[j] = true := by
      have hh := List.drop_eq_getElem_cons hj
      rw [hh] at hjt
      exact (List.cons.inj hjt).1
    have he := spike_true_index off len j hoff hj htrue
    subst j
    intro heq
    apply hsafe
    apply Fin.ext
    exact heq

/-- Table 1.1 followed immediately by its state test: parity of the
counter selects the Stage 2 versus Stage 3 state code. -/
theorem table11_then_test (N i n : ℕ) (ks : List ℕ) (hi : i ≤ N) (hn : i ≠ N)
    (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    CyclicRun (program N) (p N + ks.length * p N + n * z N + (p N + 10))
      ⟨marker N false, state1 N i false ++ tapes N ks ++
        (List.replicate n (mu N)).flatten⟩
      ⟨marker10 N (if n % 2 = 0 then false else true),
        (tapes N ks ++ counterOutput N n false) ++
          (if n % 2 = 0 then state2 N i false else state3 N i false)⟩ := by
  have hpass := table11_pass N i n ks hi hn hk
  let phase := if n % 2 = 0 then false else true
  have htest := traverse_state1prime N i false phase
    (tapes N ks ++ counterOutput N n false) hi hn
  have hpass' : CyclicRun (program N) (p N + ks.length * p N + n * z N)
    ⟨marker N false, state1 N i false ++ tapes N ks ++
      (List.replicate n (mu N)).flatten⟩
    ⟨marker N phase, state1prime N i false ++ (tapes N ks ++ counterOutput N n false)⟩ := by
    simpa [phase, List.append_assoc] using hpass
  have hrun := run_append (program N) hpass' htest
  by_cases h : n % 2 = 0 <;> simpa [phase, marker10, h] using hrun

def halt (N : ℕ) : Fin (program N).period :=
  ⟨nwH N, by dsimp [program, p, z, nwH, nwZ]; omega⟩

theorem fixed_no_halt (N k len : ℕ) (phase : Bool) (waiting : List Bool)
    (hk : k ≤ 16) (hlen : k < len) :
    ∀ j < len, ∀ c, CyclicRun (program N) j
      ⟨marker N phase, spike k len ++ waiting⟩ c → ¬ Fires (program N) (halt N) c := by
  apply spike_no_halt _ _ _ _ _ hlen
  intro he
  have hv := congrArg Fin.val he
  rw [selected_pc N k phase (by dsimp [z, nwZ]; omega)] at hv
  dsimp [halt, nwH, z, nwZ] at hv
  cases phase <;> simp at hv <;> omega

theorem state1_no_halt (N i : ℕ) (flag phase : Bool) (waiting : List Bool)
    (hi : i ≤ N) (hn : i ≠ N) :
    ∀ j < p N, ∀ c, CyclicRun (program N) j
      ⟨marker N phase, state1 N i flag ++ waiting⟩ c → ¬ Fires (program N) (halt N) c := by
  let off := 30 * i + if flag then 25 else 20
  have hoff : off < z N := by dsimp [off, z, nwZ]; split <;> omega
  have hlen : off < p N := by dsimp [p]; omega
  have hs : shiftPC (program N) (marker N phase) off ≠ halt N := by
    intro he
    have hv := congrArg Fin.val he
    rw [selected_pc N off phase hoff] at hv
    dsimp [off, halt, nwH, z, nwZ] at hv
    cases flag <;> cases phase <;> simp at hv <;> omega
  simpa [state1, word, off] using spike_no_halt (program N) (marker N phase)
    (halt N) off (p N) hlen waiting hs

theorem state1prime_no_halt (N i : ℕ) (flag phase : Bool) (waiting : List Bool)
    (hi : i ≤ N) :
    ∀ j < p N + 10, ∀ c, CyclicRun (program N) j
      ⟨marker N phase, state1prime N i flag ++ waiting⟩ c → ¬ Fires (program N) (halt N) c := by
  let off := 30 * i + if flag then 26 else 21
  have hoff : off < z N := by dsimp [off, z, nwZ]; split <;> omega
  have hlen : off < p N + 10 := by dsimp [p]; omega
  have hs : shiftPC (program N) (marker N phase) off ≠ halt N := by
    intro he
    have hv := congrArg Fin.val he
    rw [selected_pc N off phase hoff] at hv
    dsimp [off, halt, nwH, z, nwZ] at hv
    cases flag <;> cases phase <;> simp at hv <;> omega
  simpa [state1prime, word, off] using spike_no_halt (program N) (marker N phase)
    (halt N) off (p N + 10) hlen waiting hs

/-- The marked-state Table 1.1 row remains valid even for the state numbered N:
only the ordinary-state lower row is reserved for halting. -/
theorem marked_state_rows_halt (N : ℕ) :
    lower N (30 * N + 25) = state1prime N N true ∧
    lower N (30 * N + 21) = state2 N N false ∧
    lower N (30 * N + 26) = state2 N N true := by
  have h25 : 30 * N + 5 ≠ 30 * N := by omega
  have h21 : 30 * N + 1 ≠ 30 * N := by omega
  have h26 : 30 * N + 6 ≠ 30 * N := by omega
  have hd25 : (30 * N + 25) / 30 = N := by omega
  have hd21 : (30 * N + 21) / 30 = N := by omega
  have hd26 : (30 * N + 26) / 30 = N := by omega
  simp [lower, nwH, Nat.add_mod, h25, h21, h26, hd25, hd21, hd26]

theorem test_fixed_no_halt (N k : ℕ) (phase : Bool) (waiting : List Bool)
    (hk : 1 ≤ k ∧ k ≤ 6) :
    ∀ j < p N, ∀ c, CyclicRun (program N) j
      ⟨marker10 N phase, tape N k ++ waiting⟩ c → ¬ Fires (program N) (halt N) c := by
  have hkz : 10 + k < z N := by dsimp [z, nwZ]; omega
  have hklen : k < p N := by dsimp [p, z, nwZ]; omega
  have hs : shiftPC (program N) (marker10 N phase) k ≠ halt N := by
    intro he
    have hv := congrArg Fin.val he
    rw [marker10, shift_add, selected_pc N (10 + k) phase hkz] at hv
    dsimp [halt, nwH, z, nwZ] at hv
    cases phase <;> simp at hv <;> omega
  simpa [tape, word] using spike_no_halt (program N) (marker10 N phase)
    (halt N) k (p N) hklen waiting hs

theorem reserved_halt_row (N : ℕ) : lower N (nwH N) = state1 N N false := by
  simp [lower, nwH]

#print axioms test_fixed_no_halt
#print axioms reserved_halt_row
#print axioms state1prime_no_halt
#print axioms marked_state_rows_halt
#print axioms fixed_no_halt
#print axioms state1_no_halt
#print axioms table11_then_test
#print axioms table11_pass
#print axioms traverse_fixed_many
#print axioms traverse_test_fixed
#print axioms traverse_state1prime
#print axioms spike_no_halt
#print axioms traverse_counters
#print axioms traverse_state1
#print axioms traverse_fixed_full
#print axioms traverse_mu
#print axioms traverse_spike
#print axioms fixed_rows
#print axioms state_rows

end Pcp5Lean.Simulation.Stage1
