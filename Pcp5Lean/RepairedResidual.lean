import Pcp5Lean.RepairedHalting

/-! Positional safety for the actual residual queue, including the marked
counter words exposed when an even counter prefix is consumed before halt. -/
namespace Pcp5Lean.Simulation.RepairedResidual
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3 Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation.DoublingRepair
open Pcp5Lean.Simulation.StructuralFifo Pcp5Lean.Simulation.StructuralPrefixInvariant
open Pcp5Lean.Simulation.StructuralWrapHandoff Pcp5Lean.Simulation.StructuralRepairedBoundary
open Pcp5Lean.Simulation.RepairedReachableCuts
open Section2StructuralNumbered Section2Halting

def Objects6 (z : ℕ) (w : List Bool) : Prop :=
  w.length % z = 0 ∧ ∀ k (hk : k < w.length), w[k] = true → k % z ≤ 6

theorem objects6_append (z : ℕ) {u v : List Bool} (hu : Objects6 z u) (hv : Objects6 z v) :
    Objects6 z (u ++ v) := by
  obtain ⟨huLen, huOne⟩ := hu
  obtain ⟨hvLen, hvOne⟩ := hv
  constructor
  · simp [List.length_append, Nat.add_mod, huLen, hvLen]
  · intro k hk ht
    by_cases hku : k < u.length
    · have ht' : u[k] = true := by simpa [List.getElem_append_left hku] using ht
      exact huOne k hku ht'
    · have hle : u.length ≤ k := by omega
      have hvk : k - u.length < v.length := by simp only [List.length_append] at hk; omega
      have ht' : v[k - u.length] = true := by
        simpa [List.getElem_append_right hle] using ht
      have hv' := hvOne (k - u.length) hvk ht'
      have heq : k = u.length + (k - u.length) := by omega
      rw [heq, Nat.add_mod, huLen, Nat.zero_add, Nat.mod_mod]
      exact hv'

theorem objects6_spike (z n : ℕ) (hz : 7 ≤ z) (hn : n ≤ 6)
    (mult : ℕ) (hm : 0 < mult) : Objects6 z (spike n (mult*z)) := by
  have hlt : n < mult*z := by nlinarith
  constructor
  · rw [spike_length n (mult*z) hlt]; simp
  · intro k hk ht
    have hkn := spike_true_index n (mult*z) k hlt hk ht
    rw [hkn, Nat.mod_eq_of_lt (by omega)]
    exact hn

theorem objects6_tapes (N : ℕ) (ks : List ℕ) (hk : ∀ k ∈ ks, k ≤ 6) :
    Objects6 (z N) (tapes N ks) := by
  induction ks with
  | nil => simp [tapes, Objects6]
  | cons k ks ih =>
    simp only [tapes, List.flatMap_cons]
    apply objects6_append
    · simpa [tape, Stage1.word, p] using objects6_spike (z N) k (by dsimp [z,nwZ]; omega)
        (hk k (by simp)) 2 (by omega)
    · exact ih (by intro x hx; exact hk x (by simp [hx]))

theorem objects6_symbols (N : ℕ) (bs : List Bool) : Objects6 (z N) (symbols N bs) := by
  induction bs with
  | nil => simp [symbols, Objects6]
  | cons b bs ih =>
    simp only [symbols, List.flatMap_cons]
    apply objects6_append
    · cases b <;> simpa [symbol, tape, Stage1.word, p] using
        objects6_spike (z N) _ (by dsimp [z,nwZ]; omega) (by omega) 2 (by omega)
    · exact ih

theorem objects6_counters (N n : ℕ) : Objects6 (z N) (counters N n) := by
  induction n with
  | zero => simp [counters, Objects6]
  | succ n ih =>
    simp only [counters, List.replicate_succ, List.flatten_cons] at *
    apply objects6_append
    · simpa [mu, Stage1.word] using objects6_spike (z N) 0 (by dsimp [z,nwZ]; omega)
        (by omega) 1 (by omega)
    · exact ih

/-- After the state bit fires, all old residual words, including keys 5/6,
are consumed without firing the halt row a second time. -/
theorem residual6_position_safe (P : CyclicProgram) (h : Fin P.period)
    (z : ℕ) (w : List Bool) (hp : P.period = 2*z)
    (hhlo : 6 < h.val) (hhhi : h.val < z) (safe : Objects6 z w) :
    let r := List.replicate (2*z-h.val-1) false ++ w
    ∀ k < r.length, ∀ t, r.drop k = true :: t →
      ((advancePC P h).val + k) % P.period ≠ h.val := by
  dsimp only
  have hinc : (advancePC P h).val = h.val + 1 := by
    simp only [advancePC]
    apply Nat.mod_eq_of_lt
    omega
  let n := 2*z-h.val-1
  intro k hk t hdrop heq
  have hbit : (List.replicate (2*z-h.val-1) false ++ w)[k] = true := by
    have hd := List.drop_eq_getElem_cons hk
    rw [hd] at hdrop
    exact (List.cons.inj hdrop).1
  by_cases hkn : k < n
  · have hf : (List.replicate (2*z-h.val-1) false ++ w)[k] = false := by
      rw [List.getElem_append_left (by simpa [n] using hkn)]
      simp
    rw [hf] at hbit
    contradiction
  · have hle : n ≤ k := by omega
    have hob : k-n < w.length := by simp only [List.length_append, List.length_replicate] at hk; omega
    have ht : w[k-n] = true := by
      rw [List.getElem_append_right (by simp [n]; omega)] at hbit
      simpa [n] using hbit
    have hsafe := safe.2 (k-n) hob ht
    have hmod : (k-n) % z = h.val := by
      have heq0 : (h.val+1+k) % (2*z) = h.val := by simpa only [hinc, hp] using heq
      have heq' := congrArg (fun a : ℕ => a % z) heq0
      rw [Nat.mod_mod_of_dvd _ (by exact dvd_mul_left z 2 : z ∣ 2*z),
        Nat.mod_eq_of_lt hhhi] at heq'
      have heq2 : h.val+1+k = 2*z+(k-n) := by dsimp [n]; omega
      rw [heq2] at heq'
      simpa [Nat.add_mod] using heq'
    omega

/-- Explicit firing configuration and residual no-refiring from a front
final-state object, including arbitrary marked-key waiting material. -/
theorem final_state_residual (N : ℕ) (rules : Rules) (waiting : List Bool)
    (safe : Objects6 (z N) waiting) :
    let P := DoublingRepair.program N rules
    let h := DoublingRepair.halt N rules
    let r := List.replicate (p N - nwH N - 1) false ++ waiting
    SafeRun P h (nwH N) ⟨Stage1.marker N false, state1 N N false ++ waiting⟩
      ⟨h, true :: r⟩ ∧
    Fires P h ⟨h, true :: r⟩ ∧
    CyclicStep P ⟨h, true :: r⟩ ⟨advancePC P h, r ++ P.appendant h⟩ ∧
    ∀ j < r.length, ∀ e, CyclicRun P j ⟨advancePC P h, r ++ P.appendant h⟩ e → ¬ Fires P h e := by
  dsimp only
  let P := DoublingRepair.program N rules
  let h := DoublingRepair.halt N rules
  let r := List.replicate (p N - nwH N - 1) false ++ waiting
  have hp : shiftPC P (Stage1.marker N false) (nwH N) = h := by
    apply Fin.ext
    change (shiftPC (Stage1.program N) (Stage1.marker N false) (nwH N)).val = nwH N
    simpa using selected_pc N (nwH N) false (by dsimp [nwH,z,nwZ]; omega)
  have run := cyclic_consume_zeros P (Stage1.marker N false) (nwH N) (true :: r)
  rw [hp] at run
  have run' : CyclicRun P (nwH N) ⟨Stage1.marker N false, state1 N N false ++ waiting⟩
      ⟨h, true :: r⟩ := by
    simpa [state1, Stage1.word, spike, nwH, r, List.append_assoc] using run
  have prior : ∀ j < nwH N, ∀ d,
      CyclicRun P j ⟨Stage1.marker N false, state1 N N false ++ waiting⟩ d → ¬ Fires P h d := by
    intro j hj d pref fire
    have pc := cyclic_run_pc P pref
    have eq := congrArg Fin.val fire.1
    change d.pc.val = nwH N at eq
    have small : j < p N := by dsimp [p,z,nwZ,nwH] at *; omega
    change d.pc.val = (0+j) % p N at pc
    simp only [zero_add, Nat.mod_eq_of_lt small] at pc
    omega
  refine ⟨safe_of_prefix P h run' prior, ⟨rfl, r, rfl⟩, ?_, ?_⟩
  · simpa [r, List.append_assoc] using (CyclicStep.read (P := P) h true r)
  · intro j hj d rd
    apply no_firing_while_consuming P h (advancePC P h) r (P.appendant h) ?_ rd hj
    have safePos := residual6_position_safe P h (z N) waiting rfl
      (by change 6 < nwH N; dsimp [nwH]; omega)
      (by change nwH N < z N; dsimp [nwH,z,nwZ]; omega) (by simpa [List.append_assoc] using safe)
    have hv : h.val = nwH N := rfl
    simpa [r, p, hv] using safePos

/-- Every valid final boundary reaches its first firing with a positionally
safe actual residual queue, including the marked counters of prefix cuts. -/
theorem final_cut_safe_residual {m k : ℕ} (H : HaltingMachine m k) (x : Cut m k)
    (valid : Valid x) (finalState : (numbered x).1 = final) :
    ∃ t r, SafeRun (DoublingRepair.program (N m k) (rulesOf H))
      (DoublingRepair.halt (N m k) (rulesOf H)) t (configOf H x)
      ⟨DoublingRepair.halt (N m k) (rulesOf H), true :: r⟩ ∧
      ∀ j < r.length, ∀ e,
        CyclicRun (DoublingRepair.program (N m k) (rulesOf H)) j
          ⟨advancePC (DoublingRepair.program (N m k) (rulesOf H))
            (DoublingRepair.halt (N m k) (rulesOf H)),
            r ++ (DoublingRepair.program (N m k) (rulesOf H)).appendant
              (DoublingRepair.halt (N m k) (rulesOf H))⟩ e →
        ¬ Fires (DoublingRepair.program (N m k) (rulesOf H))
          (DoublingRepair.halt (N m k) (rulesOf H)) e := by
  have keys (xs : List Bool) : tapes (N m k) (initialKeys xs) = symbols (N m k) xs := by
    simp only [tapes, initialKeys, symbols, List.flatMap_map]
    rfl
  cases x with
  | old x =>
    cases x with
    | stateFirst x =>
      cases x with
      | mk q left right c =>
        change q = final at finalState
        subst q
        have safe := objects6_append (z (N m k)) (objects6_symbols (N m k) left)
          (objects6_append (z (N m k)) (objects6_counters (N m k) c) (objects6_symbols (N m k) right))
        have h := final_state_residual (N m k) (rulesOf H)
          (symbols (N m k) left ++ counters (N m k) c ++ symbols (N m k) right) (by simpa [List.append_assoc] using safe)
        refine ⟨nwH (N m k), _, ?_, h.2.2.2⟩
        simpa [configOf, StructuralReachableCuts.queueConfig, config, data, interConfig, freshInter,
          keys, mixedWords, List.flatMap_replicate, counters, N, List.append_assoc] using h.1
    | counterPrefix x =>
      cases x with
      | mk q left right c =>
        change q = final at finalState
        subst q
        have even : c % 2 = 0 := by
          have ev := physical_capacity_even (data ⟨final, left, right, c⟩)
            valid.1.2.1 valid.1.2.2.2.2
          simpa [data, freshInter] using ev
        have count := stage11_mixed_repaired (N m k) (rulesOf H) (List.replicate c true) false
          (symbols (N m k) right ++ state1 (N m k) (N m k) false ++ symbols (N m k) left)
        have phase : mixedPhase (List.replicate c true) false = false := by
          simp [mixedPhase_parity, liveCount, even]
        rw [phase] at count
        let marked := mixedKeys (List.replicate c true) false
        have mSafe : Objects6 (z (N m k)) (tapes (N m k) marked) :=
          objects6_tapes (N m k) marked (by intro key hk; have := mixedKeys_valid (List.replicate c true) false key hk; omega)
        have preRun := symbols_zero_repaired (N m k) (rulesOf H) right
          (state1 (N m k) (N m k) false ++ symbols (N m k) left ++ tapes (N m k) marked)
        have waitSafe := objects6_append (z (N m k)) (objects6_symbols (N m k) left)
          (objects6_append (z (N m k)) mSafe (objects6_symbols (N m k) right))
        have last := final_state_residual (N m k) (rulesOf H)
          (symbols (N m k) left ++ tapes (N m k) marked ++ symbols (N m k) right) (by simpa [List.append_assoc] using waitSafe)
        have joined := safe_append _ _ count (by simpa [marked, List.append_assoc] using preRun)
        have all := safe_append _ _ joined (by simpa [marked, List.append_assoc] using last.1)
        refine ⟨mixedTime (N m k) (List.replicate c true) + right.length * p (N m k) +
          nwH (N m k), _, ?_, last.2.2.2⟩
        simpa [configOf, StructuralReachableCuts.queueConfig, prefixConfig, mixedWords,
          List.flatMap_replicate, counters, N, List.append_assoc] using all
  | tapePrefix x =>
    cases x with
    | mk q left right c =>
      change q = final at finalState
      subst q
      have first := symbols_zero_repaired (N m k) (rulesOf H) right
        (state1 (N m k) (N m k) false ++ symbols (N m k) left ++ counters (N m k) c)
      have safe := objects6_append (z (N m k)) (objects6_symbols (N m k) left)
        (objects6_append (z (N m k)) (objects6_counters (N m k) c) (objects6_symbols (N m k) right))
      have last := final_state_residual (N m k) (rulesOf H)
        (symbols (N m k) left ++ counters (N m k) c ++ symbols (N m k) right) (by simpa [List.append_assoc] using safe)
      have all := safe_append _ _ first (by simpa [List.append_assoc] using last.1)
      refine ⟨right.length * p (N m k) + nwH (N m k), _, ?_, last.2.2.2⟩
      simpa [configOf, tapePrefixConfig, N, List.append_assoc] using all

/-- A halting source run yields its first halt firing with the real old
residual queue protected from refiring until that queue is consumed. -/
theorem source_halt_with_safe_residual {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k+1)))
    (h : ∃ n d, Section2TerminalReachability.sourceRun H n
      (Section2Initialization.ordinaryStart H.machine input) = some d ∧
      Section2Halting.sourceNext H d = none) :
    ∃ t r, SafeRun (DoublingRepair.program (N m k) (rulesOf H))
      (DoublingRepair.halt (N m k) (rulesOf H)) t
      (configOf H (.old (.stateFirst (seedLayout H input))))
      ⟨DoublingRepair.halt (N m k) (rulesOf H), true :: r⟩ ∧
      ∀ j < r.length, ∀ e,
        CyclicRun (DoublingRepair.program (N m k) (rulesOf H)) j
          ⟨advancePC (DoublingRepair.program (N m k) (rulesOf H))
            (DoublingRepair.halt (N m k) (rulesOf H)),
            r ++ (DoublingRepair.program (N m k) (rulesOf H)).appendant
              (DoublingRepair.halt (N m k) (rulesOf H))⟩ e →
        ¬ Fires (DoublingRepair.program (N m k) (rulesOf H))
          (DoublingRepair.halt (N m k) (rulesOf H)) e := by
  obtain ⟨n, target, run, stop⟩ := (Section2StructuralNumbered.compiler_correct H input).2.2.1.mp h
  obtain ⟨x, reach, eq⟩ := reachable_of_numbered H input n target run
  have nonempty : target.2 ≠ [] := run_nonempty H n _ _ (start_nonempty H input) run
  have fin : target.1 = final := (next_none_iff H target nonempty).1 stop
  obtain ⟨valid, _, t, first⟩ := reachable_sound H input reach
  obtain ⟨u, r, last, safe⟩ := final_cut_safe_residual H x valid (by simpa [eq] using fin)
  exact ⟨t+u, r, safe_append _ _ first last, safe⟩

end Pcp5Lean.Simulation.RepairedResidual
