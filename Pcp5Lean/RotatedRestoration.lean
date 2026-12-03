import Pcp5Lean.RotatedPrefix

/-! Stage 3 restoration with a counter block before the selected tape cell. -/
namespace Pcp5Lean.Simulation.Stage32
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage2
open Pcp5Lean.Simulation.Stage3

/-- The least-capacity loop invariant derives the lower exit marker and all
counter outputs, even when the counter block precedes the selected cell. The
Stage 3 entrance is still a premise: this theorem does not assert reachability
of this particular interleaving. -/
theorem interleaved_least_capacity_one (N i t : ℕ) (rules : Rules)
    (input : List Bool) (e : LoopData) (read written : Bool) (before after : List ℕ)
    (hne : input ≠ [])
    (hr : Reentries N (initialData input (initialCapacity input)) t e)
    (one : liveCount e.counters = 1)
    (hi : 1 ≤ i ∧ i ≤ N)
    (hb : ∀ k ∈ before, 3 ≤ k ∧ k ≤ 4)
    (ha : ∀ k ∈ after, 3 ≤ k ∧ k ≤ 4)
    (hw : (rules i read).write = .one written) :
    SafeRun (program N rules) (halt N rules)
      (stateLen N i (reentryFlag e.flag e.phase) +
        (before ++ mixedKeys e.counters e.phase ++ (if read then 2 else 1) :: after).length * p N +
        padding N i (reentryFlag e.flag e.phase))
      ⟨Stage1.marker10 N true, state3 N i (reentryFlag e.flag e.phase) ++ testObjects N
        (before ++ mixedKeys e.counters e.phase ++ (if read then 2 else 1) :: after) true⟩
      ⟨Stage1.marker N false, symbols N (before.map keySymbol) ++
        counters N (initialCapacity input) ++ symbol N written ++
        state1 N (rules i read).target false ++ symbols N (after.map keySymbol)⟩ := by
  have counter := initial_least_capacity_no_muprime N input hne t e hr one
  have validbefore : ∀ k ∈ before ++ mixedKeys e.counters e.phase, 3 ≤ k ∧ k ≤ 6 := by
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · have h := hb k hk; omega
    · rw [counter.2.1] at hk
      simp only [List.mem_replicate] at hk
      omega
  have validafter : ∀ k ∈ after, 3 ≤ k ∧ k ≤ 6 := by
    intro k hk
    have h := ha k hk
    omega
  have allvalid : ∀ k ∈ before ++ mixedKeys e.counters e.phase ++
      (if read then 2 else 1) :: after, 1 ≤ k ∧ k ≤ 6 := by
    intro k hk
    simp only [List.mem_append, List.mem_cons] at hk
    rcases hk with (hk | hk) | rfl | hk
    · have h := hb k hk; omega
    · rw [counter.2.1] at hk
      simp only [List.mem_replicate] at hk
      omega
    · cases read <;> simp
    · have h := ha k hk; omega
  have h := table31_sweep_extended N i rules (reentryFlag e.flag e.phase)
    (before ++ mixedKeys e.counters e.phase ++ (if read then 2 else 1) :: after) hi allvalid
  rw [outputs_unique_selected] at h
  rw [restored_outputs N i rules (reentryFlag e.flag e.phase) _ validbefore,
    restored_outputs N i rules (reentryFlag e.flag e.phase) _ validafter] at h
  have hbefore : restoredObjects N (before ++ mixedKeys e.counters e.phase) =
      symbols N (before.map keySymbol) ++ counters N (initialCapacity input) := by
    simp only [restoredObjects, List.flatMap_append]
    change restoredObjects N before ++ restoredObjects N (mixedKeys e.counters e.phase) = _
    rw [restored_symbols N before hb, counter.2.2]
  rw [hbefore, restored_symbols N after ha,
    one_write_action N i rules (reentryFlag e.flag e.phase) read written hw] at h
  simpa [List.append_assoc] using h

/-- On even prefix parity, both blocks halve exactly. Neither is silently
converted into a homogeneous live block. -/
theorem even_prefix_counter_arithmetic (front back : List Bool)
    (hf : liveCount front % 2 = 0) (hb : liveCount back % 2 = 0) :
    liveCount (nextCounters front false) = liveCount front / 2 ∧
    liveCount (nextCounters back false) = liveCount back / 2 ∧
    (nextCounters front false).length = front.length ∧
    (nextCounters back false).length = back.length := by
  exact ⟨nextCounters_even_count front false hf, nextCounters_even_count back false hb,
    nextCounters_length front false, nextCounters_length back false⟩

/-- The restoration claim fails for an upper-marker singleton, even at the
least possible capacity. In particular the missing key-6 row erases it. -/
theorem upper_singleton_obstruction (N : ℕ) :
    initialCapacity [false] = 1 ∧
    mixedKeys [true] true = [6] ∧
    restoredObjects N (mixedKeys [true] true) = [] ∧
    restoredObjects N (mixedKeys [true] true) ≠ counters N 1 := by
  refine ⟨by decide, rfl, rfl, ?_⟩
  simp [restoredObjects, restoredObject, mixedKeys, counters, mu, word, spike, z, nwZ]

/-- The marker after the first even-counter pass is controlled by the full
rotated tape, not by the counter parity. In particular an odd clean tape
forces upper-marker re-entry. -/
theorem rotated_clean_tape_marker (pre post : List Bool) :
    endPhase (initialKeys post ++ initialKeys pre) false =
      if (post.length + pre.length) % 2 = 0 then false else true := by
  have keys : initialKeys post ++ initialKeys pre = initialKeys (post ++ pre) := by
    simp [initialKeys, List.map_append]
  rw [keys, endPhase_parity, initialKeys_count]
  simp

/-- The physical queue at replay boundary 16 has fifteen tape cells. The
first complete even-counter iteration therefore returns at the upper marker,
so a lower-marker-only iteration cannot be applied again. -/
theorem boundary16_first_return_marker :
    endPhase (initialKeys [true,false,false,false,false,false,false,false,
      true,false,false,false,true,false] ++ initialKeys [false]) false = true := by
  rw [rotated_clean_tape_marker]
  decide

end Pcp5Lean.Simulation.Stage32
