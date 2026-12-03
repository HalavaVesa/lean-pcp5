import Pcp5Lean.Section2TerminalReachability

/-! Strict Ready exclusion through the actual left writer and predecessor scan. -/
namespace Section2StrictPrefix
open Section2TerminalReachability Section2Controller Section2LeftHandoff
open Section2BinaryDecoder Section2BinaryWrites Section2Boundary
open Section2StatefulWrites Section2OrdinaryLatch Section2RightHandoff Section2LeftShift Section2LeftComplete

/-- The real left-going writer and predecessor scan remain in dispatch, including
    the instant when the predecessor is classified. -/
theorem left_find_no_ready {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank : Fin (k+1)) (q : SourceState m) (a anchor p : Symbol k)
    (xs : List (Symbol k)) (hd : (δ q a).dir = false) (j : ℕ)
    (hj : j ≤ ((k+4) + (anchor::xs ++ [p]).length*(k+4) + (k+4)) +
      ((xs ++ [p,(δ q a).write]).length+2)*(k+4)) :
    ∀ q', (unifiedRun δ blank j
      (.dispatch (.writing ⟨⟨q,q,false,.start⟩,initialAction q⟩),
        frames (a::anchor::xs ++ [p]))).1 ≠ .handoff (.ready q') := by
  intro q'
  rw [dispatch_run_before δ blank j]
  · simp
  · intro i hi
    exact write_find_no_early δ q q (initialAction q) a anchor p xs hd i (by omega)

/-- The same exclusion holds from the actual Ready entry, after its first
    physical bit, through and including the classification boundary. -/
theorem left_ready_find_no_ready {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank : Fin (k+1)) (q : SourceState m) (a anchor p : Symbol k)
    (xs : List (Symbol k)) (hd : (δ q a).dir = false) (j : ℕ)
    (hj : 0 < j ∧ j ≤ ((k+4) + (anchor::xs ++ [p]).length*(k+4) + (k+4)) +
      ((xs ++ [p,(δ q a).write]).length+2)*(k+4)) :
    ∀ q', (unifiedRun δ blank j (.handoff (.ready q),
        frames (a::anchor::xs ++ [p]))).1 ≠ .handoff (.ready q') := by
  have hne : frames (a::anchor::xs ++ [p]) ≠ [] := by simp [frames, frame]
  rw [show j = (j-1)+1 by omega, ready_writer_run δ blank q _ hne, ← show j = (j-1)+1 by omega]
  exact left_find_no_ready δ blank q a anchor p xs hd j hj.2

/-- Strict exclusion in a classified left-handoff segment, using the existing
    safety witness for the actual handoff machine. -/
theorem classified_handoff_no_ready {m k : ℕ}
    (δ : Section2OrdinaryLatch.Rule m (k+2)) (blank : Fin (k+1))
    (act : Action m (k+2)) (p : Option (Symbol k)) (boundary : Bool)
    (w : List Bool) (hw : w ≠ []) (u : ℕ)
    (hn : ∀ j, j < u → ¬ isReady (run blank j (.classified act p boundary,w)).1)
    (j : ℕ) (hj : j < u) :
    ∀ q', (unifiedRun δ blank j (.dispatch (.classified act p boundary),w)).1 ≠
      .handoff (.ready q') := by
  intro q'
  cases j with
  | zero => simp [unifiedRun]
  | succ j =>
    rw [classified_handoff δ blank (j+1) act p boundary w (by omega) hw]
    · have hh := hn (j+1) hj
      intro he
      apply hh
      have he' : (run blank (j+1) (.classified act p boundary,w)).1 = .ready q' := by
        simpa only [Prod.fst, Unified.handoff.injEq] using he
      rw [he']
      trivial
    · intro i hi
      exact hn i (by omega)

/-- Actual left dispatch and handoff compose with no intermediate Ready. -/
theorem left_find_handoff_segment {m k : ℕ}
    (δ : Section2OrdinaryLatch.Rule m (k+2)) (blank : Fin (k+1))
    (q : SourceState m) (a anchor p : Symbol k) (xs : List (Symbol k))
    (hd : (δ q a).dir = false) (u : ℕ) (hu : 0 < u)
    (dest : Control m (k+2) × List Bool)
    (hr : run blank u
       (.classified (δ q a) (some p) (some p == some (leftEnd k)),
         frames (xs ++ [p,(δ q a).write,anchor])) = dest)
    (hn : ∀ j, j < u → ¬ isReady (run blank j
       (.classified (δ q a) (some p) (some p == some (leftEnd k)),
         frames (xs ++ [p,(δ q a).write,anchor]))).1) :
    let t := ((k+4) + (anchor::xs ++ [p]).length*(k+4) + (k+4)) +
      ((xs ++ [p,(δ q a).write]).length+2)*(k+4)
    unifiedRun δ blank (t+u) (.handoff (.ready q), frames (a::anchor::xs ++ [p])) =
      (.handoff dest.1, dest.2) ∧
    ∀ j, 0 < j → j < t+u → ∀ q',
      (unifiedRun δ blank j (.handoff (.ready q), frames (a::anchor::xs ++ [p]))).1 ≠
        .handoff (.ready q') := by
  dsimp only
  let t := ((k+4) + (anchor::xs ++ [p]).length*(k+4) + (k+4)) +
      ((xs ++ [p,(δ q a).write]).length+2)*(k+4)
  let w := frames (xs ++ [p,(δ q a).write,anchor])
  have ht : 0 < t := by dsimp [t]; omega
  have hw : w ≠ [] := by simp [w, frames, frame, List.flatMap_append]
  have hstart : unifiedRun δ blank t (.handoff (.ready q), frames (a::anchor::xs ++ [p])) =
      (.dispatch (.classified (δ q a) (some p) (some p == some (leftEnd k))), w) := by
    rw [show t = (t-1)+1 by omega,
      ready_writer_run δ blank q _ (by simp [frames, frame]), ← show t = (t-1)+1 by omega]
    exact unified_write_find δ blank q q (initialAction q) a anchor p xs hd
  constructor
  · rw [unifiedRun_add, hstart, classified_handoff δ blank u _ _ _ _ hu hw hn, hr]
  · intro j hj hjt q'
    by_cases hsmall : j ≤ t
    · exact left_ready_find_no_ready δ blank q a anchor p xs hd j ⟨hj, hsmall⟩ q'
    · rw [show j = t+(j-t) by omega, unifiedRun_add, hstart]
      exact classified_handoff_no_ready δ blank _ _ _ w hw u hn (j-t) (by omega) q'

/-- A complete actual left interior move, including every strict prefix. -/
theorem left_interior_strict {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank a written p : Fin (k+1)) (before after : List (Fin (k+1)))
    (q : SourceState m) (hd : (δ q (cell a)).dir = false)
    (hw : (δ q (cell a)).write = cell written) :
    ∃ t, 0 < t ∧
      unifiedRun δ blank t (.handoff (.ready q), Section2ReadyInterface.readyQueue (before ++ [p]) a after) =
        (.handoff (.ready (δ q (cell a)).next), Section2ReadyInterface.readyQueue before p (written::after)) ∧
      ∀ j, 0 < j → j < t → ∀ q',
        (unifiedRun δ blank j (.handoff (.ready q), Section2ReadyInterface.readyQueue (before ++ [p]) a after)).1 ≠
          .handoff (.ready q') := by
  cases after with
  | nil =>
    let xs := [leftEnd k] ++ before.map cell
    obtain ⟨u, hu, hr, hn⟩ := interior_return blank written p before [] (δ q (cell a))
    have h := left_find_handoff_segment δ blank q (cell a) (rightEnd k) (cell p) xs hd u hu
      (.ready (δ q (cell a)).next, Section2ReadyInterface.readyQueue before p [written]) (by
        simpa [xs, hw, beq_eq_false_iff_ne.mpr (cell_ne_left p)] using hr) (by simpa [xs, hw, beq_eq_false_iff_ne.mpr (cell_ne_left p)] using hn)
    dsimp only at h
    refine ⟨((k+4) + (rightEnd k::xs ++ [cell p]).length*(k+4) + (k+4)) +
      ((xs ++ [cell p,(δ q (cell a)).write]).length+2)*(k+4) + u, by positivity, ?_⟩
    simpa [Section2ReadyInterface.readyQueue, Section2ReadyInterface.readyFrames, xs,
      List.map_append, List.append_assoc] using h
  | cons b bs =>
    let xs := bs.map cell ++ [rightEnd k,leftEnd k] ++ before.map cell
    obtain ⟨u, hu, hr, hn⟩ := interior_return blank written p before (b::bs) (δ q (cell a))
    have h := left_find_handoff_segment δ blank q (cell a) (cell b) (cell p) xs hd u hu
      (.ready (δ q (cell a)).next, Section2ReadyInterface.readyQueue before p (written::b::bs)) (by
        simpa [xs, hw, beq_eq_false_iff_ne.mpr (cell_ne_left p)] using hr) (by simpa [xs, hw, beq_eq_false_iff_ne.mpr (cell_ne_left p)] using hn)
    dsimp only at h
    refine ⟨((k+4) + (cell b::xs ++ [cell p]).length*(k+4) + (k+4)) +
      ((xs ++ [cell p,(δ q (cell a)).write]).length+2)*(k+4) + u, by positivity, ?_⟩
    simpa [Section2ReadyInterface.readyQueue, Section2ReadyInterface.readyFrames, xs,
      List.map_append, List.append_assoc] using h

/-- A complete actual left boundary growth move, including every strict prefix. -/
theorem left_boundary_strict {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank a written : Fin (k+1)) (after : List (Fin (k+1)))
    (q : SourceState m) (hd : (δ q (cell a)).dir = false)
    (hw : (δ q (cell a)).write = cell written) :
    ∃ t, 0 < t ∧
      unifiedRun δ blank t (.handoff (.ready q), Section2ReadyInterface.readyQueue [] a after) =
        (.handoff (.ready (δ q (cell a)).next), Section2ReadyInterface.readyQueue [] blank (written::after)) ∧
      ∀ j, 0 < j → j < t → ∀ q',
        (unifiedRun δ blank j (.handoff (.ready q), Section2ReadyInterface.readyQueue [] a after)).1 ≠
          .handoff (.ready q') := by
  cases after with
  | nil =>
    obtain ⟨u, hu, hr, hn⟩ := boundary_return blank written [] (δ q (cell a))
    have h := left_find_handoff_segment δ blank q (cell a) (rightEnd k) (leftEnd k) [] hd u hu
      (.ready (δ q (cell a)).next, Section2ReadyInterface.readyQueue [] blank [written]) (by
        simpa [hw] using hr) (by simpa [hw] using hn)
    dsimp only at h
    refine ⟨((k+4) + ([rightEnd k,leftEnd k] : List (Symbol k)).length*(k+4) + (k+4)) +
      (([leftEnd k,(δ q (cell a)).write] : List (Symbol k)).length+2)*(k+4) + u, by positivity, ?_⟩
    simpa [Section2ReadyInterface.readyQueue, Section2ReadyInterface.readyFrames] using h
  | cons b bs =>
    let xs := bs.map cell ++ [rightEnd k]
    obtain ⟨u, hu, hr, hn⟩ := boundary_return blank written (b::bs) (δ q (cell a))
    have h := left_find_handoff_segment δ blank q (cell a) (cell b) (leftEnd k) xs hd u hu
      (.ready (δ q (cell a)).next, Section2ReadyInterface.readyQueue [] blank (written::b::bs)) (by
        simpa [xs, hw] using hr) (by simpa [xs, hw] using hn)
    dsimp only at h
    refine ⟨((k+4) + (cell b::xs ++ [leftEnd k]).length*(k+4) + (k+4)) +
      ((xs ++ [leftEnd k,(δ q (cell a)).write]).length+2)*(k+4) + u, by positivity, ?_⟩
    simpa [Section2ReadyInterface.readyQueue, Section2ReadyInterface.readyFrames, xs,
      List.append_assoc] using h

/-- No common Ready during the right classifier, including its terminal bit. -/
theorem right_classifier_no_ready {m k : ℕ}
    (δ : Section2OrdinaryLatch.Rule m (k+2)) (blank : Fin (k+1))
    (act : Action m (k+2)) (a : Symbol k) (tail : List Bool) (j : ℕ)
    (hj : j ≤ k+4) :
    ∀ q, (unifiedRun δ blank j (.dispatch (.right (.header act)), frame a ++ tail)).1 ≠
      .handoff (.ready q) := by
  intro q
  rw [dispatch_run_before δ blank j]
  · simp
  · intro i hi
    rw [Section2LeftDispatch.right_run]
    have hs := classifier_control_action act i (frame a ++ tail)
    rcases hs with h | ⟨x,d,h⟩ | ⟨b,h⟩
    · simp [h, isClassified]
    · simp [h, isClassified]
    · exact (classifier_no_early act a tail i (by omega) b h).elim

/-- Strict safety for the actual bit-consuming right predecessor pass. -/
theorem classified_pass_no_ready {m k : ℕ}
    (δ : Section2OrdinaryLatch.Rule m (k+2)) (blank : Fin (k+1))
    (act : Action m (k+2)) (boundary : Bool) (a : Symbol k) (xs : List (Symbol k))
    (j : ℕ) (hj : j < passTime xs) :
    ∀ q, (unifiedRun δ blank j (.dispatch (.right (.classified act boundary)), frames (a::xs))).1 ≠
      .handoff (.ready q) := by
  intro q
  cases j with
  | zero => simp [unifiedRun]
  | succ j =>
    have hp := move_run δ blank boundary (j+1) (.writing ⟨act.next,act.next,false,.start⟩)
      (frames (a::xs)) (by simp [Section2LeftBoundary.movingTerminal]) (by
        intro i hi; exact copy_no_early act.next a xs i (by omega))
    have he : unifiedRun δ blank (j+1) (.dispatch (.right (.classified act boundary)), frames (a::xs)) =
        unifiedRun δ blank (j+1) (.rightMove boundary (.writing ⟨act.next,act.next,false,.start⟩), frames (a::xs)) := by
      simp [unifiedRun, unifiedStep, unifiedTable, frames, frame, combinedTable,
        Section2StatefulWrites.step, Section2BinaryWrites.table, rightExit]
    rw [he, hp]
    have hn := copy_no_early act.next a xs (j+1) hj
    cases hs : (Section2LeftShift.combinedRun Section2LeftBoundary.copyRule (j+1)
      (.writing ⟨act.next,act.next,false,.start⟩, frames (a::xs))).1 with
    | writing | finding => simp [rightExit, hs]
    | shifting q' st => cases st <;> simp_all [rightExit, Section2LeftBoundary.movingTerminal]

/-- The right writer and classifier are safe, including the classifier endpoint. -/
theorem right_write_classify_no_ready {m k : ℕ}
    (δ : Section2OrdinaryLatch.Rule m (k+2)) (blank : Fin (k+1))
    (q : SourceState m) (a neighbor : Symbol k) (xs : List (Symbol k))
    (hd : (δ q a).dir = true) (j : ℕ)
    (hj : 0 < j ∧ j ≤ (k+4)+(xs.length+1)*(k+4)+(k+4)+(k+4)) :
    ∀ q', (unifiedRun δ blank j (.handoff (.ready q), frames (a::neighbor::xs))).1 ≠
      .handoff (.ready q') := by
  let wt := (k+4)+(xs.length+1)*(k+4)+(k+4)
  by_cases hs : j < wt
  · apply initial_writer_strict_no_ready δ blank q a (neighbor::xs) j
    simp only [List.length_cons]
    exact ⟨hj.1, hs⟩
  · have he : unifiedRun δ blank wt (.handoff (.ready q), frames (a::neighbor::xs)) =
        (.dispatch (.writing ⟨⟨q,(δ q a).next,true,.done⟩,δ q a⟩),
          frames ((neighbor::xs) ++ [(δ q a).write])) := by
      simpa [wt] using ready_writer_complete δ blank q a (neighbor::xs)
    cases hzero : j-wt with
    | zero =>
      have je : j = wt := by omega
      rw [je, he]
      simp
    | succ z =>
      rw [show j = wt+(j-wt) by omega, unifiedRun_add, he, hzero]
      have hin : frames ((neighbor::xs) ++ [(δ q a).write]) =
          false :: (code neighbor ++ frames (xs ++ [(δ q a).write])) := by
        simp [frames, frame, List.flatMap_append]
      rw [hin, writer_to_classifier δ blank _ rfl hd, ← hin]
      have hframe : frames ((neighbor::xs) ++ [(δ q a).write]) =
          frame neighbor ++ frames (xs ++ [(δ q a).write]) := by simp [frames]
      rw [hframe]
      exact right_classifier_no_ready δ blank (δ q a) neighbor _ (z+1) (by dsimp [wt] at *; omega)

/-- Complete right interior transition with strict-prefix safety. -/
theorem right_interior_strict {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank a written neighbor : Fin (k+1)) (before after : List (Fin (k+1)))
    (q : SourceState m) (hd : (δ q (cell a)).dir = true)
    (hw : (δ q (cell a)).write = cell written) :
    ∃ t, 0 < t ∧
      unifiedRun δ blank t (.handoff (.ready q), Section2ReadyInterface.readyQueue before a (neighbor::after)) =
        (.handoff (.ready (δ q (cell a)).next), Section2ReadyInterface.readyQueue (before ++ [written]) neighbor after) ∧
      ∀ j, 0 < j → j < t → ∀ q',
        (unifiedRun δ blank j (.handoff (.ready q), Section2ReadyInterface.readyQueue before a (neighbor::after))).1 ≠
          .handoff (.ready q') := by
  let xs := after.map cell ++ [rightEnd k,leftEnd k] ++ before.map cell
  let ys := after.map cell ++ [rightEnd k,leftEnd k] ++ before.map cell ++ [cell written]
  have hn : ys ≠ [] := by simp [ys]
  cases hy : ys with
  | nil => exact (hn hy).elim
  | cons b bs =>
    let wt := (k+4)+(xs.length+1)*(k+4)+(k+4)+(k+4)
    let pt := passTime (bs ++ [cell neighbor])
    have hi : Section2ReadyInterface.readyQueue before a (neighbor::after) =
        frames (cell a::cell neighbor::xs) := by
      simp [Section2ReadyInterface.readyQueue, Section2ReadyInterface.readyFrames, xs, List.append_assoc]
    have hc := unified_write_classify δ blank q q (initialAction q) (cell a) (cell neighbor) xs hd
    have hb : (cell neighbor == Section2Dispatch.target (δ q (cell a))) = false := by
      simp [Section2Dispatch.target, hd, cell_ne_right]
    rw [hw, hb] at hc
    have ho : xs ++ [cell written,cell neighbor] = b :: (bs ++ [cell neighbor]) := by
      have hh : xs ++ [cell written] = b::bs := by simpa [xs, ys] using hy
      calc
        _ = (xs ++ [cell written]) ++ [cell neighbor] := by simp [List.append_assoc]
        _ = _ := by rw [hh]; rfl
    have hfirst : unifiedRun δ blank wt (.handoff (.ready q), frames (cell a::cell neighbor::xs)) =
        (.dispatch (.right (.classified (δ q (cell a)) false)), frames (b::bs ++ [cell neighbor])) := by
      have hh := ready_writer_run δ blank q (frames (cell a::cell neighbor::xs)) (by simp [frames, frame]) (wt-1)
      rw [show wt-1+1=wt by dsimp [wt]; omega] at hh
      rw [hh]
      simpa [wt, ho] using hc
    have hp := classified_pass δ blank (δ q (cell a)) false b (bs ++ [cell neighbor])
    have hres : leftResult b (bs ++ [cell neighbor]) = cell neighbor :: b :: bs := by
      rw [leftResult, List.getLast?_append, List.dropLast_append_cons]
      simp
    rw [hres] at hp
    refine ⟨wt+pt, by dsimp [wt]; omega, ?_, ?_⟩
    · rw [hi, unifiedRun_add, hfirst]
      have hh : xs ++ [cell written] = b::bs := by simpa [xs, ys] using hy
      simpa [pt, rightExit, Section2ReadyInterface.readyQueue, Section2ReadyInterface.readyFrames,
        List.map_append, ← List.append_assoc, xs, hh] using hp
    · intro j hj hjt q'
      rw [hi]
      by_cases hs : j ≤ wt
      · exact right_write_classify_no_ready δ blank q (cell a) (cell neighbor) xs hd j ⟨hj, hs⟩ q'
      · rw [show j = wt+(j-wt) by omega, unifiedRun_add, hfirst]
        exact classified_pass_no_ready δ blank _ false b (bs ++ [cell neighbor]) (j-wt) (by dsimp [pt] at *; omega) q'

/-- Embed a restart prefix while retaining its non-Ready witness. -/
theorem restart_prefix_no_ready {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank : Fin (k+1)) (s : Section2RightRestart.Control m (k+2)) (w : List Bool)
    (hs : ¬ restartReady s) (j : ℕ)
    (hn : ∀ i, i ≤ j → ¬ restartReady (Section2RightRestart.run (writerRule δ) blank i (s,w)).1) :
    ∀ q, (unifiedRun δ blank j (.restart s,w)).1 ≠ .handoff (.ready q) := by
  intro q
  rw [restart_run δ blank j s w hs (fun i hi => hn i (by omega))]
  have h := hn j (by omega)
  cases he : (Section2RightRestart.run (writerRule δ) blank j (s,w)).1 <;>
    simp_all [restartReady, restartExit]

/-- Every strict prefix of the actual right-boundary restart avoids Ready. -/
theorem boundary_restart_no_ready {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank written : Fin (k+1)) (before : List (Fin (k+1))) (q : SourceState m) :
    let old := before ++ [written]
    let gxs := leftEnd k :: old.map cell
    let gt := (k+4) + gxs.length*(k+4) + (k+4)
    let dt := (old.length+3)*(k+4)
    let xs1 := old.map cell ++ [cell blank, rightEnd k]
    let xs2 := leftEnd k :: old.map cell ++ [cell blank]
    let p1 := Section2RightRestart.passTime xs1
    let p2 := Section2RightRestart.passTime xs2
    ∀ j, j < gt+dt+p1+p2 → ∀ z,
      (Section2RightRestart.run (writerRule δ) blank j
        (.growing q .start, frames (rightEnd k::gxs))).1 ≠ .ready z := by
  dsimp only
  let old := before ++ [written]
  let gxs := leftEnd k :: old.map cell
  let gt := (k+4) + gxs.length*(k+4) + (k+4)
  let dt := (old.length+3)*(k+4)
  let xs1 := old.map cell ++ [cell blank, rightEnd k]
  let xs2 := leftEnd k :: old.map cell ++ [cell blank]
  let p1 := Section2RightRestart.passTime xs1
  let p2 := Section2RightRestart.passTime xs2
  have hg : Section2RightRestart.run (writerRule δ) blank gt
      (.growing q .start, frames (rightEnd k::gxs)) =
      (.growing q .done, frames (gxs ++ [cell blank,rightEnd k])) := by
    dsimp [gt]; exact Section2RightRestart.grow_transition (writerRule δ) blank q gxs
  have hdet : Section2RightRestart.run (writerRule δ) blank dt
      (.growing q .done, frames (gxs ++ [cell blank,rightEnd k])) =
      (.first (.writing ⟨q,q,false,.start⟩), frames (leftEnd k :: old.map cell ++ [cell blank,rightEnd k])) := by
    have hpos : 0 < dt := by dsimp [dt]; positivity
    rw [show dt=(dt-1)+1 by omega]
    have he : frames (gxs ++ [cell blank,rightEnd k]) =
        false :: (code (leftEnd k) ++ frames (old.map cell ++ [cell blank,rightEnd k])) := by
      simp [gxs, frames, frame, List.flatMap_append, List.append_assoc]
    rw [he]
    have hh : ∀ t, Section2RightRestart.run (writerRule δ) blank (t+1)
        (.growing q .done, false :: (code (leftEnd k) ++ frames (old.map cell ++ [cell blank,rightEnd k]))) =
        Section2RightRestart.run (writerRule δ) blank (t+1)
        (.detecting q .header, false :: (code (leftEnd k) ++ frames (old.map cell ++ [cell blank,rightEnd k]))) := by
      intro t; simp [Section2RightRestart.run, Section2RightRestart.step, Section2RightRestart.table]
    rw [hh]
    have hi : frames (leftEnd k :: old.map cell ++ [cell blank,rightEnd k]) =
        false :: (code (leftEnd k) ++ frames (old.map cell ++ [cell blank,rightEnd k])) := by
      simp [frames, frame, List.flatMap_append, List.append_assoc]
    rw [← hi, ← show dt=(dt-1)+1 by omega]
    dsimp [dt]
    exact Section2RightRestart.detect_right (writerRule δ) blank q old
  have hf : Section2RightRestart.run (writerRule δ) blank p1
      (.first (.writing ⟨q,q,false,.start⟩), frames (leftEnd k::xs1)) =
      (.second (.writing ⟨q,q,false,.start⟩), frames (rightEnd k::xs2)) := by
    dsimp [p1]
    rw [Section2RightRestart.first_copy]
    congr 1
    simp [xs1, xs2, leftResult, List.getLast?_append, List.append_assoc]
  intro j hj z
  change j < gt+dt+p1+p2 at hj
  by_cases hgsmall : j ≤ gt
  · exact Section2RightRestart.growing_no_false_ready (writerRule δ) blank q z gxs j (by dsimp [gt] at *; omega)
  · have je : j = gt + (j-gt) := by omega
    rw [je, Section2RightRestart.run_add, hg]
    by_cases hdsmall : j-gt ≤ dt
    · have hp : 0 < j-gt := by omega
      rw [show j-gt = (j-gt-1)+1 by omega]
      have he : frames (gxs ++ [cell blank,rightEnd k]) =
          false :: (code (leftEnd k) ++ frames (old.map cell ++ [cell blank,rightEnd k])) := by
        simp [gxs, frames, frame, List.flatMap_append, List.append_assoc]
      rw [he]
      have hh : ∀ t, Section2RightRestart.run (writerRule δ) blank (t+1)
          (.growing q .done, false :: (code (leftEnd k) ++ frames (old.map cell ++ [cell blank,rightEnd k]))) =
          Section2RightRestart.run (writerRule δ) blank (t+1)
          (.detecting q .header, false :: (code (leftEnd k) ++ frames (old.map cell ++ [cell blank,rightEnd k]))) := by
        intro t; simp [Section2RightRestart.run, Section2RightRestart.step, Section2RightRestart.table]
      rw [hh]
      have hi : frames (leftEnd k :: old.map cell ++ [cell blank,rightEnd k]) =
          false :: (code (leftEnd k) ++ frames (old.map cell ++ [cell blank,rightEnd k])) := by
        simp [frames, frame, List.flatMap_append, List.append_assoc]
      rw [← hi, ← show j-gt = (j-gt-1)+1 by omega]
      apply Section2RightRestart.detecting_no_false_ready (writerRule δ) blank q z _ _ _ (by simp)
      intro i hi'
      exact detect_before q blank old i (by dsimp [dt] at *; omega)
    · rw [show j-gt = dt+(j-gt-dt) by omega, Section2RightRestart.run_add, hdet]
      change (Section2RightRestart.run (writerRule δ) blank (j-gt-dt)
        (.first (.writing ⟨q,q,false,.start⟩), frames (leftEnd k::xs1))).1 ≠ .ready z
      by_cases hfsmall : j-gt-dt ≤ p1
      · exact Section2RightRestart.first_no_false_ready (writerRule δ) blank q z (leftEnd k) xs1 _ (by dsimp [p1] at *; omega)
      · rw [show j-gt-dt = p1+(j-gt-dt-p1) by omega, Section2RightRestart.run_add, hf]
        exact Section2RightRestart.second_no_false_ready (writerRule δ) blank q z (rightEnd k) xs2 _ (by change j-gt-dt-p1 < p2; omega)

theorem boundary_finish_exact {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank written : Fin (k+1)) (before : List (Fin (k+1))) (q : SourceState m) :
    let old := before ++ [written]
    let gxs := leftEnd k :: old.map cell
    let gt := (k+4) + gxs.length*(k+4) + (k+4)
    let dt := (old.length+3)*(k+4)
    let xs1 := old.map cell ++ [cell blank, rightEnd k]
    let xs2 := leftEnd k :: old.map cell ++ [cell blank]
    unifiedRun δ blank (gt+dt+Section2RightRestart.passTime xs1+Section2RightRestart.passTime xs2)
      (.restart (.growing q .start), frames (rightEnd k :: leftEnd k :: before.map cell ++ [cell written])) =
      (.handoff (.ready q), Section2ReadyInterface.readyQueue (before ++ [written]) blank []) := by
  dsimp only
  let old := before ++ [written]
  let gxs := leftEnd k :: old.map cell
  let gt := (k+4) + gxs.length*(k+4) + (k+4)
  let dt := (old.length+3)*(k+4)
  let xs1 := old.map cell ++ [cell blank, rightEnd k]
  let xs2 := leftEnd k :: old.map cell ++ [cell blank]
  let p1 := Section2RightRestart.passTime xs1
  let p2 := Section2RightRestart.passTime xs2
  change unifiedRun δ blank (gt+dt+p1+p2) _ = _
  dsimp [p1,p2]
  rw [unifiedRun_add, unifiedRun_add, unifiedRun_add]
  have hgrow : unifiedRun δ blank gt (.restart (.growing q .start), frames (rightEnd k::gxs)) =
      (.restart (.growing q .done), frames (gxs ++ [cell blank,rightEnd k])) := by
    rw [restart_run δ blank gt _ _ (by simp [restartReady])]
    · rw [Section2RightRestart.grow_transition]; rfl
    · intro j hj
      apply (restart_no_ready_iff _).2
      intro z
      exact Section2RightRestart.growing_no_false_ready (writerRule δ) blank q z gxs j (by dsimp [gt] at *; omega)
  have hi : frames (rightEnd k :: leftEnd k :: (before.map cell ++ [cell written])) = frames (rightEnd k::gxs) := by simp [gxs, old, List.map_append, List.append_assoc]
  rw [hi, hgrow]
  have hdt : dt = (dt-1)+1 := by
    dsimp [dt]
    have hp : 0 < (old.length+3)*(k+4) := by positivity
    omega
  rw [hdt]
  have hw : frames (gxs ++ [cell blank,rightEnd k]) =
      false :: (code (leftEnd k) ++ frames (old.map cell ++ [cell blank,rightEnd k])) := by
    simp [gxs, frames, frame, List.flatMap_append, List.append_assoc]
  rw [hw, grow_detect_step]
  have hin : frames (leftEnd k :: old.map cell ++ [cell blank,rightEnd k]) =
      false :: (code (leftEnd k) ++ frames (old.map cell ++ [cell blank,rightEnd k])) := by
    simp [frames, frame, List.flatMap_append, List.append_assoc]
  rw [← hin, ← hdt]
  have hdetect : unifiedRun δ blank dt
      (.restart (.detecting q .header), frames (leftEnd k :: old.map cell ++ [cell blank,rightEnd k])) =
      (.restart (.first (.writing ⟨q,q,false,.start⟩)), frames (leftEnd k :: old.map cell ++ [cell blank,rightEnd k])) := by
    rw [restart_run δ blank dt _ _ (by simp [restartReady])]
    · rw [Section2RightRestart.detect_right]; rfl
    · intro j hj
      apply (restart_no_ready_iff _).2
      intro z
      apply Section2RightRestart.detecting_no_false_ready (writerRule δ) blank q z _ _ j (by simp)
      intro i hi
      exact detect_before q blank old i (by dsimp [dt] at *; omega)
  rw [hdetect]
  have hfirst : unifiedRun δ blank (Section2RightRestart.passTime xs1)
      (.restart (.first (.writing ⟨q,q,false,.start⟩)), frames (leftEnd k::xs1)) =
      (.restart (.second (.writing ⟨q,q,false,.start⟩)), frames (leftResult (leftEnd k) xs1)) := by
    rw [restart_run δ blank _ _ _ (by simp [restartReady])]
    · rw [Section2RightRestart.first_copy]; rfl
    · intro j hj
      apply (restart_no_ready_iff _).2
      intro z
      exact Section2RightRestart.first_no_false_ready (writerRule δ) blank q z (leftEnd k) xs1 j (by omega)
  change unifiedRun δ blank _ (unifiedRun δ blank _
    (.restart (.first (.writing ⟨q,q,false,.start⟩)), frames (leftEnd k::xs1))) = _
  rw [hfirst]
  have hl1 : leftResult (leftEnd k) xs1 = rightEnd k :: xs2 := by
    simp [xs1, xs2, leftResult, List.getLast?_append, List.append_assoc]
  rw [hl1]
  rw [restart_run δ blank _ _ _ (by simp [restartReady])]
  · rw [Section2RightRestart.second_copy]
    have hl2 : leftResult (rightEnd k) xs2 = cell blank :: rightEnd k :: leftEnd k :: old.map cell := by
      dsimp [xs2]
      rw [show leftEnd k :: (old.map cell ++ [cell blank]) = (leftEnd k :: old.map cell) ++ [cell blank] by rfl]
      rw [leftResult, List.getLast?_append, List.dropLast_append_cons]
      simp
    rw [hl2]
    simp [restartExit, Section2ReadyInterface.readyQueue, Section2ReadyInterface.readyFrames, old]
  · intro j hj
    apply (restart_no_ready_iff _).2
    intro z
    exact Section2RightRestart.second_no_false_ready (writerRule δ) blank q z (rightEnd k) xs2 j hj


/-- Right boundary growth, delimiter detection and landing are strictly safe. -/
theorem boundary_finish_strict {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank written : Fin (k+1)) (before : List (Fin (k+1))) (q : SourceState m) :
    ∃ t, 0 < t ∧ unifiedRun δ blank t
      (.restart (.growing q .start), frames (rightEnd k :: leftEnd k :: before.map cell ++ [cell written])) =
      (.handoff (.ready q), Section2ReadyInterface.readyQueue (before ++ [written]) blank []) ∧
      ∀ j, j < t → ∀ z, (unifiedRun δ blank j
        (.restart (.growing q .start), frames (rightEnd k :: leftEnd k :: before.map cell ++ [cell written]))).1 ≠
          .handoff (.ready z) := by
  let old := before ++ [written]
  let gxs := leftEnd k :: old.map cell
  let gt := (k+4) + gxs.length*(k+4) + (k+4)
  let dt := (old.length+3)*(k+4)
  let xs1 := old.map cell ++ [cell blank, rightEnd k]
  let xs2 := leftEnd k :: old.map cell ++ [cell blank]
  let p1 := Section2RightRestart.passTime xs1
  let p2 := Section2RightRestart.passTime xs2
  let t := gt+dt+p1+p2
  have hi : frames (rightEnd k :: leftEnd k :: before.map cell ++ [cell written]) =
      frames (rightEnd k::gxs) := by simp [gxs, old, List.map_append]
  refine ⟨t, by dsimp [t,gt]; omega, ?_, ?_⟩
  · exact boundary_finish_exact δ blank written before q
  · intro j hj z
    rw [hi]
    apply restart_prefix_no_ready δ blank (.growing q .start) _ (by simp [restartReady]) j
    intro i hi'
    apply (restart_no_ready_iff _).2
    intro r
    exact boundary_restart_no_ready δ blank written before q i (by change i < t; omega) r

/-- Complete right boundary transition with strict-prefix safety. -/
theorem right_boundary_strict {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank a written : Fin (k+1)) (before : List (Fin (k+1)))
    (q : SourceState m) (hd : (δ q (cell a)).dir = true)
    (hw : (δ q (cell a)).write = cell written) :
    ∃ t, 0 < t ∧
      unifiedRun δ blank t (.handoff (.ready q), Section2ReadyInterface.readyQueue before a []) =
        (.handoff (.ready (δ q (cell a)).next), Section2ReadyInterface.readyQueue (before ++ [written]) blank []) ∧
      ∀ j, 0 < j → j < t → ∀ q',
        (unifiedRun δ blank j (.handoff (.ready q), Section2ReadyInterface.readyQueue before a [])).1 ≠
          .handoff (.ready q') := by
  let xs := leftEnd k :: before.map cell
  let wt := (k+4)+(xs.length+1)*(k+4)+(k+4)+(k+4)
  let ps := before.map cell ++ [cell written,rightEnd k]
  let pt := passTime ps
  have hi : Section2ReadyInterface.readyQueue before a [] = frames (cell a::rightEnd k::xs) := by
    simp [Section2ReadyInterface.readyQueue, Section2ReadyInterface.readyFrames, xs]
  have hc := unified_write_classify δ blank q q (initialAction q) (cell a) (rightEnd k) xs hd
  have hb : (rightEnd k == Section2Dispatch.target (δ q (cell a))) = true := by
    simp [Section2Dispatch.target, hd]
  rw [hw, hb] at hc
  have hfirst : unifiedRun δ blank wt (.handoff (.ready q), frames (cell a::rightEnd k::xs)) =
      (.dispatch (.right (.classified (δ q (cell a)) true)), frames (leftEnd k::ps)) := by
    have hh := ready_writer_run δ blank q (frames (cell a::rightEnd k::xs)) (by simp [frames, frame]) (wt-1)
    rw [show wt-1+1=wt by dsimp [wt]; omega] at hh
    rw [hh]
    simpa [wt, xs, ps] using hc
  have hp := classified_pass δ blank (δ q (cell a)) true (leftEnd k) ps
  have hres : leftResult (leftEnd k) ps = rightEnd k :: leftEnd k :: before.map cell ++ [cell written] := by
    simp [ps, leftResult, List.getLast?_append, List.append_assoc]
  rw [hres] at hp
  obtain ⟨u, hu, hr, hn⟩ := boundary_finish_strict δ blank written before (δ q (cell a)).next
  refine ⟨wt+pt+u, by dsimp [wt]; omega, ?_, ?_⟩
  · rw [hi, unifiedRun_add, unifiedRun_add, hfirst]
    simpa [pt, rightExit] using hp ▸ hr
  · intro j hj hjt q'
    rw [hi]
    by_cases hs : j ≤ wt
    · exact right_write_classify_no_ready δ blank q (cell a) (rightEnd k) xs hd j ⟨hj, hs⟩ q'
    · rw [show j = wt+(j-wt) by omega, unifiedRun_add, hfirst]
      by_cases hpref : j-wt < pt
      · exact classified_pass_no_ready δ blank _ true (leftEnd k) ps _ hpref q'
      · rw [show j-wt=pt+(j-wt-pt) by omega, unifiedRun_add]
        change (unifiedRun δ blank (j-wt-pt) (unifiedRun δ blank _ _)).1 ≠ _
        rw [show unifiedRun δ blank pt _ =
          (.restart (.growing (δ q (cell a)).next .start),
            frames (rightEnd k :: leftEnd k :: before.map cell ++ [cell written])) by
              simpa [pt, rightExit] using hp]
        exact hn _ (by omega) q'

/-- Every ordinary Ready-to-Ready step is positive and has no earlier Ready. -/
theorem ready_to_ready_strict {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank : Fin (k+1)) (c : Config m k) (written : Fin (k+1))
    (hw : (δ c.state (cell c.head)).write = cell written) :
    ∃ t, 0 < t ∧ unifiedRun δ blank t (encode c) = encode (sourceStep δ blank c written) ∧
      ∀ j, 0 < j → j < t → ∀ q', (unifiedRun δ blank j (encode c)).1 ≠ .handoff (.ready q') := by
  rcases c with ⟨q,b,a,after⟩
  cases hd : (δ q (cell a)).dir with
  | false =>
    cases hb : b.reverse with
    | nil =>
      have he : b = [] := by have h := congrArg List.reverse hb; simpa using h
      subst b
      obtain ⟨t, ht, hr, hn⟩ := left_boundary_strict δ blank a written after q hd hw
      refine ⟨t, ht, ?_, ?_⟩
      · simpa [encode, sourceStep, hd] using hr
      · simpa [encode] using hn
    | cons p xs =>
      have he : b = xs.reverse ++ [p] := by have h := congrArg List.reverse hb; simpa using h
      subst b
      obtain ⟨t, ht, hr, hn⟩ := left_interior_strict δ blank a written p xs.reverse after q hd hw
      refine ⟨t, ht, ?_, ?_⟩
      · simpa [encode, sourceStep, hd] using hr
      · simpa [encode] using hn
  | true =>
    cases after with
    | nil =>
      obtain ⟨t, ht, hr, hn⟩ := right_boundary_strict δ blank a written b q hd hw
      refine ⟨t, ht, ?_, ?_⟩
      · simpa [encode, sourceStep, hd] using hr
      · simpa [encode] using hn
    | cons a' as =>
      obtain ⟨t, ht, hr, hn⟩ := right_interior_strict δ blank a written a' b as q hd hw
      refine ⟨t, ht, ?_, ?_⟩
      · simpa [encode, sourceStep, hd] using hr
      · simpa [encode] using hn

/-- Strict simulation for an arbitrary ordinary finite rule. -/
theorem ordinary_ready_to_ready_strict {m k : ℕ} (δ : SourceState m → Fin (k+1) → Action m k)
    (blank : Fin (k+1)) (c : Config m k) :
    ∃ t, 0 < t ∧ unifiedRun (liftRule δ) blank t (encode c) =
      encode (sourceStep (liftRule δ) blank c (δ c.state c.head).write) ∧
      ∀ j, 0 < j → j < t → ∀ q',
        (unifiedRun (liftRule δ) blank j (encode c)).1 ≠ .handoff (.ready q') := by
  apply ready_to_ready_strict
  rw [liftRule_cell]

#print axioms ready_to_ready_strict
#print axioms ordinary_ready_to_ready_strict
#print axioms boundary_finish_strict
#print axioms right_boundary_strict
#print axioms boundary_finish_exact
#print axioms boundary_restart_no_ready
#print axioms restart_prefix_no_ready
#print axioms right_interior_strict
#print axioms right_write_classify_no_ready
#print axioms right_classifier_no_ready
#print axioms classified_pass_no_ready
#print axioms left_interior_strict
#print axioms left_boundary_strict
#print axioms left_find_handoff_segment
#print axioms left_find_no_ready
#print axioms left_ready_find_no_ready
#print axioms classified_handoff_no_ready
end Section2StrictPrefix
