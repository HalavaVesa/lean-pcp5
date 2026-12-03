import Pcp5Lean.Section2LeftHandoff

/-! Real right-dispatch continuation in the same unified controller. -/
set_option maxRecDepth 2048
namespace Section2RightHandoff
open Section2BinaryDecoder Section2BinaryWrites Section2Boundary
open Section2StatefulWrites Section2LeftShift Section2LeftComplete
open Section2OrdinaryLatch Section2LeftHandoff

/-- The physical predecessor pass changes phase on its terminating bit. -/
theorem move_run {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2)) (blank : Fin (k+1))
    (boundary : Bool) (t : ℕ) (s : Combined m (k+2)) (w : List Bool)
    (hstart : ¬ Section2LeftBoundary.movingTerminal s)
    (h : ∀ j, j < t → ¬ Section2LeftBoundary.movingTerminal
      (combinedRun Section2LeftBoundary.copyRule j (s,w)).1) :
    unifiedRun δ blank t (.rightMove boundary s,w) =
      (rightExit boundary (combinedRun Section2LeftBoundary.copyRule t (s,w)).1,
       (combinedRun Section2LeftBoundary.copyRule t (s,w)).2) := by
  induction t generalizing s w with
  | zero =>
    cases s with
    | writing | finding => rfl
    | shifting q st => cases st <;> simp_all [Section2LeftBoundary.movingTerminal, rightExit, unifiedRun, combinedRun]
  | succ t ih =>
    cases w with
    | nil =>
      simp only [unifiedRun, unifiedStep, combinedRun, combinedStep]
      apply ih s [] hstart
      intro j hj; exact h j (by omega)
    | cons b tail =>
      have ht : ∀ j, j < t → ¬ Section2LeftBoundary.movingTerminal
          (combinedRun Section2LeftBoundary.copyRule j
            (combinedStep Section2LeftBoundary.copyRule (s,b::tail))).1 := by
        intro j hj; exact h (j+1) (by omega)
      cases t with
      | zero => simp only [unifiedRun, unifiedStep, unifiedTable, combinedRun, combinedStep]
      | succ t =>
        have hp : ¬ Section2LeftBoundary.movingTerminal
            (combinedStep Section2LeftBoundary.copyRule (s,b::tail)).1 := h 1 (by omega)
        simp only [unifiedRun, unifiedStep, unifiedTable, combinedRun, combinedStep]
        cases hs : (combinedTable Section2LeftBoundary.copyRule s b).1 with
        | writing st => exact ih _ _ (by simp [Section2LeftBoundary.movingTerminal]) (by simpa [combinedStep, hs] using ht)
        | finding q op st => exact ih _ _ (by simp [Section2LeftBoundary.movingTerminal]) (by simpa [combinedStep, hs] using ht)
        | shifting q st =>
          cases st with
          | done => simp [combinedStep, hs, Section2LeftBoundary.movingTerminal] at hp
          | boundary out carry => exact ih _ _ (by simp [Section2LeftBoundary.movingTerminal]) (by simpa [combinedStep, hs] using ht)
          | data marked out carry i d => exact ih _ _ (by simp [Section2LeftBoundary.movingTerminal]) (by simpa [combinedStep, hs] using ht)

theorem move_pass {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2)) (blank : Fin (k+1))
    (boundary : Bool) (q : SourceState m) (a : Symbol k) (xs : List (Symbol k)) :
    unifiedRun δ blank (passTime xs)
      (.rightMove boundary (.writing ⟨q,q,false,.start⟩), frames (a::xs)) =
      (rightExit boundary (.shifting q .done), frames (leftResult a xs)) := by
  rw [move_run δ blank boundary _ _ _ (by simp [Section2LeftBoundary.movingTerminal])]
  · simpa [passTime, Nat.add_assoc] using congrArg (fun c => (rightExit boundary c.1,c.2))
        (left_move (Section2LeftBoundary.copyRule (m := m)) q q q a a xs rfl)
  · intro j hj; exact copy_no_early q a xs j hj

/-- Starting the pass consumes the classifier's next bit. -/
theorem classified_pass {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2)) (blank : Fin (k+1))
    (act : Action m (k+2)) (boundary : Bool) (a : Symbol k) (xs : List (Symbol k)) :
    unifiedRun δ blank (passTime xs)
      (.dispatch (.right (.classified act boundary)), frames (a::xs)) =
      (rightExit boundary (.shifting act.next .done), frames (leftResult a xs)) := by
  have hp := move_pass δ blank boundary act.next a xs
  have ht : passTime xs = (passTime xs-1)+1 := by have := passTime_pos xs; omega
  rw [ht] at hp ⊢
  simpa [unifiedRun, unifiedStep, unifiedTable, frames, frame, combinedTable,
    Section2StatefulWrites.step, Section2BinaryWrites.table, rightExit] using hp

/-- Right classification rotates past the neighbor; one real pass restores it. -/
theorem classified_interior {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2)) (blank written neighbor : Fin (k+1))
    (before after : List (Fin (k+1))) (act : Action m (k+2)) :
    ∃ t, 0 < t ∧ unifiedRun δ blank t
      (.dispatch (.right (.classified act false)),
       frames (after.map cell ++ [rightEnd k,leftEnd k] ++ before.map cell ++ [cell written,cell neighbor])) =
      (.handoff (.ready act.next), Section2ReadyInterface.readyQueue (before ++ [written]) neighbor after) := by
  let xs := after.map cell ++ [rightEnd k,leftEnd k] ++ before.map cell ++ [cell written]
  have hn : xs ≠ [] := by simp [xs]
  cases he : xs with
  | nil => exact (hn he).elim
  | cons a tail =>
    have hp := classified_pass δ blank act false a (tail ++ [cell neighbor])
    have hh : leftResult a (tail ++ [cell neighbor]) = cell neighbor :: a :: tail := by
      rw [leftResult, List.getLast?_append, List.dropLast_append_cons]
      simp
    rw [hh] at hp
    refine ⟨passTime (tail ++ [cell neighbor]), passTime_pos _, ?_⟩
    have heq : after.map cell ++ [rightEnd k,leftEnd k] ++ before.map cell ++ [cell written] = a::tail := by
      simpa [xs] using he
    have hi : after.map cell ++ [rightEnd k,leftEnd k] ++ before.map cell ++ [cell written,cell neighbor] =
        a :: (tail ++ [cell neighbor]) := by
      calc
        _ = (after.map cell ++ [rightEnd k,leftEnd k] ++ before.map cell ++ [cell written]) ++ [cell neighbor] := by simp [List.append_assoc]
        _ = _ := by rw [heq]; rfl
    simpa [rightExit, Section2ReadyInterface.readyQueue,
      Section2ReadyInterface.readyFrames, List.map_append, ← List.append_assoc, heq, hi] using hp

/-- Embed the previously checked restart machine until its first ready state.
The very transition reaching ready installs the common unified ready control. -/
def restartReady {m n : ℕ} : Section2RightRestart.Control m n → Prop
  | .ready _ => True
  | _ => False

theorem restart_run {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank : Fin (k+1)) (t : ℕ) (s : Section2RightRestart.Control m (k+2)) (w : List Bool)
    (hs : ¬ restartReady s)
    (h : ∀ j, j < t → ¬ restartReady (Section2RightRestart.run (writerRule δ) blank j (s,w)).1) :
    unifiedRun δ blank t (.restart s,w) =
      (restartExit (Section2RightRestart.run (writerRule δ) blank t (s,w)).1,
       (Section2RightRestart.run (writerRule δ) blank t (s,w)).2) := by
  induction t generalizing s w with
  | zero => cases s <;> simp_all [restartReady, restartExit, unifiedRun, Section2RightRestart.run]
  | succ t ih =>
    cases w with
    | nil =>
      simp only [unifiedRun, unifiedStep, Section2RightRestart.run, Section2RightRestart.step]
      apply ih s [] hs
      intro j hj; exact h j (by omega)
    | cons b tail =>
      have ht : ∀ j, j < t → ¬ restartReady
          (Section2RightRestart.run (writerRule δ) blank j
            (Section2RightRestart.step (writerRule δ) blank (s,b::tail))).1 := by
        intro j hj; exact h (j+1) (by omega)
      cases t with
      | zero => simp only [unifiedRun, unifiedStep, unifiedTable, Section2RightRestart.run, Section2RightRestart.step]
      | succ t =>
        have hp : ¬ restartReady (Section2RightRestart.step (writerRule δ) blank (s,b::tail)).1 := h 1 (by omega)
        simp only [unifiedRun, unifiedStep, unifiedTable, Section2RightRestart.run, Section2RightRestart.step]
        cases he : (Section2RightRestart.table (writerRule δ) blank s b).1 with
        | ready q => simp [Section2RightRestart.step, he, restartReady] at hp
        | writing st => exact ih _ _ (by simp [restartReady]) (by simpa [Section2RightRestart.step, he] using ht)
        | growing q st => exact ih _ _ (by simp [restartReady]) (by simpa [Section2RightRestart.step, he] using ht)
        | detecting q st => exact ih _ _ (by simp [restartReady]) (by simpa [Section2RightRestart.step, he] using ht)
        | first st => exact ih _ _ (by simp [restartReady]) (by simpa [Section2RightRestart.step, he] using ht)
        | second st => exact ih _ _ (by simp [restartReady]) (by simpa [Section2RightRestart.step, he] using ht)

theorem restart_no_ready_iff {m n : ℕ} (s : Section2RightRestart.Control m n) :
    (¬ restartReady s) ↔ ∀ q, s ≠ .ready q := by
  cases s <;> simp [restartReady]

theorem classified_boundary_position {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank written : Fin (k+1)) (before : List (Fin (k+1))) (act : Action m (k+2)) :
    ∃ t, 0 < t ∧ unifiedRun δ blank t
      (.dispatch (.right (.classified act true)),
       frames (leftEnd k :: before.map cell ++ [cell written,rightEnd k])) =
      (.restart (.growing act.next .start),
       frames (rightEnd k :: leftEnd k :: before.map cell ++ [cell written])) := by
  have hp := classified_pass δ blank act true (leftEnd k) (before.map cell ++ [cell written,rightEnd k])
  have hh : leftResult (leftEnd k) (before.map cell ++ [cell written,rightEnd k]) =
      rightEnd k :: leftEnd k :: before.map cell ++ [cell written] := by
    simp [leftResult, List.getLast?_append, List.append_assoc]
  rw [hh] at hp
  exact ⟨_, passTime_pos _, by simpa [rightExit, List.append_assoc] using hp⟩

theorem detect_before {m k : ℕ} (q : SourceState m) (blank : Fin (k+1))
    (xs : List (Fin (k+1))) (j : ℕ) (hj : j < (xs.length+3)*(k+4)) :
    (Section2Completion.detectRun (rightEnd k) j
      (.header, frames (leftEnd k :: xs.map cell ++ [cell blank, rightEnd k]))).1 ≠ .found := by
  let pre := leftEnd k :: xs.map cell ++ [cell blank]
  have hpre : ∀ a ∈ pre, a ≠ rightEnd k := by
    intro a ha
    simp [pre] at ha
    rcases ha with rfl | ⟨x, _, rfl⟩ | rfl
    · exact left_ne_right k
    · exact cell_ne_right x
    · exact cell_ne_right blank
  have ht : (xs.length+3)*(k+4) = pre.length*(k+4)+(k+4) := by simp [pre, Nat.add_mul]; omega
  have hp : leftEnd k :: xs.map cell ++ [cell blank, rightEnd k] = pre ++ [rightEnd k] := by simp [pre, List.append_assoc]
  have he : frames (pre ++ [rightEnd k]) = frames pre ++ frame (rightEnd k) := by simp [frames, List.flatMap_append]
  rw [hp, he]
  by_cases hjp : j ≤ pre.length*(k+4)
  · apply Section2RightRestart.detector_no_earlier _ _ (pre.length*(k+4)) j hjp
    rw [Section2Completion.detect_frames _ pre _ hpre]
    simp
  · have htime : j = pre.length*(k+4) + (j-pre.length*(k+4)) := by omega
    rw [htime, Section2Completion.detectRun_add, Section2Completion.detect_frames _ pre _ hpre]
    have hh := Section2RightRestart.detector_frame_no_early (rightEnd k) (rightEnd k) (frames pre)
      (j-pre.length*(k+4)) (by rw [ht] at hj; omega)
    simpa using hh

theorem grow_detect_step {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank : Fin (k+1)) (q : SourceState m) (b : Bool) (tail : List Bool) (t : ℕ) :
    unifiedRun δ blank (t+1) (.restart (.growing q .done), b::tail) =
      unifiedRun δ blank (t+1) (.restart (.detecting q .header), b::tail) := by
  simp [unifiedRun, unifiedStep, unifiedTable, Section2RightRestart.table]

/-- Reuse the checked right growth, unique delimiter detection and two landing
passes, with each embedding exit triggered on a real bit. -/
theorem boundary_finish {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank written : Fin (k+1)) (before : List (Fin (k+1))) (q : SourceState m) :
    ∃ t, 0 < t ∧ unifiedRun δ blank t
      (.restart (.growing q .start), frames (rightEnd k :: leftEnd k :: before.map cell ++ [cell written])) =
      (.handoff (.ready q), Section2ReadyInterface.readyQueue (before ++ [written]) blank []) := by
  let old := before ++ [written]
  let gxs := leftEnd k :: old.map cell
  let gt := (k+4) + gxs.length*(k+4) + (k+4)
  let dt := (old.length+3)*(k+4)
  let xs1 := old.map cell ++ [cell blank, rightEnd k]
  let xs2 := leftEnd k :: old.map cell ++ [cell blank]
  let p1 := Section2RightRestart.passTime xs1
  let p2 := Section2RightRestart.passTime xs2
  refine ⟨gt+dt+p1+p2, by dsimp [gt]; omega, ?_⟩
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

theorem classified_boundary {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank written : Fin (k+1)) (before : List (Fin (k+1))) (act : Action m (k+2)) :
    ∃ t, 0 < t ∧ unifiedRun δ blank t
      (.dispatch (.right (.classified act true)),
       frames (leftEnd k :: before.map cell ++ [cell written,rightEnd k])) =
      (.handoff (.ready act.next), Section2ReadyInterface.readyQueue (before ++ [written]) blank []) := by
  obtain ⟨t, ht, hp⟩ := classified_boundary_position δ blank written before act
  obtain ⟨u, hu, hf⟩ := boundary_finish δ blank written before act.next
  refine ⟨t+u, by omega, ?_⟩
  rw [unifiedRun_add, hp]
  exact hf

/-- No classification can be produced before the final bit of a legal frame. -/
theorem classifier_no_early {m k : ℕ} (act : Action m (k+2)) (a : Symbol k)
    (tail : List Bool) (j : ℕ) (hj : j < k+4) :
    ∀ b, (Section2Dispatch.run j (.header act, frame a ++ tail)).1 ≠ .classified act b := by
  cases j with
  | zero => simp [Section2Dispatch.run]
  | succ j =>
    have hs : code a = (code a).take j ++ (code a).drop j := (List.take_append_drop j _).symm
    have hh := Section2Dispatch.data_prefix act ((code a).take j)
      ((code a).drop j ++ tail ++ [false]) 0 (by simp only [List.length_take, code_length]; omega)
      ((0,none) : Section2BinaryDecoder.Control (k+2))
    have hl : ((code a).take j).length = j := by simp only [List.length_take, code_length]; omega
    simp only [hl, zero_add, List.append_assoc] at hh
    have hz : (⟨0, by omega⟩ : Fin (k+4)) = 0 := rfl
    rw [hz] at hh
    simp only [Section2Dispatch.run, Section2Dispatch.step, Section2Dispatch.table, frame, List.cons_append]
    rw [hs]; simp only [List.append_assoc]; rw [hh]; simp

theorem classifier_control_action {m k : ℕ} (act : Action m (k+2)) (t : ℕ) (w : List Bool) :
    (Section2Dispatch.run t (.header act,w)).1 = .header act ∨
    (∃ i d, (Section2Dispatch.run t (.header act,w)).1 = .data act i d) ∨
    (∃ b, (Section2Dispatch.run t (.header act,w)).1 = .classified act b) := by
  have inv : ∀ t (s : Section2Dispatch.Control m (k+2)) (w : List Bool),
      (s = .header act ∨ (∃ i d, s = .data act i d) ∨ (∃ b, s = .classified act b)) →
      ((Section2Dispatch.run t (s,w)).1 = .header act ∨
      (∃ i d, (Section2Dispatch.run t (s,w)).1 = .data act i d) ∨
      (∃ b, (Section2Dispatch.run t (s,w)).1 = .classified act b)) := by
    intro t
    induction t with
    | zero => intro s w h; exact h
    | succ t ih =>
      intro s w h
      cases w with
      | nil => simpa [Section2Dispatch.run, Section2Dispatch.step] using ih s [] h
      | cons b tail =>
        simp only [Section2Dispatch.run, Section2Dispatch.step]
        apply ih
        rcases h with h | ⟨i,d,h⟩ | ⟨z,h⟩
        · subst s; simp [Section2Dispatch.table]
        · subst s; simp only [Section2Dispatch.table]; split <;> simp
        · subst s; simp [Section2Dispatch.table]
  exact inv t _ _ (by simp)

theorem unified_classifier {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank : Fin (k+1)) (act : Action m (k+2)) (a : Symbol k) (tail : List Bool) :
    unifiedRun δ blank (k+4) (.dispatch (.right (.header act)), frame a ++ tail) =
      (.dispatch (.right (.classified act (a == Section2Dispatch.target act))), tail ++ frame a) := by
  rw [dispatch_run_before]
  · rw [Section2LeftDispatch.right_run, Section2Dispatch.classify_frame]
  · intro j hj
    rw [Section2LeftDispatch.right_run]
    have hs := classifier_control_action act j (frame a ++ tail)
    rcases hs with h | ⟨i,d,h⟩ | ⟨b,h⟩
    · simp [h, isClassified]
    · simp [h, isClassified]
    · exact (classifier_no_early act a tail j hj b h).elim

theorem unified_writer {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank : Fin (k+1)) (q r : SourceState m) (initial : Action m (k+2))
    (a : Symbol k) (xs : List (Symbol k)) :
    unifiedRun δ blank ((k+4)+xs.length*(k+4)+(k+4))
      (.dispatch (.writing ⟨⟨q,r,false,.start⟩,initial⟩), frames (a::xs)) =
      (.dispatch (.writing ⟨⟨q,(δ q a).next,true,.done⟩,δ q a⟩), frames (xs ++ [(δ q a).write])) := by
  rw [dispatch_run_before]
  · rw [Section2LeftDispatch.writing_before]
    · have hp := Section2OrdinaryLatch.transition δ q r initial a xs
      simpa using congrArg (fun c => (Unified.dispatch (Section2LeftDispatch.Control.writing c.1),c.2)) hp
    · intro j hj
      have hp := Section2OrdinaryLatch.run_project δ j (⟨⟨q,r,false,.start⟩,initial⟩, frames (a::xs))
      have hp2 := Section2StatefulWrites.run_project (writerRule δ) j (⟨q,r,false,.start⟩, frames (a::xs))
      have hn := Section2LeftBoundary.writer_transition_no_early_done
        (Section2StatefulWrites.choose (writerRule δ) q) a xs j (by simpa using hj)
      intro he
      apply hn
      exact (congrArg Prod.fst hp2.2).symm.trans ((congrArg (fun c => c.1.inner) hp).symm.trans he)
  · intro j hj
    rw [Section2LeftDispatch.writing_before]
    · simp [isClassified]
    · intro i hi
      have hp := Section2OrdinaryLatch.run_project δ i (⟨⟨q,r,false,.start⟩,initial⟩, frames (a::xs))
      have hp2 := Section2StatefulWrites.run_project (writerRule δ) i (⟨q,r,false,.start⟩, frames (a::xs))
      have hn := Section2LeftBoundary.writer_transition_no_early_done
        (Section2StatefulWrites.choose (writerRule δ) q) a xs i (by simpa using (show i < (k+4)+xs.length*(k+4)+(k+4) by omega))
      intro he
      apply hn
      exact (congrArg Prod.fst hp2.2).symm.trans ((congrArg (fun c => c.1.inner) hp).symm.trans he)

theorem writer_to_classifier {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank : Fin (k+1)) (st : Section2OrdinaryLatch.State m (k+2))
    (hdone : st.writer.inner = .done) (hdir : st.action.dir = true) (b : Bool) (tail : List Bool) (t : ℕ) :
    unifiedRun δ blank (t+1) (.dispatch (.writing st), b::tail) =
      unifiedRun δ blank (t+1) (.dispatch (.right (.header st.action)), b::tail) := by
  simp [unifiedRun, unifiedStep, unifiedTable, Section2LeftDispatch.table, hdone, hdir]

theorem unified_write_classify {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank : Fin (k+1)) (q r : SourceState m) (initial : Action m (k+2))
    (a neighbor : Symbol k) (xs : List (Symbol k)) (hd : (δ q a).dir = true) :
    let wt := (k+4)+(xs.length+1)*(k+4)+(k+4)
    unifiedRun δ blank (wt+(k+4))
      (.dispatch (.writing ⟨⟨q,r,false,.start⟩,initial⟩), frames (a::neighbor::xs)) =
      (.dispatch (.right (.classified (δ q a) (neighbor == Section2Dispatch.target (δ q a)))),
       frames (xs ++ [(δ q a).write, neighbor])) := by
  dsimp only
  rw [unifiedRun_add]
  have hw := unified_writer δ blank q r initial a (neighbor::xs)
  simp only [List.length_cons] at hw
  rw [hw]
  have ht : k+4 = (k+3)+1 := by omega
  rw [ht]
  have hin : frames ((neighbor::xs) ++ [(δ q a).write]) =
      false :: (code neighbor ++ frames (xs ++ [(δ q a).write])) := by simp [frames, frame, List.flatMap_append]
  rw [hin, writer_to_classifier δ blank _ rfl hd, ← hin]
  have he : frames ((neighbor::xs) ++ [(δ q a).write]) =
      frame neighbor ++ frames (xs ++ [(δ q a).write]) := by simp [frames]
  rw [he, ← ht, unified_classifier]
  simp [frames, List.flatMap_append, List.append_assoc]

/-- End-to-end right interior move, with an arbitrary cell-valued write. -/
theorem unified_right_interior {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank a written neighbor : Fin (k+1)) (before after : List (Fin (k+1)))
    (q r : SourceState m) (initial : Action m (k+2))
    (hd : (δ q (cell a)).dir = true) (hw : (δ q (cell a)).write = cell written) :
    ∃ t, 0 < t ∧ unifiedRun δ blank t
      (.dispatch (.writing ⟨⟨q,r,false,.start⟩,initial⟩),
       Section2ReadyInterface.readyQueue before a (neighbor::after)) =
      (.handoff (.ready (δ q (cell a)).next),
       Section2ReadyInterface.readyQueue (before ++ [written]) neighbor after) := by
  let xs := after.map cell ++ [rightEnd k,leftEnd k] ++ before.map cell
  let wt := (k+4)+(xs.length+1)*(k+4)+(k+4)
  obtain ⟨u, hu, hr⟩ := classified_interior δ blank written neighbor before after (δ q (cell a))
  refine ⟨wt+(k+4)+u, by dsimp [wt]; omega, ?_⟩
  rw [unifiedRun_add]
  have hc := unified_write_classify δ blank q r initial (cell a) (cell neighbor) xs hd
  have hb : (cell neighbor == Section2Dispatch.target (δ q (cell a))) = false := by
    simp [Section2Dispatch.target, hd, cell_ne_right]
  rw [hw, hb] at hc
  have hi : Section2ReadyInterface.readyQueue before a (neighbor::after) =
      frames (cell a::cell neighbor::xs) := by
    simp [Section2ReadyInterface.readyQueue, Section2ReadyInterface.readyFrames, xs, List.append_assoc]
  rw [hi]
  change unifiedRun δ blank u (unifiedRun δ blank ((k+4)+(xs.length+1)*(k+4)+(k+4)+(k+4)) _) = _
  rw [hc]
  exact hr

/-- End-to-end right boundary move, including physical growth and landing. -/
theorem unified_right_boundary {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank a written : Fin (k+1)) (before : List (Fin (k+1)))
    (q r : SourceState m) (initial : Action m (k+2))
    (hd : (δ q (cell a)).dir = true) (hw : (δ q (cell a)).write = cell written) :
    ∃ t, 0 < t ∧ unifiedRun δ blank t
      (.dispatch (.writing ⟨⟨q,r,false,.start⟩,initial⟩), Section2ReadyInterface.readyQueue before a []) =
      (.handoff (.ready (δ q (cell a)).next),
       Section2ReadyInterface.readyQueue (before ++ [written]) blank []) := by
  let xs := leftEnd k :: before.map cell
  let wt := (k+4)+(xs.length+1)*(k+4)+(k+4)
  obtain ⟨u, hu, hr⟩ := classified_boundary δ blank written before (δ q (cell a))
  refine ⟨wt+(k+4)+u, by dsimp [wt]; omega, ?_⟩
  rw [unifiedRun_add]
  have hc := unified_write_classify δ blank q r initial (cell a) (rightEnd k) xs hd
  have hb : (rightEnd k == Section2Dispatch.target (δ q (cell a))) = true := by
    simp [Section2Dispatch.target, hd]
  rw [hw, hb] at hc
  have hi : Section2ReadyInterface.readyQueue before a [] =
      frames (cell a::rightEnd k::xs) := by
    simp [Section2ReadyInterface.readyQueue, Section2ReadyInterface.readyFrames, xs]
  rw [hi]
  change unifiedRun δ blank u (unifiedRun δ blank ((k+4)+(xs.length+1)*(k+4)+(k+4)+(k+4)) _) = _
  rw [hc]
  exact hr

/-- Ready executes the first fresh writer row on the current bit. -/
theorem ready_first_bit {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank : Fin (k+1)) (q : SourceState m) (b : Bool) (tail : List Bool) :
    unifiedStep δ blank (.handoff (.ready q), b::tail) =
      (.dispatch (.writing ⟨⟨q,q,false,.scan 0 (0,none)⟩,initialAction q⟩), tail ++ [true]) := by
  rfl

/-- A fresh ordinary writer instead consumes the first bit and marks it. -/
theorem writer_first_bit {m k : ℕ} (δ : Section2OrdinaryLatch.Rule m (k+2))
    (blank : Fin (k+1)) (q : SourceState m) (initial : Action m (k+2))
    (b : Bool) (tail : List Bool) :
    unifiedStep δ blank (.dispatch (.writing ⟨⟨q,q,false,.start⟩,initial⟩), b::tail) =
      (.dispatch (.writing ⟨⟨q,q,false,.scan 0 (0,none)⟩,initial⟩), tail ++ [true]) := by
  rfl

end Section2RightHandoff
