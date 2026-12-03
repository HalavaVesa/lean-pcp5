import Pcp5Lean.Stage12General

/-! The Table 3.1 extension. Transition rules specify one or two written symbols
and a next state; the double marker occurs only for a two-symbol write in the
ordinary (unflagged) case. -/
namespace Pcp5Lean.Simulation.Stage3
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1

inductive Write where
  | one (a : Bool)
  | two (a b : Bool)
  deriving DecidableEq

structure Rule where
  write : Write
  target : ℕ

abbrev Rules := ℕ → Bool → Rule

def symbol (N : ℕ) (b : Bool) : List Bool := tape N (if b then 2 else 1)
def doubleMarker (N : ℕ) : List Bool := spike 39 (p N + 40)
def writeWord (N : ℕ) : Write → List Bool
  | .one a => symbol N a
  | .two a b => symbol N a ++ symbol N b

def action (N : ℕ) (rules : Rules) (i : ℕ) (flag read : Bool) : List Bool :=
  let r := rules i read
  (match r.write with
    | .one _ => []
    | .two _ _ => if flag then [] else doubleMarker N) ++
    writeWord N r.write ++ state1 N r.target false

def lower3 (N : ℕ) (rules : Rules) (k : ℕ) : List Bool :=
  if 2 ≤ k / 30 ∧ k / 30 ≤ N + 1 then
    if k % 30 = 1 then action N rules (k / 30 - 1) false false else
    if k % 30 = 2 then action N rules (k / 30 - 1) false true else
    if k % 30 = 3 then tape N 1 else
    if k % 30 = 4 then tape N 2 else
    if k % 30 = 5 then mu N else
    if k % 30 = 11 then action N rules (k / 30 - 1) true false else
    if k % 30 = 12 then action N rules (k / 30 - 1) true true else
    if k % 30 = 13 then tape N 1 else
    if k % 30 = 14 then tape N 2 else
    if k % 30 = 15 then mu N else Stage2.lower2 N k
  else Stage2.lower2 N k

def upper3 (N k : ℕ) : List Bool :=
  if k % 30 = 24 ∧ 1 ≤ k / 30 ∧ k / 30 ≤ N then
    List.replicate (p N - 30 * (k / 30) - 30) false else
  if k % 30 = 29 ∧ 1 ≤ k / 30 ∧ k / 30 ≤ N then
    List.replicate (p N - 30 * (k / 30) - 40) false else Stage2.upper2 N k

def program (N : ℕ) (rules : Rules) : CyclicProgram where
  period := p N
  positive := (Stage2.program N).positive
  appendant pc := if pc.val < z N then lower3 N rules pc.val else upper3 N (pc.val - z N)

def halt (N : ℕ) (rules : Rules) : Fin (program N rules).period := Stage2.halt N

theorem table31_state_rows (N i : ℕ) (hi : 1 ≤ i ∧ i ≤ N) :
    upper3 N (30*i+24) = List.replicate (p N-30*i-30) false ∧
    upper3 N (30*i+29) = List.replicate (p N-30*i-40) false := by
  have h24 : (30*i+24)/30 = i := by omega
  have h29 : (30*i+29)/30 = i := by omega
  simp [upper3, Nat.add_mod, h24, h29, hi.1, hi.2]

theorem table31_object_rows (N i : ℕ) (rules : Rules) (hi : 1 ≤ i ∧ i ≤ N) :
    lower3 N rules (30*i+31) = action N rules i false false ∧
    lower3 N rules (30*i+32) = action N rules i false true ∧
    lower3 N rules (30*i+33) = tape N 1 ∧
    lower3 N rules (30*i+34) = tape N 2 ∧
    lower3 N rules (30*i+35) = mu N ∧
    lower3 N rules (30*i+41) = action N rules i true false ∧
    lower3 N rules (30*i+42) = action N rules i true true ∧
    lower3 N rules (30*i+43) = tape N 1 ∧
    lower3 N rules (30*i+44) = tape N 2 ∧
    lower3 N rules (30*i+45) = mu N := by
  have hd : ∀ r, 31 ≤ r → r ≤ 45 → (30*i+r)/30 = i+1 := by intro r a b; omega
  have hd1 := hd 31 (by omega) (by omega)
  have hd2 := hd 32 (by omega) (by omega)
  have hd3 := hd 33 (by omega) (by omega)
  have hd4 := hd 34 (by omega) (by omega)
  have hd5 := hd 35 (by omega) (by omega)
  have hd11 := hd 41 (by omega) (by omega)
  have hd12 := hd 42 (by omega) (by omega)
  have hd13 := hd 43 (by omega) (by omega)
  have hd14 := hd 44 (by omega) (by omega)
  have hd15 := hd 45 (by omega) (by omega)
  simp [lower3, Nat.add_mod, hd1, hd2, hd3, hd4, hd5, hd11, hd12, hd13, hd14, hd15, show 2 ≤ i+1 by omega, show i+1 ≤ N+1 by omega]

/-- The earlier tables' fixed entries are preserved in both halves. -/
theorem shared_fixed_agreement (N k : ℕ) (rules : Rules) (hk : k ≤ 28) :
    lower3 N rules k = Stage2.lower2 N k ∧ upper3 N k = Stage2.upper2 N k := by
  have hq : k / 30 = 0 := by omega
  simp [lower3, upper3, hq]

/-- All six residue classes used by positive-state Stage 1 and 2 rows are
preserved; Table 3.1 occupies different residue classes in each half. -/
theorem shared_state_agreement (N i r : ℕ) (rules : Rules)
    (hr : r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 25 ∨ r = 26 ∨ r = 27) :
    lower3 N rules (30*i+r) = Stage2.lower2 N (30*i+r) ∧
      upper3 N (30*i+r) = Stage2.upper2 N (30*i+r) := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [lower3, upper3, Nat.add_mod]

/-- Actual selected appendants of the old fragment agree at all fixed and
state residue classes used in its checked traversals. -/
theorem selected_agreement (N off : ℕ) (rules : Rules) (phase : Bool) (hoff : off < z N)
    (h : off ≤ 28 ∨ ∃ i r, off = 30*i+r ∧
      (r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 25 ∨ r = 26 ∨ r = 27)) :
    (program N rules).appendant (shiftPC (program N rules) (Stage1.marker N phase) off) =
      (Stage2.program N).appendant (shiftPC (Stage2.program N) (Stage1.marker N phase) off) := by
  have hv : (shiftPC (program N rules) (Stage1.marker N phase) off).val =
      (if phase then z N else 0) + off := selected_pc N off phase hoff
  have hv' : (shiftPC (Stage2.program N) (Stage1.marker N phase) off).val =
      (if phase then z N else 0) + off := selected_pc N off phase hoff
  have ha : lower3 N rules off = Stage2.lower2 N off ∧ upper3 N off = Stage2.upper2 N off := by
    rcases h with h | ⟨i,r,rfl,hr⟩
    · exact shared_fixed_agreement N off rules h
    · exact shared_state_agreement N i r rules hr
  change (if (shiftPC (program N rules) (Stage1.marker N phase) off).val < z N then _ else _) =
    (if (shiftPC (Stage2.program N) (Stage1.marker N phase) off).val < z N then _ else _)
  rw [hv, hv']
  cases phase <;> simp [hoff, ha.1, ha.2]

/-- The transcription contains no row for mu-prime at these markers;
its currently compiled appendant is the default empty word. -/
theorem missing_mu_prime_row (N i : ℕ) (rules : Rules) (hi : 1 ≤ i ∧ i ≤ N) :
    lower3 N rules (30*i+36) = [] ∧ lower3 N rules (30*i+46) = [] := by
  have hd36 : (30*i+36)/30 = i+1 := by omega
  have hd46 : (30*i+46)/30 = i+1 := by omega
  have hn36 : 30*i+36 ≠ nwH N := by dsimp [nwH]; omega
  have hn46 : 30*i+46 ≠ nwH N := by dsimp [nwH]; omega
  simp [lower3, Stage2.lower2, lower, Nat.add_mod, hd36, hd46, hn36, hn46,
    show 30*i+36 ≠ 23 by omega, show 30*i+36 ≠ 24 by omega,
    show 30*i+36 ≠ 25 by omega, show 30*i+36 ≠ 26 by omega,
    show 30*i+36 ≠ 27 by omega, show 30*i+36 ≠ 28 by omega,
    show 30*i+46 ≠ 23 by omega, show 30*i+46 ≠ 24 by omega,
    show 30*i+46 ≠ 25 by omega, show 30*i+46 ≠ 26 by omega,
    show 30*i+46 ≠ 27 by omega, show 30*i+46 ≠ 28 by omega,
    show 30*i+36 ≠ 0 by omega, show 30*i+36 ≠ 1 by omega,
    show 30*i+36 ≠ 2 by omega, show 30*i+36 ≠ 3 by omega,
    show 30*i+36 ≠ 4 by omega, show 30*i+36 ≠ 5 by omega,
    show 30*i+36 ≠ 6 by omega, show 30*i+36 ≠ 11 by omega,
    show 30*i+36 ≠ 12 by omega, show 30*i+36 ≠ 13 by omega,
    show 30*i+36 ≠ 14 by omega, show 30*i+36 ≠ 15 by omega,
    show 30*i+36 ≠ 16 by omega, show 30*i+46 ≠ 0 by omega,
    show 30*i+46 ≠ 1 by omega, show 30*i+46 ≠ 2 by omega,
    show 30*i+46 ≠ 3 by omega, show 30*i+46 ≠ 4 by omega,
    show 30*i+46 ≠ 5 by omega, show 30*i+46 ≠ 6 by omega,
    show 30*i+46 ≠ 11 by omega, show 30*i+46 ≠ 12 by omega,
    show 30*i+46 ≠ 13 by omega, show 30*i+46 ≠ 14 by omega,
    show 30*i+46 ≠ 15 by omega, show 30*i+46 ≠ 16 by omega]

/-- Transport any earlier one-hot safe traversal whose selected appendant
agrees. This covers arbitrary waiting queues and both program phases. -/
theorem transport_safe_spike (N off len : ℕ) (rules : Rules)
    (pc : Fin (program N rules).period) (waiting : List Bool) (hoff : off < len)
    (agree : (program N rules).appendant (shiftPC (program N rules) pc off) =
      (Stage2.program N).appendant (shiftPC (Stage2.program N) pc off))
    (endpc : Fin (program N rules).period) (endqueue : List Bool)
    (old : SafeRun (Stage2.program N) (Stage2.halt N) len
      ⟨pc, spike off len ++ waiting⟩ ⟨endpc, endqueue⟩) :
    SafeRun (program N rules) (halt N rules) len
      ⟨pc, spike off len ++ waiting⟩ ⟨endpc, endqueue⟩ := by
  have hn : shiftPC (program N rules) pc off ≠ halt N rules := by
    intro he
    have hr := cyclic_consume_zeros (Stage2.program N) pc off
      (true :: (List.replicate (len - off - 1) false ++ waiting))
    have hr' : CyclicRun (Stage2.program N) off ⟨pc, spike off len ++ waiting⟩
        ⟨shiftPC (Stage2.program N) pc off,
          true :: (List.replicate (len - off - 1) false ++ waiting)⟩ := by
      simpa [spike, List.append_assoc] using hr
    have hs := safe_prefix_no_firing _ _ old off hoff _ hr'
    apply hs
    exact ⟨he, _, rfl⟩
  have ht := traverse_spike (Stage2.program N) pc off len hoff waiting
  have eq := Stage2.run_unique (Stage2.program N) (safe_to_run _ _ old) ht
  cases eq
  apply safe_of_prefix
  · have htnew := traverse_spike (program N rules) pc off len hoff waiting
    rw [agree] at htnew
    convert htnew using 1 <;> congr 2 <;> apply Fin.ext <;> rfl
  · exact spike_no_halt (program N rules) pc (halt N rules) off len hoff waiting hn

/-- The earlier fixed-object and live-counter traversals are genuinely
transported into the extension, rather than only compared by lookup. -/
theorem transport_fixed (N k : ℕ) (rules : Rules) (phase : Bool) (waiting : List Bool)
    (hk : 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N rules) (halt N rules) (p N)
      ⟨Stage1.marker N phase, tape N k ++ waiting⟩
      ⟨Stage1.marker N phase, waiting ++ tape N k⟩ := by
  have hoff : k < p N := by dsimp [p, z, nwZ]; omega
  have ha := selected_agreement N k rules phase (by dsimp [z, nwZ]; omega) (Or.inl (by omega))
  have old := Stage2.transport_fixed N k phase waiting hk
  simpa [tape, word] using transport_safe_spike N k (p N) rules (Stage1.marker N phase)
    waiting hoff ha (Stage1.marker N phase) (waiting ++ tape N k) (by simpa [tape, word, Stage2.marker] using old)

theorem transport_mu (N : ℕ) (rules : Rules) (phase : Bool) (waiting : List Bool) :
    SafeRun (program N rules) (halt N rules) (z N)
      ⟨Stage1.marker N phase, mu N ++ waiting⟩
      ⟨Stage1.marker N (!phase), waiting ++ tape N (if phase then 6 else 5)⟩ := by
  have hoff : 0 < z N := by dsimp [z, nwZ]; omega
  have ha := selected_agreement N 0 rules phase hoff (Or.inl (by omega))
  have old := Stage2.transport_mu N phase waiting
  simpa [mu, word] using transport_safe_spike N 0 (z N) rules (Stage1.marker N phase)
    waiting hoff ha (Stage1.marker N (!phase)) (waiting ++ tape N (if phase then 6 else 5))
      (by simpa [mu, word, Stage2.marker] using old)

def stateOff (i : ℕ) (flag : Bool) : ℕ := 30*i + if flag then 19 else 14
def stateLen (N i : ℕ) (flag : Bool) : ℕ := z N + 30*i + if flag then 30 else 20
def base (i : ℕ) (flag : Bool) : ℕ := 30*i + if flag then 40 else 30
def padding (N i : ℕ) (flag : Bool) : ℕ := p N - base i flag

def objectPC (N : ℕ) (rules : Rules) (i : ℕ) (flag : Bool) : Fin (program N rules).period :=
  shiftPC (program N rules) (Stage1.marker N false) (base i flag)

lemma objectPC_val (N i : ℕ) (rules : Rules) (flag : Bool) (hi : i ≤ N) :
    (objectPC N rules i flag).val = base i flag := by
  change (0 + base i flag) % p N = base i flag
  simp only [Nat.zero_add]
  apply Nat.mod_eq_of_lt
  dsimp [base, p, z, nwZ]
  split <;> omega

lemma state_end_pc (N i : ℕ) (rules : Rules) (flag : Bool) (hi : i ≤ N) :
    shiftPC (program N rules) (Stage1.marker10 N true) (stateLen N i flag) = objectPC N rules i flag := by
  apply Fin.ext
  change ((Stage1.marker10 N true).val + stateLen N i flag) % p N = _
  have hm : (Stage1.marker10 N true).val = z N + 10 := by
    exact selected_pc N 10 true (by dsimp [z, nwZ]; omega)
  rw [hm]
  have he : z N + 10 + stateLen N i flag = p N + base i flag := by
    dsimp [stateLen, base, p]; cases flag <;> simp <;> omega
  rw [he, Nat.add_mod_left]
  rw [objectPC_val N i rules flag hi]
  apply Nat.mod_eq_of_lt
  dsimp [base, p, z, nwZ]; split <;> omega

lemma state_selected (N i : ℕ) (rules : Rules) (flag : Bool) (hi : 1 ≤ i ∧ i ≤ N) :
    (program N rules).appendant (shiftPC (program N rules) (Stage1.marker10 N true) (stateOff i flag)) =
      List.replicate (padding N i flag) false := by
  have hoff : 10 + stateOff i flag < z N := by dsimp [stateOff, z, nwZ]; split <;> omega
  have hv : (shiftPC (program N rules) (Stage1.marker10 N true) (stateOff i flag)).val =
      z N + (10 + stateOff i flag) := by
    change (shiftPC (Stage1.program N) (Stage1.marker10 N true) (stateOff i flag)).val = _
    rw [Stage1.marker10, shift_add, selected_pc N _ true hoff]
    simp
  change (if (shiftPC (program N rules) (Stage1.marker10 N true) (stateOff i flag)).val < z N then _ else _) = _
  rw [hv]
  simp only [show ¬ z N + (10 + stateOff i flag) < z N by omega, ↓reduceIte,
    Nat.add_sub_cancel_left]
  have hr := table31_state_rows N i hi
  cases flag
  · simpa [stateOff, padding, base, ← Nat.sub_sub, show 10 + (30*i+14) = 30*i+24 by omega] using hr.1
  · simpa [stateOff, padding, base, ← Nat.sub_sub, show 10 + (30*i+19) = 30*i+29 by omega] using hr.2
/-- The actual Stage 3 state word is read at the checked upper-half entry. -/
theorem traverse_state (N i : ℕ) (rules : Rules) (flag : Bool) (waiting : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) :
    SafeRun (program N rules) (halt N rules) (stateLen N i flag)
      ⟨Stage1.marker10 N true, state3 N i flag ++ waiting⟩
      ⟨objectPC N rules i flag, waiting ++ List.replicate (padding N i flag) false⟩ := by
  have hlen : stateOff i flag < stateLen N i flag := by
    dsimp [stateOff, stateLen, z, nwZ]; split <;> omega
  have hs : shiftPC (program N rules) (Stage1.marker10 N true) (stateOff i flag) ≠ halt N rules := by
    intro h
    have hv := congrArg Fin.val h
    have hoff : 10 + stateOff i flag < z N := by dsimp [stateOff, z, nwZ]; split <;> omega
    change (shiftPC (Stage1.program N) (Stage1.marker10 N true) (stateOff i flag)).val = nwH N at hv
    rw [Stage1.marker10, shift_add, selected_pc N _ true hoff] at hv
    dsimp [stateOff, z, nwZ, nwH] at hv
    cases flag <;> simp at hv <;> omega
  apply safe_of_prefix
  · have h := traverse_spike (program N rules) (Stage1.marker10 N true)
      (stateOff i flag) (stateLen N i flag) hlen waiting
    rw [state_selected N i rules flag hi, state_end_pc N i rules flag hi.2] at h
    cases flag <;> simpa [state3, stateOff, stateLen, word] using h
  · cases flag <;> simpa [state3, stateOff, stateLen, word] using
      spike_no_halt (program N rules) (Stage1.marker10 N true) (halt N rules)
        (stateOff i _) (stateLen N i _) hlen waiting hs

def objectOutput (N : ℕ) (rules : Rules) (i : ℕ) (flag : Bool) (k : ℕ) : List Bool :=
  if k = 1 then action N rules i flag false else
  if k = 2 then action N rules i flag true else
  if k = 3 then tape N 1 else if k = 4 then tape N 2 else if k = 5 then mu N else []

lemma object_selected (N i k : ℕ) (rules : Rules) (flag : Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hk : 1 ≤ k ∧ k ≤ 6) :
    (program N rules).appendant (shiftPC (program N rules) (objectPC N rules i flag) k) =
      objectOutput N rules i flag k := by
  have hb : base i flag + k < z N := by dsimp [base, z, nwZ]; split <;> omega
  have hv : (shiftPC (program N rules) (objectPC N rules i flag) k).val = base i flag + k := by
    change (shiftPC (Stage1.program N) (shiftPC (Stage1.program N) (Stage1.marker N false)
      (base i flag)) k).val = _
    rw [shift_add, selected_pc N _ false hb]
    simp
  change (if (shiftPC (program N rules) (objectPC N rules i flag) k).val < z N then _ else _) = _
  rw [hv, if_pos hb]
  have hr := table31_object_rows N i rules hi
  have hm := missing_mu_prime_row N i rules hi
  rcases hk with ⟨ha,hb'⟩
  interval_cases k <;> cases flag <;> simp only [base, objectOutput, ↓reduceIte] <;>
    first
    | convert hr.1 using 1 <;> congr 1 <;> omega
    | convert hr.2.1 using 1 <;> congr 1 <;> omega
    | convert hr.2.2.1 using 1 <;> congr 1 <;> omega
    | convert hr.2.2.2.1 using 1 <;> congr 1 <;> omega
    | convert hr.2.2.2.2.1 using 1 <;> congr 1 <;> omega
    | convert hr.2.2.2.2.2.1 using 1 <;> congr 1 <;> omega
    | convert hr.2.2.2.2.2.2.1 using 1 <;> congr 1 <;> omega
    | convert hr.2.2.2.2.2.2.2.1 using 1 <;> congr 1 <;> omega
    | convert hr.2.2.2.2.2.2.2.2.1 using 1 <;> congr 1 <;> omega
    | convert hr.2.2.2.2.2.2.2.2.2 using 1 <;> congr 1 <;> omega
    | convert hm.1 using 1 <;> congr 1 <;> omega
    | convert hm.2 using 1 <;> congr 1 <;> omega

lemma object_pc_full (N i : ℕ) (rules : Rules) (flag : Bool) :
    shiftPC (program N rules) (objectPC N rules i flag) (p N) = objectPC N rules i flag := by
  apply Fin.ext
  change ((objectPC N rules i flag).val + p N) % p N = (objectPC N rules i flag).val
  rw [Nat.add_mod_right]; apply Nat.mod_eq_of_lt; exact (objectPC N rules i flag).isLt

lemma object_pc_ne_halt (N i k : ℕ) (rules : Rules) (flag : Bool)
    (hi : i ≤ N) (hk : 1 ≤ k ∧ k ≤ 6) :
    shiftPC (program N rules) (objectPC N rules i flag) k ≠ halt N rules := by
  intro h
  have hv := congrArg Fin.val h
  have hoff : base i flag + k < z N := by dsimp [base, z, nwZ]; split <;> omega
  change (shiftPC (Stage1.program N) (shiftPC (Stage1.program N) (Stage1.marker N false)
      (base i flag)) k).val = nwH N at hv
  rw [shift_add, selected_pc N _ false hoff] at hv
  dsimp [base, nwH] at hv
  cases flag <;> simp at hv <;> omega

/-- Each listed object is traversed with the actual table appendant. -/
theorem traverse_object (N i k : ℕ) (rules : Rules) (flag : Bool) (waiting : List Bool)
    (hi : 1 ≤ i ∧ i ≤ N) (hk : 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N rules) (halt N rules) (p N)
      ⟨objectPC N rules i flag, tape N k ++ waiting⟩
      ⟨objectPC N rules i flag, waiting ++ objectOutput N rules i flag k⟩ := by
  have hlen : k < p N := by dsimp [p, z, nwZ]; omega
  apply safe_of_prefix
  · have h := traverse_spike (program N rules) (objectPC N rules i flag) k (p N) hlen waiting
    rw [object_selected N i k rules flag hi hk, object_pc_full] at h
    simpa [tape, word] using h
  · simpa [tape, word] using spike_no_halt (program N rules) (objectPC N rules i flag)
      (halt N rules) k (p N) hlen waiting (object_pc_ne_halt N i k rules flag hi.2 hk)

def objectOutputs (N : ℕ) (rules : Rules) (i : ℕ) (flag : Bool) (ks : List ℕ) : List Bool :=
  ks.flatMap (objectOutput N rules i flag)

theorem traverse_objects (N i : ℕ) (rules : Rules) (flag : Bool) (ks : List ℕ)
    (waiting : List Bool) (hi : 1 ≤ i ∧ i ≤ N) (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N rules) (halt N rules) (ks.length * p N)
      ⟨objectPC N rules i flag, tapes N ks ++ waiting⟩
      ⟨objectPC N rules i flag, waiting ++ objectOutputs N rules i flag ks⟩ := by
  induction ks generalizing waiting with
  | nil => simpa [tapes, objectOutputs] using
      (SafeRun.zero ⟨objectPC N rules i flag, waiting⟩ : SafeRun (program N rules) (halt N rules) 0 _ _)
  | cons k ks ih =>
    have h1 := traverse_object N i k rules flag (tapes N ks ++ waiting) hi (hk k (by simp))
    have h2 := ih (waiting ++ objectOutput N rules i flag k) (by
      intro x hx; exact hk x (by simp [hx]))
    have hall := safe_append _ _ h1 (by simpa [List.append_assoc] using h2)
    simpa [tapes, objectOutputs, List.flatMap_cons, List.append_assoc, Nat.succ_mul, Nat.add_comm] using hall

lemma padding_end (N i : ℕ) (rules : Rules) (flag : Bool) (hi : i ≤ N) :
    shiftPC (program N rules) (objectPC N rules i flag) (padding N i flag) = Stage1.marker N false := by
  apply Fin.ext
  change ((objectPC N rules i flag).val + padding N i flag) % p N = 0
  rw [objectPC_val N i rules flag hi]
  have hb : base i flag ≤ p N := by dsimp [base, p, z, nwZ]; split <;> omega
  simp [padding, Nat.add_sub_of_le hb]

theorem consume_padding (N i : ℕ) (rules : Rules) (flag : Bool) (waiting : List Bool) (hi : i ≤ N) :
    SafeRun (program N rules) (halt N rules) (padding N i flag)
      ⟨objectPC N rules i flag, List.replicate (padding N i flag) false ++ waiting⟩
      ⟨Stage1.marker N false, waiting⟩ := by
  apply safe_of_prefix
  · simpa [padding_end N i rules flag hi] using cyclic_consume_zeros (program N rules)
      (objectPC N rules i flag) (padding N i flag) waiting
  · intro k hk c run
    apply no_firing_while_consuming (program N rules) (halt N rules) (objectPC N rules i flag)
      (List.replicate (padding N i flag) false) waiting ?_ run (by simpa using hk)
    intro j hj t ht
    simp only [List.drop_replicate] at ht
    cases h : padding N i flag - j with
    | zero => simp [h] at ht
    | succ n => simp [h, List.replicate_succ] at ht

/-- Exact sweep from the queue and marker used by `stage12_to_stage3`.
Key 6 is retained in the input and has the transcription's empty output. -/
theorem table31_sweep (N i : ℕ) (rules : Rules) (flag : Bool) (ks : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    SafeRun (program N rules) (halt N rules)
      (stateLen N i flag + ks.length * p N + padding N i flag)
      ⟨Stage1.marker10 N true, state3 N i flag ++ testObjects N ks true⟩
      ⟨Stage1.marker N false, objectOutputs N rules i flag ks⟩ := by
  have h1 := traverse_state N i rules flag (tapes N ks) hi
  have h2 := traverse_objects N i rules flag ks (List.replicate (padding N i flag) false) hi hk
  have h3 := consume_padding N i rules flag (objectOutputs N rules i flag ks) hi.2
  have hall := safe_append _ _ (safe_append _ _ h1 (by simpa [List.append_assoc] using h2)) h3
  simpa [testObjects, testObject, tapes] using hall

theorem table31_no_firing (N i : ℕ) (rules : Rules) (flag : Bool) (ks : List ℕ)
    (hi : 1 ≤ i ∧ i ≤ N) (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    ∀ j < stateLen N i flag + ks.length * p N + padding N i flag, ∀ c,
      CyclicRun (program N rules) j
        ⟨Stage1.marker10 N true, state3 N i flag ++ testObjects N ks true⟩ c →
      ¬ Fires (program N rules) (halt N rules) c :=
  safe_prefix_no_firing _ _ (table31_sweep N i rules flag ks hi hk)

/-- Before the unique unmarked object only marked tape/counters can occur;
after it the queue is rotated around the generated write and new state. -/
theorem outputs_unique_selected (N i : ℕ) (rules : Rules) (flag read : Bool)
    (before after : List ℕ) :
    objectOutputs N rules i flag (before ++ (if read then 2 else 1) :: after) =
      objectOutputs N rules i flag before ++ action N rules i flag read ++
        objectOutputs N rules i flag after := by
  simp [objectOutputs, List.flatMap_append, List.flatMap_cons, objectOutput,
    List.append_assoc]
  cases read <;> simp [objectOutput, List.append_assoc]

/-- Exact output shape for a one-symbol write. -/
theorem one_write_action (N i : ℕ) (rules : Rules) (flag read a : Bool)
    (h : (rules i read).write = .one a) :
    action N rules i flag read = symbol N a ++ state1 N (rules i read).target false := by
  simp [action, h, writeWord]

/-- Exact output shape for a two-symbol write, including the doubling marker. -/
theorem two_write_action (N i : ℕ) (rules : Rules) (flag read a b : Bool)
    (h : (rules i read).write = .two a b) :
    action N rules i flag read = (if flag then [] else doubleMarker N) ++
      symbol N a ++ symbol N b ++ state1 N (rules i read).target false := by
  simp [action, h, writeWord, List.append_assoc]

/-- The sweep instantiated directly at the precise exit of `stage12_to_stage3`;
no new isolation hypothesis is imposed on the mixed counter queue. -/
theorem table31_at_loop_exit (N i : ℕ) (rules : Rules) (e : Stage2.LoopData)
    (hi : 1 ≤ i ∧ i ≤ N) (hk : ∀ k ∈ e.keys, 1 ≤ k ∧ k ≤ 4) :
    SafeRun (program N rules) (halt N rules)
      (stateLen N i (Stage2.reentryFlag e.flag e.phase) +
        (e.keys ++ Stage2.mixedKeys e.counters e.phase).length * p N +
        padding N i (Stage2.reentryFlag e.flag e.phase))
      ⟨Stage1.marker10 N true, state3 N i (Stage2.reentryFlag e.flag e.phase) ++
        testObjects N (e.keys ++ Stage2.mixedKeys e.counters e.phase) true⟩
      ⟨Stage1.marker N false, objectOutputs N rules i (Stage2.reentryFlag e.flag e.phase)
        (e.keys ++ Stage2.mixedKeys e.counters e.phase)⟩ := by
  apply table31_sweep N i rules _ _ hi
  intro k hm
  rcases List.mem_append.mp hm with hm | hm
  · have h := hk k hm; omega
  · exact Stage2.mixedKeys_valid e.counters e.phase k hm

/-- Restoration of nonselected marked objects, in their original order.
The transcription assigns no appendant to key 6. -/
def restoredObject (N k : ℕ) : List Bool :=
  if k = 3 then tape N 1 else if k = 4 then tape N 2 else
  if k = 5 then mu N else []

def restoredObjects (N : ℕ) (ks : List ℕ) : List Bool := ks.flatMap (restoredObject N)

theorem restored_outputs (N i : ℕ) (rules : Rules) (flag : Bool) (ks : List ℕ)
    (hk : ∀ k ∈ ks, 3 ≤ k ∧ k ≤ 6) :
    objectOutputs N rules i flag ks = restoredObjects N ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have hk' := hk k (by simp)
    have ht : ∀ x ∈ ks, 3 ≤ x ∧ x ≤ 6 := by
      intro x hx; exact hk x (by simp [hx])
    simp only [objectOutputs, restoredObjects, List.flatMap_cons]
    change objectOutput N rules i flag k ++ objectOutputs N rules i flag ks =
      restoredObject N k ++ restoredObjects N ks
    rw [ih ht]
    rcases hk' with ⟨ha,hb⟩
    interval_cases k <;> simp [objectOutput, restoredObject]

/-- With exactly one unmarked letter, the row selected by that letter
contributes the only action; the surrounding encoded objects stay ordered. -/
theorem table31_unique_read (N i : ℕ) (rules : Rules) (flag read : Bool)
    (before after : List ℕ) (hi : 1 ≤ i ∧ i ≤ N)
    (hb : ∀ k ∈ before, 3 ≤ k ∧ k ≤ 6)
    (ha : ∀ k ∈ after, 3 ≤ k ∧ k ≤ 6) :
    SafeRun (program N rules) (halt N rules)
      (stateLen N i flag + (before ++ (if read then 2 else 1) :: after).length * p N +
        padding N i flag)
      ⟨Stage1.marker10 N true, state3 N i flag ++
        testObjects N (before ++ (if read then 2 else 1) :: after) true⟩
      ⟨Stage1.marker N false, objectOutputs N rules i flag before ++ action N rules i flag read ++
        objectOutputs N rules i flag after⟩ := by
  have hv : ∀ k ∈ before ++ (if read then 2 else 1) :: after, 1 ≤ k ∧ k ≤ 6 := by
    intro k hk
    simp only [List.mem_append, List.mem_cons] at hk
    rcases hk with hk | hk | hk
    · have := hb k hk; omega
    · cases read <;> simp_all
    · have := ha k hk; omega
  simpa [outputs_unique_selected] using table31_sweep N i rules flag
    (before ++ (if read then 2 else 1) :: after) hi hv

/-- Exact no-doubling queue for a unique selected one-symbol transition. -/
theorem table31_one_write (N i : ℕ) (rules : Rules) (flag read a : Bool)
    (before after : List ℕ) (hi : 1 ≤ i ∧ i ≤ N)
    (hb : ∀ k ∈ before, 3 ≤ k ∧ k ≤ 6)
    (ha : ∀ k ∈ after, 3 ≤ k ∧ k ≤ 6) (hw : (rules i read).write = .one a) :
    SafeRun (program N rules) (halt N rules)
      (stateLen N i flag + (before ++ (if read then 2 else 1) :: after).length * p N +
        padding N i flag)
      ⟨Stage1.marker10 N true, state3 N i flag ++
        testObjects N (before ++ (if read then 2 else 1) :: after) true⟩
      ⟨Stage1.marker N false, objectOutputs N rules i flag before ++ symbol N a ++
        state1 N (rules i read).target false ++ objectOutputs N rules i flag after⟩ := by
  simpa [one_write_action N i rules flag read a hw, List.append_assoc] using
    table31_unique_read N i rules flag read before after hi hb ha

/-- Exact queue for a unique selected two-symbol transition. The marker D
appears precisely in the unflagged case. -/
theorem table31_two_write (N i : ℕ) (rules : Rules) (flag read a b : Bool)
    (before after : List ℕ) (hi : 1 ≤ i ∧ i ≤ N)
    (hb : ∀ k ∈ before, 3 ≤ k ∧ k ≤ 6)
    (ha : ∀ k ∈ after, 3 ≤ k ∧ k ≤ 6) (hw : (rules i read).write = .two a b) :
    SafeRun (program N rules) (halt N rules)
      (stateLen N i flag + (before ++ (if read then 2 else 1) :: after).length * p N +
        padding N i flag)
      ⟨Stage1.marker10 N true, state3 N i flag ++
        testObjects N (before ++ (if read then 2 else 1) :: after) true⟩
      ⟨Stage1.marker N false, objectOutputs N rules i flag before ++
        (if flag then [] else doubleMarker N) ++ symbol N a ++ symbol N b ++
        state1 N (rules i read).target false ++ objectOutputs N rules i flag after⟩ := by
  simpa [two_write_action N i rules flag read a b hw, List.append_assoc] using
    table31_unique_read N i rules flag read before after hi hb ha

/-- One-symbol case with the surrounding objects explicitly restored. -/
theorem table31_one_write_restored (N i : ℕ) (rules : Rules) (flag read a : Bool)
    (before after : List ℕ) (hi : 1 ≤ i ∧ i ≤ N)
    (hb : ∀ k ∈ before, 3 ≤ k ∧ k ≤ 6)
    (ha : ∀ k ∈ after, 3 ≤ k ∧ k ≤ 6) (hw : (rules i read).write = .one a) :
    SafeRun (program N rules) (halt N rules)
      (stateLen N i flag + (before ++ (if read then 2 else 1) :: after).length * p N +
        padding N i flag)
      ⟨Stage1.marker10 N true, state3 N i flag ++
        testObjects N (before ++ (if read then 2 else 1) :: after) true⟩
      ⟨Stage1.marker N false, restoredObjects N before ++ symbol N a ++
        state1 N (rules i read).target false ++ restoredObjects N after⟩ := by
  simpa [restored_outputs N i rules flag before hb, restored_outputs N i rules flag after ha] using
    table31_one_write N i rules flag read a before after hi hb ha hw

/-- If the selected cell is first in the entry queue, the doubling case
starts Table 3.2 with the actual D word at marker zero. -/
theorem table32_entry_first (N i : ℕ) (rules : Rules) (read a b : Bool)
    (after : List ℕ) (hi : 1 ≤ i ∧ i ≤ N)
    (ha : ∀ k ∈ after, 3 ≤ k ∧ k ≤ 6) (hw : (rules i read).write = .two a b) :
    SafeRun (program N rules) (halt N rules)
      (stateLen N i false + ((if read then 2 else 1) :: after).length * p N + padding N i false)
      ⟨Stage1.marker10 N true, state3 N i false ++
        testObjects N ((if read then 2 else 1) :: after) true⟩
      ⟨Stage1.marker N false, doubleMarker N ++ symbol N a ++ symbol N b ++
        state1 N (rules i read).target false ++ objectOutputs N rules i false after⟩ := by
  simpa [objectOutputs, List.append_assoc] using
    table31_two_write N i rules false read a b [] after hi (by simp) ha hw

#print axioms table32_entry_first
#print axioms table31_at_loop_exit
#print axioms transport_fixed
#print axioms transport_mu
#print axioms selected_agreement
#print axioms transport_safe_spike
#print axioms table31_sweep
#print axioms table31_no_firing
#print axioms restored_outputs
#print axioms table31_unique_read
#print axioms table31_one_write_restored
#print axioms table31_one_write
#print axioms table31_two_write
#print axioms shared_fixed_agreement
#print axioms shared_state_agreement
#print axioms table31_state_rows
#print axioms table31_object_rows
end Pcp5Lean.Simulation.Stage3
