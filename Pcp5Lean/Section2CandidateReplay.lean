import Mathlib

/-! A small, independent check of the reconstructed candidate's clockwise
path and of the stated clean endpoint representation. It does NOT verify the
Python bit-level cyclic replay, the source transcription, or a compiler. -/
namespace Section2CandidateReplay

inductive Obj where
  | state (i : Nat)
  | tape (b : Bool)
  | counter
  deriving DecidableEq, Repr

def seed : List Bool := [false, false, false, false, false, false, false, false, true, false]

def clock (s : Nat × List Bool) : Nat × List Bool :=
  match s.2 with
  | [] => s
  | b :: rest => (s.1 + 1, rest ++ [b])

def iter : Nat → Nat × List Bool → Nat × List Bool
  | 0, s => s
  | n+1, s => iter n (clock s)

def initial : List Obj :=
  [.state 1] ++ seed.map Obj.tape ++ List.replicate 16 .counter

def firstEndpoint : List Obj :=
  [.tape false, .state 2] ++ (seed.drop 1).map Obj.tape ++ List.replicate 16 .counter

/-- Exactly six copy steps, followed by halt on entry to state 7. -/
theorem clockwise_path :
    (List.range 7).map (fun n => iter n (1, seed)) =
    [(1, [false,false,false,false,false,false,false,false,true,false]),
     (2, [false,false,false,false,false,false,false,true,false,false]),
     (3, [false,false,false,false,false,false,true,false,false,false]),
     (4, [false,false,false,false,false,true,false,false,false,false]),
     (5, [false,false,false,false,true,false,false,false,false,false]),
     (6, [false,false,false,true,false,false,false,false,false,false]),
     (7, [false,false,true,false,false,false,false,false,false,false])] := by
  decide

/-- Equation (3)'s 10-symbol seed uses capacity 16, the least power of two
at least 10; the other concrete parameters and initialization are explicit. -/
theorem initialization :
    seed.length = 10 ∧ 2^3 < seed.length ∧ seed.length ≤ 2^4 ∧
    30*7+61 = 271 ∧ 2*271 = 542 ∧ 30*7+20 = 230 ∧
    initial = [.state 1, .tape false, .tape false, .tape false, .tape false,
      .tape false, .tape false, .tape false, .tape false, .tape true,
      .tape false] ++ List.replicate 16 .counter := by
  decide

/-- This object-level endpoint (the Python replay checks it is reached) has
not the canonical state-first physical order, although its clockwise tape,
read after the state and wrapping around, is the correct successor. -/
theorem first_boundary_breaks_state_first :
    firstEndpoint ≠ [.state 2] ++ ((clock (1,seed)).2.map Obj.tape) ++
      List.replicate 16 .counter ∧
    (seed.drop 1 ++ [false]) = (clock (1,seed)).2 ∧
    firstEndpoint.take 2 = [.tape false, .state 2] := by
  decide

end Section2CandidateReplay
