import Mathlib

def ThueMorseSignedRecurrence.letter : Nat → Bool :=
  Nat.binaryRec false fun bit _ parity => bit != parity

def ThueMorseSignedRecurrence.factor (length start : Nat) : List Bool :=
  (List.range length).map (fun i => ThueMorseSignedRecurrence.letter (start + i))

def ThueMorseSignedRecurrence.reduce (word : List Bool) : List Bool :=
  word.destutter (fun a b => a ≠ b)

def ThueMorseSignedRecurrence.reducedParikh (length start : Nat) : Nat × Nat :=
  let word := ThueMorseSignedRecurrence.reduce (ThueMorseSignedRecurrence.factor length start)
  (word.count false, word.count true)

noncomputable def ThueMorseSignedRecurrence.parikhClasses (length : Nat) :
    Finset (Nat × Nat) := by
  classical
  exact ((Finset.range (length + 1)).product (Finset.range (length + 1))).filter
    fun counts => ∃ start, ThueMorseSignedRecurrence.reducedParikh length start = counts

noncomputable def ThueMorseSignedRecurrence.complexity (length : Nat) : Nat :=
  (ThueMorseSignedRecurrence.parikhClasses length).card

def ThueMorseSignedRecurrence.appendDigit (digit : Bool)
    (state : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  let (a, b, c, d) := state
  if digit then (1 - d, 1 - a, d, c) else (b, a, 1 - d, 1 - a)

def ThueMorseSignedRecurrence.parityState : Nat → Nat × Nat × Nat × Nat :=
  Nat.binaryRec (0, 0, 0, 1) fun digit _ state =>
    ThueMorseSignedRecurrence.appendDigit digit state

def wishpool_target_prop : Prop :=
  ∀ n : Nat,
    let state := ThueMorseSignedRecurrence.parityState n
    ((ThueMorseSignedRecurrence.complexity (4 * n + 2) : Int) -
      (ThueMorseSignedRecurrence.complexity (4 * n) : Int) =
        if n = 0 then 2 else (state.2.1 : Int) - (state.1 : Int)) ∧
    (ThueMorseSignedRecurrence.complexity (4 * n) =
      if n = 0 then 1 else ThueMorseSignedRecurrence.complexity (n + 1) + 1 + state.1)
