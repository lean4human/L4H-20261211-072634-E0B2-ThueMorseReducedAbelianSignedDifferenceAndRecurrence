-- trureturing-ref: e9f306d23b3c52f8cd5108ce0dcfc77de5d68c38
import Target
import D5.S1.Words.Complexity.ThueMorseReducedAbelianRecurrence

open D5.S1.Words.Complexity

private theorem reducedParikh_eq (length start : Nat) :
    ThueMorseSignedRecurrence.reducedParikh length start = reducedParikh length start :=
  (reducedParikh_eq_parikh_runCompress length start).symm

private theorem complexity_eq (length : Nat) :
    ThueMorseSignedRecurrence.complexity length = R length := by
  classical
  unfold ThueMorseSignedRecurrence.complexity R
  apply congrArg Finset.card
  apply Finset.ext
  intro counts
  simp only [ThueMorseSignedRecurrence.parikhClasses, reducedAbelianClasses, Finset.mem_filter]
  constructor
  · rintro ⟨hcounts, start, hstart⟩
    exact ⟨hcounts, start, (reducedParikh_eq length start).symm.trans hstart⟩
  · rintro ⟨hcounts, start, hstart⟩
    exact ⟨hcounts, start, (reducedParikh_eq length start).trans hstart⟩

private def parityTuple (state : AlternationParity) : Nat × Nat × Nat × Nat :=
  (state.minBit, state.maxBit, state.nextMinBit, state.nextMaxBit)

private theorem targetParity_bit (digit : Bool) (n : Nat) :
    ThueMorseSignedRecurrence.parityState (Nat.bit digit n) =
      ThueMorseSignedRecurrence.appendDigit digit (ThueMorseSignedRecurrence.parityState n) := by
  unfold ThueMorseSignedRecurrence.parityState
  apply Nat.binaryRec_eq
  exact Or.inl rfl

private theorem upstreamParity_bit (digit : Bool) (n : Nat) :
    parityTuple (alternationParity (Nat.bit digit n)) =
      ThueMorseSignedRecurrence.appendDigit digit (parityTuple (alternationParity n)) := by
  unfold alternationParity
  rw [Nat.binaryRec_eq]
  · cases digit <;> rfl
  · exact Or.inl rfl

private theorem parityState_eq (n : Nat) :
    ThueMorseSignedRecurrence.parityState n = parityTuple (alternationParity n) := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit digit n ih => rw [targetParity_bit, upstreamParity_bit, ih]

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  dsimp only
  simp only [complexity_eq, parityState_eq, parityTuple]
  have h := reducedAbelianComplexity_even_recurrence_and_signed_difference n
  exact ⟨h.2.2, h.1⟩
