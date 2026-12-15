module

public import Submission.E101.From588
public import Submission.E101.Solution

@[expose] public section

/-! The full little-o statement with the original extremal function. -/

theorem Erdos588.erdos_588_proved : Erdos588.productStatement := by
  by_contra h
  exact E101.not_denseFailure (E101.denseFailure_of_cap (E101.ambientCap_of_failure h))
