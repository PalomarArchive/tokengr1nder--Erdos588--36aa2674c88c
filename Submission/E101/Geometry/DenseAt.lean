module

public import Submission.E101.Geometry.Basic

@[expose] public section

namespace E101
/-- At least `δ n²` *named true* fourfolds on `n` wires, concurrency at most `ambientCap`
and no repeated velocities in this generic counting chart. -/
def DenseAt (δ : ℝ) (n : ℕ) : Prop :=
  ∃ m : ℕ, (δ * (n:ℝ)^2 ≤ m) ∧ Nonempty (FourDiagram (Fin n) (Fin m))

def DenseFailure : Prop := ∃ δ > 0, ∀ K : ℕ, ∃ n ≥ K, DenseAt δ n

end E101
