module

public import Mathlib.Tactic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Nat.Choose.Bounds
public import Submission.E101.Cap

@[expose] public section

/-! A finite allowable-sequence interface. Ranks are zero-based. A single step
modifies only its event block, and its old and new places are confined to the
same interval of length equal to the size of the block. No assumption of stretchability enters the crop. -/
namespace E101.Sweep
open Finset
open scoped Classical

structure Tape (X : Type*) [Fintype X] where
  len : ℕ
  block : ℕ → Finset X
  rank : ℕ → X → ℕ
  left : ℕ → ℕ
  inj : ∀ t, t ≤ len → Function.Injective (rank t)
  rank_lt : ∀ t, t ≤ len → ∀ x, rank t x < Fintype.card X
  len_le : len ≤ (Fintype.card X)^2
  pairs_le : (∑ t ∈ range len, (block t).offDiag.card) ≤ (Fintype.card X)^2
  block_le : ∀ t, t < len → (block t).card ≤ ambientCap
  still : ∀ t, t < len → ∀ x, x ∉ block t → rank (t+1) x = rank t x
  before : ∀ t, t < len → ∀ x ∈ block t, left t ≤ rank t x ∧ rank t x < left t + (block t).card
  after : ∀ t, t < len → ∀ x ∈ block t, left t ≤ rank (t+1) x ∧ rank (t+1) x < left t + (block t).card

namespace Tape
variable {X : Type*} [Fintype X]
def rich (D : Tape X) := (range D.len).filter fun t => 4 ≤ (D.block t).card

/-- Total number of wire occurrences in a set of steps. -/
def mass (D : Tape X) (H : Finset ℕ) := ∑ t ∈ H, (D.block t).card

/-- At phase `s`, an unsafe event may straddle the boundary of its rank band. -/
def boundarySteps (D : Tape X) (k s : ℕ) :=
  (range D.len).filter fun t => (D.left t+s)/k ≠ (D.left t+((D.block t).card - 1)+s)/k
end Tape
end E101.Sweep
