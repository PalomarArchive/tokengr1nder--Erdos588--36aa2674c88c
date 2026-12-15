module

public import Erdos588

@[expose] public section

/-! Fix a single ambient cap throughout the four-mark construction.
A failure of the target selects a fixed cap, independent of the size.
No conclusion about the existence of a counterexample is assumed. -/
noncomputable section
namespace E101
open Erdos588
open scoped Classical

def denseAtCap (k : ℕ) : Prop :=
  4 ≤ k ∧ ∃ q : ℕ, 0 < q ∧ ∀ N : ℕ, ∃ A : Finset Point,
    N ≤ A.card ∧ NonCollinearFor (k+1) (A : Set Point) ∧ A.card^2 < q*richLineCount A k

def ambientCap : ℕ :=
  if h : ∃ k, denseAtCap k then Classical.choose h else 4

theorem ambientCap_four : 4 ≤ ambientCap := by
  unfold ambientCap
  split
  · rename_i h
    exact (Classical.choose_spec h).1
  exact le_rfl

theorem ambientCap_of_failure (bad : ¬ productStatement) : denseAtCap ambientCap := by
  rw [erdos_588_iff_nat_mul] at bad
  push Not at bad
  obtain ⟨k,hk,q,many⟩ := bad
  have qp : 0 < q := by
    obtain ⟨n,_,h⟩ := many 0
    exact Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) h)
  have ex : ∃ k, denseAtCap k := by
    refine ⟨k,hk,q,qp,?_⟩
    intro N
    obtain ⟨n,big,high⟩ := many N
    have gt : ¬ f k n ≤ n^2/q := by
      rw [Nat.le_div_iff_mul_le qp,Nat.mul_comm]
      exact high.not_ge
    rw [f_le_iff] at gt
    push Not at gt
    obtain ⟨A,size,cap,large⟩ := gt
    refine ⟨A,size.symm ▸ big,cap,?_⟩
    rw [size,Nat.mul_comm q,← Nat.div_lt_iff_lt_mul qp]
    exact large
  rw [ambientCap,dite_eq_left ex]
  exact Classical.choose_spec ex

end E101
