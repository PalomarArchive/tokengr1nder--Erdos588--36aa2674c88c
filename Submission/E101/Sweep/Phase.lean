module

public import Submission.E101.Sweep.Core

@[expose] public section

/-! A window with m wires can meet a rank-band boundary in at most m-1 phases. -/
namespace E101.Sweep
open Finset

private theorem bad_phases_le (k l d : ℕ) (hd : d < k) :
    ((range k).filter (fun s => (l+s)/k ≠ (l+d+s)/k)).card ≤ d := by
  have h0 : 0 < k := by omega
  calc
    _ ≤ (Ico (k-d) k).card := by
      apply card_le_card_of_injOn (fun s => (l+s)%k)
      · intro s hs
        obtain ⟨_,hne⟩ := mem_filter.mp hs
        refine mem_Ico.mpr ⟨?_, Nat.mod_lt _ h0⟩
        have heq : l+d+s = (l+s)+d := by omega
        rw [heq, Nat.add_div (a := l+s) (b := d) h0, Nat.div_eq_of_lt hd, Nat.mod_eq_of_lt hd] at hne
        change k-d ≤ (l+s)%k
        split at hne <;> omega
      · intro s hs u hu he
        exact (Nat.ModEq.add_left_cancel' l he).eq_of_lt_of_lt
          (mem_range.mp (mem_filter.mp hs).1) (mem_range.mp (mem_filter.mp hu).1)
    _ = d := by rw [Nat.card_Ico]; omega

theorem phase_exists {X : Type*} [Fintype X] (D : Tape X) (k : ℕ) (hk : ambientCap ≤ k) :
    ∃ s < k, k * D.mass (D.boundarySteps k s) ≤ (Fintype.card X)^2 := by
  have hk4 := ambientCap_four.trans hk
  have hsum : ∑ s ∈ range k, D.mass (D.boundarySteps k s) ≤ (Fintype.card X)^2 := calc
    _ = ∑ t ∈ range D.len, ((range k).filter fun s =>
        (D.left t+s)/k ≠ (D.left t+((D.block t).card - 1)+s)/k).card * (D.block t).card := by
          simp only [Tape.mass, Tape.boundarySteps, card_filter, sum_filter, sum_mul,
            ite_mul, one_mul, zero_mul]
          rw [sum_comm]
    _ ≤ ∑ t ∈ range D.len, (D.block t).offDiag.card := by
      refine sum_le_sum fun t ht => ?_
      have hm := (D.block_le t (mem_range.mp ht)).trans hk
      have hd : (D.block t).card - 1 < k := by omega
      exact (Nat.mul_le_mul_right (D.block t).card (bad_phases_le k (D.left t) _ hd)).trans_eq
        (by rw [Nat.mul_comm, Nat.mul_sub_one, offDiag_card])
    _ ≤ _ := D.pairs_le
  by_contra! h
  have hn : (range k).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  have hlt := sum_lt_sum_of_nonempty hn (f := fun _ => (Fintype.card X)^2)
    (g := fun s => k * D.mass (D.boundarySteps k s)) fun s hs => h s (mem_range.mp hs)
  simp only [sum_const, card_range, smul_eq_mul, ← mul_sum] at hlt
  exact hlt.not_ge (Nat.mul_le_mul_left k hsum)
end E101.Sweep
