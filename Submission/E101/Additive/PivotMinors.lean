module

public import Submission.E101.Additive.PivotFactors

@[expose] public section

/-! Ground reduction checks, separated from the algebraic soundness proof. -/
namespace E101.Terminal.Pivot.Check
open Role
set_option maxRecDepth 200000



private def CertInterval {d : ℕ} (p : Fin d → Prop) (lo hi : ℕ) : Prop :=
  ∀ i : Fin d, lo ≤ i.val → i.val < hi → p i

private theorem certIntervalJoin {d lo mid hi : ℕ} {p : Fin d → Prop}
    (a : CertInterval p lo mid) (b : CertInterval p mid hi) :
    CertInterval p lo hi := by
  intro i hl hr
  rcases lt_or_ge i.val mid with h | h
  · exact a i hl h
  · exact b i h hr

private theorem certIntervalAll {d : ℕ} {p : Fin d → Prop}
    (a : CertInterval p 0 d) : ∀ i, p i :=
  fun i => a i (Nat.zero_le _) i.isLt

private theorem certIntervalCheck {d lo hi : ℕ} [NeZero d] {p : Fin d → Prop}
    (h : ∀ j : Fin (hi-lo), p (Fin.ofNat d (lo+j.val))) : CertInterval p lo hi := by
  intro i hl hr
  let j : Fin (hi-lo) := ⟨i.val-lo, by omega⟩
  have he : Fin.ofNat d (lo+j.val) = i := by
    apply Fin.ext
    change (lo+(i.val-lo)) % d = i.val
    rw [Nat.add_sub_of_le hl, Nat.mod_eq_of_lt i.isLt]
  exact he ▸ h j

private theorem certIntervalRow {d : ℕ} (p : Fin d → Fin d → Prop) (i : Fin d)
    (h : CertInterval (p i) 0 d) :
    CertInterval (fun r => ∀ j, p r j) i.val (i.val+1) := by
  intro r hl hr
  have e : r = i := Fin.ext (by omega)
  subst r
  exact certIntervalAll h

private def certProductA (i j : Fin 20) : Prop :=
  times (certA.scale i) (spec ((packet A) (certA.rows i) (certA.cols j))) =
    dot (fun k => coeff j (certA.upper k)) (certA.lower i)

private def certTriangularA (i : Fin 20) : Prop :=
  (∀ j : Fin 20, i < j → coeff j (certA.lower i) = []) ∧
  (∀ j : Fin 20, j < i → coeff j (certA.upper i) = []) ∧
  (coeff i (certA.lower i) = (certA.lp i).poly ∧ (certA.lp i).c ≠ 0) ∧
  (coeff i (certA.upper i) = (certA.up i).poly ∧ (certA.up i).c ≠ 0)

private theorem certTriangularA_0 : CertInterval (certTriangularA) 0 4 := by
  apply certIntervalCheck
  unfold certTriangularA
  decide +kernel

private theorem certTriangularA_4 : CertInterval (certTriangularA) 4 8 := by
  apply certIntervalCheck
  unfold certTriangularA
  decide +kernel

private theorem certTriangularA_8 : CertInterval (certTriangularA) 8 12 := by
  apply certIntervalCheck
  unfold certTriangularA
  decide +kernel

private theorem certTriangularA_12 : CertInterval (certTriangularA) 12 16 := by
  apply certIntervalCheck
  unfold certTriangularA
  decide +kernel

private theorem certTriangularA_16 : CertInterval (certTriangularA) 16 20 := by
  apply certIntervalCheck
  unfold certTriangularA
  decide +kernel

private theorem certTriangularAAll : ∀ i, certTriangularA i :=
  certIntervalAll (certIntervalJoin (certIntervalJoin certTriangularA_0
    certTriangularA_4)
    (certIntervalJoin certTriangularA_8
    (certIntervalJoin certTriangularA_12
    certTriangularA_16)))

private theorem certProductARow0_0 : CertInterval (certProductA 0) 0 20 := by
  apply certIntervalCheck
  unfold certProductA
  decide +kernel

private theorem certProductARow0 : CertInterval (fun r => ∀ j, certProductA r j) 0 1 :=
  certIntervalRow certProductA 0 certProductARow0_0

private theorem certProductARow1_0 : CertInterval (certProductA 1) 0 20 := by
  apply certIntervalCheck
  unfold certProductA
  decide +kernel

private theorem certProductARow1 : CertInterval (fun r => ∀ j, certProductA r j) 1 2 :=
  certIntervalRow certProductA 1 certProductARow1_0

private theorem certProductARow2_0 : CertInterval (certProductA 2) 0 20 := by
  apply certIntervalCheck
  unfold certProductA
  decide +kernel

private theorem certProductARow2 : CertInterval (fun r => ∀ j, certProductA r j) 2 3 :=
  certIntervalRow certProductA 2 certProductARow2_0

private theorem certProductARow3_0 : CertInterval (certProductA 3) 0 20 := by
  apply certIntervalCheck
  unfold certProductA
  decide +kernel

private theorem certProductARow3 : CertInterval (fun r => ∀ j, certProductA r j) 3 4 :=
  certIntervalRow certProductA 3 certProductARow3_0

private theorem certProductARow4_0 : CertInterval (certProductA 4) 0 20 := by
  apply certIntervalCheck
  unfold certProductA
  decide +kernel

private theorem certProductARow4 : CertInterval (fun r => ∀ j, certProductA r j) 4 5 :=
  certIntervalRow certProductA 4 certProductARow4_0

private theorem certProductARow5_0 : CertInterval (certProductA 5) 0 20 := by
  apply certIntervalCheck
  unfold certProductA
  decide +kernel

private theorem certProductARow5 : CertInterval (fun r => ∀ j, certProductA r j) 5 6 :=
  certIntervalRow certProductA 5 certProductARow5_0

private theorem certProductARow6_0 : CertInterval (certProductA 6) 0 20 := by
  apply certIntervalCheck
  unfold certProductA
  decide +kernel

private theorem certProductARow6 : CertInterval (fun r => ∀ j, certProductA r j) 6 7 :=
  certIntervalRow certProductA 6 certProductARow6_0

private theorem certProductARow7_0 : CertInterval (certProductA 7) 0 20 := by
  apply certIntervalCheck
  unfold certProductA
  decide +kernel

private theorem certProductARow7 : CertInterval (fun r => ∀ j, certProductA r j) 7 8 :=
  certIntervalRow certProductA 7 certProductARow7_0

private theorem certProductARow8_0 : CertInterval (certProductA 8) 0 20 := by
  apply certIntervalCheck
  unfold certProductA
  decide +kernel

private theorem certProductARow8 : CertInterval (fun r => ∀ j, certProductA r j) 8 9 :=
  certIntervalRow certProductA 8 certProductARow8_0

private theorem certProductARow9_0 : CertInterval (certProductA 9) 0 20 := by
  apply certIntervalCheck
  unfold certProductA
  decide +kernel

private theorem certProductARow9 : CertInterval (fun r => ∀ j, certProductA r j) 9 10 :=
  certIntervalRow certProductA 9 certProductARow9_0

private theorem certProductARow10_0 : CertInterval (certProductA 10) 0 20 := by
  apply certIntervalCheck
  unfold certProductA
  decide +kernel

private theorem certProductARow10 : CertInterval (fun r => ∀ j, certProductA r j) 10 11 :=
  certIntervalRow certProductA 10 certProductARow10_0

private theorem certProductARow11_0 : CertInterval (certProductA 11) 0 20 := by
  apply certIntervalCheck
  unfold certProductA
  decide +kernel

private theorem certProductARow11 : CertInterval (fun r => ∀ j, certProductA r j) 11 12 :=
  certIntervalRow certProductA 11 certProductARow11_0

private theorem certProductARow12_0 : CertInterval (certProductA 12) 0 20 := by
  apply certIntervalCheck
  unfold certProductA
  decide +kernel

private theorem certProductARow12 : CertInterval (fun r => ∀ j, certProductA r j) 12 13 :=
  certIntervalRow certProductA 12 certProductARow12_0

private theorem certProductARow13_0 : CertInterval (certProductA 13) 0 20 := by
  apply certIntervalCheck
  unfold certProductA
  decide +kernel

private theorem certProductARow13 : CertInterval (fun r => ∀ j, certProductA r j) 13 14 :=
  certIntervalRow certProductA 13 certProductARow13_0

private theorem certProductARow14_0 : CertInterval (certProductA 14) 0 20 := by
  apply certIntervalCheck
  unfold certProductA
  decide +kernel

private theorem certProductARow14 : CertInterval (fun r => ∀ j, certProductA r j) 14 15 :=
  certIntervalRow certProductA 14 certProductARow14_0

private theorem certProductARow15_0 : CertInterval (certProductA 15) 0 20 := by
  apply certIntervalCheck
  unfold certProductA
  decide +kernel

private theorem certProductARow15 : CertInterval (fun r => ∀ j, certProductA r j) 15 16 :=
  certIntervalRow certProductA 15 certProductARow15_0

private theorem certProductARow16_0 : CertInterval (certProductA 16) 0 20 := by
  apply certIntervalCheck
  unfold certProductA
  decide +kernel

private theorem certProductARow16 : CertInterval (fun r => ∀ j, certProductA r j) 16 17 :=
  certIntervalRow certProductA 16 certProductARow16_0

private theorem certProductARow17_0 : CertInterval (certProductA 17) 0 20 := by
  apply certIntervalCheck
  unfold certProductA
  decide +kernel

private theorem certProductARow17 : CertInterval (fun r => ∀ j, certProductA r j) 17 18 :=
  certIntervalRow certProductA 17 certProductARow17_0

private theorem certProductARow18_0 : CertInterval (certProductA 18) 0 20 := by
  apply certIntervalCheck
  unfold certProductA
  decide +kernel

private theorem certProductARow18 : CertInterval (fun r => ∀ j, certProductA r j) 18 19 :=
  certIntervalRow certProductA 18 certProductARow18_0

private theorem certProductARow19_0 : CertInterval (certProductA 19) 0 20 := by
  apply certIntervalCheck
  unfold certProductA
  decide +kernel

private theorem certProductARow19 : CertInterval (fun r => ∀ j, certProductA r j) 19 20 :=
  certIntervalRow certProductA 19 certProductARow19_0

private theorem certProductAAll : ∀ i j, certProductA i j :=
  certIntervalAll (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductARow0
    certProductARow1)
    (certIntervalJoin certProductARow2
    (certIntervalJoin certProductARow3
    certProductARow4)))
    (certIntervalJoin (certIntervalJoin certProductARow5
    certProductARow6)
    (certIntervalJoin certProductARow7
    (certIntervalJoin certProductARow8
    certProductARow9))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductARow10
    certProductARow11)
    (certIntervalJoin certProductARow12
    (certIntervalJoin certProductARow13
    certProductARow14)))
    (certIntervalJoin (certIntervalJoin certProductARow15
    certProductARow16)
    (certIntervalJoin certProductARow17
    (certIntervalJoin certProductARow18
    certProductARow19)))))

theorem validA : Valid (packet A) certA :=
  ⟨certProductAAll, fun i => (certTriangularAAll i).1, fun i => (certTriangularAAll i).2.1,
    fun i => (certTriangularAAll i).2.2.1, fun i => (certTriangularAAll i).2.2.2⟩


private def certProductB (i j : Fin 20) : Prop :=
  times (certB.scale i) (spec ((packet B) (certB.rows i) (certB.cols j))) =
    dot (fun k => coeff j (certB.upper k)) (certB.lower i)

private def certTriangularB (i : Fin 20) : Prop :=
  (∀ j : Fin 20, i < j → coeff j (certB.lower i) = []) ∧
  (∀ j : Fin 20, j < i → coeff j (certB.upper i) = []) ∧
  (coeff i (certB.lower i) = (certB.lp i).poly ∧ (certB.lp i).c ≠ 0) ∧
  (coeff i (certB.upper i) = (certB.up i).poly ∧ (certB.up i).c ≠ 0)

private theorem certTriangularB_0 : CertInterval (certTriangularB) 0 4 := by
  apply certIntervalCheck
  unfold certTriangularB
  decide +kernel

private theorem certTriangularB_4 : CertInterval (certTriangularB) 4 8 := by
  apply certIntervalCheck
  unfold certTriangularB
  decide +kernel

private theorem certTriangularB_8 : CertInterval (certTriangularB) 8 12 := by
  apply certIntervalCheck
  unfold certTriangularB
  decide +kernel

private theorem certTriangularB_12 : CertInterval (certTriangularB) 12 16 := by
  apply certIntervalCheck
  unfold certTriangularB
  decide +kernel

private theorem certTriangularB_16 : CertInterval (certTriangularB) 16 20 := by
  apply certIntervalCheck
  unfold certTriangularB
  decide +kernel

private theorem certTriangularBAll : ∀ i, certTriangularB i :=
  certIntervalAll (certIntervalJoin (certIntervalJoin certTriangularB_0
    certTriangularB_4)
    (certIntervalJoin certTriangularB_8
    (certIntervalJoin certTriangularB_12
    certTriangularB_16)))

private theorem certProductBRow0_0 : CertInterval (certProductB 0) 0 20 := by
  apply certIntervalCheck
  unfold certProductB
  decide +kernel

private theorem certProductBRow0 : CertInterval (fun r => ∀ j, certProductB r j) 0 1 :=
  certIntervalRow certProductB 0 certProductBRow0_0

private theorem certProductBRow1_0 : CertInterval (certProductB 1) 0 20 := by
  apply certIntervalCheck
  unfold certProductB
  decide +kernel

private theorem certProductBRow1 : CertInterval (fun r => ∀ j, certProductB r j) 1 2 :=
  certIntervalRow certProductB 1 certProductBRow1_0

private theorem certProductBRow2_0 : CertInterval (certProductB 2) 0 20 := by
  apply certIntervalCheck
  unfold certProductB
  decide +kernel

private theorem certProductBRow2 : CertInterval (fun r => ∀ j, certProductB r j) 2 3 :=
  certIntervalRow certProductB 2 certProductBRow2_0

private theorem certProductBRow3_0 : CertInterval (certProductB 3) 0 20 := by
  apply certIntervalCheck
  unfold certProductB
  decide +kernel

private theorem certProductBRow3 : CertInterval (fun r => ∀ j, certProductB r j) 3 4 :=
  certIntervalRow certProductB 3 certProductBRow3_0

private theorem certProductBRow4_0 : CertInterval (certProductB 4) 0 20 := by
  apply certIntervalCheck
  unfold certProductB
  decide +kernel

private theorem certProductBRow4 : CertInterval (fun r => ∀ j, certProductB r j) 4 5 :=
  certIntervalRow certProductB 4 certProductBRow4_0

private theorem certProductBRow5_0 : CertInterval (certProductB 5) 0 20 := by
  apply certIntervalCheck
  unfold certProductB
  decide +kernel

private theorem certProductBRow5 : CertInterval (fun r => ∀ j, certProductB r j) 5 6 :=
  certIntervalRow certProductB 5 certProductBRow5_0

private theorem certProductBRow6_0 : CertInterval (certProductB 6) 0 20 := by
  apply certIntervalCheck
  unfold certProductB
  decide +kernel

private theorem certProductBRow6 : CertInterval (fun r => ∀ j, certProductB r j) 6 7 :=
  certIntervalRow certProductB 6 certProductBRow6_0

private theorem certProductBRow7_0 : CertInterval (certProductB 7) 0 20 := by
  apply certIntervalCheck
  unfold certProductB
  decide +kernel

private theorem certProductBRow7 : CertInterval (fun r => ∀ j, certProductB r j) 7 8 :=
  certIntervalRow certProductB 7 certProductBRow7_0

private theorem certProductBRow8_0 : CertInterval (certProductB 8) 0 20 := by
  apply certIntervalCheck
  unfold certProductB
  decide +kernel

private theorem certProductBRow8 : CertInterval (fun r => ∀ j, certProductB r j) 8 9 :=
  certIntervalRow certProductB 8 certProductBRow8_0

private theorem certProductBRow9_0 : CertInterval (certProductB 9) 0 20 := by
  apply certIntervalCheck
  unfold certProductB
  decide +kernel

private theorem certProductBRow9 : CertInterval (fun r => ∀ j, certProductB r j) 9 10 :=
  certIntervalRow certProductB 9 certProductBRow9_0

private theorem certProductBRow10_0 : CertInterval (certProductB 10) 0 20 := by
  apply certIntervalCheck
  unfold certProductB
  decide +kernel

private theorem certProductBRow10 : CertInterval (fun r => ∀ j, certProductB r j) 10 11 :=
  certIntervalRow certProductB 10 certProductBRow10_0

private theorem certProductBRow11_0 : CertInterval (certProductB 11) 0 20 := by
  apply certIntervalCheck
  unfold certProductB
  decide +kernel

private theorem certProductBRow11 : CertInterval (fun r => ∀ j, certProductB r j) 11 12 :=
  certIntervalRow certProductB 11 certProductBRow11_0

private theorem certProductBRow12_0 : CertInterval (certProductB 12) 0 20 := by
  apply certIntervalCheck
  unfold certProductB
  decide +kernel

private theorem certProductBRow12 : CertInterval (fun r => ∀ j, certProductB r j) 12 13 :=
  certIntervalRow certProductB 12 certProductBRow12_0

private theorem certProductBRow13_0 : CertInterval (certProductB 13) 0 20 := by
  apply certIntervalCheck
  unfold certProductB
  decide +kernel

private theorem certProductBRow13 : CertInterval (fun r => ∀ j, certProductB r j) 13 14 :=
  certIntervalRow certProductB 13 certProductBRow13_0

private theorem certProductBRow14_0 : CertInterval (certProductB 14) 0 20 := by
  apply certIntervalCheck
  unfold certProductB
  decide +kernel

private theorem certProductBRow14 : CertInterval (fun r => ∀ j, certProductB r j) 14 15 :=
  certIntervalRow certProductB 14 certProductBRow14_0

private theorem certProductBRow15_0 : CertInterval (certProductB 15) 0 20 := by
  apply certIntervalCheck
  unfold certProductB
  decide +kernel

private theorem certProductBRow15 : CertInterval (fun r => ∀ j, certProductB r j) 15 16 :=
  certIntervalRow certProductB 15 certProductBRow15_0

private theorem certProductBRow16_0 : CertInterval (certProductB 16) 0 20 := by
  apply certIntervalCheck
  unfold certProductB
  decide +kernel

private theorem certProductBRow16 : CertInterval (fun r => ∀ j, certProductB r j) 16 17 :=
  certIntervalRow certProductB 16 certProductBRow16_0

private theorem certProductBRow17_0 : CertInterval (certProductB 17) 0 20 := by
  apply certIntervalCheck
  unfold certProductB
  decide +kernel

private theorem certProductBRow17 : CertInterval (fun r => ∀ j, certProductB r j) 17 18 :=
  certIntervalRow certProductB 17 certProductBRow17_0

private theorem certProductBRow18_0 : CertInterval (certProductB 18) 0 20 := by
  apply certIntervalCheck
  unfold certProductB
  decide +kernel

private theorem certProductBRow18 : CertInterval (fun r => ∀ j, certProductB r j) 18 19 :=
  certIntervalRow certProductB 18 certProductBRow18_0

private theorem certProductBRow19_0 : CertInterval (certProductB 19) 0 20 := by
  apply certIntervalCheck
  unfold certProductB
  decide +kernel

private theorem certProductBRow19 : CertInterval (fun r => ∀ j, certProductB r j) 19 20 :=
  certIntervalRow certProductB 19 certProductBRow19_0

private theorem certProductBAll : ∀ i j, certProductB i j :=
  certIntervalAll (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductBRow0
    certProductBRow1)
    (certIntervalJoin certProductBRow2
    (certIntervalJoin certProductBRow3
    certProductBRow4)))
    (certIntervalJoin (certIntervalJoin certProductBRow5
    certProductBRow6)
    (certIntervalJoin certProductBRow7
    (certIntervalJoin certProductBRow8
    certProductBRow9))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductBRow10
    certProductBRow11)
    (certIntervalJoin certProductBRow12
    (certIntervalJoin certProductBRow13
    certProductBRow14)))
    (certIntervalJoin (certIntervalJoin certProductBRow15
    certProductBRow16)
    (certIntervalJoin certProductBRow17
    (certIntervalJoin certProductBRow18
    certProductBRow19)))))

theorem validB : Valid (packet B) certB :=
  ⟨certProductBAll, fun i => (certTriangularBAll i).1, fun i => (certTriangularBAll i).2.1,
    fun i => (certTriangularBAll i).2.2.1, fun i => (certTriangularBAll i).2.2.2⟩


private def certProductC (i j : Fin 20) : Prop :=
  times (certC.scale i) (spec ((packet C) (certC.rows i) (certC.cols j))) =
    dot (fun k => coeff j (certC.upper k)) (certC.lower i)

private def certTriangularC (i : Fin 20) : Prop :=
  (∀ j : Fin 20, i < j → coeff j (certC.lower i) = []) ∧
  (∀ j : Fin 20, j < i → coeff j (certC.upper i) = []) ∧
  (coeff i (certC.lower i) = (certC.lp i).poly ∧ (certC.lp i).c ≠ 0) ∧
  (coeff i (certC.upper i) = (certC.up i).poly ∧ (certC.up i).c ≠ 0)

private theorem certTriangularC_0 : CertInterval (certTriangularC) 0 4 := by
  apply certIntervalCheck
  unfold certTriangularC
  decide +kernel

private theorem certTriangularC_4 : CertInterval (certTriangularC) 4 8 := by
  apply certIntervalCheck
  unfold certTriangularC
  decide +kernel

private theorem certTriangularC_8 : CertInterval (certTriangularC) 8 12 := by
  apply certIntervalCheck
  unfold certTriangularC
  decide +kernel

private theorem certTriangularC_12 : CertInterval (certTriangularC) 12 16 := by
  apply certIntervalCheck
  unfold certTriangularC
  decide +kernel

private theorem certTriangularC_16 : CertInterval (certTriangularC) 16 20 := by
  apply certIntervalCheck
  unfold certTriangularC
  decide +kernel

private theorem certTriangularCAll : ∀ i, certTriangularC i :=
  certIntervalAll (certIntervalJoin (certIntervalJoin certTriangularC_0
    certTriangularC_4)
    (certIntervalJoin certTriangularC_8
    (certIntervalJoin certTriangularC_12
    certTriangularC_16)))

private theorem certProductCRow0_0 : CertInterval (certProductC 0) 0 20 := by
  apply certIntervalCheck
  unfold certProductC
  decide +kernel

private theorem certProductCRow0 : CertInterval (fun r => ∀ j, certProductC r j) 0 1 :=
  certIntervalRow certProductC 0 certProductCRow0_0

private theorem certProductCRow1_0 : CertInterval (certProductC 1) 0 20 := by
  apply certIntervalCheck
  unfold certProductC
  decide +kernel

private theorem certProductCRow1 : CertInterval (fun r => ∀ j, certProductC r j) 1 2 :=
  certIntervalRow certProductC 1 certProductCRow1_0

private theorem certProductCRow2_0 : CertInterval (certProductC 2) 0 20 := by
  apply certIntervalCheck
  unfold certProductC
  decide +kernel

private theorem certProductCRow2 : CertInterval (fun r => ∀ j, certProductC r j) 2 3 :=
  certIntervalRow certProductC 2 certProductCRow2_0

private theorem certProductCRow3_0 : CertInterval (certProductC 3) 0 20 := by
  apply certIntervalCheck
  unfold certProductC
  decide +kernel

private theorem certProductCRow3 : CertInterval (fun r => ∀ j, certProductC r j) 3 4 :=
  certIntervalRow certProductC 3 certProductCRow3_0

private theorem certProductCRow4_0 : CertInterval (certProductC 4) 0 20 := by
  apply certIntervalCheck
  unfold certProductC
  decide +kernel

private theorem certProductCRow4 : CertInterval (fun r => ∀ j, certProductC r j) 4 5 :=
  certIntervalRow certProductC 4 certProductCRow4_0

private theorem certProductCRow5_0 : CertInterval (certProductC 5) 0 20 := by
  apply certIntervalCheck
  unfold certProductC
  decide +kernel

private theorem certProductCRow5 : CertInterval (fun r => ∀ j, certProductC r j) 5 6 :=
  certIntervalRow certProductC 5 certProductCRow5_0

private theorem certProductCRow6_0 : CertInterval (certProductC 6) 0 20 := by
  apply certIntervalCheck
  unfold certProductC
  decide +kernel

private theorem certProductCRow6 : CertInterval (fun r => ∀ j, certProductC r j) 6 7 :=
  certIntervalRow certProductC 6 certProductCRow6_0

private theorem certProductCRow7_0 : CertInterval (certProductC 7) 0 20 := by
  apply certIntervalCheck
  unfold certProductC
  decide +kernel

private theorem certProductCRow7 : CertInterval (fun r => ∀ j, certProductC r j) 7 8 :=
  certIntervalRow certProductC 7 certProductCRow7_0

private theorem certProductCRow8_0 : CertInterval (certProductC 8) 0 20 := by
  apply certIntervalCheck
  unfold certProductC
  decide +kernel

private theorem certProductCRow8 : CertInterval (fun r => ∀ j, certProductC r j) 8 9 :=
  certIntervalRow certProductC 8 certProductCRow8_0

private theorem certProductCRow9_0 : CertInterval (certProductC 9) 0 20 := by
  apply certIntervalCheck
  unfold certProductC
  decide +kernel

private theorem certProductCRow9 : CertInterval (fun r => ∀ j, certProductC r j) 9 10 :=
  certIntervalRow certProductC 9 certProductCRow9_0

private theorem certProductCRow10_0 : CertInterval (certProductC 10) 0 20 := by
  apply certIntervalCheck
  unfold certProductC
  decide +kernel

private theorem certProductCRow10 : CertInterval (fun r => ∀ j, certProductC r j) 10 11 :=
  certIntervalRow certProductC 10 certProductCRow10_0

private theorem certProductCRow11_0 : CertInterval (certProductC 11) 0 20 := by
  apply certIntervalCheck
  unfold certProductC
  decide +kernel

private theorem certProductCRow11 : CertInterval (fun r => ∀ j, certProductC r j) 11 12 :=
  certIntervalRow certProductC 11 certProductCRow11_0

private theorem certProductCRow12_0 : CertInterval (certProductC 12) 0 20 := by
  apply certIntervalCheck
  unfold certProductC
  decide +kernel

private theorem certProductCRow12 : CertInterval (fun r => ∀ j, certProductC r j) 12 13 :=
  certIntervalRow certProductC 12 certProductCRow12_0

private theorem certProductCRow13_0 : CertInterval (certProductC 13) 0 20 := by
  apply certIntervalCheck
  unfold certProductC
  decide +kernel

private theorem certProductCRow13 : CertInterval (fun r => ∀ j, certProductC r j) 13 14 :=
  certIntervalRow certProductC 13 certProductCRow13_0

private theorem certProductCRow14_0 : CertInterval (certProductC 14) 0 20 := by
  apply certIntervalCheck
  unfold certProductC
  decide +kernel

private theorem certProductCRow14 : CertInterval (fun r => ∀ j, certProductC r j) 14 15 :=
  certIntervalRow certProductC 14 certProductCRow14_0

private theorem certProductCRow15_0 : CertInterval (certProductC 15) 0 20 := by
  apply certIntervalCheck
  unfold certProductC
  decide +kernel

private theorem certProductCRow15 : CertInterval (fun r => ∀ j, certProductC r j) 15 16 :=
  certIntervalRow certProductC 15 certProductCRow15_0

private theorem certProductCRow16_0 : CertInterval (certProductC 16) 0 20 := by
  apply certIntervalCheck
  unfold certProductC
  decide +kernel

private theorem certProductCRow16 : CertInterval (fun r => ∀ j, certProductC r j) 16 17 :=
  certIntervalRow certProductC 16 certProductCRow16_0

private theorem certProductCRow17_0 : CertInterval (certProductC 17) 0 20 := by
  apply certIntervalCheck
  unfold certProductC
  decide +kernel

private theorem certProductCRow17 : CertInterval (fun r => ∀ j, certProductC r j) 17 18 :=
  certIntervalRow certProductC 17 certProductCRow17_0

private theorem certProductCRow18_0 : CertInterval (certProductC 18) 0 20 := by
  apply certIntervalCheck
  unfold certProductC
  decide +kernel

private theorem certProductCRow18 : CertInterval (fun r => ∀ j, certProductC r j) 18 19 :=
  certIntervalRow certProductC 18 certProductCRow18_0

private theorem certProductCRow19_0 : CertInterval (certProductC 19) 0 20 := by
  apply certIntervalCheck
  unfold certProductC
  decide +kernel

private theorem certProductCRow19 : CertInterval (fun r => ∀ j, certProductC r j) 19 20 :=
  certIntervalRow certProductC 19 certProductCRow19_0

private theorem certProductCAll : ∀ i j, certProductC i j :=
  certIntervalAll (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductCRow0
    certProductCRow1)
    (certIntervalJoin certProductCRow2
    (certIntervalJoin certProductCRow3
    certProductCRow4)))
    (certIntervalJoin (certIntervalJoin certProductCRow5
    certProductCRow6)
    (certIntervalJoin certProductCRow7
    (certIntervalJoin certProductCRow8
    certProductCRow9))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductCRow10
    certProductCRow11)
    (certIntervalJoin certProductCRow12
    (certIntervalJoin certProductCRow13
    certProductCRow14)))
    (certIntervalJoin (certIntervalJoin certProductCRow15
    certProductCRow16)
    (certIntervalJoin certProductCRow17
    (certIntervalJoin certProductCRow18
    certProductCRow19)))))

theorem validC : Valid (packet C) certC :=
  ⟨certProductCAll, fun i => (certTriangularCAll i).1, fun i => (certTriangularCAll i).2.1,
    fun i => (certTriangularCAll i).2.2.1, fun i => (certTriangularCAll i).2.2.2⟩


private def certProductD (i j : Fin 20) : Prop :=
  times (certD.scale i) (spec ((packet D) (certD.rows i) (certD.cols j))) =
    dot (fun k => coeff j (certD.upper k)) (certD.lower i)

private def certTriangularD (i : Fin 20) : Prop :=
  (∀ j : Fin 20, i < j → coeff j (certD.lower i) = []) ∧
  (∀ j : Fin 20, j < i → coeff j (certD.upper i) = []) ∧
  (coeff i (certD.lower i) = (certD.lp i).poly ∧ (certD.lp i).c ≠ 0) ∧
  (coeff i (certD.upper i) = (certD.up i).poly ∧ (certD.up i).c ≠ 0)

private theorem certTriangularD_0 : CertInterval (certTriangularD) 0 4 := by
  apply certIntervalCheck
  unfold certTriangularD
  decide +kernel

private theorem certTriangularD_4 : CertInterval (certTriangularD) 4 8 := by
  apply certIntervalCheck
  unfold certTriangularD
  decide +kernel

private theorem certTriangularD_8 : CertInterval (certTriangularD) 8 12 := by
  apply certIntervalCheck
  unfold certTriangularD
  decide +kernel

private theorem certTriangularD_12 : CertInterval (certTriangularD) 12 16 := by
  apply certIntervalCheck
  unfold certTriangularD
  decide +kernel

private theorem certTriangularD_16 : CertInterval (certTriangularD) 16 20 := by
  apply certIntervalCheck
  unfold certTriangularD
  decide +kernel

private theorem certTriangularDAll : ∀ i, certTriangularD i :=
  certIntervalAll (certIntervalJoin (certIntervalJoin certTriangularD_0
    certTriangularD_4)
    (certIntervalJoin certTriangularD_8
    (certIntervalJoin certTriangularD_12
    certTriangularD_16)))

private theorem certProductDRow0_0 : CertInterval (certProductD 0) 0 20 := by
  apply certIntervalCheck
  unfold certProductD
  decide +kernel

private theorem certProductDRow0 : CertInterval (fun r => ∀ j, certProductD r j) 0 1 :=
  certIntervalRow certProductD 0 certProductDRow0_0

private theorem certProductDRow1_0 : CertInterval (certProductD 1) 0 20 := by
  apply certIntervalCheck
  unfold certProductD
  decide +kernel

private theorem certProductDRow1 : CertInterval (fun r => ∀ j, certProductD r j) 1 2 :=
  certIntervalRow certProductD 1 certProductDRow1_0

private theorem certProductDRow2_0 : CertInterval (certProductD 2) 0 20 := by
  apply certIntervalCheck
  unfold certProductD
  decide +kernel

private theorem certProductDRow2 : CertInterval (fun r => ∀ j, certProductD r j) 2 3 :=
  certIntervalRow certProductD 2 certProductDRow2_0

private theorem certProductDRow3_0 : CertInterval (certProductD 3) 0 20 := by
  apply certIntervalCheck
  unfold certProductD
  decide +kernel

private theorem certProductDRow3 : CertInterval (fun r => ∀ j, certProductD r j) 3 4 :=
  certIntervalRow certProductD 3 certProductDRow3_0

private theorem certProductDRow4_0 : CertInterval (certProductD 4) 0 20 := by
  apply certIntervalCheck
  unfold certProductD
  decide +kernel

private theorem certProductDRow4 : CertInterval (fun r => ∀ j, certProductD r j) 4 5 :=
  certIntervalRow certProductD 4 certProductDRow4_0

private theorem certProductDRow5_0 : CertInterval (certProductD 5) 0 20 := by
  apply certIntervalCheck
  unfold certProductD
  decide +kernel

private theorem certProductDRow5 : CertInterval (fun r => ∀ j, certProductD r j) 5 6 :=
  certIntervalRow certProductD 5 certProductDRow5_0

private theorem certProductDRow6_0 : CertInterval (certProductD 6) 0 20 := by
  apply certIntervalCheck
  unfold certProductD
  decide +kernel

private theorem certProductDRow6 : CertInterval (fun r => ∀ j, certProductD r j) 6 7 :=
  certIntervalRow certProductD 6 certProductDRow6_0

private theorem certProductDRow7_0 : CertInterval (certProductD 7) 0 20 := by
  apply certIntervalCheck
  unfold certProductD
  decide +kernel

private theorem certProductDRow7 : CertInterval (fun r => ∀ j, certProductD r j) 7 8 :=
  certIntervalRow certProductD 7 certProductDRow7_0

private theorem certProductDRow8_0 : CertInterval (certProductD 8) 0 20 := by
  apply certIntervalCheck
  unfold certProductD
  decide +kernel

private theorem certProductDRow8 : CertInterval (fun r => ∀ j, certProductD r j) 8 9 :=
  certIntervalRow certProductD 8 certProductDRow8_0

private theorem certProductDRow9_0 : CertInterval (certProductD 9) 0 20 := by
  apply certIntervalCheck
  unfold certProductD
  decide +kernel

private theorem certProductDRow9 : CertInterval (fun r => ∀ j, certProductD r j) 9 10 :=
  certIntervalRow certProductD 9 certProductDRow9_0

private theorem certProductDRow10_0 : CertInterval (certProductD 10) 0 20 := by
  apply certIntervalCheck
  unfold certProductD
  decide +kernel

private theorem certProductDRow10 : CertInterval (fun r => ∀ j, certProductD r j) 10 11 :=
  certIntervalRow certProductD 10 certProductDRow10_0

private theorem certProductDRow11_0 : CertInterval (certProductD 11) 0 20 := by
  apply certIntervalCheck
  unfold certProductD
  decide +kernel

private theorem certProductDRow11 : CertInterval (fun r => ∀ j, certProductD r j) 11 12 :=
  certIntervalRow certProductD 11 certProductDRow11_0

private theorem certProductDRow12_0 : CertInterval (certProductD 12) 0 20 := by
  apply certIntervalCheck
  unfold certProductD
  decide +kernel

private theorem certProductDRow12 : CertInterval (fun r => ∀ j, certProductD r j) 12 13 :=
  certIntervalRow certProductD 12 certProductDRow12_0

private theorem certProductDRow13_0 : CertInterval (certProductD 13) 0 20 := by
  apply certIntervalCheck
  unfold certProductD
  decide +kernel

private theorem certProductDRow13 : CertInterval (fun r => ∀ j, certProductD r j) 13 14 :=
  certIntervalRow certProductD 13 certProductDRow13_0

private theorem certProductDRow14_0 : CertInterval (certProductD 14) 0 20 := by
  apply certIntervalCheck
  unfold certProductD
  decide +kernel

private theorem certProductDRow14 : CertInterval (fun r => ∀ j, certProductD r j) 14 15 :=
  certIntervalRow certProductD 14 certProductDRow14_0

private theorem certProductDRow15_0 : CertInterval (certProductD 15) 0 20 := by
  apply certIntervalCheck
  unfold certProductD
  decide +kernel

private theorem certProductDRow15 : CertInterval (fun r => ∀ j, certProductD r j) 15 16 :=
  certIntervalRow certProductD 15 certProductDRow15_0

private theorem certProductDRow16_0 : CertInterval (certProductD 16) 0 20 := by
  apply certIntervalCheck
  unfold certProductD
  decide +kernel

private theorem certProductDRow16 : CertInterval (fun r => ∀ j, certProductD r j) 16 17 :=
  certIntervalRow certProductD 16 certProductDRow16_0

private theorem certProductDRow17_0 : CertInterval (certProductD 17) 0 20 := by
  apply certIntervalCheck
  unfold certProductD
  decide +kernel

private theorem certProductDRow17 : CertInterval (fun r => ∀ j, certProductD r j) 17 18 :=
  certIntervalRow certProductD 17 certProductDRow17_0

private theorem certProductDRow18_0 : CertInterval (certProductD 18) 0 20 := by
  apply certIntervalCheck
  unfold certProductD
  decide +kernel

private theorem certProductDRow18 : CertInterval (fun r => ∀ j, certProductD r j) 18 19 :=
  certIntervalRow certProductD 18 certProductDRow18_0

private theorem certProductDRow19_0 : CertInterval (certProductD 19) 0 20 := by
  apply certIntervalCheck
  unfold certProductD
  decide +kernel

private theorem certProductDRow19 : CertInterval (fun r => ∀ j, certProductD r j) 19 20 :=
  certIntervalRow certProductD 19 certProductDRow19_0

private theorem certProductDAll : ∀ i j, certProductD i j :=
  certIntervalAll (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductDRow0
    certProductDRow1)
    (certIntervalJoin certProductDRow2
    (certIntervalJoin certProductDRow3
    certProductDRow4)))
    (certIntervalJoin (certIntervalJoin certProductDRow5
    certProductDRow6)
    (certIntervalJoin certProductDRow7
    (certIntervalJoin certProductDRow8
    certProductDRow9))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductDRow10
    certProductDRow11)
    (certIntervalJoin certProductDRow12
    (certIntervalJoin certProductDRow13
    certProductDRow14)))
    (certIntervalJoin (certIntervalJoin certProductDRow15
    certProductDRow16)
    (certIntervalJoin certProductDRow17
    (certIntervalJoin certProductDRow18
    certProductDRow19)))))

theorem validD : Valid (packet D) certD :=
  ⟨certProductDAll, fun i => (certTriangularDAll i).1, fun i => (certTriangularDAll i).2.1,
    fun i => (certTriangularDAll i).2.2.1, fun i => (certTriangularDAll i).2.2.2⟩

end E101.Terminal.Pivot.Check
