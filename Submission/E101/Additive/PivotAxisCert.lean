module

public import Submission.E101.Additive.PivotFactors

@[expose] public section

/-! Kernel replay of the 157-pivot factorization. Row-sized checks bound
peak reduction memory; the numerical values of `λ` are never enumerated. -/
namespace E101.Terminal.Pivot.Check
set_option maxRecDepth 200000

set_option Elab.async false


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

private def certProductAxis (i j : Fin 157) : Prop :=
  times (axisCert.scale i) (spec (axis (axisCert.rows i) (axisCert.cols j))) =
    dot (fun k => coeff j (axisCert.upper k)) (axisCert.lower i)

private def certTriangularAxis (i : Fin 157) : Prop :=
  (∀ j : Fin 157, i < j → coeff j (axisCert.lower i) = []) ∧
  (∀ j : Fin 157, j < i → coeff j (axisCert.upper i) = []) ∧
  (coeff i (axisCert.lower i) = (axisCert.lp i).poly ∧ (axisCert.lp i).c ≠ 0) ∧
  (coeff i (axisCert.upper i) = (axisCert.up i).poly ∧ (axisCert.up i).c ≠ 0)

private theorem certTriangularAxis_0 : CertInterval (certTriangularAxis) 0 1 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_1 : CertInterval (certTriangularAxis) 1 2 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_2 : CertInterval (certTriangularAxis) 2 3 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_3 : CertInterval (certTriangularAxis) 3 4 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_4 : CertInterval (certTriangularAxis) 4 5 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_5 : CertInterval (certTriangularAxis) 5 6 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_6 : CertInterval (certTriangularAxis) 6 7 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_7 : CertInterval (certTriangularAxis) 7 8 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_8 : CertInterval (certTriangularAxis) 8 9 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_9 : CertInterval (certTriangularAxis) 9 10 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_10 : CertInterval (certTriangularAxis) 10 11 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_11 : CertInterval (certTriangularAxis) 11 12 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_12 : CertInterval (certTriangularAxis) 12 13 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_13 : CertInterval (certTriangularAxis) 13 14 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_14 : CertInterval (certTriangularAxis) 14 15 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_15 : CertInterval (certTriangularAxis) 15 16 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_16 : CertInterval (certTriangularAxis) 16 17 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_17 : CertInterval (certTriangularAxis) 17 18 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_18 : CertInterval (certTriangularAxis) 18 19 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_19 : CertInterval (certTriangularAxis) 19 20 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_20 : CertInterval (certTriangularAxis) 20 21 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_21 : CertInterval (certTriangularAxis) 21 22 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_22 : CertInterval (certTriangularAxis) 22 23 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_23 : CertInterval (certTriangularAxis) 23 24 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_24 : CertInterval (certTriangularAxis) 24 25 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_25 : CertInterval (certTriangularAxis) 25 26 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_26 : CertInterval (certTriangularAxis) 26 27 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_27 : CertInterval (certTriangularAxis) 27 28 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_28 : CertInterval (certTriangularAxis) 28 29 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_29 : CertInterval (certTriangularAxis) 29 30 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_30 : CertInterval (certTriangularAxis) 30 31 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_31 : CertInterval (certTriangularAxis) 31 32 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_32 : CertInterval (certTriangularAxis) 32 33 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_33 : CertInterval (certTriangularAxis) 33 34 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_34 : CertInterval (certTriangularAxis) 34 35 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_35 : CertInterval (certTriangularAxis) 35 36 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_36 : CertInterval (certTriangularAxis) 36 37 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_37 : CertInterval (certTriangularAxis) 37 38 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_38 : CertInterval (certTriangularAxis) 38 39 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_39 : CertInterval (certTriangularAxis) 39 40 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_40 : CertInterval (certTriangularAxis) 40 41 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_41 : CertInterval (certTriangularAxis) 41 42 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_42 : CertInterval (certTriangularAxis) 42 43 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_43 : CertInterval (certTriangularAxis) 43 44 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_44 : CertInterval (certTriangularAxis) 44 45 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_45 : CertInterval (certTriangularAxis) 45 46 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_46 : CertInterval (certTriangularAxis) 46 47 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_47 : CertInterval (certTriangularAxis) 47 48 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_48 : CertInterval (certTriangularAxis) 48 49 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_49 : CertInterval (certTriangularAxis) 49 50 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_50 : CertInterval (certTriangularAxis) 50 51 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_51 : CertInterval (certTriangularAxis) 51 52 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_52 : CertInterval (certTriangularAxis) 52 53 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_53 : CertInterval (certTriangularAxis) 53 54 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_54 : CertInterval (certTriangularAxis) 54 55 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_55 : CertInterval (certTriangularAxis) 55 56 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_56 : CertInterval (certTriangularAxis) 56 57 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_57 : CertInterval (certTriangularAxis) 57 58 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_58 : CertInterval (certTriangularAxis) 58 59 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_59 : CertInterval (certTriangularAxis) 59 60 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_60 : CertInterval (certTriangularAxis) 60 61 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_61 : CertInterval (certTriangularAxis) 61 62 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_62 : CertInterval (certTriangularAxis) 62 63 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_63 : CertInterval (certTriangularAxis) 63 64 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_64 : CertInterval (certTriangularAxis) 64 65 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_65 : CertInterval (certTriangularAxis) 65 66 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_66 : CertInterval (certTriangularAxis) 66 67 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_67 : CertInterval (certTriangularAxis) 67 68 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_68 : CertInterval (certTriangularAxis) 68 69 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_69 : CertInterval (certTriangularAxis) 69 70 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_70 : CertInterval (certTriangularAxis) 70 71 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_71 : CertInterval (certTriangularAxis) 71 72 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_72 : CertInterval (certTriangularAxis) 72 73 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_73 : CertInterval (certTriangularAxis) 73 74 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_74 : CertInterval (certTriangularAxis) 74 75 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_75 : CertInterval (certTriangularAxis) 75 76 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_76 : CertInterval (certTriangularAxis) 76 77 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_77 : CertInterval (certTriangularAxis) 77 78 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_78 : CertInterval (certTriangularAxis) 78 79 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_79 : CertInterval (certTriangularAxis) 79 80 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_80 : CertInterval (certTriangularAxis) 80 81 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_81 : CertInterval (certTriangularAxis) 81 82 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_82 : CertInterval (certTriangularAxis) 82 83 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_83 : CertInterval (certTriangularAxis) 83 84 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_84 : CertInterval (certTriangularAxis) 84 85 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_85 : CertInterval (certTriangularAxis) 85 86 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_86 : CertInterval (certTriangularAxis) 86 87 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_87 : CertInterval (certTriangularAxis) 87 88 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_88 : CertInterval (certTriangularAxis) 88 89 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_89 : CertInterval (certTriangularAxis) 89 90 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_90 : CertInterval (certTriangularAxis) 90 91 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_91 : CertInterval (certTriangularAxis) 91 92 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_92 : CertInterval (certTriangularAxis) 92 93 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_93 : CertInterval (certTriangularAxis) 93 94 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_94 : CertInterval (certTriangularAxis) 94 95 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_95 : CertInterval (certTriangularAxis) 95 96 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_96 : CertInterval (certTriangularAxis) 96 97 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_97 : CertInterval (certTriangularAxis) 97 98 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_98 : CertInterval (certTriangularAxis) 98 99 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_99 : CertInterval (certTriangularAxis) 99 100 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_100 : CertInterval (certTriangularAxis) 100 101 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_101 : CertInterval (certTriangularAxis) 101 102 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_102 : CertInterval (certTriangularAxis) 102 103 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_103 : CertInterval (certTriangularAxis) 103 104 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_104 : CertInterval (certTriangularAxis) 104 105 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_105 : CertInterval (certTriangularAxis) 105 106 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_106 : CertInterval (certTriangularAxis) 106 107 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_107 : CertInterval (certTriangularAxis) 107 108 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_108 : CertInterval (certTriangularAxis) 108 109 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_109 : CertInterval (certTriangularAxis) 109 110 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_110 : CertInterval (certTriangularAxis) 110 111 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_111 : CertInterval (certTriangularAxis) 111 112 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_112 : CertInterval (certTriangularAxis) 112 113 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_113 : CertInterval (certTriangularAxis) 113 114 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_114 : CertInterval (certTriangularAxis) 114 115 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_115 : CertInterval (certTriangularAxis) 115 116 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_116 : CertInterval (certTriangularAxis) 116 117 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_117 : CertInterval (certTriangularAxis) 117 118 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_118 : CertInterval (certTriangularAxis) 118 119 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_119 : CertInterval (certTriangularAxis) 119 120 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_120 : CertInterval (certTriangularAxis) 120 121 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_121 : CertInterval (certTriangularAxis) 121 122 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_122 : CertInterval (certTriangularAxis) 122 123 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_123 : CertInterval (certTriangularAxis) 123 124 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_124 : CertInterval (certTriangularAxis) 124 125 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_125 : CertInterval (certTriangularAxis) 125 126 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_126 : CertInterval (certTriangularAxis) 126 127 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_127 : CertInterval (certTriangularAxis) 127 128 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_128 : CertInterval (certTriangularAxis) 128 129 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_129 : CertInterval (certTriangularAxis) 129 130 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_130 : CertInterval (certTriangularAxis) 130 131 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_131 : CertInterval (certTriangularAxis) 131 132 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_132 : CertInterval (certTriangularAxis) 132 133 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_133 : CertInterval (certTriangularAxis) 133 134 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_134 : CertInterval (certTriangularAxis) 134 135 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_135 : CertInterval (certTriangularAxis) 135 136 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_136 : CertInterval (certTriangularAxis) 136 137 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_137 : CertInterval (certTriangularAxis) 137 138 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_138 : CertInterval (certTriangularAxis) 138 139 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_139 : CertInterval (certTriangularAxis) 139 140 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_140 : CertInterval (certTriangularAxis) 140 141 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_141 : CertInterval (certTriangularAxis) 141 142 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_142 : CertInterval (certTriangularAxis) 142 143 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_143 : CertInterval (certTriangularAxis) 143 144 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_144 : CertInterval (certTriangularAxis) 144 145 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_145 : CertInterval (certTriangularAxis) 145 146 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_146 : CertInterval (certTriangularAxis) 146 147 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_147 : CertInterval (certTriangularAxis) 147 148 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_148 : CertInterval (certTriangularAxis) 148 149 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_149 : CertInterval (certTriangularAxis) 149 150 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_150 : CertInterval (certTriangularAxis) 150 151 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_151 : CertInterval (certTriangularAxis) 151 152 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_152 : CertInterval (certTriangularAxis) 152 153 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_153 : CertInterval (certTriangularAxis) 153 154 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_154 : CertInterval (certTriangularAxis) 154 155 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_155 : CertInterval (certTriangularAxis) 155 156 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxis_156 : CertInterval (certTriangularAxis) 156 157 := by
  apply certIntervalCheck
  unfold certTriangularAxis
  decide +kernel

private theorem certTriangularAxisAll : ∀ i, certTriangularAxis i :=
  certIntervalAll (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin certTriangularAxis_0
    certTriangularAxis_1)
    (certIntervalJoin certTriangularAxis_2
    certTriangularAxis_3))
    (certIntervalJoin (certIntervalJoin certTriangularAxis_4
    certTriangularAxis_5)
    (certIntervalJoin certTriangularAxis_6
    (certIntervalJoin certTriangularAxis_7
    certTriangularAxis_8))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin certTriangularAxis_9
    certTriangularAxis_10)
    (certIntervalJoin certTriangularAxis_11
    (certIntervalJoin certTriangularAxis_12
    certTriangularAxis_13)))
    (certIntervalJoin (certIntervalJoin certTriangularAxis_14
    certTriangularAxis_15)
    (certIntervalJoin certTriangularAxis_16
    (certIntervalJoin certTriangularAxis_17
    certTriangularAxis_18)))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin certTriangularAxis_19
    certTriangularAxis_20)
    (certIntervalJoin certTriangularAxis_21
    (certIntervalJoin certTriangularAxis_22
    certTriangularAxis_23)))
    (certIntervalJoin (certIntervalJoin certTriangularAxis_24
    certTriangularAxis_25)
    (certIntervalJoin certTriangularAxis_26
    (certIntervalJoin certTriangularAxis_27
    certTriangularAxis_28))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin certTriangularAxis_29
    certTriangularAxis_30)
    (certIntervalJoin certTriangularAxis_31
    (certIntervalJoin certTriangularAxis_32
    certTriangularAxis_33)))
    (certIntervalJoin (certIntervalJoin certTriangularAxis_34
    certTriangularAxis_35)
    (certIntervalJoin certTriangularAxis_36
    (certIntervalJoin certTriangularAxis_37
    certTriangularAxis_38))))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin certTriangularAxis_39
    certTriangularAxis_40)
    (certIntervalJoin certTriangularAxis_41
    certTriangularAxis_42))
    (certIntervalJoin (certIntervalJoin certTriangularAxis_43
    certTriangularAxis_44)
    (certIntervalJoin certTriangularAxis_45
    (certIntervalJoin certTriangularAxis_46
    certTriangularAxis_47))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin certTriangularAxis_48
    certTriangularAxis_49)
    (certIntervalJoin certTriangularAxis_50
    (certIntervalJoin certTriangularAxis_51
    certTriangularAxis_52)))
    (certIntervalJoin (certIntervalJoin certTriangularAxis_53
    certTriangularAxis_54)
    (certIntervalJoin certTriangularAxis_55
    (certIntervalJoin certTriangularAxis_56
    certTriangularAxis_57)))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin certTriangularAxis_58
    certTriangularAxis_59)
    (certIntervalJoin certTriangularAxis_60
    (certIntervalJoin certTriangularAxis_61
    certTriangularAxis_62)))
    (certIntervalJoin (certIntervalJoin certTriangularAxis_63
    certTriangularAxis_64)
    (certIntervalJoin certTriangularAxis_65
    (certIntervalJoin certTriangularAxis_66
    certTriangularAxis_67))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin certTriangularAxis_68
    certTriangularAxis_69)
    (certIntervalJoin certTriangularAxis_70
    (certIntervalJoin certTriangularAxis_71
    certTriangularAxis_72)))
    (certIntervalJoin (certIntervalJoin certTriangularAxis_73
    certTriangularAxis_74)
    (certIntervalJoin certTriangularAxis_75
    (certIntervalJoin certTriangularAxis_76
    certTriangularAxis_77)))))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin certTriangularAxis_78
    certTriangularAxis_79)
    (certIntervalJoin certTriangularAxis_80
    certTriangularAxis_81))
    (certIntervalJoin (certIntervalJoin certTriangularAxis_82
    certTriangularAxis_83)
    (certIntervalJoin certTriangularAxis_84
    (certIntervalJoin certTriangularAxis_85
    certTriangularAxis_86))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin certTriangularAxis_87
    certTriangularAxis_88)
    (certIntervalJoin certTriangularAxis_89
    (certIntervalJoin certTriangularAxis_90
    certTriangularAxis_91)))
    (certIntervalJoin (certIntervalJoin certTriangularAxis_92
    certTriangularAxis_93)
    (certIntervalJoin certTriangularAxis_94
    (certIntervalJoin certTriangularAxis_95
    certTriangularAxis_96)))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin certTriangularAxis_97
    certTriangularAxis_98)
    (certIntervalJoin certTriangularAxis_99
    (certIntervalJoin certTriangularAxis_100
    certTriangularAxis_101)))
    (certIntervalJoin (certIntervalJoin certTriangularAxis_102
    certTriangularAxis_103)
    (certIntervalJoin certTriangularAxis_104
    (certIntervalJoin certTriangularAxis_105
    certTriangularAxis_106))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin certTriangularAxis_107
    certTriangularAxis_108)
    (certIntervalJoin certTriangularAxis_109
    (certIntervalJoin certTriangularAxis_110
    certTriangularAxis_111)))
    (certIntervalJoin (certIntervalJoin certTriangularAxis_112
    certTriangularAxis_113)
    (certIntervalJoin certTriangularAxis_114
    (certIntervalJoin certTriangularAxis_115
    certTriangularAxis_116))))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin certTriangularAxis_117
    certTriangularAxis_118)
    (certIntervalJoin certTriangularAxis_119
    (certIntervalJoin certTriangularAxis_120
    certTriangularAxis_121)))
    (certIntervalJoin (certIntervalJoin certTriangularAxis_122
    certTriangularAxis_123)
    (certIntervalJoin certTriangularAxis_124
    (certIntervalJoin certTriangularAxis_125
    certTriangularAxis_126))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin certTriangularAxis_127
    certTriangularAxis_128)
    (certIntervalJoin certTriangularAxis_129
    (certIntervalJoin certTriangularAxis_130
    certTriangularAxis_131)))
    (certIntervalJoin (certIntervalJoin certTriangularAxis_132
    certTriangularAxis_133)
    (certIntervalJoin certTriangularAxis_134
    (certIntervalJoin certTriangularAxis_135
    certTriangularAxis_136)))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin certTriangularAxis_137
    certTriangularAxis_138)
    (certIntervalJoin certTriangularAxis_139
    (certIntervalJoin certTriangularAxis_140
    certTriangularAxis_141)))
    (certIntervalJoin (certIntervalJoin certTriangularAxis_142
    certTriangularAxis_143)
    (certIntervalJoin certTriangularAxis_144
    (certIntervalJoin certTriangularAxis_145
    certTriangularAxis_146))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin certTriangularAxis_147
    certTriangularAxis_148)
    (certIntervalJoin certTriangularAxis_149
    (certIntervalJoin certTriangularAxis_150
    certTriangularAxis_151)))
    (certIntervalJoin (certIntervalJoin certTriangularAxis_152
    certTriangularAxis_153)
    (certIntervalJoin certTriangularAxis_154
    (certIntervalJoin certTriangularAxis_155
    certTriangularAxis_156))))))))

private theorem certProductAxisRow0_0 : CertInterval (certProductAxis 0) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow0 : CertInterval (fun r => ∀ j, certProductAxis r j) 0 1 :=
  certIntervalRow certProductAxis 0 certProductAxisRow0_0

private theorem certProductAxisRow1_0 : CertInterval (certProductAxis 1) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow1 : CertInterval (fun r => ∀ j, certProductAxis r j) 1 2 :=
  certIntervalRow certProductAxis 1 certProductAxisRow1_0

private theorem certProductAxisRow2_0 : CertInterval (certProductAxis 2) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow2 : CertInterval (fun r => ∀ j, certProductAxis r j) 2 3 :=
  certIntervalRow certProductAxis 2 certProductAxisRow2_0

private theorem certProductAxisRow3_0 : CertInterval (certProductAxis 3) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow3 : CertInterval (fun r => ∀ j, certProductAxis r j) 3 4 :=
  certIntervalRow certProductAxis 3 certProductAxisRow3_0

private theorem certProductAxisRow4_0 : CertInterval (certProductAxis 4) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow4 : CertInterval (fun r => ∀ j, certProductAxis r j) 4 5 :=
  certIntervalRow certProductAxis 4 certProductAxisRow4_0

private theorem certProductAxisRow5_0 : CertInterval (certProductAxis 5) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow5 : CertInterval (fun r => ∀ j, certProductAxis r j) 5 6 :=
  certIntervalRow certProductAxis 5 certProductAxisRow5_0

private theorem certProductAxisRow6_0 : CertInterval (certProductAxis 6) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow6 : CertInterval (fun r => ∀ j, certProductAxis r j) 6 7 :=
  certIntervalRow certProductAxis 6 certProductAxisRow6_0

private theorem certProductAxisRow7_0 : CertInterval (certProductAxis 7) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow7 : CertInterval (fun r => ∀ j, certProductAxis r j) 7 8 :=
  certIntervalRow certProductAxis 7 certProductAxisRow7_0

private theorem certProductAxisRow8_0 : CertInterval (certProductAxis 8) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow8 : CertInterval (fun r => ∀ j, certProductAxis r j) 8 9 :=
  certIntervalRow certProductAxis 8 certProductAxisRow8_0

private theorem certProductAxisRow9_0 : CertInterval (certProductAxis 9) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow9 : CertInterval (fun r => ∀ j, certProductAxis r j) 9 10 :=
  certIntervalRow certProductAxis 9 certProductAxisRow9_0

private theorem certProductAxisRow10_0 : CertInterval (certProductAxis 10) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow10 : CertInterval (fun r => ∀ j, certProductAxis r j) 10 11 :=
  certIntervalRow certProductAxis 10 certProductAxisRow10_0

private theorem certProductAxisRow11_0 : CertInterval (certProductAxis 11) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow11 : CertInterval (fun r => ∀ j, certProductAxis r j) 11 12 :=
  certIntervalRow certProductAxis 11 certProductAxisRow11_0

private theorem certProductAxisRow12_0 : CertInterval (certProductAxis 12) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow12 : CertInterval (fun r => ∀ j, certProductAxis r j) 12 13 :=
  certIntervalRow certProductAxis 12 certProductAxisRow12_0

private theorem certProductAxisRow13_0 : CertInterval (certProductAxis 13) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow13 : CertInterval (fun r => ∀ j, certProductAxis r j) 13 14 :=
  certIntervalRow certProductAxis 13 certProductAxisRow13_0

private theorem certProductAxisRow14_0 : CertInterval (certProductAxis 14) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow14 : CertInterval (fun r => ∀ j, certProductAxis r j) 14 15 :=
  certIntervalRow certProductAxis 14 certProductAxisRow14_0

private theorem certProductAxisRow15_0 : CertInterval (certProductAxis 15) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow15 : CertInterval (fun r => ∀ j, certProductAxis r j) 15 16 :=
  certIntervalRow certProductAxis 15 certProductAxisRow15_0

private theorem certProductAxisRow16_0 : CertInterval (certProductAxis 16) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow16 : CertInterval (fun r => ∀ j, certProductAxis r j) 16 17 :=
  certIntervalRow certProductAxis 16 certProductAxisRow16_0

private theorem certProductAxisRow17_0 : CertInterval (certProductAxis 17) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow17 : CertInterval (fun r => ∀ j, certProductAxis r j) 17 18 :=
  certIntervalRow certProductAxis 17 certProductAxisRow17_0

private theorem certProductAxisRow18_0 : CertInterval (certProductAxis 18) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow18 : CertInterval (fun r => ∀ j, certProductAxis r j) 18 19 :=
  certIntervalRow certProductAxis 18 certProductAxisRow18_0

private theorem certProductAxisRow19_0 : CertInterval (certProductAxis 19) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow19 : CertInterval (fun r => ∀ j, certProductAxis r j) 19 20 :=
  certIntervalRow certProductAxis 19 certProductAxisRow19_0

private theorem certProductAxisRow20_0 : CertInterval (certProductAxis 20) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow20 : CertInterval (fun r => ∀ j, certProductAxis r j) 20 21 :=
  certIntervalRow certProductAxis 20 certProductAxisRow20_0

private theorem certProductAxisRow21_0 : CertInterval (certProductAxis 21) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow21 : CertInterval (fun r => ∀ j, certProductAxis r j) 21 22 :=
  certIntervalRow certProductAxis 21 certProductAxisRow21_0

private theorem certProductAxisRow22_0 : CertInterval (certProductAxis 22) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow22 : CertInterval (fun r => ∀ j, certProductAxis r j) 22 23 :=
  certIntervalRow certProductAxis 22 certProductAxisRow22_0

private theorem certProductAxisRow23_0 : CertInterval (certProductAxis 23) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow23 : CertInterval (fun r => ∀ j, certProductAxis r j) 23 24 :=
  certIntervalRow certProductAxis 23 certProductAxisRow23_0

private theorem certProductAxisRow24_0 : CertInterval (certProductAxis 24) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow24 : CertInterval (fun r => ∀ j, certProductAxis r j) 24 25 :=
  certIntervalRow certProductAxis 24 certProductAxisRow24_0

private theorem certProductAxisRow25_0 : CertInterval (certProductAxis 25) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow25 : CertInterval (fun r => ∀ j, certProductAxis r j) 25 26 :=
  certIntervalRow certProductAxis 25 certProductAxisRow25_0

private theorem certProductAxisRow26_0 : CertInterval (certProductAxis 26) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow26 : CertInterval (fun r => ∀ j, certProductAxis r j) 26 27 :=
  certIntervalRow certProductAxis 26 certProductAxisRow26_0

private theorem certProductAxisRow27_0 : CertInterval (certProductAxis 27) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow27 : CertInterval (fun r => ∀ j, certProductAxis r j) 27 28 :=
  certIntervalRow certProductAxis 27 certProductAxisRow27_0

private theorem certProductAxisRow28_0 : CertInterval (certProductAxis 28) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow28 : CertInterval (fun r => ∀ j, certProductAxis r j) 28 29 :=
  certIntervalRow certProductAxis 28 certProductAxisRow28_0

private theorem certProductAxisRow29_0 : CertInterval (certProductAxis 29) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow29 : CertInterval (fun r => ∀ j, certProductAxis r j) 29 30 :=
  certIntervalRow certProductAxis 29 certProductAxisRow29_0

private theorem certProductAxisRow30_0 : CertInterval (certProductAxis 30) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow30 : CertInterval (fun r => ∀ j, certProductAxis r j) 30 31 :=
  certIntervalRow certProductAxis 30 certProductAxisRow30_0

private theorem certProductAxisRow31_0 : CertInterval (certProductAxis 31) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow31 : CertInterval (fun r => ∀ j, certProductAxis r j) 31 32 :=
  certIntervalRow certProductAxis 31 certProductAxisRow31_0

private theorem certProductAxisRow32_0 : CertInterval (certProductAxis 32) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow32 : CertInterval (fun r => ∀ j, certProductAxis r j) 32 33 :=
  certIntervalRow certProductAxis 32 certProductAxisRow32_0

private theorem certProductAxisRow33_0 : CertInterval (certProductAxis 33) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow33 : CertInterval (fun r => ∀ j, certProductAxis r j) 33 34 :=
  certIntervalRow certProductAxis 33 certProductAxisRow33_0

private theorem certProductAxisRow34_0 : CertInterval (certProductAxis 34) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow34 : CertInterval (fun r => ∀ j, certProductAxis r j) 34 35 :=
  certIntervalRow certProductAxis 34 certProductAxisRow34_0

private theorem certProductAxisRow35_0 : CertInterval (certProductAxis 35) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow35 : CertInterval (fun r => ∀ j, certProductAxis r j) 35 36 :=
  certIntervalRow certProductAxis 35 certProductAxisRow35_0

private theorem certProductAxisRow36_0 : CertInterval (certProductAxis 36) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow36 : CertInterval (fun r => ∀ j, certProductAxis r j) 36 37 :=
  certIntervalRow certProductAxis 36 certProductAxisRow36_0

private theorem certProductAxisRow37_0 : CertInterval (certProductAxis 37) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow37 : CertInterval (fun r => ∀ j, certProductAxis r j) 37 38 :=
  certIntervalRow certProductAxis 37 certProductAxisRow37_0

private theorem certProductAxisRow38_0 : CertInterval (certProductAxis 38) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow38 : CertInterval (fun r => ∀ j, certProductAxis r j) 38 39 :=
  certIntervalRow certProductAxis 38 certProductAxisRow38_0

private theorem certProductAxisRow39_0 : CertInterval (certProductAxis 39) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow39 : CertInterval (fun r => ∀ j, certProductAxis r j) 39 40 :=
  certIntervalRow certProductAxis 39 certProductAxisRow39_0

private theorem certProductAxisRow40_0 : CertInterval (certProductAxis 40) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow40 : CertInterval (fun r => ∀ j, certProductAxis r j) 40 41 :=
  certIntervalRow certProductAxis 40 certProductAxisRow40_0

private theorem certProductAxisRow41_0 : CertInterval (certProductAxis 41) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow41 : CertInterval (fun r => ∀ j, certProductAxis r j) 41 42 :=
  certIntervalRow certProductAxis 41 certProductAxisRow41_0

private theorem certProductAxisRow42_0 : CertInterval (certProductAxis 42) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow42 : CertInterval (fun r => ∀ j, certProductAxis r j) 42 43 :=
  certIntervalRow certProductAxis 42 certProductAxisRow42_0

private theorem certProductAxisRow43_0 : CertInterval (certProductAxis 43) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow43 : CertInterval (fun r => ∀ j, certProductAxis r j) 43 44 :=
  certIntervalRow certProductAxis 43 certProductAxisRow43_0

private theorem certProductAxisRow44_0 : CertInterval (certProductAxis 44) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow44 : CertInterval (fun r => ∀ j, certProductAxis r j) 44 45 :=
  certIntervalRow certProductAxis 44 certProductAxisRow44_0

private theorem certProductAxisRow45_0 : CertInterval (certProductAxis 45) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow45 : CertInterval (fun r => ∀ j, certProductAxis r j) 45 46 :=
  certIntervalRow certProductAxis 45 certProductAxisRow45_0

private theorem certProductAxisRow46_0 : CertInterval (certProductAxis 46) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow46 : CertInterval (fun r => ∀ j, certProductAxis r j) 46 47 :=
  certIntervalRow certProductAxis 46 certProductAxisRow46_0

private theorem certProductAxisRow47_0 : CertInterval (certProductAxis 47) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow47 : CertInterval (fun r => ∀ j, certProductAxis r j) 47 48 :=
  certIntervalRow certProductAxis 47 certProductAxisRow47_0

private theorem certProductAxisRow48_0 : CertInterval (certProductAxis 48) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow48 : CertInterval (fun r => ∀ j, certProductAxis r j) 48 49 :=
  certIntervalRow certProductAxis 48 certProductAxisRow48_0

private theorem certProductAxisRow49_0 : CertInterval (certProductAxis 49) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow49 : CertInterval (fun r => ∀ j, certProductAxis r j) 49 50 :=
  certIntervalRow certProductAxis 49 certProductAxisRow49_0

private theorem certProductAxisRow50_0 : CertInterval (certProductAxis 50) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow50 : CertInterval (fun r => ∀ j, certProductAxis r j) 50 51 :=
  certIntervalRow certProductAxis 50 certProductAxisRow50_0

private theorem certProductAxisRow51_0 : CertInterval (certProductAxis 51) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow51 : CertInterval (fun r => ∀ j, certProductAxis r j) 51 52 :=
  certIntervalRow certProductAxis 51 certProductAxisRow51_0

private theorem certProductAxisRow52_0 : CertInterval (certProductAxis 52) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow52 : CertInterval (fun r => ∀ j, certProductAxis r j) 52 53 :=
  certIntervalRow certProductAxis 52 certProductAxisRow52_0

private theorem certProductAxisRow53_0 : CertInterval (certProductAxis 53) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow53 : CertInterval (fun r => ∀ j, certProductAxis r j) 53 54 :=
  certIntervalRow certProductAxis 53 certProductAxisRow53_0

private theorem certProductAxisRow54_0 : CertInterval (certProductAxis 54) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow54 : CertInterval (fun r => ∀ j, certProductAxis r j) 54 55 :=
  certIntervalRow certProductAxis 54 certProductAxisRow54_0

private theorem certProductAxisRow55_0 : CertInterval (certProductAxis 55) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow55 : CertInterval (fun r => ∀ j, certProductAxis r j) 55 56 :=
  certIntervalRow certProductAxis 55 certProductAxisRow55_0

private theorem certProductAxisRow56_0 : CertInterval (certProductAxis 56) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow56 : CertInterval (fun r => ∀ j, certProductAxis r j) 56 57 :=
  certIntervalRow certProductAxis 56 certProductAxisRow56_0

private theorem certProductAxisRow57_0 : CertInterval (certProductAxis 57) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow57 : CertInterval (fun r => ∀ j, certProductAxis r j) 57 58 :=
  certIntervalRow certProductAxis 57 certProductAxisRow57_0

private theorem certProductAxisRow58_0 : CertInterval (certProductAxis 58) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow58 : CertInterval (fun r => ∀ j, certProductAxis r j) 58 59 :=
  certIntervalRow certProductAxis 58 certProductAxisRow58_0

private theorem certProductAxisRow59_0 : CertInterval (certProductAxis 59) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow59 : CertInterval (fun r => ∀ j, certProductAxis r j) 59 60 :=
  certIntervalRow certProductAxis 59 certProductAxisRow59_0

private theorem certProductAxisRow60_0 : CertInterval (certProductAxis 60) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow60 : CertInterval (fun r => ∀ j, certProductAxis r j) 60 61 :=
  certIntervalRow certProductAxis 60 certProductAxisRow60_0

private theorem certProductAxisRow61_0 : CertInterval (certProductAxis 61) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow61 : CertInterval (fun r => ∀ j, certProductAxis r j) 61 62 :=
  certIntervalRow certProductAxis 61 certProductAxisRow61_0

private theorem certProductAxisRow62_0 : CertInterval (certProductAxis 62) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow62 : CertInterval (fun r => ∀ j, certProductAxis r j) 62 63 :=
  certIntervalRow certProductAxis 62 certProductAxisRow62_0

private theorem certProductAxisRow63_0 : CertInterval (certProductAxis 63) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow63 : CertInterval (fun r => ∀ j, certProductAxis r j) 63 64 :=
  certIntervalRow certProductAxis 63 certProductAxisRow63_0

private theorem certProductAxisRow64_0 : CertInterval (certProductAxis 64) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow64 : CertInterval (fun r => ∀ j, certProductAxis r j) 64 65 :=
  certIntervalRow certProductAxis 64 certProductAxisRow64_0

private theorem certProductAxisRow65_0 : CertInterval (certProductAxis 65) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow65 : CertInterval (fun r => ∀ j, certProductAxis r j) 65 66 :=
  certIntervalRow certProductAxis 65 certProductAxisRow65_0

private theorem certProductAxisRow66_0 : CertInterval (certProductAxis 66) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow66 : CertInterval (fun r => ∀ j, certProductAxis r j) 66 67 :=
  certIntervalRow certProductAxis 66 certProductAxisRow66_0

private theorem certProductAxisRow67_0 : CertInterval (certProductAxis 67) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow67 : CertInterval (fun r => ∀ j, certProductAxis r j) 67 68 :=
  certIntervalRow certProductAxis 67 certProductAxisRow67_0

private theorem certProductAxisRow68_0 : CertInterval (certProductAxis 68) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow68 : CertInterval (fun r => ∀ j, certProductAxis r j) 68 69 :=
  certIntervalRow certProductAxis 68 certProductAxisRow68_0

private theorem certProductAxisRow69_0 : CertInterval (certProductAxis 69) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow69 : CertInterval (fun r => ∀ j, certProductAxis r j) 69 70 :=
  certIntervalRow certProductAxis 69 certProductAxisRow69_0

private theorem certProductAxisRow70_0 : CertInterval (certProductAxis 70) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow70 : CertInterval (fun r => ∀ j, certProductAxis r j) 70 71 :=
  certIntervalRow certProductAxis 70 certProductAxisRow70_0

private theorem certProductAxisRow71_0 : CertInterval (certProductAxis 71) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow71 : CertInterval (fun r => ∀ j, certProductAxis r j) 71 72 :=
  certIntervalRow certProductAxis 71 certProductAxisRow71_0

private theorem certProductAxisRow72_0 : CertInterval (certProductAxis 72) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow72 : CertInterval (fun r => ∀ j, certProductAxis r j) 72 73 :=
  certIntervalRow certProductAxis 72 certProductAxisRow72_0

private theorem certProductAxisRow73_0 : CertInterval (certProductAxis 73) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow73 : CertInterval (fun r => ∀ j, certProductAxis r j) 73 74 :=
  certIntervalRow certProductAxis 73 certProductAxisRow73_0

private theorem certProductAxisRow74_0 : CertInterval (certProductAxis 74) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow74 : CertInterval (fun r => ∀ j, certProductAxis r j) 74 75 :=
  certIntervalRow certProductAxis 74 certProductAxisRow74_0

private theorem certProductAxisRow75_0 : CertInterval (certProductAxis 75) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow75 : CertInterval (fun r => ∀ j, certProductAxis r j) 75 76 :=
  certIntervalRow certProductAxis 75 certProductAxisRow75_0

private theorem certProductAxisRow76_0 : CertInterval (certProductAxis 76) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow76 : CertInterval (fun r => ∀ j, certProductAxis r j) 76 77 :=
  certIntervalRow certProductAxis 76 certProductAxisRow76_0

private theorem certProductAxisRow77_0 : CertInterval (certProductAxis 77) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow77 : CertInterval (fun r => ∀ j, certProductAxis r j) 77 78 :=
  certIntervalRow certProductAxis 77 certProductAxisRow77_0

private theorem certProductAxisRow78_0 : CertInterval (certProductAxis 78) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow78 : CertInterval (fun r => ∀ j, certProductAxis r j) 78 79 :=
  certIntervalRow certProductAxis 78 certProductAxisRow78_0

private theorem certProductAxisRow79_0 : CertInterval (certProductAxis 79) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow79 : CertInterval (fun r => ∀ j, certProductAxis r j) 79 80 :=
  certIntervalRow certProductAxis 79 certProductAxisRow79_0

private theorem certProductAxisRow80_0 : CertInterval (certProductAxis 80) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow80 : CertInterval (fun r => ∀ j, certProductAxis r j) 80 81 :=
  certIntervalRow certProductAxis 80 certProductAxisRow80_0

private theorem certProductAxisRow81_0 : CertInterval (certProductAxis 81) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow81 : CertInterval (fun r => ∀ j, certProductAxis r j) 81 82 :=
  certIntervalRow certProductAxis 81 certProductAxisRow81_0

private theorem certProductAxisRow82_0 : CertInterval (certProductAxis 82) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow82 : CertInterval (fun r => ∀ j, certProductAxis r j) 82 83 :=
  certIntervalRow certProductAxis 82 certProductAxisRow82_0

private theorem certProductAxisRow83_0 : CertInterval (certProductAxis 83) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow83 : CertInterval (fun r => ∀ j, certProductAxis r j) 83 84 :=
  certIntervalRow certProductAxis 83 certProductAxisRow83_0

private theorem certProductAxisRow84_0 : CertInterval (certProductAxis 84) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow84 : CertInterval (fun r => ∀ j, certProductAxis r j) 84 85 :=
  certIntervalRow certProductAxis 84 certProductAxisRow84_0

private theorem certProductAxisRow85_0 : CertInterval (certProductAxis 85) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow85 : CertInterval (fun r => ∀ j, certProductAxis r j) 85 86 :=
  certIntervalRow certProductAxis 85 certProductAxisRow85_0

private theorem certProductAxisRow86_0 : CertInterval (certProductAxis 86) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow86 : CertInterval (fun r => ∀ j, certProductAxis r j) 86 87 :=
  certIntervalRow certProductAxis 86 certProductAxisRow86_0

private theorem certProductAxisRow87_0 : CertInterval (certProductAxis 87) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow87 : CertInterval (fun r => ∀ j, certProductAxis r j) 87 88 :=
  certIntervalRow certProductAxis 87 certProductAxisRow87_0

private theorem certProductAxisRow88_0 : CertInterval (certProductAxis 88) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow88 : CertInterval (fun r => ∀ j, certProductAxis r j) 88 89 :=
  certIntervalRow certProductAxis 88 certProductAxisRow88_0

private theorem certProductAxisRow89_0 : CertInterval (certProductAxis 89) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow89 : CertInterval (fun r => ∀ j, certProductAxis r j) 89 90 :=
  certIntervalRow certProductAxis 89 certProductAxisRow89_0

private theorem certProductAxisRow90_0 : CertInterval (certProductAxis 90) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow90 : CertInterval (fun r => ∀ j, certProductAxis r j) 90 91 :=
  certIntervalRow certProductAxis 90 certProductAxisRow90_0

private theorem certProductAxisRow91_0 : CertInterval (certProductAxis 91) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow91 : CertInterval (fun r => ∀ j, certProductAxis r j) 91 92 :=
  certIntervalRow certProductAxis 91 certProductAxisRow91_0

private theorem certProductAxisRow92_0 : CertInterval (certProductAxis 92) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow92 : CertInterval (fun r => ∀ j, certProductAxis r j) 92 93 :=
  certIntervalRow certProductAxis 92 certProductAxisRow92_0

private theorem certProductAxisRow93_0 : CertInterval (certProductAxis 93) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow93 : CertInterval (fun r => ∀ j, certProductAxis r j) 93 94 :=
  certIntervalRow certProductAxis 93 certProductAxisRow93_0

private theorem certProductAxisRow94_0 : CertInterval (certProductAxis 94) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow94 : CertInterval (fun r => ∀ j, certProductAxis r j) 94 95 :=
  certIntervalRow certProductAxis 94 certProductAxisRow94_0

private theorem certProductAxisRow95_0 : CertInterval (certProductAxis 95) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow95 : CertInterval (fun r => ∀ j, certProductAxis r j) 95 96 :=
  certIntervalRow certProductAxis 95 certProductAxisRow95_0

private theorem certProductAxisRow96_0 : CertInterval (certProductAxis 96) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow96 : CertInterval (fun r => ∀ j, certProductAxis r j) 96 97 :=
  certIntervalRow certProductAxis 96 certProductAxisRow96_0

private theorem certProductAxisRow97_0 : CertInterval (certProductAxis 97) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow97 : CertInterval (fun r => ∀ j, certProductAxis r j) 97 98 :=
  certIntervalRow certProductAxis 97 certProductAxisRow97_0

private theorem certProductAxisRow98_0 : CertInterval (certProductAxis 98) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow98 : CertInterval (fun r => ∀ j, certProductAxis r j) 98 99 :=
  certIntervalRow certProductAxis 98 certProductAxisRow98_0

private theorem certProductAxisRow99_0 : CertInterval (certProductAxis 99) 0 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow99 : CertInterval (fun r => ∀ j, certProductAxis r j) 99 100 :=
  certIntervalRow certProductAxis 99 certProductAxisRow99_0

private theorem certProductAxisRow100_0 : CertInterval (certProductAxis 100) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow100_48 : CertInterval (certProductAxis 100) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow100_96 : CertInterval (certProductAxis 100) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow100_144 : CertInterval (certProductAxis 100) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow100 : CertInterval (fun r => ∀ j, certProductAxis r j) 100 101 :=
  certIntervalRow certProductAxis 100 (certIntervalJoin (certIntervalJoin certProductAxisRow100_0
    certProductAxisRow100_48)
    (certIntervalJoin certProductAxisRow100_96
    certProductAxisRow100_144))

private theorem certProductAxisRow101_0 : CertInterval (certProductAxis 101) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow101_48 : CertInterval (certProductAxis 101) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow101_96 : CertInterval (certProductAxis 101) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow101_144 : CertInterval (certProductAxis 101) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow101 : CertInterval (fun r => ∀ j, certProductAxis r j) 101 102 :=
  certIntervalRow certProductAxis 101 (certIntervalJoin (certIntervalJoin certProductAxisRow101_0
    certProductAxisRow101_48)
    (certIntervalJoin certProductAxisRow101_96
    certProductAxisRow101_144))

private theorem certProductAxisRow102_0 : CertInterval (certProductAxis 102) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow102_48 : CertInterval (certProductAxis 102) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow102_96 : CertInterval (certProductAxis 102) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow102_144 : CertInterval (certProductAxis 102) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow102 : CertInterval (fun r => ∀ j, certProductAxis r j) 102 103 :=
  certIntervalRow certProductAxis 102 (certIntervalJoin (certIntervalJoin certProductAxisRow102_0
    certProductAxisRow102_48)
    (certIntervalJoin certProductAxisRow102_96
    certProductAxisRow102_144))

private theorem certProductAxisRow103_0 : CertInterval (certProductAxis 103) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow103_48 : CertInterval (certProductAxis 103) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow103_96 : CertInterval (certProductAxis 103) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow103_144 : CertInterval (certProductAxis 103) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow103 : CertInterval (fun r => ∀ j, certProductAxis r j) 103 104 :=
  certIntervalRow certProductAxis 103 (certIntervalJoin (certIntervalJoin certProductAxisRow103_0
    certProductAxisRow103_48)
    (certIntervalJoin certProductAxisRow103_96
    certProductAxisRow103_144))

private theorem certProductAxisRow104_0 : CertInterval (certProductAxis 104) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow104_48 : CertInterval (certProductAxis 104) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow104_96 : CertInterval (certProductAxis 104) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow104_144 : CertInterval (certProductAxis 104) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow104 : CertInterval (fun r => ∀ j, certProductAxis r j) 104 105 :=
  certIntervalRow certProductAxis 104 (certIntervalJoin (certIntervalJoin certProductAxisRow104_0
    certProductAxisRow104_48)
    (certIntervalJoin certProductAxisRow104_96
    certProductAxisRow104_144))

private theorem certProductAxisRow105_0 : CertInterval (certProductAxis 105) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow105_48 : CertInterval (certProductAxis 105) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow105_96 : CertInterval (certProductAxis 105) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow105_144 : CertInterval (certProductAxis 105) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow105 : CertInterval (fun r => ∀ j, certProductAxis r j) 105 106 :=
  certIntervalRow certProductAxis 105 (certIntervalJoin (certIntervalJoin certProductAxisRow105_0
    certProductAxisRow105_48)
    (certIntervalJoin certProductAxisRow105_96
    certProductAxisRow105_144))

private theorem certProductAxisRow106_0 : CertInterval (certProductAxis 106) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow106_48 : CertInterval (certProductAxis 106) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow106_96 : CertInterval (certProductAxis 106) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow106_144 : CertInterval (certProductAxis 106) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow106 : CertInterval (fun r => ∀ j, certProductAxis r j) 106 107 :=
  certIntervalRow certProductAxis 106 (certIntervalJoin (certIntervalJoin certProductAxisRow106_0
    certProductAxisRow106_48)
    (certIntervalJoin certProductAxisRow106_96
    certProductAxisRow106_144))

private theorem certProductAxisRow107_0 : CertInterval (certProductAxis 107) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow107_48 : CertInterval (certProductAxis 107) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow107_96 : CertInterval (certProductAxis 107) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow107_144 : CertInterval (certProductAxis 107) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow107 : CertInterval (fun r => ∀ j, certProductAxis r j) 107 108 :=
  certIntervalRow certProductAxis 107 (certIntervalJoin (certIntervalJoin certProductAxisRow107_0
    certProductAxisRow107_48)
    (certIntervalJoin certProductAxisRow107_96
    certProductAxisRow107_144))

private theorem certProductAxisRow108_0 : CertInterval (certProductAxis 108) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow108_48 : CertInterval (certProductAxis 108) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow108_96 : CertInterval (certProductAxis 108) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow108_144 : CertInterval (certProductAxis 108) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow108 : CertInterval (fun r => ∀ j, certProductAxis r j) 108 109 :=
  certIntervalRow certProductAxis 108 (certIntervalJoin (certIntervalJoin certProductAxisRow108_0
    certProductAxisRow108_48)
    (certIntervalJoin certProductAxisRow108_96
    certProductAxisRow108_144))

private theorem certProductAxisRow109_0 : CertInterval (certProductAxis 109) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow109_48 : CertInterval (certProductAxis 109) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow109_96 : CertInterval (certProductAxis 109) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow109_144 : CertInterval (certProductAxis 109) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow109 : CertInterval (fun r => ∀ j, certProductAxis r j) 109 110 :=
  certIntervalRow certProductAxis 109 (certIntervalJoin (certIntervalJoin certProductAxisRow109_0
    certProductAxisRow109_48)
    (certIntervalJoin certProductAxisRow109_96
    certProductAxisRow109_144))

private theorem certProductAxisRow110_0 : CertInterval (certProductAxis 110) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow110_48 : CertInterval (certProductAxis 110) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow110_96 : CertInterval (certProductAxis 110) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow110_144 : CertInterval (certProductAxis 110) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow110 : CertInterval (fun r => ∀ j, certProductAxis r j) 110 111 :=
  certIntervalRow certProductAxis 110 (certIntervalJoin (certIntervalJoin certProductAxisRow110_0
    certProductAxisRow110_48)
    (certIntervalJoin certProductAxisRow110_96
    certProductAxisRow110_144))

private theorem certProductAxisRow111_0 : CertInterval (certProductAxis 111) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow111_48 : CertInterval (certProductAxis 111) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow111_96 : CertInterval (certProductAxis 111) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow111_144 : CertInterval (certProductAxis 111) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow111 : CertInterval (fun r => ∀ j, certProductAxis r j) 111 112 :=
  certIntervalRow certProductAxis 111 (certIntervalJoin (certIntervalJoin certProductAxisRow111_0
    certProductAxisRow111_48)
    (certIntervalJoin certProductAxisRow111_96
    certProductAxisRow111_144))

private theorem certProductAxisRow112_0 : CertInterval (certProductAxis 112) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow112_48 : CertInterval (certProductAxis 112) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow112_96 : CertInterval (certProductAxis 112) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow112_144 : CertInterval (certProductAxis 112) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow112 : CertInterval (fun r => ∀ j, certProductAxis r j) 112 113 :=
  certIntervalRow certProductAxis 112 (certIntervalJoin (certIntervalJoin certProductAxisRow112_0
    certProductAxisRow112_48)
    (certIntervalJoin certProductAxisRow112_96
    certProductAxisRow112_144))

private theorem certProductAxisRow113_0 : CertInterval (certProductAxis 113) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow113_48 : CertInterval (certProductAxis 113) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow113_96 : CertInterval (certProductAxis 113) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow113_144 : CertInterval (certProductAxis 113) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow113 : CertInterval (fun r => ∀ j, certProductAxis r j) 113 114 :=
  certIntervalRow certProductAxis 113 (certIntervalJoin (certIntervalJoin certProductAxisRow113_0
    certProductAxisRow113_48)
    (certIntervalJoin certProductAxisRow113_96
    certProductAxisRow113_144))

private theorem certProductAxisRow114_0 : CertInterval (certProductAxis 114) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow114_48 : CertInterval (certProductAxis 114) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow114_96 : CertInterval (certProductAxis 114) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow114_144 : CertInterval (certProductAxis 114) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow114 : CertInterval (fun r => ∀ j, certProductAxis r j) 114 115 :=
  certIntervalRow certProductAxis 114 (certIntervalJoin (certIntervalJoin certProductAxisRow114_0
    certProductAxisRow114_48)
    (certIntervalJoin certProductAxisRow114_96
    certProductAxisRow114_144))

private theorem certProductAxisRow115_0 : CertInterval (certProductAxis 115) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow115_48 : CertInterval (certProductAxis 115) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow115_96 : CertInterval (certProductAxis 115) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow115_144 : CertInterval (certProductAxis 115) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow115 : CertInterval (fun r => ∀ j, certProductAxis r j) 115 116 :=
  certIntervalRow certProductAxis 115 (certIntervalJoin (certIntervalJoin certProductAxisRow115_0
    certProductAxisRow115_48)
    (certIntervalJoin certProductAxisRow115_96
    certProductAxisRow115_144))

private theorem certProductAxisRow116_0 : CertInterval (certProductAxis 116) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow116_48 : CertInterval (certProductAxis 116) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow116_96 : CertInterval (certProductAxis 116) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow116_144 : CertInterval (certProductAxis 116) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow116 : CertInterval (fun r => ∀ j, certProductAxis r j) 116 117 :=
  certIntervalRow certProductAxis 116 (certIntervalJoin (certIntervalJoin certProductAxisRow116_0
    certProductAxisRow116_48)
    (certIntervalJoin certProductAxisRow116_96
    certProductAxisRow116_144))

private theorem certProductAxisRow117_0 : CertInterval (certProductAxis 117) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow117_48 : CertInterval (certProductAxis 117) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow117_96 : CertInterval (certProductAxis 117) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow117_144 : CertInterval (certProductAxis 117) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow117 : CertInterval (fun r => ∀ j, certProductAxis r j) 117 118 :=
  certIntervalRow certProductAxis 117 (certIntervalJoin (certIntervalJoin certProductAxisRow117_0
    certProductAxisRow117_48)
    (certIntervalJoin certProductAxisRow117_96
    certProductAxisRow117_144))

private theorem certProductAxisRow118_0 : CertInterval (certProductAxis 118) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow118_48 : CertInterval (certProductAxis 118) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow118_96 : CertInterval (certProductAxis 118) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow118_144 : CertInterval (certProductAxis 118) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow118 : CertInterval (fun r => ∀ j, certProductAxis r j) 118 119 :=
  certIntervalRow certProductAxis 118 (certIntervalJoin (certIntervalJoin certProductAxisRow118_0
    certProductAxisRow118_48)
    (certIntervalJoin certProductAxisRow118_96
    certProductAxisRow118_144))

private theorem certProductAxisRow119_0 : CertInterval (certProductAxis 119) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow119_48 : CertInterval (certProductAxis 119) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow119_96 : CertInterval (certProductAxis 119) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow119_144 : CertInterval (certProductAxis 119) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow119 : CertInterval (fun r => ∀ j, certProductAxis r j) 119 120 :=
  certIntervalRow certProductAxis 119 (certIntervalJoin (certIntervalJoin certProductAxisRow119_0
    certProductAxisRow119_48)
    (certIntervalJoin certProductAxisRow119_96
    certProductAxisRow119_144))

private theorem certProductAxisRow120_0 : CertInterval (certProductAxis 120) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow120_48 : CertInterval (certProductAxis 120) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow120_96 : CertInterval (certProductAxis 120) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow120_144 : CertInterval (certProductAxis 120) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow120 : CertInterval (fun r => ∀ j, certProductAxis r j) 120 121 :=
  certIntervalRow certProductAxis 120 (certIntervalJoin (certIntervalJoin certProductAxisRow120_0
    certProductAxisRow120_48)
    (certIntervalJoin certProductAxisRow120_96
    certProductAxisRow120_144))

private theorem certProductAxisRow121_0 : CertInterval (certProductAxis 121) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow121_48 : CertInterval (certProductAxis 121) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow121_96 : CertInterval (certProductAxis 121) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow121_144 : CertInterval (certProductAxis 121) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow121 : CertInterval (fun r => ∀ j, certProductAxis r j) 121 122 :=
  certIntervalRow certProductAxis 121 (certIntervalJoin (certIntervalJoin certProductAxisRow121_0
    certProductAxisRow121_48)
    (certIntervalJoin certProductAxisRow121_96
    certProductAxisRow121_144))

private theorem certProductAxisRow122_0 : CertInterval (certProductAxis 122) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow122_48 : CertInterval (certProductAxis 122) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow122_96 : CertInterval (certProductAxis 122) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow122_144 : CertInterval (certProductAxis 122) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow122 : CertInterval (fun r => ∀ j, certProductAxis r j) 122 123 :=
  certIntervalRow certProductAxis 122 (certIntervalJoin (certIntervalJoin certProductAxisRow122_0
    certProductAxisRow122_48)
    (certIntervalJoin certProductAxisRow122_96
    certProductAxisRow122_144))

private theorem certProductAxisRow123_0 : CertInterval (certProductAxis 123) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow123_48 : CertInterval (certProductAxis 123) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow123_96 : CertInterval (certProductAxis 123) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow123_144 : CertInterval (certProductAxis 123) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow123 : CertInterval (fun r => ∀ j, certProductAxis r j) 123 124 :=
  certIntervalRow certProductAxis 123 (certIntervalJoin (certIntervalJoin certProductAxisRow123_0
    certProductAxisRow123_48)
    (certIntervalJoin certProductAxisRow123_96
    certProductAxisRow123_144))

private theorem certProductAxisRow124_0 : CertInterval (certProductAxis 124) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow124_48 : CertInterval (certProductAxis 124) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow124_96 : CertInterval (certProductAxis 124) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow124_144 : CertInterval (certProductAxis 124) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow124 : CertInterval (fun r => ∀ j, certProductAxis r j) 124 125 :=
  certIntervalRow certProductAxis 124 (certIntervalJoin (certIntervalJoin certProductAxisRow124_0
    certProductAxisRow124_48)
    (certIntervalJoin certProductAxisRow124_96
    certProductAxisRow124_144))

private theorem certProductAxisRow125_0 : CertInterval (certProductAxis 125) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow125_48 : CertInterval (certProductAxis 125) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow125_96 : CertInterval (certProductAxis 125) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow125_144 : CertInterval (certProductAxis 125) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow125 : CertInterval (fun r => ∀ j, certProductAxis r j) 125 126 :=
  certIntervalRow certProductAxis 125 (certIntervalJoin (certIntervalJoin certProductAxisRow125_0
    certProductAxisRow125_48)
    (certIntervalJoin certProductAxisRow125_96
    certProductAxisRow125_144))

private theorem certProductAxisRow126_0 : CertInterval (certProductAxis 126) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow126_48 : CertInterval (certProductAxis 126) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow126_96 : CertInterval (certProductAxis 126) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow126_144 : CertInterval (certProductAxis 126) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow126 : CertInterval (fun r => ∀ j, certProductAxis r j) 126 127 :=
  certIntervalRow certProductAxis 126 (certIntervalJoin (certIntervalJoin certProductAxisRow126_0
    certProductAxisRow126_48)
    (certIntervalJoin certProductAxisRow126_96
    certProductAxisRow126_144))

private theorem certProductAxisRow127_0 : CertInterval (certProductAxis 127) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow127_48 : CertInterval (certProductAxis 127) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow127_96 : CertInterval (certProductAxis 127) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow127_144 : CertInterval (certProductAxis 127) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow127 : CertInterval (fun r => ∀ j, certProductAxis r j) 127 128 :=
  certIntervalRow certProductAxis 127 (certIntervalJoin (certIntervalJoin certProductAxisRow127_0
    certProductAxisRow127_48)
    (certIntervalJoin certProductAxisRow127_96
    certProductAxisRow127_144))

private theorem certProductAxisRow128_0 : CertInterval (certProductAxis 128) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow128_48 : CertInterval (certProductAxis 128) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow128_96 : CertInterval (certProductAxis 128) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow128_144 : CertInterval (certProductAxis 128) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow128 : CertInterval (fun r => ∀ j, certProductAxis r j) 128 129 :=
  certIntervalRow certProductAxis 128 (certIntervalJoin (certIntervalJoin certProductAxisRow128_0
    certProductAxisRow128_48)
    (certIntervalJoin certProductAxisRow128_96
    certProductAxisRow128_144))

private theorem certProductAxisRow129_0 : CertInterval (certProductAxis 129) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow129_48 : CertInterval (certProductAxis 129) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow129_96 : CertInterval (certProductAxis 129) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow129_144 : CertInterval (certProductAxis 129) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow129 : CertInterval (fun r => ∀ j, certProductAxis r j) 129 130 :=
  certIntervalRow certProductAxis 129 (certIntervalJoin (certIntervalJoin certProductAxisRow129_0
    certProductAxisRow129_48)
    (certIntervalJoin certProductAxisRow129_96
    certProductAxisRow129_144))

private theorem certProductAxisRow130_0 : CertInterval (certProductAxis 130) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow130_48 : CertInterval (certProductAxis 130) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow130_96 : CertInterval (certProductAxis 130) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow130_144 : CertInterval (certProductAxis 130) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow130 : CertInterval (fun r => ∀ j, certProductAxis r j) 130 131 :=
  certIntervalRow certProductAxis 130 (certIntervalJoin (certIntervalJoin certProductAxisRow130_0
    certProductAxisRow130_48)
    (certIntervalJoin certProductAxisRow130_96
    certProductAxisRow130_144))

private theorem certProductAxisRow131_0 : CertInterval (certProductAxis 131) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow131_48 : CertInterval (certProductAxis 131) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow131_96 : CertInterval (certProductAxis 131) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow131_144 : CertInterval (certProductAxis 131) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow131 : CertInterval (fun r => ∀ j, certProductAxis r j) 131 132 :=
  certIntervalRow certProductAxis 131 (certIntervalJoin (certIntervalJoin certProductAxisRow131_0
    certProductAxisRow131_48)
    (certIntervalJoin certProductAxisRow131_96
    certProductAxisRow131_144))

private theorem certProductAxisRow132_0 : CertInterval (certProductAxis 132) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow132_48 : CertInterval (certProductAxis 132) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow132_96 : CertInterval (certProductAxis 132) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow132_144 : CertInterval (certProductAxis 132) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow132 : CertInterval (fun r => ∀ j, certProductAxis r j) 132 133 :=
  certIntervalRow certProductAxis 132 (certIntervalJoin (certIntervalJoin certProductAxisRow132_0
    certProductAxisRow132_48)
    (certIntervalJoin certProductAxisRow132_96
    certProductAxisRow132_144))

private theorem certProductAxisRow133_0 : CertInterval (certProductAxis 133) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow133_48 : CertInterval (certProductAxis 133) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow133_96 : CertInterval (certProductAxis 133) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow133_144 : CertInterval (certProductAxis 133) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow133 : CertInterval (fun r => ∀ j, certProductAxis r j) 133 134 :=
  certIntervalRow certProductAxis 133 (certIntervalJoin (certIntervalJoin certProductAxisRow133_0
    certProductAxisRow133_48)
    (certIntervalJoin certProductAxisRow133_96
    certProductAxisRow133_144))

private theorem certProductAxisRow134_0 : CertInterval (certProductAxis 134) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow134_48 : CertInterval (certProductAxis 134) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow134_96 : CertInterval (certProductAxis 134) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow134_144 : CertInterval (certProductAxis 134) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow134 : CertInterval (fun r => ∀ j, certProductAxis r j) 134 135 :=
  certIntervalRow certProductAxis 134 (certIntervalJoin (certIntervalJoin certProductAxisRow134_0
    certProductAxisRow134_48)
    (certIntervalJoin certProductAxisRow134_96
    certProductAxisRow134_144))

private theorem certProductAxisRow135_0 : CertInterval (certProductAxis 135) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow135_48 : CertInterval (certProductAxis 135) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow135_96 : CertInterval (certProductAxis 135) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow135_144 : CertInterval (certProductAxis 135) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow135 : CertInterval (fun r => ∀ j, certProductAxis r j) 135 136 :=
  certIntervalRow certProductAxis 135 (certIntervalJoin (certIntervalJoin certProductAxisRow135_0
    certProductAxisRow135_48)
    (certIntervalJoin certProductAxisRow135_96
    certProductAxisRow135_144))

private theorem certProductAxisRow136_0 : CertInterval (certProductAxis 136) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow136_48 : CertInterval (certProductAxis 136) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow136_96 : CertInterval (certProductAxis 136) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow136_144 : CertInterval (certProductAxis 136) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow136 : CertInterval (fun r => ∀ j, certProductAxis r j) 136 137 :=
  certIntervalRow certProductAxis 136 (certIntervalJoin (certIntervalJoin certProductAxisRow136_0
    certProductAxisRow136_48)
    (certIntervalJoin certProductAxisRow136_96
    certProductAxisRow136_144))

private theorem certProductAxisRow137_0 : CertInterval (certProductAxis 137) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow137_48 : CertInterval (certProductAxis 137) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow137_96 : CertInterval (certProductAxis 137) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow137_144 : CertInterval (certProductAxis 137) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow137 : CertInterval (fun r => ∀ j, certProductAxis r j) 137 138 :=
  certIntervalRow certProductAxis 137 (certIntervalJoin (certIntervalJoin certProductAxisRow137_0
    certProductAxisRow137_48)
    (certIntervalJoin certProductAxisRow137_96
    certProductAxisRow137_144))

private theorem certProductAxisRow138_0 : CertInterval (certProductAxis 138) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow138_48 : CertInterval (certProductAxis 138) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow138_96 : CertInterval (certProductAxis 138) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow138_144 : CertInterval (certProductAxis 138) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow138 : CertInterval (fun r => ∀ j, certProductAxis r j) 138 139 :=
  certIntervalRow certProductAxis 138 (certIntervalJoin (certIntervalJoin certProductAxisRow138_0
    certProductAxisRow138_48)
    (certIntervalJoin certProductAxisRow138_96
    certProductAxisRow138_144))

private theorem certProductAxisRow139_0 : CertInterval (certProductAxis 139) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow139_48 : CertInterval (certProductAxis 139) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow139_96 : CertInterval (certProductAxis 139) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow139_144 : CertInterval (certProductAxis 139) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow139 : CertInterval (fun r => ∀ j, certProductAxis r j) 139 140 :=
  certIntervalRow certProductAxis 139 (certIntervalJoin (certIntervalJoin certProductAxisRow139_0
    certProductAxisRow139_48)
    (certIntervalJoin certProductAxisRow139_96
    certProductAxisRow139_144))

private theorem certProductAxisRow140_0 : CertInterval (certProductAxis 140) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow140_48 : CertInterval (certProductAxis 140) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow140_96 : CertInterval (certProductAxis 140) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow140_144 : CertInterval (certProductAxis 140) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow140 : CertInterval (fun r => ∀ j, certProductAxis r j) 140 141 :=
  certIntervalRow certProductAxis 140 (certIntervalJoin (certIntervalJoin certProductAxisRow140_0
    certProductAxisRow140_48)
    (certIntervalJoin certProductAxisRow140_96
    certProductAxisRow140_144))

private theorem certProductAxisRow141_0 : CertInterval (certProductAxis 141) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow141_48 : CertInterval (certProductAxis 141) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow141_96 : CertInterval (certProductAxis 141) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow141_144 : CertInterval (certProductAxis 141) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow141 : CertInterval (fun r => ∀ j, certProductAxis r j) 141 142 :=
  certIntervalRow certProductAxis 141 (certIntervalJoin (certIntervalJoin certProductAxisRow141_0
    certProductAxisRow141_48)
    (certIntervalJoin certProductAxisRow141_96
    certProductAxisRow141_144))

private theorem certProductAxisRow142_0 : CertInterval (certProductAxis 142) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow142_48 : CertInterval (certProductAxis 142) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow142_96 : CertInterval (certProductAxis 142) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow142_144 : CertInterval (certProductAxis 142) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow142 : CertInterval (fun r => ∀ j, certProductAxis r j) 142 143 :=
  certIntervalRow certProductAxis 142 (certIntervalJoin (certIntervalJoin certProductAxisRow142_0
    certProductAxisRow142_48)
    (certIntervalJoin certProductAxisRow142_96
    certProductAxisRow142_144))

private theorem certProductAxisRow143_0 : CertInterval (certProductAxis 143) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow143_48 : CertInterval (certProductAxis 143) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow143_96 : CertInterval (certProductAxis 143) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow143_144 : CertInterval (certProductAxis 143) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow143 : CertInterval (fun r => ∀ j, certProductAxis r j) 143 144 :=
  certIntervalRow certProductAxis 143 (certIntervalJoin (certIntervalJoin certProductAxisRow143_0
    certProductAxisRow143_48)
    (certIntervalJoin certProductAxisRow143_96
    certProductAxisRow143_144))

private theorem certProductAxisRow144_0 : CertInterval (certProductAxis 144) 0 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow144_48 : CertInterval (certProductAxis 144) 48 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow144_96 : CertInterval (certProductAxis 144) 96 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow144_144 : CertInterval (certProductAxis 144) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow144 : CertInterval (fun r => ∀ j, certProductAxis r j) 144 145 :=
  certIntervalRow certProductAxis 144 (certIntervalJoin (certIntervalJoin certProductAxisRow144_0
    certProductAxisRow144_48)
    (certIntervalJoin certProductAxisRow144_96
    certProductAxisRow144_144))

private theorem certProductAxisRow145_0 : CertInterval (certProductAxis 145) 0 16 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow145_16 : CertInterval (certProductAxis 145) 16 32 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow145_32 : CertInterval (certProductAxis 145) 32 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow145_48 : CertInterval (certProductAxis 145) 48 64 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow145_64 : CertInterval (certProductAxis 145) 64 80 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow145_80 : CertInterval (certProductAxis 145) 80 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow145_96 : CertInterval (certProductAxis 145) 96 112 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow145_112 : CertInterval (certProductAxis 145) 112 128 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow145_128 : CertInterval (certProductAxis 145) 128 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow145_144 : CertInterval (certProductAxis 145) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow145 : CertInterval (fun r => ∀ j, certProductAxis r j) 145 146 :=
  certIntervalRow certProductAxis 145 (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductAxisRow145_0
    certProductAxisRow145_16)
    (certIntervalJoin certProductAxisRow145_32
    (certIntervalJoin certProductAxisRow145_48
    certProductAxisRow145_64)))
    (certIntervalJoin (certIntervalJoin certProductAxisRow145_80
    certProductAxisRow145_96)
    (certIntervalJoin certProductAxisRow145_112
    (certIntervalJoin certProductAxisRow145_128
    certProductAxisRow145_144))))

private theorem certProductAxisRow146_0 : CertInterval (certProductAxis 146) 0 16 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow146_16 : CertInterval (certProductAxis 146) 16 32 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow146_32 : CertInterval (certProductAxis 146) 32 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow146_48 : CertInterval (certProductAxis 146) 48 64 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow146_64 : CertInterval (certProductAxis 146) 64 80 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow146_80 : CertInterval (certProductAxis 146) 80 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow146_96 : CertInterval (certProductAxis 146) 96 112 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow146_112 : CertInterval (certProductAxis 146) 112 128 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow146_128 : CertInterval (certProductAxis 146) 128 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow146_144 : CertInterval (certProductAxis 146) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow146 : CertInterval (fun r => ∀ j, certProductAxis r j) 146 147 :=
  certIntervalRow certProductAxis 146 (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductAxisRow146_0
    certProductAxisRow146_16)
    (certIntervalJoin certProductAxisRow146_32
    (certIntervalJoin certProductAxisRow146_48
    certProductAxisRow146_64)))
    (certIntervalJoin (certIntervalJoin certProductAxisRow146_80
    certProductAxisRow146_96)
    (certIntervalJoin certProductAxisRow146_112
    (certIntervalJoin certProductAxisRow146_128
    certProductAxisRow146_144))))

private theorem certProductAxisRow147_0 : CertInterval (certProductAxis 147) 0 16 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow147_16 : CertInterval (certProductAxis 147) 16 32 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow147_32 : CertInterval (certProductAxis 147) 32 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow147_48 : CertInterval (certProductAxis 147) 48 64 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow147_64 : CertInterval (certProductAxis 147) 64 80 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow147_80 : CertInterval (certProductAxis 147) 80 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow147_96 : CertInterval (certProductAxis 147) 96 112 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow147_112 : CertInterval (certProductAxis 147) 112 128 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow147_128 : CertInterval (certProductAxis 147) 128 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow147_144 : CertInterval (certProductAxis 147) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow147 : CertInterval (fun r => ∀ j, certProductAxis r j) 147 148 :=
  certIntervalRow certProductAxis 147 (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductAxisRow147_0
    certProductAxisRow147_16)
    (certIntervalJoin certProductAxisRow147_32
    (certIntervalJoin certProductAxisRow147_48
    certProductAxisRow147_64)))
    (certIntervalJoin (certIntervalJoin certProductAxisRow147_80
    certProductAxisRow147_96)
    (certIntervalJoin certProductAxisRow147_112
    (certIntervalJoin certProductAxisRow147_128
    certProductAxisRow147_144))))

private theorem certProductAxisRow148_0 : CertInterval (certProductAxis 148) 0 16 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow148_16 : CertInterval (certProductAxis 148) 16 32 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow148_32 : CertInterval (certProductAxis 148) 32 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow148_48 : CertInterval (certProductAxis 148) 48 64 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow148_64 : CertInterval (certProductAxis 148) 64 80 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow148_80 : CertInterval (certProductAxis 148) 80 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow148_96 : CertInterval (certProductAxis 148) 96 112 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow148_112 : CertInterval (certProductAxis 148) 112 128 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow148_128 : CertInterval (certProductAxis 148) 128 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow148_144 : CertInterval (certProductAxis 148) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow148 : CertInterval (fun r => ∀ j, certProductAxis r j) 148 149 :=
  certIntervalRow certProductAxis 148 (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductAxisRow148_0
    certProductAxisRow148_16)
    (certIntervalJoin certProductAxisRow148_32
    (certIntervalJoin certProductAxisRow148_48
    certProductAxisRow148_64)))
    (certIntervalJoin (certIntervalJoin certProductAxisRow148_80
    certProductAxisRow148_96)
    (certIntervalJoin certProductAxisRow148_112
    (certIntervalJoin certProductAxisRow148_128
    certProductAxisRow148_144))))

private theorem certProductAxisRow149_0 : CertInterval (certProductAxis 149) 0 16 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow149_16 : CertInterval (certProductAxis 149) 16 32 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow149_32 : CertInterval (certProductAxis 149) 32 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow149_48 : CertInterval (certProductAxis 149) 48 64 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow149_64 : CertInterval (certProductAxis 149) 64 80 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow149_80 : CertInterval (certProductAxis 149) 80 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow149_96 : CertInterval (certProductAxis 149) 96 112 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow149_112 : CertInterval (certProductAxis 149) 112 128 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow149_128 : CertInterval (certProductAxis 149) 128 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow149_144 : CertInterval (certProductAxis 149) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow149 : CertInterval (fun r => ∀ j, certProductAxis r j) 149 150 :=
  certIntervalRow certProductAxis 149 (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductAxisRow149_0
    certProductAxisRow149_16)
    (certIntervalJoin certProductAxisRow149_32
    (certIntervalJoin certProductAxisRow149_48
    certProductAxisRow149_64)))
    (certIntervalJoin (certIntervalJoin certProductAxisRow149_80
    certProductAxisRow149_96)
    (certIntervalJoin certProductAxisRow149_112
    (certIntervalJoin certProductAxisRow149_128
    certProductAxisRow149_144))))

private theorem certProductAxisRow150_0 : CertInterval (certProductAxis 150) 0 16 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow150_16 : CertInterval (certProductAxis 150) 16 32 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow150_32 : CertInterval (certProductAxis 150) 32 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow150_48 : CertInterval (certProductAxis 150) 48 64 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow150_64 : CertInterval (certProductAxis 150) 64 80 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow150_80 : CertInterval (certProductAxis 150) 80 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow150_96 : CertInterval (certProductAxis 150) 96 112 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow150_112 : CertInterval (certProductAxis 150) 112 128 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow150_128 : CertInterval (certProductAxis 150) 128 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow150_144 : CertInterval (certProductAxis 150) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow150 : CertInterval (fun r => ∀ j, certProductAxis r j) 150 151 :=
  certIntervalRow certProductAxis 150 (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductAxisRow150_0
    certProductAxisRow150_16)
    (certIntervalJoin certProductAxisRow150_32
    (certIntervalJoin certProductAxisRow150_48
    certProductAxisRow150_64)))
    (certIntervalJoin (certIntervalJoin certProductAxisRow150_80
    certProductAxisRow150_96)
    (certIntervalJoin certProductAxisRow150_112
    (certIntervalJoin certProductAxisRow150_128
    certProductAxisRow150_144))))

private theorem certProductAxisRow151_0 : CertInterval (certProductAxis 151) 0 16 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow151_16 : CertInterval (certProductAxis 151) 16 32 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow151_32 : CertInterval (certProductAxis 151) 32 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow151_48 : CertInterval (certProductAxis 151) 48 64 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow151_64 : CertInterval (certProductAxis 151) 64 80 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow151_80 : CertInterval (certProductAxis 151) 80 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow151_96 : CertInterval (certProductAxis 151) 96 112 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow151_112 : CertInterval (certProductAxis 151) 112 128 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow151_128 : CertInterval (certProductAxis 151) 128 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow151_144 : CertInterval (certProductAxis 151) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow151 : CertInterval (fun r => ∀ j, certProductAxis r j) 151 152 :=
  certIntervalRow certProductAxis 151 (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductAxisRow151_0
    certProductAxisRow151_16)
    (certIntervalJoin certProductAxisRow151_32
    (certIntervalJoin certProductAxisRow151_48
    certProductAxisRow151_64)))
    (certIntervalJoin (certIntervalJoin certProductAxisRow151_80
    certProductAxisRow151_96)
    (certIntervalJoin certProductAxisRow151_112
    (certIntervalJoin certProductAxisRow151_128
    certProductAxisRow151_144))))

private theorem certProductAxisRow152_0 : CertInterval (certProductAxis 152) 0 16 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow152_16 : CertInterval (certProductAxis 152) 16 32 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow152_32 : CertInterval (certProductAxis 152) 32 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow152_48 : CertInterval (certProductAxis 152) 48 64 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow152_64 : CertInterval (certProductAxis 152) 64 80 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow152_80 : CertInterval (certProductAxis 152) 80 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow152_96 : CertInterval (certProductAxis 152) 96 112 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow152_112 : CertInterval (certProductAxis 152) 112 128 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow152_128 : CertInterval (certProductAxis 152) 128 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow152_144 : CertInterval (certProductAxis 152) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow152 : CertInterval (fun r => ∀ j, certProductAxis r j) 152 153 :=
  certIntervalRow certProductAxis 152 (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductAxisRow152_0
    certProductAxisRow152_16)
    (certIntervalJoin certProductAxisRow152_32
    (certIntervalJoin certProductAxisRow152_48
    certProductAxisRow152_64)))
    (certIntervalJoin (certIntervalJoin certProductAxisRow152_80
    certProductAxisRow152_96)
    (certIntervalJoin certProductAxisRow152_112
    (certIntervalJoin certProductAxisRow152_128
    certProductAxisRow152_144))))

private theorem certProductAxisRow153_0 : CertInterval (certProductAxis 153) 0 16 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow153_16 : CertInterval (certProductAxis 153) 16 32 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow153_32 : CertInterval (certProductAxis 153) 32 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow153_48 : CertInterval (certProductAxis 153) 48 64 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow153_64 : CertInterval (certProductAxis 153) 64 80 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow153_80 : CertInterval (certProductAxis 153) 80 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow153_96 : CertInterval (certProductAxis 153) 96 112 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow153_112 : CertInterval (certProductAxis 153) 112 128 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow153_128 : CertInterval (certProductAxis 153) 128 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow153_144 : CertInterval (certProductAxis 153) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow153 : CertInterval (fun r => ∀ j, certProductAxis r j) 153 154 :=
  certIntervalRow certProductAxis 153 (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductAxisRow153_0
    certProductAxisRow153_16)
    (certIntervalJoin certProductAxisRow153_32
    (certIntervalJoin certProductAxisRow153_48
    certProductAxisRow153_64)))
    (certIntervalJoin (certIntervalJoin certProductAxisRow153_80
    certProductAxisRow153_96)
    (certIntervalJoin certProductAxisRow153_112
    (certIntervalJoin certProductAxisRow153_128
    certProductAxisRow153_144))))

private theorem certProductAxisRow154_0 : CertInterval (certProductAxis 154) 0 16 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow154_16 : CertInterval (certProductAxis 154) 16 32 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow154_32 : CertInterval (certProductAxis 154) 32 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow154_48 : CertInterval (certProductAxis 154) 48 64 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow154_64 : CertInterval (certProductAxis 154) 64 80 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow154_80 : CertInterval (certProductAxis 154) 80 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow154_96 : CertInterval (certProductAxis 154) 96 112 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow154_112 : CertInterval (certProductAxis 154) 112 128 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow154_128 : CertInterval (certProductAxis 154) 128 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow154_144 : CertInterval (certProductAxis 154) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow154 : CertInterval (fun r => ∀ j, certProductAxis r j) 154 155 :=
  certIntervalRow certProductAxis 154 (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductAxisRow154_0
    certProductAxisRow154_16)
    (certIntervalJoin certProductAxisRow154_32
    (certIntervalJoin certProductAxisRow154_48
    certProductAxisRow154_64)))
    (certIntervalJoin (certIntervalJoin certProductAxisRow154_80
    certProductAxisRow154_96)
    (certIntervalJoin certProductAxisRow154_112
    (certIntervalJoin certProductAxisRow154_128
    certProductAxisRow154_144))))

private theorem certProductAxisRow155_0 : CertInterval (certProductAxis 155) 0 16 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow155_16 : CertInterval (certProductAxis 155) 16 32 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow155_32 : CertInterval (certProductAxis 155) 32 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow155_48 : CertInterval (certProductAxis 155) 48 64 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow155_64 : CertInterval (certProductAxis 155) 64 80 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow155_80 : CertInterval (certProductAxis 155) 80 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow155_96 : CertInterval (certProductAxis 155) 96 112 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow155_112 : CertInterval (certProductAxis 155) 112 128 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow155_128 : CertInterval (certProductAxis 155) 128 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow155_144 : CertInterval (certProductAxis 155) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow155 : CertInterval (fun r => ∀ j, certProductAxis r j) 155 156 :=
  certIntervalRow certProductAxis 155 (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductAxisRow155_0
    certProductAxisRow155_16)
    (certIntervalJoin certProductAxisRow155_32
    (certIntervalJoin certProductAxisRow155_48
    certProductAxisRow155_64)))
    (certIntervalJoin (certIntervalJoin certProductAxisRow155_80
    certProductAxisRow155_96)
    (certIntervalJoin certProductAxisRow155_112
    (certIntervalJoin certProductAxisRow155_128
    certProductAxisRow155_144))))

private theorem certProductAxisRow156_0 : CertInterval (certProductAxis 156) 0 16 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow156_16 : CertInterval (certProductAxis 156) 16 32 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow156_32 : CertInterval (certProductAxis 156) 32 48 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow156_48 : CertInterval (certProductAxis 156) 48 64 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow156_64 : CertInterval (certProductAxis 156) 64 80 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow156_80 : CertInterval (certProductAxis 156) 80 96 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow156_96 : CertInterval (certProductAxis 156) 96 112 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow156_112 : CertInterval (certProductAxis 156) 112 128 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow156_128 : CertInterval (certProductAxis 156) 128 144 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow156_144 : CertInterval (certProductAxis 156) 144 157 := by
  apply certIntervalCheck
  unfold certProductAxis
  decide +kernel

private theorem certProductAxisRow156 : CertInterval (fun r => ∀ j, certProductAxis r j) 156 157 :=
  certIntervalRow certProductAxis 156 (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductAxisRow156_0
    certProductAxisRow156_16)
    (certIntervalJoin certProductAxisRow156_32
    (certIntervalJoin certProductAxisRow156_48
    certProductAxisRow156_64)))
    (certIntervalJoin (certIntervalJoin certProductAxisRow156_80
    certProductAxisRow156_96)
    (certIntervalJoin certProductAxisRow156_112
    (certIntervalJoin certProductAxisRow156_128
    certProductAxisRow156_144))))

private theorem certProductAxisAll : ∀ i j, certProductAxis i j :=
  certIntervalAll (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductAxisRow0
    certProductAxisRow1)
    (certIntervalJoin certProductAxisRow2
    certProductAxisRow3))
    (certIntervalJoin (certIntervalJoin certProductAxisRow4
    certProductAxisRow5)
    (certIntervalJoin certProductAxisRow6
    (certIntervalJoin certProductAxisRow7
    certProductAxisRow8))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductAxisRow9
    certProductAxisRow10)
    (certIntervalJoin certProductAxisRow11
    (certIntervalJoin certProductAxisRow12
    certProductAxisRow13)))
    (certIntervalJoin (certIntervalJoin certProductAxisRow14
    certProductAxisRow15)
    (certIntervalJoin certProductAxisRow16
    (certIntervalJoin certProductAxisRow17
    certProductAxisRow18)))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductAxisRow19
    certProductAxisRow20)
    (certIntervalJoin certProductAxisRow21
    (certIntervalJoin certProductAxisRow22
    certProductAxisRow23)))
    (certIntervalJoin (certIntervalJoin certProductAxisRow24
    certProductAxisRow25)
    (certIntervalJoin certProductAxisRow26
    (certIntervalJoin certProductAxisRow27
    certProductAxisRow28))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductAxisRow29
    certProductAxisRow30)
    (certIntervalJoin certProductAxisRow31
    (certIntervalJoin certProductAxisRow32
    certProductAxisRow33)))
    (certIntervalJoin (certIntervalJoin certProductAxisRow34
    certProductAxisRow35)
    (certIntervalJoin certProductAxisRow36
    (certIntervalJoin certProductAxisRow37
    certProductAxisRow38))))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductAxisRow39
    certProductAxisRow40)
    (certIntervalJoin certProductAxisRow41
    certProductAxisRow42))
    (certIntervalJoin (certIntervalJoin certProductAxisRow43
    certProductAxisRow44)
    (certIntervalJoin certProductAxisRow45
    (certIntervalJoin certProductAxisRow46
    certProductAxisRow47))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductAxisRow48
    certProductAxisRow49)
    (certIntervalJoin certProductAxisRow50
    (certIntervalJoin certProductAxisRow51
    certProductAxisRow52)))
    (certIntervalJoin (certIntervalJoin certProductAxisRow53
    certProductAxisRow54)
    (certIntervalJoin certProductAxisRow55
    (certIntervalJoin certProductAxisRow56
    certProductAxisRow57)))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductAxisRow58
    certProductAxisRow59)
    (certIntervalJoin certProductAxisRow60
    (certIntervalJoin certProductAxisRow61
    certProductAxisRow62)))
    (certIntervalJoin (certIntervalJoin certProductAxisRow63
    certProductAxisRow64)
    (certIntervalJoin certProductAxisRow65
    (certIntervalJoin certProductAxisRow66
    certProductAxisRow67))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductAxisRow68
    certProductAxisRow69)
    (certIntervalJoin certProductAxisRow70
    (certIntervalJoin certProductAxisRow71
    certProductAxisRow72)))
    (certIntervalJoin (certIntervalJoin certProductAxisRow73
    certProductAxisRow74)
    (certIntervalJoin certProductAxisRow75
    (certIntervalJoin certProductAxisRow76
    certProductAxisRow77)))))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductAxisRow78
    certProductAxisRow79)
    (certIntervalJoin certProductAxisRow80
    certProductAxisRow81))
    (certIntervalJoin (certIntervalJoin certProductAxisRow82
    certProductAxisRow83)
    (certIntervalJoin certProductAxisRow84
    (certIntervalJoin certProductAxisRow85
    certProductAxisRow86))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductAxisRow87
    certProductAxisRow88)
    (certIntervalJoin certProductAxisRow89
    (certIntervalJoin certProductAxisRow90
    certProductAxisRow91)))
    (certIntervalJoin (certIntervalJoin certProductAxisRow92
    certProductAxisRow93)
    (certIntervalJoin certProductAxisRow94
    (certIntervalJoin certProductAxisRow95
    certProductAxisRow96)))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductAxisRow97
    certProductAxisRow98)
    (certIntervalJoin certProductAxisRow99
    (certIntervalJoin certProductAxisRow100
    certProductAxisRow101)))
    (certIntervalJoin (certIntervalJoin certProductAxisRow102
    certProductAxisRow103)
    (certIntervalJoin certProductAxisRow104
    (certIntervalJoin certProductAxisRow105
    certProductAxisRow106))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductAxisRow107
    certProductAxisRow108)
    (certIntervalJoin certProductAxisRow109
    (certIntervalJoin certProductAxisRow110
    certProductAxisRow111)))
    (certIntervalJoin (certIntervalJoin certProductAxisRow112
    certProductAxisRow113)
    (certIntervalJoin certProductAxisRow114
    (certIntervalJoin certProductAxisRow115
    certProductAxisRow116))))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductAxisRow117
    certProductAxisRow118)
    (certIntervalJoin certProductAxisRow119
    (certIntervalJoin certProductAxisRow120
    certProductAxisRow121)))
    (certIntervalJoin (certIntervalJoin certProductAxisRow122
    certProductAxisRow123)
    (certIntervalJoin certProductAxisRow124
    (certIntervalJoin certProductAxisRow125
    certProductAxisRow126))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductAxisRow127
    certProductAxisRow128)
    (certIntervalJoin certProductAxisRow129
    (certIntervalJoin certProductAxisRow130
    certProductAxisRow131)))
    (certIntervalJoin (certIntervalJoin certProductAxisRow132
    certProductAxisRow133)
    (certIntervalJoin certProductAxisRow134
    (certIntervalJoin certProductAxisRow135
    certProductAxisRow136)))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductAxisRow137
    certProductAxisRow138)
    (certIntervalJoin certProductAxisRow139
    (certIntervalJoin certProductAxisRow140
    certProductAxisRow141)))
    (certIntervalJoin (certIntervalJoin certProductAxisRow142
    certProductAxisRow143)
    (certIntervalJoin certProductAxisRow144
    (certIntervalJoin certProductAxisRow145
    certProductAxisRow146))))
    (certIntervalJoin (certIntervalJoin (certIntervalJoin certProductAxisRow147
    certProductAxisRow148)
    (certIntervalJoin certProductAxisRow149
    (certIntervalJoin certProductAxisRow150
    certProductAxisRow151)))
    (certIntervalJoin (certIntervalJoin certProductAxisRow152
    certProductAxisRow153)
    (certIntervalJoin certProductAxisRow154
    (certIntervalJoin certProductAxisRow155
    certProductAxisRow156))))))))

theorem validAxis : Valid axis axisCert :=
  ⟨certProductAxisAll, fun i => (certTriangularAxisAll i).1, fun i => (certTriangularAxisAll i).2.1,
    fun i => (certTriangularAxisAll i).2.2.1, fun i => (certTriangularAxisAll i).2.2.2⟩

end E101.Terminal.Pivot.Check
