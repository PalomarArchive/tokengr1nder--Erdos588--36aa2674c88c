module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Erdős Problem 588

Source: https://www.erdosproblems.com/588
-/

open Affine Filter Asymptotics
open scoped BigOperators

namespace Erdos588

/-- The real affine plane. -/
abbrev Point := ℝ × ℝ

/-- No `n` points of `S` are collinear. This is the definition used by DeepMind's
`formal-conjectures` geometry library, specialized to the real affine plane. -/
def NonCollinearFor (n : ℕ) (S : Set Point) : Prop :=
  ∀ B : Set Point, B ⊆ S → B.Finite → B.ncard = n → ¬ Collinear ℝ B

/-- Excluding `m` collinear points also excludes every larger collinear subset. -/
theorem NonCollinearFor.mono {m n : ℕ} {S : Set Point} (hmn : m ≤ n)
    (hS : NonCollinearFor m S) : NonCollinearFor n S := by
  intro A hAS hAfin hAcard hAcol
  have hmA : m ≤ A.ncard := by simpa [hAcard] using hmn
  obtain ⟨B, hBA, hBcard⟩ := A.exists_subset_card_eq hmA
  exact hS B (hBA.trans hAS) (hAfin.subset hBA) hBcard (hAcol.subset hBA)

/-- The affine line determined by a two-element point set. -/
noncomputable def lineOfPair (B : Finset Point) : AffineSubspace ℝ Point :=
  affineSpan ℝ (B : Set Point)

/-- All affine lines determined by pairs of distinct points of `A`. -/
noncomputable def determinedLines (A : Finset Point) : Finset (AffineSubspace ℝ Point) :=
  by
    classical
    exact (A.powersetCard 2).image lineOfPair

/-- A two-point subset of `A` contributes its affine span to `determinedLines A`.
This is the public constructor interface for the implementation `lineOfPair`. -/
theorem affineSpan_mem_determinedLines_of_mem_powersetCard
    {A B : Finset Point} (hB : B ∈ A.powersetCard 2) :
    affineSpan ℝ (B : Set Point) ∈ determinedLines A := by
  classical
  rw [determinedLines]
  exact Finset.mem_image.mpr ⟨B, hB, rfl⟩

/-- The points of `A` on `L`. -/
noncomputable def pointsOnLine (A : Finset Point) (L : AffineSubspace ℝ Point) : Finset Point :=
  by
    classical
    exact A.filter fun p ↦ p ∈ L

/-- The determined lines containing at least `k` points of `A`. -/
noncomputable def richLines (A : Finset Point) (k : ℕ) : Finset (AffineSubspace ℝ Point) :=
  (determinedLines A).filter fun L ↦ k ≤ (pointsOnLine A L).card

/-- The determined lines containing exactly `k` points of `A`. -/
noncomputable def exactLines (A : Finset Point) (k : ℕ) : Finset (AffineSubspace ℝ Point) :=
  (determinedLines A).filter fun L ↦ (pointsOnLine A L).card = k

/-- Number of determined lines containing at least `k` points. -/
noncomputable def richLineCount (A : Finset Point) (k : ℕ) : ℕ :=
  (richLines A k).card

/-- Number of determined lines containing exactly `k` points. -/
noncomputable def exactLineCount (A : Finset Point) (k : ℕ) : ℕ :=
  (exactLines A k).card

/-- The extremal function from Erdős Problem 588. -/
noncomputable def f (k n : ℕ) : ℕ :=
  sSup {richLineCount A k | (A : Finset Point) (_ : A.card = n)
    (_ : NonCollinearFor (k + 1) (A : Set Point))}

/-- The analogous extremal function for lines containing exactly `k` points. -/
noncomputable def fExact (k n : ℕ) : ℕ :=
  sSup {exactLineCount A k | (A : Finset Point) (_ : A.card = n)
    (_ : NonCollinearFor (k + 1) (A : Set Point))}

/-- The open statement of Erdős Problem 588. -/
def productStatement : Prop :=
  ∀ k ≥ 4, (fun n ↦ (f k n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ 2)

/-- The little-`o` assertion in the conjecture, expressed without asymptotic notation. -/
theorem natCast_isLittleO_sq_iff (g : ℕ → ℕ) :
    (fun n ↦ (g n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ 2) ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, (g n : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
  simp only [Asymptotics.isLittleO_iff, Real.norm_natCast, norm_pow,
    Filter.eventually_atTop]

/-- A natural-number multiplier characterization of little-`o` of `n²`. -/
theorem natCast_isLittleO_sq_iff_nat_mul (g : ℕ → ℕ) :
    (fun n ↦ (g n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ 2) ↔
      ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, m * g n ≤ n ^ 2 := by
  simp only [Asymptotics.isLittleO_iff_nat_mul_le, Real.norm_natCast,
    Filter.eventually_atTop, ← Nat.cast_mul, ← Nat.cast_pow, Nat.cast_le]

/-- Little-`o` of `n²` is convergence of the normalized count to zero. -/
theorem natCast_isLittleO_sq_iff_tendsto_div (g : ℕ → ℕ) :
    (fun n ↦ (g n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ 2) ↔
      Tendsto (fun n ↦ (g n : ℝ) / (n : ℝ) ^ 2) atTop (nhds 0) := by
  apply Asymptotics.isLittleO_iff_tendsto'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  intro hz
  have hnpos : 0 < n := Nat.zero_lt_one.trans_le hn
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
  exact ((pow_ne_zero 2 hn_ne) hz).elim

/-- Erdős Problem 588 in its eventual epsilon form. -/
theorem erdos_588_iff_epsilon :
    productStatement ↔
      ∀ k ≥ 4, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        (f k n : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
  simp only [productStatement, Asymptotics.isLittleO_iff, Real.norm_natCast, norm_pow,
    Filter.eventually_atTop]

/-- A formulation of the conjecture entirely in natural-number inequalities. -/
theorem erdos_588_iff_nat_mul :
    productStatement ↔
      ∀ k ≥ 4, ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, m * f k n ≤ n ^ 2 := by
  simp only [productStatement, natCast_isLittleO_sq_iff_nat_mul]

theorem erdos_588_iff_tendsto_div :
    productStatement ↔
      ∀ k ≥ 4,
        Tendsto (fun n ↦ (f k n : ℝ) / (n : ℝ) ^ 2) atTop (nhds 0) := by
  simp only [productStatement, natCast_isLittleO_sq_iff_tendsto_div]

theorem pointsOnLine_subset (A : Finset Point) (L : AffineSubspace ℝ Point) :
    pointsOnLine A L ⊆ A := by
  classical
  exact (Finset.filter_subset (fun p : Point ↦ p ∈ L) A)

theorem pointsOnLine_card_le (A : Finset Point) (L : AffineSubspace ℝ Point) :
    (pointsOnLine A L).card ≤ A.card := by
  exact Finset.card_le_card (pointsOnLine_subset A L)

/-- Fewer than `k` points determine no `k`-rich line. -/
theorem richLines_eq_empty_of_card_lt (A : Finset Point) {k : ℕ}
    (hAk : A.card < k) : richLines A k = ∅ := by
  classical
  ext L
  constructor
  · intro hL
    exfalso
    rw [richLines, Finset.mem_filter] at hL
    exact (not_le_of_gt hAk) (hL.2.trans (pointsOnLine_card_le A L))
  · intro hL
    simp at hL

theorem richLineCount_eq_zero_of_card_lt (A : Finset Point) {k : ℕ}
    (hAk : A.card < k) : richLineCount A k = 0 := by
  simp [richLineCount, richLines_eq_empty_of_card_lt A hAk]

/-- The extremal count vanishes below the richness threshold. -/
theorem f_eq_zero_of_lt {k n : ℕ} (hnk : n < k) : f k n = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply csSup_le'
  rintro _ ⟨A, hA, _, rfl⟩
  exact Nat.le_zero.2 <| richLineCount_eq_zero_of_card_lt A (hA.trans_lt hnk)

theorem richLines_subset_determinedLines (A : Finset Point) (k : ℕ) :
    richLines A k ⊆ determinedLines A := by
  exact Finset.filter_subset _ _

/-- Raising the richness threshold can only remove rich lines. -/
theorem richLines_anti (A : Finset Point) {k l : ℕ} (hkl : k ≤ l) :
    richLines A l ⊆ richLines A k := by
  classical
  intro L hL
  simp only [richLines, Finset.mem_filter] at hL ⊢
  exact ⟨hL.1, hkl.trans hL.2⟩

theorem richLineCount_anti (A : Finset Point) {k l : ℕ} (hkl : k ≤ l) :
    richLineCount A l ≤ richLineCount A k := by
  exact Finset.card_le_card (richLines_anti A hkl)

lemma collinear_coe_affineSpan_pair (a b : Point) :
    Collinear ℝ (line[ℝ, a, b] : Set Point) := by
  rw [collinear_iff_rank_le_one, ← AffineSubspace.direction_eq_vectorSpan,
    direction_affineSpan]
  exact collinear_pair ℝ a b

/-- Admissibility bounds the number of points on every determined line by `k`. -/
theorem pointsOnLine_card_le_of_nonCollinearFor
    {A : Finset Point} {k : ℕ} (hA : NonCollinearFor (k + 1) (A : Set Point))
    {L : AffineSubspace ℝ Point} (hL : L ∈ determinedLines A) :
    (pointsOnLine A L).card ≤ k := by
  classical
  by_contra hcard
  have hk : k + 1 ≤ (pointsOnLine A L).card := by
    exact Nat.succ_le_iff.mpr (Nat.lt_of_not_ge hcard)
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hk
  apply hA (S : Set Point)
  · intro x hx
    exact Finset.mem_coe.mpr
      (pointsOnLine_subset A L (hSsub (Finset.mem_coe.mp hx)))
  · exact S.finite_toSet
  · simpa using hScard
  · rw [determinedLines] at hL
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hB).2
    apply (collinear_coe_affineSpan_pair a b).subset
    intro x hx
    have hx' : x ∈ pointsOnLine A (lineOfPair {a, b}) :=
      hSsub (Finset.mem_coe.mp hx)
    simpa [pointsOnLine, lineOfPair] using (Finset.mem_filter.mp hx').2

/-- On an admissible point set, "at least `k`" and "exactly `k`" define the same lines. -/
theorem richLines_eq_exactLines
    {A : Finset Point} {k : ℕ} (hA : NonCollinearFor (k + 1) (A : Set Point)) :
    richLines A k = exactLines A k := by
  classical
  ext L
  simp only [richLines, exactLines, Finset.mem_filter]
  constructor
  · rintro ⟨hL, hk⟩
    exact ⟨hL, Nat.le_antisymm (pointsOnLine_card_le_of_nonCollinearFor hA hL) hk⟩
  · rintro ⟨hL, heq⟩
    exact ⟨hL, heq.ge⟩

theorem richLineCount_eq_exactLineCount
    {A : Finset Point} {k : ℕ} (hA : NonCollinearFor (k + 1) (A : Set Point)) :
    richLineCount A k = exactLineCount A k := by
  simp [richLineCount, exactLineCount, richLines_eq_exactLines hA]

/-- The extremal formulations using rich lines and exactly-`k` lines agree. -/
theorem f_eq_fExact (k n : ℕ) : f k n = fExact k n := by
  unfold f fExact
  congr 1
  ext m
  constructor
  · rintro ⟨A, hcard, hA, rfl⟩
    exact ⟨A, hcard, hA, (richLineCount_eq_exactLineCount hA).symm⟩
  · rintro ⟨A, hcard, hA, rfl⟩
    exact ⟨A, hcard, hA, richLineCount_eq_exactLineCount hA⟩

/-- The conjecture is unchanged when stated using exactly-`k` lines. -/
theorem erdos_588_iff_exact :
    productStatement ↔
      ∀ k ≥ 4, (fun n ↦ (fExact k n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ 2) := by
  simp only [productStatement, f_eq_fExact]

/-- Distinct rich lines cannot carry the same unordered pair of points. -/
theorem richLines_pair_powersets_pairwiseDisjoint (A : Finset Point) (k : ℕ) :
    (richLines A k : Set (AffineSubspace ℝ Point)).PairwiseDisjoint
      (fun L ↦ (pointsOnLine A L).powersetCard 2) := by
  classical
  rintro L₁ hL₁ L₂ hL₂ hne
  change Disjoint ((pointsOnLine A L₁).powersetCard 2)
    ((pointsOnLine A L₂).powersetCard 2)
  rw [Finset.disjoint_left]
  intro P hP₁ hP₂
  have hP₁' := Finset.mem_powersetCard.mp hP₁
  have hP₂' := Finset.mem_powersetCard.mp hP₂
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hP₁'.2
  apply hne
  have hxL₁ : x ∈ L₁ := (Finset.mem_filter.mp (hP₁'.1 (by simp))).2
  have hyL₁ : y ∈ L₁ := (Finset.mem_filter.mp (hP₁'.1 (by simp))).2
  have hxL₂ : x ∈ L₂ := (Finset.mem_filter.mp (hP₂'.1 (by simp))).2
  have hyL₂ : y ∈ L₂ := (Finset.mem_filter.mp (hP₂'.1 (by simp))).2
  obtain ⟨B₁, hB₁, hB₁L⟩ := Finset.mem_image.mp (Finset.filter_subset _ _ hL₁)
  obtain ⟨a₁, b₁, ha₁b₁, rfl⟩ := Finset.card_eq_two.mp
    (Finset.mem_powersetCard.mp hB₁).2
  obtain ⟨B₂, hB₂, hB₂L⟩ := Finset.mem_image.mp (Finset.filter_subset _ _ hL₂)
  obtain ⟨a₂, b₂, ha₂b₂, rfl⟩ := Finset.card_eq_two.mp
    (Finset.mem_powersetCard.mp hB₂).2
  have hxGen₁ : x ∈ lineOfPair {a₁, b₁} := by simpa [hB₁L] using hxL₁
  have hyGen₁ : y ∈ lineOfPair {a₁, b₁} := by simpa [hB₁L] using hyL₁
  have hxGen₂ : x ∈ lineOfPair {a₂, b₂} := by simpa [hB₂L] using hxL₂
  have hyGen₂ : y ∈ lineOfPair {a₂, b₂} := by simpa [hB₂L] using hyL₂
  have hxGen₁' : x ∈ line[ℝ, a₁, b₁] := by simpa [lineOfPair] using hxGen₁
  have hyGen₁' : y ∈ line[ℝ, a₁, b₁] := by simpa [lineOfPair] using hyGen₁
  have hxGen₂' : x ∈ line[ℝ, a₂, b₂] := by simpa [lineOfPair] using hxGen₂
  have hyGen₂' : y ∈ line[ℝ, a₂, b₂] := by simpa [lineOfPair] using hyGen₂
  have heq₁ : affineSpan ℝ ({x, y} : Set Point) = L₁ := by
    rw [← hB₁L]
    simpa [lineOfPair] using
      affineSpan_pair_eq_of_mem_of_mem_of_ne hxGen₁' hyGen₁' hxy
  have heq₂ : affineSpan ℝ ({x, y} : Set Point) = L₂ := by
    rw [← hB₂L]
    simpa [lineOfPair] using
      affineSpan_pair_eq_of_mem_of_mem_of_ne hxGen₂' hyGen₂' hxy
  exact heq₁.symm.trans heq₂

/-- The sharp elementary packing inequality for `k`-rich lines. -/
theorem richLineCount_mul_choose_two_le (A : Finset Point) (k : ℕ) :
    richLineCount A k * k.choose 2 ≤ A.card.choose 2 := by
  classical
  calc
    richLineCount A k * k.choose 2 = ∑ _L ∈ richLines A k, k.choose 2 := by
      simp [richLineCount]
    _ ≤ ∑ L ∈ richLines A k, (pointsOnLine A L).card.choose 2 := by
      apply Finset.sum_le_sum
      intro L hL
      exact Nat.choose_le_choose 2 (Finset.mem_filter.mp hL).2
    _ = ((richLines A k).biUnion fun L ↦ (pointsOnLine A L).powersetCard 2).card := by
      rw [Finset.card_biUnion (richLines_pair_powersets_pairwiseDisjoint A k)]
      simp_rw [Finset.card_powersetCard]
    _ ≤ (A.powersetCard 2).card := by
      apply Finset.card_le_card
      exact Finset.biUnion_subset.mpr fun L _hL ↦
        Finset.powersetCard_mono (pointsOnLine_subset A L)
    _ = A.card.choose 2 := Finset.card_powersetCard 2 A

theorem richLineCount_le_choose_div (A : Finset Point) {k : ℕ} (hk : 2 ≤ k) :
    richLineCount A k ≤ A.card.choose 2 / k.choose 2 := by
  rw [Nat.le_div_iff_mul_le (Nat.choose_pos hk)]
  exact richLineCount_mul_choose_two_le A k

theorem richLineCount_le_choose (A : Finset Point) (k : ℕ) :
    richLineCount A k ≤ A.card.choose 2 := by
  calc
    richLineCount A k ≤ (determinedLines A).card :=
      Finset.card_le_card (richLines_subset_determinedLines A k)
    _ ≤ (A.powersetCard 2).card := by
      classical
      unfold determinedLines
      exact Finset.card_image_le
    _ = A.card.choose 2 := by simp

theorem f_le_choose (k n : ℕ) : f k n ≤ n.choose 2 := by
  apply csSup_le'
  rintro _ ⟨A, hA, _, rfl⟩
  simpa [hA] using richLineCount_le_choose A k

/-- The elementary pair bound gives a quadratic big-`O` estimate. -/
theorem f_isBigO_sq (k : ℕ) :
    (fun n ↦ (f k n : ℝ)) =O[atTop] (fun n ↦ (n : ℝ) ^ 2) := by
  apply IsBigO.of_bound'
  filter_upwards with n
  simp only [Real.norm_natCast, norm_pow]
  rw [← Nat.cast_pow]
  exact_mod_cast (f_le_choose k n).trans (Nat.choose_le_pow n 2)

/-- `f k n` is the least uniform upper bound for all admissible configurations. -/
theorem f_le_iff (k n c : ℕ) :
    f k n ≤ c ↔
      ∀ A : Finset Point, A.card = n →
        NonCollinearFor (k + 1) (A : Set Point) → richLineCount A k ≤ c := by
  let S : Set ℕ :=
    {richLineCount A k | (A : Finset Point) (_ : A.card = n)
      (_ : NonCollinearFor (k + 1) (A : Set Point))}
  have hSbdd : BddAbove S := by
    refine ⟨n.choose 2, ?_⟩
    rintro _ ⟨A, hA, _, rfl⟩
    simpa [hA] using richLineCount_le_choose A k
  constructor
  · intro hf A hA hadm
    exact (le_csSup hSbdd ⟨A, hA, hadm, rfl⟩).trans hf
  · intro h
    apply csSup_le'
    rintro _ ⟨A, hA, hadm, rfl⟩
    exact h A hA hadm

/-- Every admissible configuration is bounded by the extremal function. -/
theorem richLineCount_le_f (A : Finset Point) (k n : ℕ) (hA : A.card = n)
    (hadm : NonCollinearFor (k + 1) (A : Set Point)) :
    richLineCount A k ≤ f k n :=
  (f_le_iff k n (f k n)).mp le_rfl A hA hadm

/-- Whenever the admissible family is nonempty, the supremal rich-line count is
attained by an admissible point set. -/
theorem exists_extremizer {k n : ℕ}
    (hadm : ∃ A : Finset Point,
      A.card = n ∧ NonCollinearFor (k + 1) (A : Set Point)) :
    ∃ A : Finset Point, A.card = n ∧
      NonCollinearFor (k + 1) (A : Set Point) ∧ richLineCount A k = f k n := by
  let S : Set ℕ :=
    {richLineCount A k | (A : Finset Point) (_ : A.card = n)
      (_ : NonCollinearFor (k + 1) (A : Set Point))}
  have hS_nonempty : S.Nonempty := by
    obtain ⟨A, hcard, hA⟩ := hadm
    exact ⟨richLineCount A k, ⟨A, hcard, hA, rfl⟩⟩
  have hS_bdd : BddAbove S := by
    refine ⟨n.choose 2, ?_⟩
    rintro m ⟨A, hcard, _hA, rfl⟩
    simpa [hcard] using richLineCount_le_choose A k
  have hmem : sSup S ∈ S := Nat.sSup_mem hS_nonempty hS_bdd
  change f k n ∈ S at hmem
  obtain ⟨A, hcard, hA, hcount⟩ := hmem
  exact ⟨A, hcard, hA, hcount⟩

theorem f_le_choose_div {k n : ℕ} (hk : 2 ≤ k) :
    f k n ≤ n.choose 2 / k.choose 2 := by
  apply csSup_le'
  rintro _ ⟨A, hA, _, rfl⟩
  simpa [hA] using richLineCount_le_choose_div A hk

theorem f_mul_choose_two_le {k n : ℕ} (hk : 2 ≤ k) :
    f k n * k.choose 2 ≤ n.choose 2 :=
  (Nat.le_div_iff_mul_le (Nat.choose_pos hk)).mp (f_le_choose_div hk)

/-- The family of point blocks carried by the `k`-rich lines of `A`. -/
noncomputable def richPointSets (A : Finset Point) (k : ℕ) : Finset (Finset Point) := by
  classical
  exact (richLines A k).image (pointsOnLine A)

/-- A `k`-uniform linear family on `A`: every block is a `k`-subset of `A`, and two
distinct blocks have no common two-element subset. -/
def IsKUniformLinearFamily (A : Finset Point) (k : ℕ)
    (family : Finset (Finset Point)) : Prop :=
  (∀ B ∈ family, B ⊆ A ∧ B.card = k) ∧
    (family : Set (Finset Point)).PairwiseDisjoint fun B ↦ B.powersetCard 2

/-- Distinct rich lines have distinct point blocks once the threshold is at least two. -/
theorem pointsOnLine_injOn_richLines (A : Finset Point) {k : ℕ} (hk : 2 ≤ k) :
    Set.InjOn (pointsOnLine A) (richLines A k) := by
  classical
  intro L₁ hL₁ L₂ hL₂ heq
  by_contra hne
  have hdisj := richLines_pair_powersets_pairwiseDisjoint A k hL₁ hL₂ hne
  have hcard : 2 ≤ (pointsOnLine A L₁).card :=
    hk.trans (Finset.mem_filter.mp hL₁).2
  obtain ⟨Q, hQ⟩ := Finset.powersetCard_nonempty.2 hcard
  have hQ₂ : Q ∈ (pointsOnLine A L₂).powersetCard 2 := by
    simpa [heq] using hQ
  exact Finset.disjoint_left.mp hdisj hQ hQ₂

/-- Packaging lines as point blocks preserves the rich-line count. -/
theorem richPointSets_card (A : Finset Point) {k : ℕ} (hk : 2 ≤ k) :
    (richPointSets A k).card = richLineCount A k := by
  classical
  rw [richPointSets, richLineCount]
  exact Finset.card_image_of_injOn (pointsOnLine_injOn_richLines A hk)

/-- The point blocks of rich lines form a linear family. -/
theorem richPointSets_pairwiseDisjoint (A : Finset Point) (k : ℕ) :
    (richPointSets A k : Set (Finset Point)).PairwiseDisjoint
      fun B ↦ B.powersetCard 2 := by
  classical
  rintro B hB C hC hBC
  obtain ⟨L₁, hL₁, rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨L₂, hL₂, rfl⟩ := Finset.mem_image.mp hC
  apply richLines_pair_powersets_pairwiseDisjoint A k hL₁ hL₂
  rintro rfl
  exact hBC rfl

/-- On an admissible point set, rich point blocks are `k`-uniform and linear. -/
theorem richPointSets_isKUniformLinearFamily {A : Finset Point} {k : ℕ}
    (hA : NonCollinearFor (k + 1) (A : Set Point)) :
    IsKUniformLinearFamily A k (richPointSets A k) := by
  classical
  constructor
  · intro B hB
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hB
    refine ⟨pointsOnLine_subset A L, ?_⟩
    exact Nat.le_antisymm
      (pointsOnLine_card_le_of_nonCollinearFor hA (Finset.mem_filter.mp hL).1)
      (Finset.mem_filter.mp hL).2
  · exact richPointSets_pairwiseDisjoint A k

/-- The sharp pair-packing bound for every finite `k`-uniform linear family. -/
theorem IsKUniformLinearFamily.card_mul_choose_two_le {A : Finset Point} {k : ℕ}
    {family : Finset (Finset Point)}
    (hfamily : IsKUniformLinearFamily A k family) :
    family.card * k.choose 2 ≤ A.card.choose 2 := by
  classical
  calc
    family.card * k.choose 2 = ∑ _B ∈ family, k.choose 2 := by simp
    _ = ∑ B ∈ family, B.card.choose 2 := by
      apply Finset.sum_congr rfl
      intro B hB
      rw [(hfamily.1 B hB).2]
    _ = (family.biUnion fun B ↦ B.powersetCard 2).card := by
      rw [Finset.card_biUnion hfamily.2]
      simp_rw [Finset.card_powersetCard]
    _ ≤ (A.powersetCard 2).card := by
      apply Finset.card_le_card
      exact Finset.biUnion_subset.mpr fun B hB ↦
        Finset.powersetCard_mono (hfamily.1 B hB).1
    _ = A.card.choose 2 := Finset.card_powersetCard 2 A

/-- Every admissible configuration yields a finite `k`-uniform linear family whose size is
exactly its rich-line count. -/
theorem exists_richPointSets_certificate {A : Finset Point} {k : ℕ} (hk : 2 ≤ k)
    (hA : NonCollinearFor (k + 1) (A : Set Point)) :
    ∃ family : Finset (Finset Point), IsKUniformLinearFamily A k family ∧
      family.card = richLineCount A k := by
  exact ⟨richPointSets A k, richPointSets_isKUniformLinearFamily hA,
    richPointSets_card A hk⟩

/-- Finite geometric-removal form: every admissible `n`-point configuration has, eventually,
at most `n² / m` exact rich-line blocks, for every natural multiplier `m`. -/
def RichFamilyRemovalStatement : Prop :=
  ∀ k ≥ 4, ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset Point,
    A.card = n → NonCollinearFor (k + 1) (A : Set Point) →
      m * (richPointSets A k).card ≤ n ^ 2

/-- Erdős Problem 588 is exactly the finite geometric-removal statement for the packaged
`k`-uniform linear families. -/
theorem erdos_588_iff_richFamilyRemoval :
    productStatement ↔ RichFamilyRemovalStatement := by
  constructor
  · rw [erdos_588_iff_nat_mul]
    intro h k hk m
    obtain ⟨N, hN⟩ := h k hk m
    refine ⟨N, ?_⟩
    intro n hn A hAcard hA
    rw [richPointSets_card A (by omega)]
    exact (Nat.mul_le_mul_left m (richLineCount_le_f A k n hAcard hA)).trans (hN n hn)
  · intro h
    rw [erdos_588_iff_nat_mul]
    intro k hk m
    obtain ⟨N, hN⟩ := h k hk m
    refine ⟨N, ?_⟩
    intro n hn
    by_cases hm : m = 0
    · simp [hm]
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    rw [Nat.mul_comm, ← Nat.le_div_iff_mul_le hmpos]
    apply (f_le_iff k n (n ^ 2 / m)).2
    intro A hAcard hA
    rw [Nat.le_div_iff_mul_le hmpos, ← richPointSets_card A (by omega), Nat.mul_comm]
    exact hN n hn A hAcard hA

/-- A point on the standard parabola. -/
def parabolaPoint (x : ℝ) : Point := (x, x ^ 2)

/-- Three distinct points of the standard parabola are not collinear. -/
theorem parabola_not_collinear {a b c : ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ Collinear ℝ ({parabolaPoint a, parabolaPoint b, parabolaPoint c} : Set Point) := by
  intro hcol
  have hc : parabolaPoint c ∈ line[ℝ, parabolaPoint a, parabolaPoint b] :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) (by
      intro h
      exact hab (congrArg Prod.fst h))
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hc
  obtain ⟨r, hr⟩ := hc
  have hx : a + r * (b - a) = c := by
    have h := congrArg Prod.fst hr
    simp [parabolaPoint, AffineMap.lineMap_apply] at h
    linarith
  have hy : a ^ 2 + r * (b ^ 2 - a ^ 2) = c ^ 2 := by
    have h := congrArg Prod.snd hr
    simp [parabolaPoint, AffineMap.lineMap_apply] at h
    linarith
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hr' : r = (c - a) / (b - a) := by
    apply (eq_div_iff hba).2
    nlinarith [hx]
  rw [hr'] at hy
  field_simp [hba] at hy
  have hfactor : (b - a) * ((c - a) * (c - b)) = 0 := by
    nlinarith [hy]
  have : (c - a) * (c - b) = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left hba
  rcases mul_eq_zero.mp this with h | h
  · exact hac (sub_eq_zero.mp h).symm
  · exact hbc (sub_eq_zero.mp h).symm

/-- The first `n` integral points of the standard parabola. -/
noncomputable def parabolaConfiguration (n : ℕ) : Finset Point := by
  classical
  exact (Finset.range n).image fun i : ℕ ↦ parabolaPoint (i : ℝ)

theorem parabolaPoint_nat_injective :
    Function.Injective (fun i : ℕ ↦ parabolaPoint (i : ℝ)) := by
  intro i j h
  exact Nat.cast_injective (congrArg Prod.fst h)

theorem parabolaConfiguration_card (n : ℕ) :
    (parabolaConfiguration n).card = n := by
  rw [parabolaConfiguration, Finset.card_image_of_injective _ parabolaPoint_nat_injective]
  exact Finset.card_range n

theorem parabolaConfiguration_nonCollinearFor_three (n : ℕ) :
    NonCollinearFor 3 (parabolaConfiguration n : Set Point) := by
  intro B hB _ hBcard
  obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Set.ncard_eq_three.mp hBcard
  have hp := hB (by simp : p ∈ ({p, q, r} : Set Point))
  have hq := hB (by simp : q ∈ ({p, q, r} : Set Point))
  have hr := hB (by simp : r ∈ ({p, q, r} : Set Point))
  simp only [parabolaConfiguration, Finset.coe_image, Finset.coe_range,
    Set.mem_image] at hp hq hr
  obtain ⟨i, hi, rfl⟩ := hp
  obtain ⟨j, hj, rfl⟩ := hq
  obtain ⟨l, hl, rfl⟩ := hr
  apply parabola_not_collinear
  · exact_mod_cast fun hij : i = j ↦ hpq (hij ▸ rfl)
  · exact_mod_cast fun hil : i = l ↦ hpr (hil ▸ rfl)
  · exact_mod_cast fun hjl : j = l ↦ hqr (hjl ▸ rfl)

/-- For every richness threshold relevant to Problem 588, the parabola gives an
admissible configuration of every finite cardinality. -/
theorem parabolaConfiguration_admissible {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    NonCollinearFor (k + 1) (parabolaConfiguration n : Set Point) := by
  apply NonCollinearFor.mono (n := k + 1) ?_ (parabolaConfiguration_nonCollinearFor_three n)
  simpa only [show 3 = 2 + 1 by rfl] using Nat.add_le_add_right hk 1

theorem exists_admissible_configuration {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ∃ A : Finset Point,
      A.card = n ∧ NonCollinearFor (k + 1) (A : Set Point) := by
  exact ⟨parabolaConfiguration n, parabolaConfiguration_card n,
    parabolaConfiguration_admissible hk n⟩

/-- For `k ≥ 2`, the supremum in the definition of `f k n` is unconditionally attained. -/
theorem exists_extremizer_of_two_le {k n : ℕ} (hk : 2 ≤ k) :
    ∃ A : Finset Point, A.card = n ∧
      NonCollinearFor (k + 1) (A : Set Point) ∧ richLineCount A k = f k n := by
  exact exists_extremizer (exists_admissible_configuration hk n)

private def thresholdP0 : Point := (0, 0)
private def thresholdP1 : Point := (1, 0)

private noncomputable def thresholdConfig (k : ℕ) : Finset Point := by
  classical
  exact (Finset.range k).image fun i : ℕ ↦
    AffineMap.lineMap thresholdP0 thresholdP1 (i : ℝ)

private theorem thresholdP0_ne_thresholdP1 : thresholdP0 ≠ thresholdP1 := by
  simp [thresholdP0, thresholdP1]

private theorem thresholdConfig_card (k : ℕ) : (thresholdConfig k).card = k := by
  classical
  rw [thresholdConfig, Finset.card_image_of_injective]
  · exact Finset.card_range k
  · exact (AffineMap.lineMap_injective ℝ thresholdP0_ne_thresholdP1).comp
      Nat.cast_injective

private theorem nonCollinearFor_succ_of_card_le {A : Finset Point} {k : ℕ}
    (hcard : A.card ≤ k) : NonCollinearFor (k + 1) (A : Set Point) := by
  intro B hBA hBfinite hBncard
  have hle : B.ncard ≤ (A : Set Point).ncard := Set.ncard_le_ncard hBA A.finite_toSet
  simp only [Set.ncard_coe_finset, hBncard] at hle
  omega

private theorem thresholdConfig_admissible (k : ℕ) :
    NonCollinearFor (k + 1) (thresholdConfig k : Set Point) := by
  apply nonCollinearFor_succ_of_card_le
  rw [thresholdConfig_card]

private theorem thresholdConfig_subset_line (k : ℕ) :
    (thresholdConfig k : Set Point) ⊆ line[ℝ, thresholdP0, thresholdP1] := by
  intro x hx
  rw [Finset.mem_coe, thresholdConfig, Finset.mem_image] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

private theorem thresholdP0_mem_thresholdConfig {k : ℕ} (hk : 2 ≤ k) :
    thresholdP0 ∈ thresholdConfig k := by
  classical
  rw [thresholdConfig, Finset.mem_image]
  refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
  simp [AffineMap.lineMap_apply]

private theorem thresholdP1_mem_thresholdConfig {k : ℕ} (hk : 2 ≤ k) :
    thresholdP1 ∈ thresholdConfig k := by
  classical
  rw [thresholdConfig, Finset.mem_image]
  refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
  simp [AffineMap.lineMap_apply]

private theorem thresholdLine_mem_determinedLines {k : ℕ} (hk : 2 ≤ k) :
    line[ℝ, thresholdP0, thresholdP1] ∈ determinedLines (thresholdConfig k) := by
  classical
  rw [determinedLines, Finset.mem_image]
  refine ⟨{thresholdP0, thresholdP1}, ?_, ?_⟩
  · rw [Finset.mem_powersetCard]
    constructor
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact thresholdP0_mem_thresholdConfig hk
      · exact thresholdP1_mem_thresholdConfig hk
    · simp [thresholdP0_ne_thresholdP1]
  · simp [lineOfPair]

private theorem thresholdConfig_pointsOnLine (k : ℕ) :
    pointsOnLine (thresholdConfig k) line[ℝ, thresholdP0, thresholdP1] =
      thresholdConfig k := by
  classical
  apply Finset.Subset.antisymm (pointsOnLine_subset _ _)
  intro x hx
  rw [pointsOnLine, Finset.mem_filter]
  exact ⟨hx, thresholdConfig_subset_line k (Finset.mem_coe.mpr hx)⟩

private theorem one_le_richLineCount_thresholdConfig {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ richLineCount (thresholdConfig k) k := by
  rw [richLineCount, Finset.one_le_card]
  refine ⟨line[ℝ, thresholdP0, thresholdP1], ?_⟩
  rw [richLines, Finset.mem_filter]
  exact ⟨thresholdLine_mem_determinedLines hk, by
    rw [thresholdConfig_pointsOnLine, thresholdConfig_card]⟩

/-- At the first nonzero threshold, one collinear `k`-tuple gives exactly one rich line. -/
theorem f_self_eq_one {k : ℕ} (hk : 2 ≤ k) : f k k = 1 := by
  apply Nat.le_antisymm
  · simpa [Nat.div_self (Nat.choose_pos hk)] using
      (f_le_choose_div (k := k) (n := k) hk)
  · let S : Set ℕ := {richLineCount A k | (A : Finset Point) (_ : A.card = k)
      (_ : NonCollinearFor (k + 1) (A : Set Point))}
    have hmem : richLineCount (thresholdConfig k) k ∈ S := by
      exact ⟨thresholdConfig k, thresholdConfig_card k,
        thresholdConfig_admissible k, rfl⟩
    have hbdd : BddAbove S := by
      refine ⟨k.choose 2, ?_⟩
      rintro _ ⟨A, hAcard, _, rfl⟩
      simpa [hAcard] using richLineCount_le_choose A k
    exact (one_le_richLineCount_thresholdConfig hk).trans
      (le_csSup hbdd hmem)

private def nextThresholdOff : Point := (0, 1)

private noncomputable def nextThresholdConfig (k : ℕ) : Finset Point :=
  insert nextThresholdOff (thresholdConfig k)

private theorem nextThresholdOff_not_mem_thresholdConfig (k : ℕ) :
    nextThresholdOff ∉ thresholdConfig k := by
  classical
  rw [thresholdConfig]
  intro h
  obtain ⟨i, _hi, hEq⟩ := Finset.mem_image.mp h
  have h := congrArg Prod.snd hEq
  norm_num [nextThresholdOff, thresholdP0, thresholdP1,
    AffineMap.lineMap_apply] at h

private theorem nextThresholdConfig_card (k : ℕ) :
    (nextThresholdConfig k).card = k + 1 := by
  classical
  rw [nextThresholdConfig, Finset.card_insert_of_notMem
    (nextThresholdOff_not_mem_thresholdConfig k), thresholdConfig_card]

private theorem nextThresholdOff_not_mem_thresholdLine :
    nextThresholdOff ∉ line[ℝ, thresholdP0, thresholdP1] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  rintro ⟨r, hr⟩
  have h := congrArg Prod.snd hr
  norm_num [nextThresholdOff, thresholdP0, thresholdP1,
    AffineMap.lineMap_apply] at h

private theorem nextThresholdConfig_not_collinear {k : ℕ} (hk : 2 ≤ k) :
    ¬ Collinear ℝ (nextThresholdConfig k : Set Point) := by
  intro hcol
  have hOff : nextThresholdOff ∈ nextThresholdConfig k := by
    simp [nextThresholdConfig]
  have hP0 : thresholdP0 ∈ nextThresholdConfig k := by
    exact Finset.mem_insert_of_mem (thresholdP0_mem_thresholdConfig hk)
  have hP1 : thresholdP1 ∈ nextThresholdConfig k := by
    exact Finset.mem_insert_of_mem (thresholdP1_mem_thresholdConfig hk)
  exact nextThresholdOff_not_mem_thresholdLine
    (hcol.mem_affineSpan_of_mem_of_ne hP0 hP1 hOff thresholdP0_ne_thresholdP1)

private theorem nextThresholdConfig_admissible {k : ℕ} (hk : 2 ≤ k) :
    NonCollinearFor (k + 1) (nextThresholdConfig k : Set Point) := by
  intro B hB hBfinite hBcard hBcol
  have hBAcard : B.ncard = (nextThresholdConfig k : Set Point).ncard := by
    rw [hBcard, Set.ncard_coe_finset, nextThresholdConfig_card]
  have hEq : B = (nextThresholdConfig k : Set Point) := by
    exact Set.eq_of_subset_of_ncard_le hB (by rw [← hBAcard])
      (nextThresholdConfig k).finite_toSet
  exact nextThresholdConfig_not_collinear hk (hEq ▸ hBcol)

private theorem thresholdLine_mem_nextThresholdDeterminedLines {k : ℕ} (hk : 2 ≤ k) :
    line[ℝ, thresholdP0, thresholdP1] ∈ determinedLines (nextThresholdConfig k) := by
  classical
  rw [determinedLines, Finset.mem_image]
  refine ⟨{thresholdP0, thresholdP1}, ?_, ?_⟩
  · rw [Finset.mem_powersetCard]
    constructor
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_insert_of_mem (thresholdP0_mem_thresholdConfig hk)
      · exact Finset.mem_insert_of_mem (thresholdP1_mem_thresholdConfig hk)
    · simp [thresholdP0_ne_thresholdP1]
  · simp [lineOfPair]

private theorem thresholdConfig_subset_nextThresholdPointsOnLine (k : ℕ) :
    thresholdConfig k ⊆
      pointsOnLine (nextThresholdConfig k) line[ℝ, thresholdP0, thresholdP1] := by
  classical
  intro x hx
  rw [pointsOnLine, Finset.mem_filter]
  exact ⟨by simp [nextThresholdConfig, hx],
    thresholdConfig_subset_line k (Finset.mem_coe.mpr hx)⟩

private theorem one_le_richLineCount_nextThresholdConfig {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ richLineCount (nextThresholdConfig k) k := by
  rw [richLineCount, Finset.one_le_card]
  refine ⟨line[ℝ, thresholdP0, thresholdP1], ?_⟩
  rw [richLines, Finset.mem_filter]
  refine ⟨thresholdLine_mem_nextThresholdDeterminedLines hk, ?_⟩
  calc
    k = (thresholdConfig k).card := (thresholdConfig_card k).symm
    _ ≤ _ := Finset.card_le_card (thresholdConfig_subset_nextThresholdPointsOnLine k)

private theorem choose_succ_div_choose_eq_one {k : ℕ} (hk : 4 ≤ k) :
    (k + 1).choose 2 / k.choose 2 = 1 := by
  have hchoose_gt : k < k.choose 2 := by
    induction k, hk using Nat.le_induction with
    | base => norm_num [Nat.choose]
    | succ k hk ih =>
        have hrec : (k + 1).choose 2 = k + k.choose 2 := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right]
        rw [hrec]
        omega
  apply Nat.div_eq_of_lt_le
  · simpa using Nat.choose_le_choose 2 (Nat.le_succ k)
  · have hrec : (k + 1).choose 2 = k + k.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    rw [hrec]
    omega

/-- For `k ≥ 4`, adjoining one point off a `k`-point line still leaves exactly one
`k`-rich line in the extremal configuration. -/
theorem f_succ_self_eq_one {k : ℕ} (hk : 4 ≤ k) : f k (k + 1) = 1 := by
  apply Nat.le_antisymm
  · simpa [choose_succ_div_choose_eq_one hk] using
      (f_le_choose_div (k := k) (n := k + 1) (by omega))
  · exact (one_le_richLineCount_nextThresholdConfig (by omega)).trans
      (richLineCount_le_f (nextThresholdConfig k) k (k + 1)
        (nextThresholdConfig_card k) (nextThresholdConfig_admissible (by omega)))

/-- Four points determine at most one line containing at least three of them. -/
private theorem richLineCount_three_le_one_of_card_eq_four
    (A : Finset Point) (hAcard : A.card = 4) : richLineCount A 3 ≤ 1 := by
  classical
  rw [richLineCount]
  by_contra hnot
  have htwo : 1 < (richLines A 3).card := Nat.lt_of_not_ge hnot
  obtain ⟨L₁, hL₁, L₂, hL₂, hne⟩ := Finset.one_lt_card.mp htwo
  let B := pointsOnLine A L₁
  let C := pointsOnLine A L₂
  have hBcard : 3 ≤ B.card := (Finset.mem_filter.mp hL₁).2
  have hCcard : 3 ≤ C.card := (Finset.mem_filter.mp hL₂).2
  have hUnion : (B ∪ C).card ≤ A.card := by
    apply Finset.card_le_card
    exact Finset.union_subset (pointsOnLine_subset A L₁) (pointsOnLine_subset A L₂)
  have hInter : 2 ≤ (B ∩ C).card := by
    have hInclExcl := Finset.card_union_add_card_inter B C
    omega
  obtain ⟨Q, hQ⟩ := Finset.powersetCard_nonempty.mpr hInter
  have hQB : Q ∈ B.powersetCard 2 :=
    Finset.powersetCard_mono Finset.inter_subset_left hQ
  have hQC : Q ∈ C.powersetCard 2 :=
    Finset.powersetCard_mono Finset.inter_subset_right hQ
  have hdisj := richLines_pair_powersets_pairwiseDisjoint A 3 hL₁ hL₂ hne
  exact (Finset.disjoint_left.mp hdisj hQB) hQC

private theorem f_three_four_eq_one : f 3 4 = 1 := by
  apply Nat.le_antisymm
  · apply (f_le_iff 3 4 1).2
    intro A hAcard _hA
    exact richLineCount_three_le_one_of_card_eq_four A hAcard
  · exact (one_le_richLineCount_nextThresholdConfig (k := 3) (by omega)).trans
      (richLineCount_le_f (nextThresholdConfig 3) 3 4
        (nextThresholdConfig_card 3) (nextThresholdConfig_admissible (by omega)))

/-- The strongest nondegenerate range: `f k (k+1) = 1` for every `k ≥ 3`.
(`k = 2` is exceptional: three noncollinear points determine three 2-rich lines.) -/
theorem f_succ_self_eq_one_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    f k (k + 1) = 1 := by
  by_cases h : k = 3
  · subst k
    exact f_three_four_eq_one
  · exact f_succ_self_eq_one (by omega)

private def secondThresholdOff : Point := (0, 2)
private def thresholdP2 : Point := (2, 0)
private def thresholdP3 : Point := (3, 0)

private noncomputable def secondThresholdConfig (k : ℕ) : Finset Point :=
  insert secondThresholdOff (nextThresholdConfig k)

private theorem secondThresholdOff_not_mem_thresholdConfig (k : ℕ) :
    secondThresholdOff ∉ thresholdConfig k := by
  classical
  rw [thresholdConfig]
  intro h
  obtain ⟨i, _hi, hEq⟩ := Finset.mem_image.mp h
  have h := congrArg Prod.snd hEq
  norm_num [secondThresholdOff, thresholdP0, thresholdP1,
    AffineMap.lineMap_apply] at h

private theorem secondThresholdOff_ne_nextThresholdOff :
    secondThresholdOff ≠ nextThresholdOff := by
  norm_num [secondThresholdOff, nextThresholdOff]

private theorem secondThresholdOff_not_mem_nextThresholdConfig (k : ℕ) :
    secondThresholdOff ∉ nextThresholdConfig k := by
  intro h
  rw [nextThresholdConfig, Finset.mem_insert] at h
  rcases h with h | h
  · exact secondThresholdOff_ne_nextThresholdOff h
  · exact secondThresholdOff_not_mem_thresholdConfig k h

private theorem secondThresholdConfig_card (k : ℕ) :
    (secondThresholdConfig k).card = k + 2 := by
  classical
  rw [secondThresholdConfig, Finset.card_insert_of_notMem
    (secondThresholdOff_not_mem_nextThresholdConfig k), nextThresholdConfig_card]

private theorem thresholdP2_mem_thresholdConfig {k : ℕ} (hk : 3 ≤ k) :
    thresholdP2 ∈ thresholdConfig k := by
  classical
  rw [thresholdConfig, Finset.mem_image]
  refine ⟨2, Finset.mem_range.mpr (by omega), ?_⟩
  norm_num [thresholdP2, thresholdP0, thresholdP1, AffineMap.lineMap_apply]

private theorem thresholdP3_mem_thresholdConfig {k : ℕ} (hk : 4 ≤ k) :
    thresholdP3 ∈ thresholdConfig k := by
  classical
  rw [thresholdConfig, Finset.mem_image]
  refine ⟨3, Finset.mem_range.mpr (by omega), ?_⟩
  norm_num [thresholdP3, thresholdP0, thresholdP1, AffineMap.lineMap_apply]

private def firstThresholdWitness : Set Point :=
  {thresholdP0, thresholdP1, nextThresholdOff}

private def secondThresholdWitness : Set Point :=
  {thresholdP2, thresholdP3, secondThresholdOff}

private theorem firstThresholdWitness_subset_secondThresholdConfig
    {k : ℕ} (hk : 4 ≤ k) :
    firstThresholdWitness ⊆ (secondThresholdConfig k : Set Point) := by
  intro x hx
  simp only [firstThresholdWitness, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rw [Finset.mem_coe]
  rcases hx with rfl | rfl | rfl
  · exact Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
      thresholdP0_mem_thresholdConfig (by omega)
  · exact Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
      thresholdP1_mem_thresholdConfig (by omega)
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

private theorem secondThresholdWitness_subset_secondThresholdConfig
    {k : ℕ} (hk : 4 ≤ k) :
    secondThresholdWitness ⊆ (secondThresholdConfig k : Set Point) := by
  intro x hx
  simp only [secondThresholdWitness, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rw [Finset.mem_coe]
  rcases hx with rfl | rfl | rfl
  · exact Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
      thresholdP2_mem_thresholdConfig (by omega)
  · exact Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
      thresholdP3_mem_thresholdConfig hk
  · exact Finset.mem_insert_self _ _

private theorem thresholdWitnesses_disjoint :
    Disjoint firstThresholdWitness secondThresholdWitness := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  simp only [firstThresholdWitness, secondThresholdWitness,
    Set.mem_insert_iff, Set.mem_singleton_iff] at hx₁ hx₂
  rcases hx₁ with rfl | rfl | rfl <;>
    rcases hx₂ with h | h | h <;>
    norm_num [thresholdP0, thresholdP1, thresholdP2, thresholdP3,
      nextThresholdOff, secondThresholdOff] at h

private theorem horizontal_triple_not_collinear
    {a b x y : ℝ} (hab : a ≠ b) (hy : y ≠ 0) :
    ¬ Collinear ℝ ({(a, 0), (b, 0), (x, y)} : Set Point) := by
  intro hcol
  have hmem : (x, y) ∈ line[ℝ, (a, 0), (b, 0)] :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) (by
      intro h
      exact hab (congrArg Prod.fst h))
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hmem
  obtain ⟨r, hr⟩ := hmem
  have hsnd := congrArg Prod.snd hr
  simp [AffineMap.lineMap_apply] at hsnd
  exact hy hsnd.symm

private theorem firstThresholdWitness_not_collinear :
    ¬ Collinear ℝ firstThresholdWitness := by
  simpa [firstThresholdWitness, thresholdP0, thresholdP1, nextThresholdOff] using
    (horizontal_triple_not_collinear (a := 0) (b := 1) (x := 0) (y := 1)
      (by norm_num) (by norm_num))

private theorem secondThresholdWitness_not_collinear :
    ¬ Collinear ℝ secondThresholdWitness := by
  simpa [secondThresholdWitness, thresholdP2, thresholdP3, secondThresholdOff] using
    (horizontal_triple_not_collinear (a := 2) (b := 3) (x := 0) (y := 2)
      (by norm_num) (by norm_num))

private theorem nonCollinearFor_of_two_disjoint_noncollinear_witnesses
    {A : Finset Point} {k : ℕ} {T₁ T₂ : Set Point}
    (hAcard : A.card = k + 2) (hT₁A : T₁ ⊆ (A : Set Point))
    (hT₂A : T₂ ⊆ (A : Set Point)) (hdisj : Disjoint T₁ T₂)
    (hT₁ : ¬ Collinear ℝ T₁) (hT₂ : ¬ Collinear ℝ T₂) :
    NonCollinearFor (k + 1) (A : Set Point) := by
  intro B hBA hBfinite hBcard hBcol
  by_cases hT₁B : T₁ ⊆ B
  · exact hT₁ (hBcol.subset hT₁B)
  by_cases hT₂B : T₂ ⊆ B
  · exact hT₂ (hBcol.subset hT₂B)
  obtain ⟨x, hxT₁, hxB⟩ := Set.not_subset.mp hT₁B
  obtain ⟨y, hyT₂, hyB⟩ := Set.not_subset.mp hT₂B
  have hxy : x ≠ y := by
    intro h
    subst y
    exact (Set.disjoint_left.mp hdisj hxT₁) hyT₂
  have hpair : ({x, y} : Set Point) ⊆ (A : Set Point) \ B := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨hT₁A hxT₁, hxB⟩
    · exact ⟨hT₂A hyT₂, hyB⟩
  have hdiffcard : ((A : Set Point) \ B).ncard = 1 := by
    rw [Set.ncard_sdiff' hBA A.finite_toSet, Set.ncard_coe_finset, hAcard, hBcard]
    omega
  have htwo : ({x, y} : Set Point).ncard ≤ ((A : Set Point) \ B).ncard :=
    Set.ncard_le_ncard hpair A.finite_toSet.sdiff
  rw [Set.ncard_pair hxy, hdiffcard] at htwo
  omega

private theorem secondThresholdConfig_admissible {k : ℕ} (hk : 4 ≤ k) :
    NonCollinearFor (k + 1) (secondThresholdConfig k : Set Point) := by
  exact nonCollinearFor_of_two_disjoint_noncollinear_witnesses
    (secondThresholdConfig_card k)
    (firstThresholdWitness_subset_secondThresholdConfig hk)
    (secondThresholdWitness_subset_secondThresholdConfig hk)
    thresholdWitnesses_disjoint firstThresholdWitness_not_collinear
    secondThresholdWitness_not_collinear

private theorem thresholdLine_mem_secondThresholdDeterminedLines
    {k : ℕ} (hk : 2 ≤ k) :
    line[ℝ, thresholdP0, thresholdP1] ∈ determinedLines (secondThresholdConfig k) := by
  classical
  rw [determinedLines, Finset.mem_image]
  refine ⟨{thresholdP0, thresholdP1}, ?_, ?_⟩
  · rw [Finset.mem_powersetCard]
    constructor
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
          thresholdP0_mem_thresholdConfig hk
      · exact Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
          thresholdP1_mem_thresholdConfig hk
    · simp [thresholdP0_ne_thresholdP1]
  · simp [lineOfPair]

private theorem thresholdConfig_subset_secondThresholdPointsOnLine (k : ℕ) :
    thresholdConfig k ⊆
      pointsOnLine (secondThresholdConfig k) line[ℝ, thresholdP0, thresholdP1] := by
  classical
  intro x hx
  rw [pointsOnLine, Finset.mem_filter]
  exact ⟨by simp [secondThresholdConfig, nextThresholdConfig, hx],
    thresholdConfig_subset_line k (Finset.mem_coe.mpr hx)⟩

private theorem one_le_richLineCount_secondThresholdConfig {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ richLineCount (secondThresholdConfig k) k := by
  rw [richLineCount, Finset.one_le_card]
  refine ⟨line[ℝ, thresholdP0, thresholdP1], ?_⟩
  rw [richLines, Finset.mem_filter]
  refine ⟨thresholdLine_mem_secondThresholdDeterminedLines hk, ?_⟩
  calc
    k = (thresholdConfig k).card := (thresholdConfig_card k).symm
    _ ≤ _ := Finset.card_le_card (thresholdConfig_subset_secondThresholdPointsOnLine k)

private theorem choose_add_two_div_choose_eq_one {k : ℕ} (hk : 6 ≤ k) :
    (k + 2).choose 2 / k.choose 2 = 1 := by
  have hchoose_gt : 2 * k + 1 < k.choose 2 := by
    induction k, hk using Nat.le_induction with
    | base => norm_num [Nat.choose]
    | succ k hk ih =>
        have hrec : (k + 1).choose 2 = k + k.choose 2 := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right]
        rw [hrec]
        omega
  have hrec : (k + 2).choose 2 = k.choose 2 + (2 * k + 1) := by
    calc
      (k + 2).choose 2 = (k + 1) + (k + 1).choose 2 := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
      _ = (k + 1) + (k + k.choose 2) := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
      _ = k.choose 2 + (2 * k + 1) := by omega
  apply Nat.div_eq_of_lt_le
  · simpa using Nat.choose_le_choose 2 (by omega : k ≤ k + 2)
  · rw [hrec]
    omega

/-- For `k ≥ 6`, two points may be adjoined off a `k`-point line while the pair bound
still forces the extremal number of `k`-rich lines to equal one. -/
theorem f_add_two_eq_one {k : ℕ} (hk : 6 ≤ k) : f k (k + 2) = 1 := by
  apply Nat.le_antisymm
  · simpa [choose_add_two_div_choose_eq_one hk] using
      (f_le_choose_div (k := k) (n := k + 2) (by omega))
  · exact (one_le_richLineCount_secondThresholdConfig (by omega)).trans
      (richLineCount_le_f (secondThresholdConfig k) k (k + 2)
        (secondThresholdConfig_card k) (secondThresholdConfig_admissible (by omega)))

/-- If `k ≥ 4`, two distinct `k`-rich lines would share at least two of the
`k+2` ambient points, which is impossible for distinct affine lines. -/
private theorem richLineCount_le_one_of_card_eq_add_two
    (A : Finset Point) {k : ℕ} (hk : 4 ≤ k) (hAcard : A.card = k + 2) :
    richLineCount A k ≤ 1 := by
  classical
  rw [richLineCount]
  by_contra hnot
  have htwo : 1 < (richLines A k).card := Nat.lt_of_not_ge hnot
  obtain ⟨L₁, hL₁, L₂, hL₂, hne⟩ := Finset.one_lt_card.mp htwo
  let B := pointsOnLine A L₁
  let C := pointsOnLine A L₂
  have hBcard : k ≤ B.card := (Finset.mem_filter.mp hL₁).2
  have hCcard : k ≤ C.card := (Finset.mem_filter.mp hL₂).2
  have hUnion : (B ∪ C).card ≤ A.card := by
    apply Finset.card_le_card
    exact Finset.union_subset (pointsOnLine_subset A L₁) (pointsOnLine_subset A L₂)
  have hInter : 2 ≤ (B ∩ C).card := by
    have hInclExcl := Finset.card_union_add_card_inter B C
    omega
  obtain ⟨Q, hQ⟩ := Finset.powersetCard_nonempty.mpr hInter
  have hQB : Q ∈ B.powersetCard 2 :=
    Finset.powersetCard_mono Finset.inter_subset_left hQ
  have hQC : Q ∈ C.powersetCard 2 :=
    Finset.powersetCard_mono Finset.inter_subset_right hQ
  have hdisj := richLines_pair_powersets_pairwiseDisjoint A k hL₁ hL₂ hne
  exact (Finset.disjoint_left.mp hdisj hQB) hQC

/-- Strongest range for this exact value: `f k (k+2) = 1` for every `k ≥ 4`.
For `k = 3`, two 3-rich lines with one common point fit in five points. -/
theorem f_add_two_eq_one_of_four_le {k : ℕ} (hk : 4 ≤ k) :
    f k (k + 2) = 1 := by
  apply Nat.le_antisymm
  · apply (f_le_iff k (k + 2) 1).2
    intro A hAcard _hA
    exact richLineCount_le_one_of_card_eq_add_two A hk hAcard
  · exact (one_le_richLineCount_secondThresholdConfig (by omega)).trans
      (richLineCount_le_f (secondThresholdConfig k) k (k + 2)
        (secondThresholdConfig_card k) (secondThresholdConfig_admissible hk))

/-- The `i`th additional point, strictly above the horizontal threshold line. -/
private def verticalExtraPoint (i : ℕ) : Point :=
  (0, ((i + 1 : ℕ) : ℝ))

/-- The first `r` positive integral points on the vertical axis. -/
private noncomputable def verticalExtraConfig (r : ℕ) : Finset Point := by
  classical
  exact (Finset.range r).image verticalExtraPoint

private theorem verticalExtraPoint_injective : Function.Injective verticalExtraPoint := by
  intro i j h
  have hsnd := congrArg Prod.snd h
  simp only [verticalExtraPoint, Nat.cast_inj] at hsnd
  omega

private theorem verticalExtraConfig_card (r : ℕ) :
    (verticalExtraConfig r).card = r := by
  classical
  rw [verticalExtraConfig,
    Finset.card_image_of_injective _ verticalExtraPoint_injective,
    Finset.card_range]

private theorem verticalExtraPoint_snd_ne_zero (i : ℕ) :
    (verticalExtraPoint i).2 ≠ 0 := by
  simp only [verticalExtraPoint, Nat.cast_add, Nat.cast_one]
  positivity

private theorem verticalExtraConfig_snd_ne_zero {r : ℕ} {p : Point}
    (hp : p ∈ verticalExtraConfig r) : p.2 ≠ 0 := by
  classical
  rw [verticalExtraConfig, Finset.mem_image] at hp
  obtain ⟨i, _hi, rfl⟩ := hp
  exact verticalExtraPoint_snd_ne_zero i

private theorem thresholdConfig_snd_eq_zero {k : ℕ} {p : Point}
    (hp : p ∈ thresholdConfig k) : p.2 = 0 := by
  classical
  rw [thresholdConfig, Finset.mem_image] at hp
  obtain ⟨i, _hi, rfl⟩ := hp
  simp [thresholdP0, thresholdP1, AffineMap.lineMap_apply]

private theorem thresholdConfig_disjoint_verticalExtraConfig (k r : ℕ) :
    Disjoint (thresholdConfig k) (verticalExtraConfig r) := by
  classical
  rw [Finset.disjoint_left]
  intro p hpH hpV
  exact verticalExtraConfig_snd_ne_zero hpV (thresholdConfig_snd_eq_zero hpH)

/-- A `k`-point horizontal line together with `r` points strictly above it. -/
private noncomputable def thresholdPlusConfig (k r : ℕ) : Finset Point :=
  thresholdConfig k ∪ verticalExtraConfig r

private theorem thresholdPlusConfig_card (k r : ℕ) :
    (thresholdPlusConfig k r).card = k + r := by
  classical
  rw [thresholdPlusConfig,
    Finset.card_union_of_disjoint (thresholdConfig_disjoint_verticalExtraConfig k r),
    thresholdConfig_card, verticalExtraConfig_card]

/-- No `k+1` points of the horizontal-plus-vertical construction are collinear when
there are at most `k-2` additional points. -/
private theorem thresholdPlusConfig_admissible {k r : ℕ}
    (hr : r + 2 ≤ k) :
    NonCollinearFor (k + 1) (thresholdPlusConfig k r : Set Point) := by
  classical
  intro B hBA hBfinite hBcard hBcol
  let BF : Finset Point := hBfinite.toFinset
  let H : Finset Point := thresholdConfig k
  let V : Finset Point := verticalExtraConfig r
  let HB : Finset Point := BF ∩ H
  let VB : Finset Point := BF ∩ V
  have hBFcard : BF.card = k + 1 := by
    rw [← hBcard, Set.ncard_eq_toFinset_card B hBfinite]
  have hBFsub : BF ⊆ thresholdPlusConfig k r := by
    intro p hp
    have hpB : p ∈ B := hBfinite.mem_toFinset.mp hp
    exact Finset.mem_coe.mp (hBA hpB)
  have hdecomp : BF = HB ∪ VB := by
    apply Finset.Subset.antisymm
    · intro p hp
      have hpA := hBFsub hp
      rw [thresholdPlusConfig, Finset.mem_union] at hpA
      rcases hpA with hpH | hpV
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hp, hpH⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hp, hpV⟩)
    · exact Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have hpartsDisjoint : Disjoint HB VB := by
    exact (thresholdConfig_disjoint_verticalExtraConfig k r).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hpartsCard : BF.card = HB.card + VB.card := by
    rw [hdecomp, Finset.card_union_of_disjoint hpartsDisjoint]
  have hHBcard : HB.card ≤ k := by
    calc
      HB.card ≤ H.card := Finset.card_le_card Finset.inter_subset_right
      _ = k := thresholdConfig_card k
  have hVBcard : VB.card ≤ r := by
    calc
      VB.card ≤ V.card := Finset.card_le_card Finset.inter_subset_right
      _ = r := verticalExtraConfig_card r
  have hHBtwo : 1 < HB.card := by omega
  have hVBpos : 0 < VB.card := by omega
  obtain ⟨x, hxHB, y, hyHB, hxy⟩ := Finset.one_lt_card.mp hHBtwo
  obtain ⟨z, hzVB⟩ := Finset.card_pos.mp hVBpos
  have hxB : x ∈ B := hBfinite.mem_toFinset.mp (Finset.mem_inter.mp hxHB).1
  have hyB : y ∈ B := hBfinite.mem_toFinset.mp (Finset.mem_inter.mp hyHB).1
  have hzB : z ∈ B := hBfinite.mem_toFinset.mp (Finset.mem_inter.mp hzVB).1
  have hxH : x ∈ thresholdConfig k := (Finset.mem_inter.mp hxHB).2
  have hyH : y ∈ thresholdConfig k := (Finset.mem_inter.mp hyHB).2
  have hzV : z ∈ verticalExtraConfig r := (Finset.mem_inter.mp hzVB).2
  have hzline : z ∈ line[ℝ, x, y] :=
    hBcol.mem_affineSpan_of_mem_of_ne hxB hyB hzB hxy
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hzline
  obtain ⟨t, ht⟩ := hzline
  have hsnd := congrArg Prod.snd ht
  have hxzero := thresholdConfig_snd_eq_zero hxH
  have hyzero := thresholdConfig_snd_eq_zero hyH
  have hznonzero := verticalExtraConfig_snd_ne_zero hzV
  simp [AffineMap.lineMap_apply, hxzero, hyzero] at hsnd
  exact hznonzero hsnd.symm

private theorem thresholdLine_mem_thresholdPlusDeterminedLines
    {k r : ℕ} (hk : 2 ≤ k) :
    line[ℝ, thresholdP0, thresholdP1] ∈ determinedLines (thresholdPlusConfig k r) := by
  classical
  rw [determinedLines, Finset.mem_image]
  refine ⟨{thresholdP0, thresholdP1}, ?_, ?_⟩
  · rw [Finset.mem_powersetCard]
    constructor
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_union_left _ (thresholdP0_mem_thresholdConfig hk)
      · exact Finset.mem_union_left _ (thresholdP1_mem_thresholdConfig hk)
    · simp [thresholdP0_ne_thresholdP1]
  · simp [lineOfPair]

private theorem thresholdConfig_subset_thresholdPlusPointsOnLine (k r : ℕ) :
    thresholdConfig k ⊆
      pointsOnLine (thresholdPlusConfig k r) line[ℝ, thresholdP0, thresholdP1] := by
  classical
  intro x hx
  rw [pointsOnLine, Finset.mem_filter]
  exact ⟨Finset.mem_union_left _ hx,
    thresholdConfig_subset_line k (Finset.mem_coe.mpr hx)⟩

private theorem one_le_richLineCount_thresholdPlusConfig
    {k r : ℕ} (hk : 2 ≤ k) :
    1 ≤ richLineCount (thresholdPlusConfig k r) k := by
  rw [richLineCount, Finset.one_le_card]
  refine ⟨line[ℝ, thresholdP0, thresholdP1], ?_⟩
  rw [richLines, Finset.mem_filter]
  refine ⟨thresholdLine_mem_thresholdPlusDeterminedLines hk, ?_⟩
  calc
    k = (thresholdConfig k).card := (thresholdConfig_card k).symm
    _ ≤ _ := Finset.card_le_card (thresholdConfig_subset_thresholdPlusPointsOnLine k r)

/-- If `r+2 ≤ k`, two distinct `k`-rich lines cannot fit among `k+r` points. -/
private theorem richLineCount_le_one_of_card_eq_add
    (A : Finset Point) {k r : ℕ} (hr : r + 2 ≤ k) (hAcard : A.card = k + r) :
    richLineCount A k ≤ 1 := by
  classical
  rw [richLineCount]
  by_contra hnot
  have htwo : 1 < (richLines A k).card := Nat.lt_of_not_ge hnot
  obtain ⟨L₁, hL₁, L₂, hL₂, hne⟩ := Finset.one_lt_card.mp htwo
  let B := pointsOnLine A L₁
  let C := pointsOnLine A L₂
  have hBcard : k ≤ B.card := (Finset.mem_filter.mp hL₁).2
  have hCcard : k ≤ C.card := (Finset.mem_filter.mp hL₂).2
  have hUnion : (B ∪ C).card ≤ A.card := by
    apply Finset.card_le_card
    exact Finset.union_subset (pointsOnLine_subset A L₁) (pointsOnLine_subset A L₂)
  have hInter : 2 ≤ (B ∩ C).card := by
    have hInclExcl := Finset.card_union_add_card_inter B C
    omega
  obtain ⟨Q, hQ⟩ := Finset.powersetCard_nonempty.mpr hInter
  have hQB : Q ∈ B.powersetCard 2 :=
    Finset.powersetCard_mono Finset.inter_subset_left hQ
  have hQC : Q ∈ C.powersetCard 2 :=
    Finset.powersetCard_mono Finset.inter_subset_right hQ
  have hdisj := richLines_pair_powersets_pairwiseDisjoint A k hL₁ hL₂ hne
  exact (Finset.disjoint_left.mp hdisj hQB) hQC

/-- General exact-value interval: a `k`-point line is the unique possible `k`-rich line
among `k+r` points whenever `r ≤ k-2`. -/
theorem f_add_eq_one {k r : ℕ} (hk : 2 ≤ k) (hr : r + 2 ≤ k) :
    f k (k + r) = 1 := by
  apply Nat.le_antisymm
  · apply (f_le_iff k (k + r) 1).2
    intro A hAcard _hA
    exact richLineCount_le_one_of_card_eq_add A hr hAcard
  · exact (one_le_richLineCount_thresholdPlusConfig (k := k) (r := r) hk).trans
      (richLineCount_le_f (thresholdPlusConfig k r) k (k + r)
        (thresholdPlusConfig_card k r) (thresholdPlusConfig_admissible hr))

/-- Interval form of `f_add_eq_one`: throughout the full range from `k` through
`2 * k - 2`, the extremal value is exactly one. -/
theorem f_eq_one_of_le_of_le_two_mul_sub_two {k n : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hn : n ≤ 2 * k - 2) : f k n = 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkn
  apply f_add_eq_one hk
  omega

end Erdos588
