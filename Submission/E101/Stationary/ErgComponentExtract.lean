module

public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.Average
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
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Dynamics.Ergodic.Extreme
public import Submission.E101.Stationary.ErgComponentLaw

@[expose] public section

/-!
# Component selection with local counts

Properties and local counts are transferred simultaneously along countable
lists. A separate first-moment selection avoids all the exceptional labels
while retaining at least the original integral of **one** score. We do not
assert that several arbitrary expectations retain their individual values.
-/

namespace E101.Stationary.PairInvariant

open MeasureTheory ProbabilityTheory Filter Set
open scoped MeasureTheory ProbabilityTheory ENNReal

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {t y : X → X} (hμ : PairInvariant t y μ)
  {E : Type*} [NormedAddCommGroup E]

/-- An integrable local count is integrable on almost every component. -/
theorem ae_component_integrable {f : X → E} (hf : Integrable f μ) :
    ∀ᵐ c ∂hμ.componentMix, Integrable f (hμ.componentKernel c) := by
  apply Measure.ae_integrable_of_integrable_comp
  rwa [hμ.componentKernel_barycenter]

/-- Extended nonnegative counts can be used without a cast or truncation. -/
theorem ae_component_lintegral_lt_top {ι : Type*} [Countable ι] {f : ι → X → ℝ≥0∞}
    (hm : ∀ i, Measurable (f i)) (hf : ∀ i, ∫⁻ x, f i x ∂μ < ∞) :
    ∀ᵐ c ∂hμ.componentMix, ∀ i, ∫⁻ x, f i x ∂hμ.componentKernel c < ∞ := by
  apply ae_all_iff.2
  intro i
  apply ae_lt_top (hm i).lintegral_kernel
  rw [← Measure.lintegral_bind hμ.componentKernel.aemeasurable (hm i).aemeasurable,
    hμ.componentKernel_barycenter]
  exact (hf i).ne

/-- A single conull label event, including ergodicity, a countable list of
sample properties, and a countable list of integrability tests. -/
theorem ae_component_data {ι κ : Type*} [Countable ι] [Countable κ]
    {P : ι → X → Prop} (hP : ∀ i, ∀ᵐ x ∂μ, P i x) {count : κ → X → E}
    (hcount : ∀ j, Integrable (count j) μ) :
    ∀ᵐ c ∂hμ.componentMix, PairErgodic t y (hμ.componentKernel c) ∧
      (∀ i, ∀ᵐ x ∂hμ.componentKernel c, P i x) ∧ (∀ j, Integrable (count j) (hμ.componentKernel c)) :=
  hμ.ae_component_ergodic.and ((ae_all_iff.2 fun i => hμ.ae_component_of_ae (hP i)).and
    (ae_all_iff.2 fun j => hμ.ae_component_integrable (hcount j)))

/-- The scalar means are integrable in the label and have the original mean. -/
theorem integral_component_mean {f : X → ℝ} (hf : Integrable f μ) :
    Integrable (fun c => ∫ x, f x ∂hμ.componentKernel c) hμ.componentMix ∧
      ∫ c, ∫ x, f x ∂hμ.componentKernel c ∂hμ.componentMix = ∫ x, f x ∂μ := by
  have H : Integrable f ((hμ.componentKernel ∘ₖ Kernel.const Unit hμ.componentMix) ()) := by
    rwa [← Measure.comp_eq_comp_const_apply, hμ.componentKernel_barycenter]
  refine ⟨H.integral_comp, (Kernel.integral_comp H).symm.trans ?_⟩
  rw [← Measure.comp_eq_comp_const_apply, hμ.componentKernel_barycenter]

/-- Select at least the original score, avoiding *any* conull exception list.
This version can combine data about samples, kernels, or a factor marginal. -/
theorem exists_component_ge_of_ae {f : X → ℝ} (hf : Integrable f μ)
    {Q : ComponentLabel → Prop} (hQ : ∀ᵐ c ∂hμ.componentMix, Q c) :
    ∃ c, Q c ∧ Integrable f (hμ.componentKernel c) ∧
      (∫ x, f x ∂μ) ≤ ∫ x, f x ∂hμ.componentKernel c := by
  classical
  obtain ⟨hi, hmean⟩ := hμ.integral_component_mean hf
  have h := hQ.and (hμ.ae_component_integrable hf)
  obtain ⟨c, hc, hle⟩ := exists_notMem_null_integral_le hi (ae_iff.mp h)
  exact ⟨c, (not_not.mp hc).1, (not_not.mp hc).2, hmean ▸ hle⟩

end E101.Stationary.PairInvariant
