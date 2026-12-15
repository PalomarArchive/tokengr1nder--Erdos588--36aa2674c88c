module

public import Submission.E101.Weld.TileResidue
public import Mathlib.Tactic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Dynamics.Ergodic.Extreme
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section

/-! # Extract a literal nonsingular submatrix from an over-cap sublist -/
namespace E101.Weld
open Finset Submodule Matrix Module
open scoped Classical
noncomputable section
variable {K I : Type*} [Field K] {m e : ℕ} {L : Finset I} {x : I → Fin m → K}

/-- Indices (wire slots), not a deduplicated empirical ray distribution. -/
theorem spanning_basis {U : Finset I} (hspan : span K (x '' (U : Set I)) = ⊤) :
    ∃ b : Fin m → I, (∀ j, b j ∈ U) ∧ LinearIndependent K (x ∘ b) := by
  obtain ⟨f,mem,_,ind⟩ := exists_fun_fin_finrank_span_eq K (x '' (U : Set I))
  have sz : finrank K (span K (x '' (U : Set I))) = m := by rw [hspan,finrank_top,finrank_fin_fun]
  let g := Fin.cast sz.symm
  choose b hb eqn using fun j => mem (g j)
  refine ⟨b,hb,?_⟩
  have eqf : x ∘ b = f ∘ g := funext eqn
  rw [eqf]; exact ind.comp g (Fin.cast_injective _)

theorem basis_of_over_cap (cap : Residue.HyperplaneCap K L x e) {U : Finset I} (sub : U ⊆ L) (big : e < U.card) :
    ∃ b : Fin m → I, (∀ j, b j ∈ U) ∧ LinearIndependent K (x ∘ b) := by
  apply spanning_basis
  by_contra ne
  have bound := cap.proper_slice _ ne
  exact big.not_ge ((card_le_card (t := L.filter fun i => x i ∈ span K (x '' (U : Set I)))
    (fun i hi => mem_filter.mpr ⟨sub hi,subset_span ⟨i,hi,rfl⟩⟩)).trans bound)

end
end E101.Weld
