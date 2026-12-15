module

public import Submission.E101.Cap
public import Submission.E101.Geometry.Basic
public import Submission.E101.Geometry.DenseAt

@[expose] public section

/-!
# From a dense E588 configuration to a four-mark wire diagram

Use a shear so that the first coordinates are distinct. Each original
point gives one wire and each rich line gives one site. We mark four
witnesses per site while retaining the ambient bound at every crossing.
-/

noncomputable section
namespace E101
open Affine Erdos588 Finset
open scoped Classical

namespace From588

private def speed (c : ℝ) (x : Point) : ℝ := x.1 + c * x.2

private theorem shear (A : Finset Point) :
    ∃ c : ℝ, Set.InjOn (speed c) (A : Set Point) := by
  let bad := (A ×ˢ A).image fun p => (p.2.1 - p.1.1) / (p.1.2 - p.2.2)
  obtain ⟨c,hc⟩ := bad.exists_notMem
  refine ⟨c, ?_⟩
  intro x hx y hy h
  unfold speed at h
  by_cases e : x.2 = y.2
  · rw [e] at h
    exact Prod.ext (add_right_cancel h) e
  exfalso
  apply hc
  refine mem_image.mpr ⟨(x,y), mem_product.mpr ⟨hx,hy⟩, ?_⟩
  apply (div_eq_iff (sub_ne_zero.mpr e)).mpr
  linear_combination -h

/-- The inverse image of the line with equation `v*t+h=y` in the sheared plane. -/
private def dualLine (c : ℝ) (z : Point) : AffineSubspace ℝ Point :=
  line[ℝ, ((-c * z.2, z.2) : Point), ((1 - c * (z.2 - z.1), z.2 - z.1) : Point)]

private theorem mem_dualLine (c : ℝ) (z x : Point) :
    x ∈ dualLine c z ↔ speed c x * z.1 + x.2 = z.2 := by
  rw [dualLine, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨s,rfl⟩
    simp only [speed, AffineMap.lineMap_apply_module, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · intro h
    refine ⟨speed c x, ?_⟩
    unfold speed at h ⊢
    apply Prod.ext <;>
      simp only [AffineMap.lineMap_apply_module, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · linear_combination c * h
    · linear_combination -h

private theorem site {A : Finset Point} {c : ℝ} (hc : Set.InjOn (speed c) (A : Set Point))
    {L : AffineSubspace ℝ Point} (hL : L ∈ determinedLines A) :
    ∃ z : Point, L = dualLine c z := by
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hL
  obtain ⟨sub,size⟩ := mem_powersetCard.mp hB
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp size
  have ha : a ∈ (A : Set Point) := sub (by simp)
  have hb : b ∈ (A : Set Point) := sub (by simp)
  have hd : speed c a - speed c b ≠ 0 :=
    sub_ne_zero.mpr (fun e => ne (hc ha hb e))
  let t := (b.2 - a.2) / (speed c a - speed c b)
  let z : Point := (t, speed c a * t + a.2)
  have h₁ : a ∈ dualLine c z := (mem_dualLine c z a).mpr rfl
  have h₂ : b ∈ dualLine c z := by
    rw [mem_dualLine]
    change speed c b * t + b.2 = speed c a * t + a.2
    have ht : t * (speed c a - speed c b) = b.2 - a.2 := div_mul_cancel₀ _ hd
    linear_combination -ht
  refine ⟨z, ?_⟩
  change affineSpan ℝ (({a,b} : Finset Point) : Set Point) = dualLine c z
  rw [coe_insert, coe_singleton]
  unfold dualLine at h₁ h₂ ⊢
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne h₁ h₂ ne

private theorem line_bound {A : Finset Point} {k : ℕ}
    (hA : NonCollinearFor (k+1) (A : Set Point)) (c : ℝ) (z : Point) :
    (pointsOnLine A (dualLine c z)).card ≤ k := by
  let B := pointsOnLine A (dualLine c z)
  by_contra! h
  have many : k + 1 ≤ B.card := h
  apply (hA.mono many) (B : Set Point)
  · exact fun _ hx => pointsOnLine_subset A _ hx
  · exact B.finite_toSet
  · simp
  · have col : Collinear ℝ (dualLine c z : Set Point) := by
      unfold dualLine
      exact collinear_coe_affineSpan_pair _ _
    exact col.subset (fun _ hx => (mem_filter.mp hx).2)

private theorem marks {A : Finset Point} {L : AffineSubspace ℝ Point}
    (hL : 4 ≤ (pointsOnLine A L).card) :
    ∃ f : Fin 4 ↪ Fin A.card, ∀ j, (A.equivFin.symm (f j)).val ∈ L := by
  obtain ⟨B,sub,size⟩ := exists_subset_card_eq hL
  let e : Fin 4 ≃ B := (Finset.equivFinOfCardEq size).symm
  let f : Fin 4 ↪ A :=
    ⟨fun j => ⟨(e j).val, pointsOnLine_subset A L (sub (e j).property)⟩,
      fun _ _ h => e.injective (Subtype.ext (congrArg (fun z : A => z.val) h))⟩
  refine ⟨f.trans A.equivFin.toEmbedding, ?_⟩
  intro j
  change (A.equivFin.symm (A.equivFin (f j))).val ∈ L
  rw [Equiv.symm_apply_apply]
  exact (mem_filter.mp (sub (e j).property)).2

theorem diagram (A : Finset Point) (hA : NonCollinearFor (ambientCap+1) (A : Set Point)) :
    Nonempty (FourDiagram (Fin A.card) (Fin (richLineCount A ambientCap))) := by
  obtain ⟨c,hc⟩ := shear A
  let w := A.equivFin.symm
  let rows := (richLines A ambientCap).equivFin.symm
  have rich (i : Fin (richLineCount A ambientCap)) :
      (rows i).val ∈ determinedLines A ∧ ambientCap ≤ (pointsOnLine A (rows i).val).card :=
    mem_filter.mp (rows i).property
  choose pos hpos using fun i => site hc (rich i).1
  choose slot hslot using fun i => marks (ambientCap_four.trans (rich i).2)
  refine ⟨{
    vel := fun i => speed c (w i).val
    off := fun i => (w i).val.2
    pos := pos
    slot := slot
    pos_inj := ?_
    vel_inj := ?_
    on_wire := ?_
    cap := ?_
  }⟩
  · intro i j h
    apply rows.injective
    apply Subtype.ext
    rw [hpos i, hpos j, h]
  · intro i j h
    exact w.injective (Subtype.ext (hc (w i).property (w j).property h))
  · intro i j
    have hit := hslot i j
    rw [hpos i] at hit
    exact (mem_dualLine c (pos i) _).mp hit
  · intro t y
    apply le_trans _ (line_bound hA c (t,y))
    apply card_le_card_of_injOn (fun i => (w i).val) _
      (Subtype.val_injective.comp w.injective).injOn
    intro i hi
    exact mem_filter.mpr ⟨(w i).property, (mem_dualLine c (t,y) _).mpr (mem_filter.mp hi).2⟩

end From588

/-- The density loss is zero. Only four witnesses are named on each rich line. -/
theorem denseFailure_of_cap (h : denseAtCap ambientCap) : DenseFailure := by
  obtain ⟨_,q,hq,many⟩ := h
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  refine ⟨(q:ℝ)⁻¹, inv_pos.mpr hq', ?_⟩
  intro N
  obtain ⟨A,size,cap,high⟩ := many N
  refine ⟨A.card,size,richLineCount A ambientCap,?_,From588.diagram A cap⟩
  rw [← div_eq_inv_mul, div_le_iff₀ hq', mul_comm _ (q:ℝ)]
  exact_mod_cast high.le

end E101
