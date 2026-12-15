module

public import Submission.E101.OfficialDefs
public import Erdos588

@[expose] public section

/-!
# Transport between the Euclidean and product planes

A single coordinate equivalence preserves admissibility, the complete
collection of determined lines, and the intersection cardinality of each.
Thus the two suprema are over exactly the same natural-number values.
-/

open Affine EuclideanGeometry Filter Asymptotics
open scoped Classical

noncomputable section
namespace Erdos588
namespace Transport

private def e : ℝ² ≃ᵃ[ℝ] Point :=
  ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans (LinearEquiv.finTwoArrow ℝ ℝ)).toAffineEquiv

private theorem collinear_image {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (g : V ≃ᵃ[ℝ] W) {B : Set V} (h : Collinear ℝ B) : Collinear ℝ (g '' B) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h ⊢
  obtain ⟨p,v,H⟩ := h
  refine ⟨g p,g.linear v,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨c,hc⟩ := H x hx
  exact ⟨c, by rw [hc, g.map_vadd, map_smul]⟩

private theorem admissible {S : Set ℝ²} {A : Finset Point}
    (ha : (A : Set Point) = e '' S) (r : ℕ) :
    EuclideanGeometry.NonCollinearFor r S ↔ Erdos588.NonCollinearFor r (A : Set Point) := by
  constructor
  · intro cap B sub fin size col
    apply cap (e.symm '' B) _ (fin.image _) ((Set.ncard_image_of_injective _ e.symm.injective).trans size)
      (collinear_image _ col)
    rw [ha] at sub
    rintro _ ⟨b,hb,rfl⟩
    obtain ⟨p,hp,rfl⟩ := sub hb
    rwa [e.symm_apply_apply]
  · intro cap B sub fin size col
    apply cap (e '' B) _ (fin.image _) ((Set.ncard_image_of_injective _ e.injective).trans size)
      (collinear_image _ col)
    rw [ha]
    exact Set.image_mono sub

private def move : AffineSubspace ℝ ℝ² → AffineSubspace ℝ Point :=
  AffineSubspace.map (e : ℝ² →ᵃ[ℝ] Point)

private theorem move_injective : Function.Injective move := by
  have left : Function.LeftInverse (AffineSubspace.comap (e : ℝ² →ᵃ[ℝ] Point)) move :=
    AffineSubspace.comap_map_eq_of_injective (f := (e : ℝ² →ᵃ[ℝ] Point)) e.injective
  exact left.injective

private theorem move_pair (p q : ℝ²) :
    move (affineSpan ℝ ({p,q} : Set ℝ²)) = affineSpan ℝ ({e p,e q} : Set Point) := by
  simp only [move, AffineSubspace.map_span, AffineEquiv.coe_coe, Set.image_pair]

private theorem hits {S : Set ℝ²} {A : Finset Point} (ha : (A : Set Point) = e '' S)
    (L : AffineSubspace ℝ ℝ²) :
    (pointsOnLine A (move L)).card = ((L : Set ℝ²) ∩ S).ncard := by
  have h : (pointsOnLine A (move L) : Set Point) = e '' ((L : Set ℝ²) ∩ S) := by
    rw [Set.image_inter e.injective, ← ha]
    have hl : (move L : Set Point) = e '' (L : Set ℝ²) := by
      simp only [move, AffineSubspace.coe_map, AffineEquiv.coe_coe]
    rw [← hl]
    ext x
    simp [pointsOnLine, and_comm]
  rw [← Set.ncard_coe_finset, h, Set.ncard_image_of_injective _ e.injective]

private theorem lines {S : Set ℝ²} {A : Finset Point} (ha : (A : Set Point) = e '' S)
    (k : ℕ) : move '' linesWithPointsFor k S = (exactLines A k : Set (AffineSubspace ℝ Point)) := by
  ext L
  constructor
  · rintro ⟨M,⟨⟨p,hp,q,hq,hpq,rfl⟩,h⟩,rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_, (hits ha _).trans h⟩
    rw [move_pair]
    have hp' : e p ∈ A := by
      change e p ∈ (A : Set Point)
      rw [ha]
      exact ⟨p,hp,rfl⟩
    have hq' : e q ∈ A := by
      change e q ∈ (A : Set Point)
      rw [ha]
      exact ⟨q,hq,rfl⟩
    have pair : ({e p,e q} : Finset Point) ∈ A.powersetCard 2 := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.insert_subset hp' (Finset.singleton_subset_iff.mpr hq'),
        Finset.card_pair (e.injective.ne hpq)⟩
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      affineSpan_mem_determinedLines_of_mem_powersetCard pair
  · intro h
    obtain ⟨hL,hk⟩ := Finset.mem_filter.mp (show L ∈ exactLines A k from h)
    rw [determinedLines] at hL
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨sub,size⟩ := Finset.mem_powersetCard.mp hB
    obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp size
    have ha' : a ∈ (A : Set Point) := sub (Finset.mem_insert_self _ _)
    have hb' : b ∈ (A : Set Point) := sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [ha] at ha' hb'
    obtain ⟨p,hp,rfl⟩ := ha'
    obtain ⟨q,hq,rfl⟩ := hb'
    let M := affineSpan ℝ ({p,q} : Set ℝ²)
    have he : move M = affineSpan ℝ (({e p,e q} : Finset Point) : Set Point) := by
      rw [Finset.coe_insert, Finset.coe_singleton]
      exact move_pair _ _
    refine ⟨M,⟨⟨p,hp,q,hq,fun h => ne (congrArg e h),rfl⟩,?_⟩,he⟩
    rw [← hits ha, he]
    exact hk

private theorem count {S : Set ℝ²} {A : Finset Point} (ha : (A : Set Point) = e '' S)
    (k : ℕ) : (linesWithPointsFor k S).ncard = exactLineCount A k := by
  rw [← Set.ncard_image_of_injective _ move_injective, lines ha, Set.ncard_coe_finset]
  rfl

private theorem size {S : Set ℝ²} {A : Finset Point} (ha : (A : Set Point) = e '' S) :
    A.card = S.ncard := by
  rw [← Set.ncard_coe_finset,ha,Set.ncard_image_of_injective _ e.injective]

theorem maximum_eq (k n : ℕ) : numLinesWithPointsMax k n = fExact k n := by
  unfold numLinesWithPointsMax fExact
  congr 1
  ext m
  constructor
  · rintro ⟨S,hn,fin,cap,rfl⟩
    let A := (fin.image e).toFinset
    have ha : (A : Set Point) = e '' S := (fin.image e).coe_toFinset
    exact ⟨A,(size ha).trans hn,(admissible ha _).mp cap,(count ha k).symm⟩
  · rintro ⟨A,hn,cap,rfl⟩
    let S := e.symm '' (A : Set Point)
    have ha : (A : Set Point) = e '' S := by
      dsimp only [S]
      rw [Set.image_image]
      simp
    exact ⟨S,(size ha).symm.trans hn,A.finite_toSet.image _,(admissible ha _).mpr cap,count ha k⟩

end Transport

theorem numLinesWithPointsMax_eq_f (k n : ℕ) : numLinesWithPointsMax k n = f k n :=
  (Transport.maximum_eq k n).trans (f_eq_fExact k n).symm

theorem official_of_product (proved : productStatement) :
    ∀ k : ℕ, 4 ≤ k →
      (fun n : ℕ ↦ (numLinesWithPointsMax k n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  simpa only [numLinesWithPointsMax_eq_f] using
    (show ∀ k ≥ 4, (fun n ↦ (f k n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ 2) from proved)

end Erdos588
