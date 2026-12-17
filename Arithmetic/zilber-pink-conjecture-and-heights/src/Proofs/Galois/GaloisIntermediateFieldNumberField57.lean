import Mathlib
import Proofs.Galois.GaloisNumberFieldMatrix41

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.E7
open Polynomial NumberField

def intermediateFieldPolyComplexDef_2 (P : ℚ[X]) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (P.rootSet ℂ)

instance h_step_15551 (P : ℚ[X]) : IsSplittingField ℚ (intermediateFieldPolyComplexDef_2 P) P :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

instance h_step_50222 (P : ℚ[X]) : FiniteDimensional ℚ (intermediateFieldPolyComplexDef_2 P) :=
  IsSplittingField.finiteDimensional _ P

instance h_step_16248 (P : ℚ[X]) : Normal ℚ (intermediateFieldPolyComplexDef_2 P) := Normal.of_isSplittingField P

instance h_step_1381 (P : ℚ[X]) : IsGalois ℚ (intermediateFieldPolyComplexDef_2 P) :=
  isGalois_iff.2 ⟨inferInstance, inferInstance⟩

instance h_step_28486 (P : ℚ[X]) : NumberField (intermediateFieldPolyComplexDef_2 P) := {}

theorem poly_le_lem_91 (L : E.AuxStruct297) [FiniteDimensional ℚ L] :
    ∃ P : ℚ[X], L ≤ intermediateFieldPolyComplexDef_2 P := by
  let b := Module.finBasis ℚ L
  have hint : ∀ i, IsIntegral ℚ ((b i : L) : ℂ) := fun i =>
    ((Algebra.IsIntegral.isIntegral (R := ℚ) (b i)).map (IsScalarTower.toAlgHom ℚ L ℂ))
  let P : ℚ[X] := ∏ i, minpoly ℚ ((b i : L) : ℂ)
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => minpoly.ne_zero (hint i)
  refine ⟨P, ?_⟩
  have hb : ∀ i, ((b i : L) : ℂ) ∈ intermediateFieldPolyComplexDef_2 P := by
    intro i
    refine IntermediateField.subset_adjoin ℚ _ (Polynomial.mem_rootSet.2 ⟨hP0, ?_⟩)
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (minpoly.aeval ℚ _)
  intro a ha
  have h1 := congrArg (fun y : L => (y : ℂ)) (b.sum_repr ⟨a, ha⟩)
  simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at h1
  rw [← h1]
  exact IntermediateField.sum_mem _ fun i _ => IntermediateField.smul_mem _ (hb i)

theorem aux_lem_15421 : auxDef_12552 := by
  intro h_step_34840 h_step_37381 L σ r hfd hr
  obtain ⟨c, hc⟩ := h_step_34840
  obtain ⟨P, hle⟩ := poly_le_lem_91 L
  set L' := intermediateFieldPolyComplexDef_2 P
  let σ' : L' ≃ₐ[ℚ] L' :=
    (AlgEquiv.ofRingEquiv (f := σ) (fun q => map_ratCast σ q)).restrictNormal L'
  have hσ' : ∀ a : L', ((σ' a : L') : ℂ) = σ a := fun a =>
    AlgEquiv.restrictNormal_commutes (AlgEquiv.ofRingEquiv (f := σ) (fun q => map_ratCast σ q)) L' a
  set rr := r * (discr L').natAbs
  have h_step_12771 : 0 < rr := Nat.mul_pos hr (Int.natAbs_pos.2 (discr_ne_zero L'))
  obtain ⟨p, Q, hp, hpr, hQ, hnorm, h_step_34589, -⟩ := hc ℚ L' σ' rr h_step_12771
  have hdisc : ¬ (p : ℤ) ∣ discr L' := by
    intro h
    apply hpr
    have h2 := Int.natAbs_dvd_natAbs.2 h
    rw [Int.natAbs_natCast] at h2
    exact Dvd.dvd.mul_left h2 r
  obtain ⟨v, aux_sym_6589, h_step_18722, -⟩ := h_step_37381 ℚ L' (algebraMap L' ℂ) σ' p Q hp hdisc hQ hnorm h_step_34589
  refine ⟨p, v, aux_sym_6589, fun h => hpr (Dvd.dvd.mul_right h _), fun a ha => ?_⟩
  have h1 := h_step_18722 ⟨a, hle ha⟩
  rw [IntermediateField.algebraMap_apply] at h1
  rw [h1, IntermediateField.algebraMap_apply, hσ']

end aux_sym_6671.E7
