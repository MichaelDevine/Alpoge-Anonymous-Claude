import Mathlib
import Proofs.ArtinGalois.E7PrimeCoprimeLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Polynomial NumberField

def artinGaloisDef_252 (P : ℚ[X]) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (P.rootSet ℂ)

instance h_step_hyp_17636 (P : ℚ[X]) : IsSplittingField ℚ (artinGaloisDef_252 P) P :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

instance h_step_hyp_56724 (P : ℚ[X]) : FiniteDimensional ℚ (artinGaloisDef_252 P) :=
  IsSplittingField.finiteDimensional _ P

instance h_step_hyp_18386 (P : ℚ[X]) : Normal ℚ (artinGaloisDef_252 P) := Normal.of_isSplittingField P

instance h_step_hyp_1604 (P : ℚ[X]) : IsGalois ℚ (artinGaloisDef_252 P) :=
  isGalois_iff.2 ⟨inferInstance, inferInstance⟩

instance h_step_hyp_32314 (P : ℚ[X]) : NumberField (artinGaloisDef_252 P) := {}

theorem artin_galois_le_lem_1738 (L : E.AlgClosureLoc10) [FiniteDimensional ℚ L] :
    ∃ P : ℚ[X], L ≤ artinGaloisDef_252 P := by
  let b := Module.finBasis ℚ L
  have hint : ∀ i, IsIntegral ℚ ((b i : L) : ℂ) := fun i =>
    ((Algebra.IsIntegral.isIntegral (R := ℚ) (b i)).map (IsScalarTower.toAlgHom ℚ L ℂ))
  let P : ℚ[X] := ∏ i, minpoly ℚ ((b i : L) : ℂ)
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => minpoly.ne_zero (hint i)
  refine ⟨P, ?_⟩
  have hb : ∀ i, ((b i : L) : ℂ) ∈ artinGaloisDef_252 P := by
    intro i
    refine IntermediateField.subset_adjoin ℚ _ (Polynomial.mem_rootSet.2 ⟨hP0, ?_⟩)
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (minpoly.aeval ℚ _)
  intro a ha
  have h1 := congrArg (fun y : L => (y : ℂ)) (b.sum_repr ⟨a, ha⟩)
  simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at h1
  rw [← h1]
  exact IntermediateField.sum_mem _ fun i _ => IntermediateField.smul_mem _ (hb i)

theorem artin_galois_eq_lem_4740 : IsArtinGaloisEqPred1998 := by
  intro h_le_hyp_9776 h_step_hyp_42366 L σ r hfd hr
  obtain ⟨c, hc⟩ := h_le_hyp_9776
  obtain ⟨P, hle⟩ := artin_galois_le_lem_1738 L
  set L' := artinGaloisDef_252 P
  let σ' : L' ≃ₐ[ℚ] L' :=
    (AlgEquiv.ofRingEquiv (f := σ) (fun q => map_ratCast σ q)).restrictNormal L'
  have hσ' : ∀ a : L', ((σ' a : L') : ℂ) = σ a := fun a =>
    AlgEquiv.restrictNormal_commutes (AlgEquiv.ofRingEquiv (f := σ) (fun q => map_ratCast σ q)) L' a
  set rr := r * (discr L').natAbs
  have h_eq_hyp_2206 : 0 < rr := Nat.mul_pos hr (Int.natAbs_pos.2 (discr_ne_zero L'))
  obtain ⟨p, Q, hp, hpr, hQ, hnorm, h_coeff_sum_eq_hyp_2, -⟩ := hc ℚ L' σ' rr h_eq_hyp_2206
  have hdisc : ¬ (p : ℤ) ∣ discr L' := by
    intro h
    apply hpr
    have h2 := Int.natAbs_dvd_natAbs.2 h
    rw [Int.natAbs_natCast] at h2
    exact Dvd.dvd.mul_left h2 r
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_21166, -⟩ := h_step_hyp_42366 ℚ L' (algebraMap L' ℂ) σ' p Q hp hdisc hQ hnorm h_coeff_sum_eq_hyp_2
  refine ⟨p, v, core_arithmetic_eq_lem_15176, fun h => hpr (Dvd.dvd.mul_right h _), fun a ha => ?_⟩
  have h1 := h_step_hyp_21166 ⟨a, hle ha⟩
  rw [IntermediateField.algebraMap_apply] at h1
  rw [h1, IntermediateField.algebraMap_apply, hσ']

end PureShimura.E7
