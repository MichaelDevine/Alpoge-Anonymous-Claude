import Proofs.SchemesCurves.AbelianHeightsNs112SchemesCurves646
import Proofs.SchemesCurves.AbelianHeightsNs112CardSubset2
import Proofs.SchemesCurves.SchemeSchemesCurvesEqPart6
import Proofs.SchemesCurves.SchemeCoreArithmeticNs2976

noncomputable section

namespace Arithmetic2.Parshin.AbelianHeightsNs112

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry IsLocalRing
open Scheme
open scoped Classical TensorProduct

open Polynomial in
theorem schemes_curves_eq_lem_2760 (k : SchemesCurvesStruct36) (c : LinearRecurrenceNs64) (hS : ConvexMeasureNs34.IsArtinGaloisIffPred110) : IsFinPlaceIdealLogNeZeroPred := by
  intro F K _ _ _ _ _ _ C j h_step_hyp_54716 X l μ q v hg ⟨t, ht⟩ core_arithmetic_eq_lem_15176 q0 witt_subspace_eq_lem_336 hq hM
  let _ : Algebra C.field K := j.toAlgebra
  let _ : Algebra F K := ((algebraMap ArtinGaloisStruct462 K).comp (algebraMap F ArtinGaloisStruct462)).toAlgebra
  have _ : IsScalarTower F C.field K := IsScalarTower.of_algebraMap_eq fun a => (h_step_hyp_54716.1 a).symm
  have _ : IsScalarTower F ArtinGaloisStruct462 K := IsScalarTower.of_algebraMap_eq fun a => rfl
  have hj : ∀ a, algebraMap C.field K a = j a := fun a => rfl
  let δ : Derivation F C.field K := (X.D.restrictScalars F).compAlgebraMap C.field
  have hδ : ∀ a, δ a = X.D (j a) := fun a => rfl
  have h_le_hyp_8222 : δ t = 1 := by rw [hδ, ht, X.hD]
  have matrix_linear_mem_lem_1702 : Transcendental F t := by
    intro halg
    have hint : IsIntegral F t := halg.isIntegral
    have hsep : (minpoly F t).Separable := (minpoly.irreducible hint).separable
    have h0 := congrArg δ (minpoly.aeval F t)
    rw [Derivation.map_aeval, map_zero, h_le_hyp_8222] at h0
    have h1 : aeval t (derivative (minpoly F t)) = 0 := by
      have h2 : j (aeval t (derivative (minpoly F t))) = 0 := by
        rw [← hj, ← mul_one (algebraMap C.field K _), ← Algebra.smul_def]; exact h0
      exact (map_eq_zero_iff j j.injective).1 h2
    exact hsep.aeval_derivative_ne_zero (minpoly.aeval F t) h1
  obtain ⟨d, hdt, h_le_hyp_12744, -⟩ := SchemesCurvesNs404 k F C t matrix_linear_mem_lem_1702
  have hXD : ∀ a, X.D (algebraMap C.field K a) = algebraMap C.field K (d a) := by
    intro a
    have h := congrArg δ.liftKaehlerDifferential (h_le_hyp_12744 a)
    rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D, h_le_hyp_8222, Algebra.smul_def, mul_one] at h
    rw [hj, ← hδ]; exact h
  set O := (l.maximalIdeal.valuation F).valuationSubring with hO
  have h_iff_hyp_14 : ∀ a, a ∈ O ↔ l a ≤ 1 := by
    intro a
    rw [hO, Valuation.mem_valuationSubring_iff, ← FinitePlace.norm_embedding_eq,
      FinitePlace.norm_embedding, NumberField.HeightOneSpectrum.adicAbv_def,
      NNReal.coe_le_one, WithZeroMulInt.toNNReal_le_one_iff 
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]
  have h_ne_hyp_202 : O ≠ ⊤ := by
    intro hT
    obtain ⟨π, hπ⟩ := (l.maximalIdeal).valuation_exists_uniformizer F
    have hmem : π⁻¹ ∈ O := hT ▸ ValuationSubring.mem_top _
    rw [hO, Valuation.mem_valuationSubring_iff, map_inv₀, hπ] at hmem
    exact absurd hmem (by simp)
  have hd : d ≠ 0 := by
    intro h0; rw [h0, Derivation.zero_apply] at hdt; exact zero_ne_one hdt
  have := (SchemesCurvesNs104 F O h_ne_hyp_202).1
  obtain ⟨n, B, θ, hA, hN⟩ :=
    artin_galois_iff_of_mvpoly_poly_lem_72 k (schemes_curves_eq_lem_3322 k SchemesCurvesNs104 (schemes_curves_eq_lem_3270 k) (schemes_curves_eq_lem_2636 k) SchemesCurvesNs626 (SchemesCurvesNs482 k)) hS h_ne_hyp_202 hd hM
  exact fin_place_iff_lem_4 SchemesCurvesNs104 (SchemesCurvesNs272 k SchemesCurvesNs104) (core_arithmetic_eq_lem_304 k c).val_fld_4454
    (matrix_linear_eq_lem_3980 SchemesCurvesNs104 SchemesCurvesNs784 (galois_eq_lem_8 k) SchemesCurvesNs652) F C.field (k.IsCombinatoricsGraphIffPred16 F C).1 K X d h_step_hyp_54716.2 ⟨t, ht⟩ hXD l O n B θ μ q v
    h_ne_hyp_202 hd hg h_iff_hyp_14 core_arithmetic_eq_lem_15176 q0 witt_subspace_eq_lem_336 hq hA hN

end Arithmetic2.Parshin.AbelianHeightsNs112
