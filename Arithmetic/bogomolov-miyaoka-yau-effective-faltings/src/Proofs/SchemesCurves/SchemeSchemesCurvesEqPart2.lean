import Proofs.SchemesCurves.SchemeMatrixLinearEqPart2

noncomputable section

namespace Arithmetic2.Parshin.Scheme

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry IsLocalRing
open scoped Classical TensorProduct

open Polynomial in
theorem schemes_curves_eq_lem_244 : SchemesCurvesStruct36 → ArtinGaloisCoreNs → SchemesCurvesStruct162 → SchemesCurvesStruct176 → IsFinPlaceSumIffPred → IsFinPlaceIdealValIffPred2 := by
  intro h_step_hyp_19992 h_le_hyp_12454 h_step_hyp_32752 h_card_hyp_78 hCA F K _ _ _ _ _ _ C j h_step_hyp_54716 n P X l ν hg h_step_hyp_56674 hx h_step_hyp_56876
  obtain ⟨t, ht⟩ := (h_step_hyp_56674 X.x).1 hx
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
  obtain ⟨d, hdt, h_le_hyp_12744, -⟩ := h_step_hyp_32752 F C t matrix_linear_mem_lem_1702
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
  have := (h_le_hyp_12454 F O h_ne_hyp_202).1
  obtain ⟨n', B, θ, ch, hA⟩ := h_card_hyp_78 F C O ν d h_ne_hyp_202 hd h_step_hyp_56876
  have h_mem_hyp_2840 := (h_step_hyp_19992.IsCombinatoricsGraphIffPred16 F C).1
  exact hCA F C.field h_mem_hyp_2840 K X d h_step_hyp_54716.2 ⟨t, ht⟩ hXD n P l O n' B θ ch ν h_ne_hyp_202 hd hg h_iff_hyp_14 h_step_hyp_56674 hA

end Arithmetic2.Parshin.Scheme
