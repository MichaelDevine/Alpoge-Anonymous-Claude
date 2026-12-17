import Proofs.Scheme.SchemeIntermediateFieldNumberField31

noncomputable section

namespace aux_sym_5167.AuxNs6225.Scheme

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs2369 KaehlerDifferential AlgebraicGeometry IsLocalRing
open scoped Classical TensorProduct

open Polynomial in
theorem aux_lem_2219 : AuxStruct70 → AuxNs137 → numberFieldDerivationAlgHomDef → numberFieldDerivationDef_3 → placeAlgHomFinsetDef_2 → placeFinsetSumDef := by
  intro h_step_17689 h_step_44711 h_step_28865 h_step_24630 hCA F K _ _ _ _ _ _ C j h_step_48455 n P X l ν hg h_step_50180 hx h_step_50344
  obtain ⟨t, ht⟩ := (h_step_50180 X.x).1 hx
  let _ : Algebra C.field K := j.toAlgebra
  let _ : Algebra F K := ((algebraMap aux_sym_7787 K).comp (algebraMap F aux_sym_7787)).toAlgebra
  have _ : IsScalarTower F C.field K := IsScalarTower.of_algebraMap_eq fun a => (h_step_48455.1 a).symm
  have _ : IsScalarTower F aux_sym_7787 K := IsScalarTower.of_algebraMap_eq fun a => rfl
  have hj : ∀ a, algebraMap C.field K a = j a := fun a => rfl
  let δ : Derivation F C.field K := (X.D.restrictScalars F).compAlgebraMap C.field
  have hδ : ∀ a, δ a = X.D (j a) := fun a => rfl
  have h_step_29547 : δ t = 1 := by rw [hδ, ht, X.hD]
  have aux_sym_6778 : Transcendental F t := by
    intro halg
    have hint : IsIntegral F t := halg.isIntegral
    have hsep : (minpoly F t).Separable := (minpoly.irreducible hint).separable
    have h0 := congrArg δ (minpoly.aeval F t)
    rw [Derivation.map_aeval, map_zero, h_step_29547] at h0
    have h1 : aeval t (derivative (minpoly F t)) = 0 := by
      have h2 : j (aeval t (derivative (minpoly F t))) = 0 := by
        rw [← hj, ← mul_one (algebraMap C.field K _), ← Algebra.smul_def]; exact h0
      exact (map_eq_zero_iff j j.injective).1 h2
    exact hsep.aeval_derivative_ne_zero (minpoly.aeval F t) h1
  obtain ⟨d, hdt, h_step_45764, -⟩ := h_step_28865 F C t aux_sym_6778
  have hXD : ∀ a, X.D (algebraMap C.field K a) = algebraMap C.field K (d a) := by
    intro a
    have h := congrArg δ.liftKaehlerDifferential (h_step_45764 a)
    rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D, h_step_29547, Algebra.smul_def, mul_one] at h
    rw [hj, ← hδ]; exact h
  set O := (l.maximalIdeal.valuation F).valuationSubring with hO
  have h_step_3446 : ∀ a, a ∈ O ↔ l a ≤ 1 := by
    intro a
    rw [hO, Valuation.mem_valuationSubring_iff, ← FinitePlace.norm_embedding_eq,
      FinitePlace.norm_embedding, NumberField.HeightOneSpectrum.adicAbv_def,
      NNReal.coe_le_one, WithZeroMulInt.toNNReal_le_one_iff 
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]
  have h_step_23611 : O ≠ ⊤ := by
    intro hT
    obtain ⟨π, hπ⟩ := (l.maximalIdeal).valuation_exists_uniformizer F
    have hmem : π⁻¹ ∈ O := hT ▸ ValuationSubring.mem_top _
    rw [hO, Valuation.mem_valuationSubring_iff, map_inv₀, hπ] at hmem
    exact absurd hmem (by simp)
  have hd : d ≠ 0 := by
    intro h0; rw [h0, Derivation.zero_apply] at hdt; exact zero_ne_one hdt
  have := (h_step_44711 F O h_step_23611).1
  obtain ⟨n', B, θ, ch, hA⟩ := h_step_24630 F C O ν d h_step_23611 hd h_step_50344
  have h_step_36822 := (h_step_17689.aux_sym_4681 F C).1
  exact hCA F C.field h_step_36822 K X d h_step_48455.2 ⟨t, ht⟩ hXD n P l O n' B θ ch ν h_step_23611 hd hg h_step_3446 h_step_50180 hA

end aux_sym_5167.AuxNs6225.Scheme
