import Proofs.Scheme.SchemeIntermediateFieldNumberField16
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldIff2
import Proofs.Scheme.SchemeIntermediateFieldNumberField24
import Proofs.Scheme.SchemeDefs

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs1402

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs2369 KaehlerDifferential AlgebraicGeometry IsLocalRing
open Scheme
open scoped Classical TensorProduct

open Polynomial in
theorem aux_lem_22821 (k : AuxStruct70) (c : AuxNs2638) (hS : AuxNs112.auxDef_12058) : placeLogDef := by
  intro F K _ _ _ _ _ _ C j h_step_48455 X l μ q v hg ⟨t, ht⟩ aux_sym_6589 q0 aux_sym_1323 hq hM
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
  obtain ⟨d, hdt, h_step_45764, -⟩ := AuxNs2892 k F C t aux_sym_6778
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
  have := (AuxNs875 F O h_step_23611).1
  obtain ⟨n, B, θ, hA, hN⟩ :=
    aux_sym_10633 k (aux_lem_27475 k AuxNs875 (aux_lem_26851 k) (aux_lem_21556 k) AuxNs4468 (AuxNs3365 k)) hS h_step_23611 hd hM
  exact place_log_iff_lem AuxNs875 (AuxNs1908 k AuxNs875) (aux_decl_453 k c).aux_sym_7349
    (aux_lem_9448 AuxNs875 AuxNs5548 (aux_lem_24122 k) aux_sym_7351) F C.field (k.aux_sym_4681 F C).1 K X d h_step_48455.2 ⟨t, ht⟩ hXD l O n B θ μ q v
    h_step_23611 hd hg h_step_3446 aux_sym_6589 q0 aux_sym_1323 hq hA hN

end aux_sym_5167.AuxNs6225.AuxNs1402
