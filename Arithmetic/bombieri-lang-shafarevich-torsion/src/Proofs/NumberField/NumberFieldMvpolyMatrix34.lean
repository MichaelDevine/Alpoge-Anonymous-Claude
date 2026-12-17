module
public import Proofs.NumberField.NumberFieldMvpolyMatrixEq2
public import Proofs.Measure.MeasureMvpolyPolyNeZero
public import Proofs.Measure.MeasureIntegralRingHom
public import Proofs.General.SubalgebraCoeff
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation10
public import Proofs.NumberField.NumberFieldPlaceIdealEq
public import Proofs.NumberField.NumberFieldKaehlerLinearMap
public import Proofs.Kaehler.KaehlerAlgHomSubalgebraEq
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationEq3
public import Proofs.Measure.MeasurableMeasureMvpolyEqZero
public import Proofs.NumberField.NumberFieldRingHomComplexEq3
public import Proofs.NumberField.NumberFieldRingHomAlgHomEq2
public import Proofs.Matrix.MatrixComplexDerivLe10
public import Proofs.Measure.MeasureIntegrableIntegralLe3
public import Proofs.MvPolynomial.MvpolyPolyMatrixIff3
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule34

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField IsDedekindDomain MvPolynomial

theorem aux_lem_3962 : matrixRingHomComplexDef_3 :=
  aux_lem_19985 aux_lem_19506

theorem aux_lem_17499 : matrixRingHomComplexDef_11 :=
  aux_lem_3337

theorem aux_lem_32419 : matrixRingHomComplexDef_4 :=
  aux_lem_27991

theorem mvpoly_alg_hom_exists_of_matrix_lem {g : ℕ} (M : ℕ) (L : Type) [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : AuxNs1421 τ) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
      mvpolyMatrixRingHomDef_8 L i τ M F ρ :=
  mvpoly_alg_hom_exists_of_matrix_lem_2 aux_lem_3962 M L i τ hτ

theorem aux_lem_25239 : intermediateFieldNumberFieldAlgHomDef_7 :=
  aux_lem_7386 aux_lem_10215

namespace AuxNs1953

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

theorem aux_eq_lem_11310 (hs : numberFieldIdealLogDef_3) (m : AuxNs1953 L K g) (c : L) (hc : c ≠ 0)
    (hfin : (Function.support m.intermediateFieldNumberFieldIdealDef).Finite)
    (aux_sym_1515 : ∀ w, m.intermediateFieldNumberFieldIdealDef w ≠ ⊤ ∧ m.intermediateFieldNumberFieldIdealDef w ≠ ⊥) (hreg : m.AuxNs315) :
    (m.smul c hc).ringHomComplexLogDef = m.ringHomComplexLogDef :=
  aux_eq_lem_12590 aux_lem_32044 aux_lem_14620
    aux_lem_13774 aux_lem_11800 hs m c hc hfin aux_sym_1515 hreg

theorem aux_eq_lem_7490 (hc : ringHomComplexDef_9) (m m' : AuxNs1953 L K g)
    (h_step_44515 : m.auxDef_5676 m') : m.ringHomComplexLogDef = m'.ringHomComplexLogDef :=
  aux_eq_lem_15476 aux_lem_25492 aux_lem_8815
    (aux_lem_18462 aux_lem_6035) hc m m' h_step_44515

end AuxNs1953

theorem number_field_mvpoly_lt_lem_2 (hR : numberFieldMvpolyMatrixDef_57) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
        ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
        ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
          mvpolyMatrixRingHomDef_8 L i τ M F ρ ∧ ∃ m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g, m.AuxNs315 :=
  number_field_mvpoly_lt_lem aux_lem_3962 hR g

end aux_sym_5167.aux_sym_6953
