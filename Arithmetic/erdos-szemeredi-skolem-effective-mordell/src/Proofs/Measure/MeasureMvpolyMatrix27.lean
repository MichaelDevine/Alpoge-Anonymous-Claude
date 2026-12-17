module
public import Proofs.NumberField.NumberFieldKaehlerMvpoly2
import Proofs.Measure.MeasureIntermediateFieldMvpoly2
import Proofs.Matrix.MatrixComplexContinuousLe2
import Proofs.Measure.MeasureMvpolyRingHom3
import Proofs.Measure.MeasurableMeasureComplexEqZero

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MeasureTheory Filter MeasureIntermediateFieldNs3

private theorem aux_lem_27876 {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L]
    {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F} (hτ : AuxNs1421 τ)
    (hρ : mvpolyMatrixRingHomDef_8 L i τ M F ρ) : AuxNs1802 i τ ρ where
  cone := hρ
  differentiable c := differentiableOn_univ.mp (aux_lem_15788 g M τ hτ c).differentiableOn
  fld_2177 Q hQ :=
    aux_lem_11528 aux_lem_15788 aux_lem_19742 g M τ hτ L i Q hQ

section

variable {g M : ℕ} {hM : 0 < M} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L]
  {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F}

private theorem eventually_lem_16 (hS : AuxNs1802 i τ ρ) (c : aux_sym_10374 g M) :
    ∀ᶠ z in measureComplexFilterDef g, matrixRingHomComplexDef_15 i τ (auxDef_13540 hM ρ c) z =
      aux_sym_3667 M τ z c / aux_sym_3667 M τ z (aux_sym_5276 hM) := by
  by_cases h0 : ρ (X (aux_sym_5276 hM)) = 0
  · have h_step_42554 : ρ (1 : MvPolynomial (aux_sym_10374 g M) L) ≠ 0 := by simp
    have hr : ((auxDef_13540 hM ρ c : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) = ρ            0 / ρ 1 := by
      change ρ (X c) / ρ (X (aux_sym_5276 hM)) = _
      rw [h0, div_zero, map_zero, zero_div]
    filter_upwards [eventually_ne_zero_of_mvpoly_lem hS h_step_42554 hr] with z hz
    have hθ : aux_sym_3667 M τ z (aux_sym_5276 hM) = 0 := by
      simpa [auxDef_7016, mvpolyMatrixRingHomDef_3] using eq_zero_of_mvpoly_complex_lem_7 hS.cone               h0 z
    change mvpolyMatrixRingHomDef_9 i τ ρ _ z = _
    rw [hz.2, hθ]
    simp [auxDef_7016, mvpolyMatrixRingHomDef_3]
  · have hr : ((auxDef_13540 hM ρ c : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) =
        ρ (X c) / ρ (X (aux_sym_5276 hM)) := rfl
    filter_upwards [eventually_ne_zero_of_mvpoly_lem hS h0 hr] with z hz
    change mvpolyMatrixRingHomDef_9 i τ ρ _ z = _
    rw [hz.2]
    simp [auxDef_7016, mvpolyMatrixRingHomDef_3]

private theorem eventually_aeval_eq_of_mvpoly_lem_5 (hS : AuxNs1802 i τ ρ) {ι : Type}
    (k : ι → intermediateFieldMvpolyAlgHomDef_5 hM ρ) (P : MvPolynomial ι L) :
    ∀ᶠ z in measureComplexFilterDef g,
      matrixRingHomComplexDef_15 i τ (aeval k P) z = eval₂ i (fun j => matrixRingHomComplexDef_15 i τ (k j) z) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [alg_hom_eventually_eq_lem_4 (hM := hM) hS a] with z hz
    rw [aeval_C, hz, eval₂_C]
  | add p q hp hq =>
    filter_upwards [hp, hq, eventually_eq_lem_6 hS (aeval k p) (aeval k q)] with z h1 h2 h3
    rw [map_add, h3, h1, h2, eval₂_add]
  | mul_X p j hp =>
    filter_upwards [hp, eventually_eq_lem_32 hS (aeval k p) (k j)] with z h1 h2
    rw [map_mul, aeval_X, h2, h1, eval₂_mul, eval₂_X]

end

public theorem aux_lem_16289 : numberFieldMvpolyMatrixDef_15 := by
  intro g M hM L _ _ i τ F _ _ ρ hτ hρ
  have hS := aux_lem_27876 hτ hρ
  exact ⟨fun c => of_complex_eventually_lem_4 (eventually_lem_16 hS c),
    fun ι _ P k => of_complex_eventually_lem_4 (eventually_aeval_eq_of_mvpoly_lem_5 hS k P)⟩

end aux_sym_5167.aux_sym_6953
