import Proofs.NumberField.NumberFieldMvpolyMatrix50
import Proofs.Measure.MeasureIntermediateFieldMvpolyIff
import Proofs.Integration.IntegralIntermediateFieldNumberFieldDefs
import Proofs.Measure.MeasureNumberFieldMvpoly3

namespace aux_sym_5167.aux_sym_6953

open AuxNs4304 Module NumberField

theorem aux_lem_30858 : auxDef_2219 := by
  intro g M hM hd
  have hL : aux_sym_5756 g ∣ M := (dvd_mul_right _ _).trans hd
  have h₄ : 4 ∣ M :=
    (Dvd.dvd.mul_right (pow_dvd_pow 2 (show 2 ≤ g + 4 by omega)) _).trans hL
  obtain ⟨δ, hδ⟩ := aux_exists_lem_577 hM (Nat.le_of_dvd hM hL) h₄
  refine ⟨aux_lem_29294 hM.ne' hd,
    fun τ h L _ _ i y hy hζ _ F _ _ ρ hρ s τ' σ ε h' hε ker k ⟨c, hc⟩ => ?_⟩
  exact aux_lem_1235 hM h hρ (aux_lem_29294 hM.ne' hd τ h L i y hy hζ).1
    (of_ring_hom_complex_lem_54 hM (even_iff_two_dvd.2 (.trans (by decide) h₄))
      (hδ τ h L i y hy F ρ hρ) h' hε ker hc)

theorem aux_lt_lem_1204 (g : ℕ) : 0 < aux_sym_408 g := by
  unfold aux_sym_408 aux_sym_5756 auxDef_8533
  positivity

theorem of_number_field_matrix_lem_5 {g M : ℕ} (hM : 0 < M) (hd : aux_sym_408 g ∣ M)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (y : aux_sym_10374 g M → L) (hy : ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y)
    (hζ : ∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) : mvpolyMatrixIdealDef_3 L i τ M :=
  ((aux_lem_30858 g M hM hd).1 τ hτ L i y hy hζ).1

theorem aux_lem_1341 {g M : ℕ} (hM : 0 < M) (hd : aux_sym_408 g ∣ M) :
    numberFieldMvpolyMatrixDef_8 g M hM :=
  (aux_lem_30858 g M hM hd).2

def numberFieldMvpolyMatrixDef_30 : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∀ d : ℕ,
    ∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      finrank ℚ L = d → ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
      (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → ∀ m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g, m.AuxNs315 →
          m.ringHomComplexLogDef ≤ (((g + ε) * Real.log |(discr L : ℝ)| + C : ℝ) : EReal)

theorem aux_lem_25632 (h : numberFieldMvpolyMatrixDef_45) :
    numberFieldMvpolyMatrixDef_30 := by
  intro g ε hε
  obtain ⟨M₀, h_step_7816, hM⟩ := h g ε hε
  refine ⟨M₀ * aux_sym_408 g, Nat.mul_pos h_step_7816 (aux_lt_lem_1204 g), fun M hM' hd d => ?_⟩
  obtain ⟨C, hC⟩ := hM M hM' ((dvd_mul_right _ _).trans hd) d
  exact ⟨C, fun τ hτ L _ _ i y aux_sym_8921 hy hζ F _ _ ρ hρ m hm =>
    hC τ hτ L i y aux_sym_8921 hy hζ
      (of_number_field_matrix_lem_5 hM' ((dvd_mul_left _ _).trans hd) hτ L i y hy hζ)
      F ρ hρ m hm⟩


theorem aux_lem_32424 : auxDef_9123 :=
  fun g => ⟨aux_sym_408 g, aux_lt_lem_1204 g, fun _ hM hd _ hτ L _ _ i y hy hζ =>
    (of_number_field_matrix_lem_5 hM hd hτ L i y hy hζ).ge⟩

end aux_sym_5167.aux_sym_6953

