module
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPolyMatrix

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private theorem mvpoly_poly_eq_lem_2024 {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ) (P : MvPolynomial (CoreArithmeticNs3768 g M) L) (z : Fin g → ℂ) :
    mvpolyPolyDef_88 s τ σ ε P z =
      MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
        (fun c z => ε c * matrixDef_362 M τ z (σ c)) P z := by
  have h := MvPolynomial.comp_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
    (fun c z => ε c * matrixDef_362 M τ z (σ c)) (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
  exact (congrArg (fun φ : MvPolynomial (CoreArithmeticNs3768 g M) L →+* ℂ => φ P) h).symm

private theorem analytic_prop_of_mvpoly_poly_lem_8 (hAn : IsAnalyticMatrixEqPred) {L : Type} [Field L]
    (s : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ε : CoreArithmeticNs3768 g M → ℂ)
    (P : MvPolynomial (CoreArithmeticNs3768 g M) L) :
    AnalyticOnNhd ℂ (mvpolyPolyDef_88 s τ σ ε P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : mvpolyPolyDef_88 s τ σ ε (C a) = fun _ => s a := by
      funext z; simp [mvpolyPolyDef_88]
    rw [h]; exact analyticOnNhd_const
  | add p q hp hq =>
    have h : mvpolyPolyDef_88 s τ σ ε (p + q) =
        fun z => mvpolyPolyDef_88 s τ σ ε p z + mvpolyPolyDef_88 s τ σ ε q z := by
      funext z; simp [mvpolyPolyDef_88]
    rw [h]; exact hp.add hq
  | mul_X p c hp =>
    have h : mvpolyPolyDef_88 s τ σ ε (p * X c) =
        fun z => mvpolyPolyDef_88 s τ σ ε p z * (ε c * matrixDef_362 M τ z (σ c)) := by
      funext z; simp [mvpolyPolyDef_88]
    rw [h]; exact hp.mul (analyticOnNhd_const.mul (hAn g M τ hτ (σ c)))

private theorem complex_analytic_eq_of_mvpoly_poly_lem_30 {L : Type} [Field L] {F : Type} [Field F]
    [Algebra L F] {ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F} {s : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M}
    {ε : CoreArithmeticNs3768 g M → ℂ} (det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε)
    {P Q : MvPolynomial (CoreArithmeticNs3768 g M) L} (h : ρ P = ρ Q) (z : Fin g → ℂ) :
    mvpolyPolyDef_88 s τ σ ε P z = mvpolyPolyDef_88 s τ σ ε Q z := by
  have hmem : P - Q ∈ mvpolyPolyIdealDef_146 L s τ M σ ε := by
    rw [← det_exists_lem_30, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact h
  have h0 := congrFun (show MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
    (fun c z => ε c * matrixDef_362 M τ z (σ c)) (P - Q) = 0 from hmem) z
  rw [mvpoly_poly_eq_lem_2024, mvpoly_poly_eq_lem_2024, ← sub_eq_zero]
  simpa only [map_sub, Pi.sub_apply, Pi.zero_apply] using h0

private theorem complex_analytic_ne_zero_of_mvpoly_poly_lem_4 (hAn : IsAnalyticMatrixEqPred) (h_step_hyp_1640 : IsAnalyticAbsExistsPred2)
    {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F} {s : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) {σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M}
    {ε : CoreArithmeticNs3768 g M → ℂ} (det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε)
    {Q : MvPolynomial (CoreArithmeticNs3768 g M) L} (hQ : ρ Q ≠ 0) :
    ∀ᵐ z, mvpolyPolyDef_88 s τ σ ε Q z ≠ 0 := by
  have hz : ∃ z, mvpolyPolyDef_88 s τ σ ε Q z ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    apply hQ
    have hmem : Q ∈ mvpolyPolyIdealDef_146 L s τ M σ ε := by
      show MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
        (fun c z => ε c * matrixDef_362 M τ z (σ c)) Q = 0
      funext z
      rw [← mvpoly_poly_eq_lem_2024]
      exact hcon z
    rw [← det_exists_lem_30, RingHom.mem_ker] at hmem
    exact hmem
  have h_step_hyp_34084 := h_step_hyp_1640 g _ (analytic_prop_of_mvpoly_poly_lem_8 hAn s hτ σ ε Q) hz
  exact ae_iff.2 (by simpa only [ne_eq, not_not] using h_step_hyp_34084)

private theorem complex_analytic_eq_of_mvpoly_poly_lem_54 (hAn : IsAnalyticMatrixEqPred) (h_step_hyp_1640 : IsAnalyticAbsExistsPred2)
    {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) (s : L →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ) (det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε) :
    ∀ᵐ z, mvpolyPolyDef_1036 s τ σ ε ρ (1 : F) z = 1 := by
  have hex : ∃ PQ : MvPolynomial (CoreArithmeticNs3768 g M) L × MvPolynomial (CoreArithmeticNs3768 g M) L,
      ρ PQ.2 ≠ 0 ∧ (1 : F) = ρ PQ.1 / ρ PQ.2 := ⟨(1, 1), by simp⟩
  obtain ⟨hQ, hPQ⟩ := hex.choose_spec
  have hPQ' : ρ hex.choose.1 = ρ hex.choose.2 := by
    rw [eq_div_iff hQ, one_mul] at hPQ
    exact hPQ.symm
  filter_upwards [complex_analytic_ne_zero_of_mvpoly_poly_lem_4 hAn h_step_hyp_1640 hτ det_exists_lem_30 hQ] with z hz
  rw [mvpolyPolyDef_1036, dite_eq_left_of_eq_true (eq_true hex),
    complex_analytic_eq_of_mvpoly_poly_lem_30 det_exists_lem_30 hPQ' z, div_self hz]

theorem complex_analytic_eq_lem_480 : IsMatrixLinearLtPred22 := by
  intro hAn h_step_hyp_1640 g M hM hRI hAlg τ hτ L _ _ i y hy hζ h_step_hyp_50860 F _ _ ρ hcone s τ' σ ε hτ' hε det_exists_lem_30 k hk
  obtain ⟨c, hc⟩ := hk
  have h1 := complex_analytic_eq_of_mvpoly_poly_lem_54 hAn h_step_hyp_1640 ρ s hτ' σ ε det_exists_lem_30
  obtain ⟨e, he, coeff_ne_zero_of_val_lem, hsum⟩ := hRI τ hτ L i y hy h_step_hyp_50860 F ρ hcone s τ' σ ε hτ' hε det_exists_lem_30 2 ![k, 1]
    ![1, -c] (by intro h; simpa using congrFun h 0)
    (by filter_upwards [hc, h1] with z hz h_eq_hyp_2000; simp [Fin.sum_univ_two, hz, h_eq_hyp_2000])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hsum
  have he0 : e 0 ≠ 0 := by
    intro h0
    have h_eq_hyp_8490 : e 1 = 0 := by simpa [h0] using hsum
    exact coeff_ne_zero_of_val_lem (funext (Fin.forall_fin_two.2 ⟨h0, h_eq_hyp_8490⟩))
  have h_le_hyp_10258 : k = -(e 1) / e 0 := by
    rw [eq_div_iff he0]
    linear_combination hsum
  have halg : IsAlgebraic L k := by
    rw [h_le_hyp_10258, div_eq_mul_inv]
    exact isAlgebraic_iff_isIntegral.2 ((isAlgebraic_iff_isIntegral.1 (he 1)).neg.mul
      (isAlgebraic_iff_isIntegral.1 (he 0).inv))
  exact hAlg τ hτ L i y hy h_step_hyp_50860 hζ F ρ hcone k halg

end Arithmetic2.AbelianHeights
