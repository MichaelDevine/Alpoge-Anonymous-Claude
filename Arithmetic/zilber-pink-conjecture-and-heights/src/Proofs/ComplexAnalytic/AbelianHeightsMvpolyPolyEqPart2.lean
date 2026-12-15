module
public import Proofs.PolynomialRings.AbelianHeightsMatrix232

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private lemma mvpoly_poly_eq_lem_682 {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ) (R : MvPolynomial (CoreArithmeticNs3768 g M) L) (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
        (fun c w => ε c * matrixDef_362 M τ w (σ c)) R z = mvpolyPolyDef_88 s τ σ ε R z := by
  induction R using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C]; simp [mvpolyPolyDef_88]
  | add p q hp hq => rw [map_add, Pi.add_apply, hp, hq]; simp [mvpolyPolyDef_88, eval₂_add]
  | mul_X p c hp =>
    rw [map_mul, Pi.mul_apply, hp, eval₂Hom_X']
    simp [mvpolyPolyDef_88, eval₂_mul]

private lemma complex_analytic_iff_of_mvpoly_poly_lem_10 {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ) (R : MvPolynomial (CoreArithmeticNs3768 g M) L) :
    R ∈ mvpolyPolyIdealDef_146 L s τ M σ ε ↔ ∀ z, mvpolyPolyDef_88 s τ σ ε R z = 0 := by
  rw [mvpolyPolyIdealDef_146, RingHom.mem_ker, funext_iff]
  simp only [mvpoly_poly_eq_lem_682, Pi.zero_apply]

private lemma analytic_prop_of_mvpoly_poly_lem_6 (hAn : IsAnalyticMatrixEqPred) {L : Type} [Field L]
    (s : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ε : CoreArithmeticNs3768 g M → ℂ)
    (R : MvPolynomial (CoreArithmeticNs3768 g M) L) :
    AnalyticOnNhd ℂ (mvpolyPolyDef_88 s τ σ ε R) Set.univ := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    have h : mvpolyPolyDef_88 s τ σ ε (C a) = fun _ => s a := by
      funext z; simp [mvpolyPolyDef_88]
    rw [h]; exact analyticOnNhd_const
  | add p q hp hq =>
    have h : mvpolyPolyDef_88 s τ σ ε (p + q) =
        fun z => mvpolyPolyDef_88 s τ σ ε p z + mvpolyPolyDef_88 s τ σ ε q z := by
      funext z; simp [mvpolyPolyDef_88, eval₂_add]
    rw [h]; exact hp.add hq
  | mul_X p c hp =>
    have h : mvpolyPolyDef_88 s τ σ ε (p * X c) =
        fun z => mvpolyPolyDef_88 s τ σ ε p z * (ε c * matrixDef_362 M τ z (σ c)) := by
      funext z; simp [mvpolyPolyDef_88, eval₂_mul]
    rw [h]; exact hp.mul (analyticOnNhd_const.mul (hAn g M τ hτ (σ c)))

theorem complex_analytic_eq_lem_1032 : IsPolynomialRingsEqPred200 := by
  intro hAn h_step_hyp_1640 g M L _ F _ _ ρ s τ' σ ε hτ' _ det_exists_lem_30 P Q hQ
  set v := mvpolyPolyDef_88 s τ' σ ε with core_arithmetic_eq_lem_15176
  have hae : ∀ R, ρ R ≠ 0 → ∀ᵐ z, v R z ≠ 0 := by
    intro R hR
    have coeff_ne_zero_of_val_lem : ∃ z, v R z ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      apply hR
      rw [← RingHom.mem_ker, det_exists_lem_30, complex_analytic_iff_of_mvpoly_poly_lem_10]
      exact h
    have h_step_hyp_34084 := h_step_hyp_1640 g (v R) (analytic_prop_of_mvpoly_poly_lem_6 hAn s hτ' σ ε R) coeff_ne_zero_of_val_lem
    rw [ae_iff]
    simpa only [not_not] using h_step_hyp_34084
  have hex : ∃ PQ : MvPolynomial (CoreArithmeticNs3768 g M) L × MvPolynomial (CoreArithmeticNs3768 g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ P / ρ Q = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, rfl⟩
  obtain ⟨h_step_hyp_43780, hPQ⟩ := hex.choose_spec
  set P₀ := hex.choose.1
  set Q₀ := hex.choose.2
  have h_eq_hyp_6764 : mvpolyPolyDef_1036 s τ' σ ε ρ (ρ P / ρ Q) = fun z => v P₀ z / v Q₀ z := by
    funext z
    simp only [mvpolyPolyDef_1036, hex, ↓reduceDIte]
    rfl
  have h_step_hyp_10702 : ∀ z, v P z * v Q₀ z = v P₀ z * v Q z := by
    have hmem : P * Q₀ - P₀ * Q ∈ mvpolyPolyIdealDef_146 L s τ' M σ ε := by
      rw [← det_exists_lem_30, RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero]
      exact (div_eq_div_iff hQ h_step_hyp_43780).mp hPQ
    intro z
    have h := (complex_analytic_iff_of_mvpoly_poly_lem_10 s τ' σ ε _).mp hmem z
    simp only [core_arithmetic_eq_lem_15176, mvpolyPolyDef_88, eval₂_sub, eval₂_mul] at h ⊢
    exact sub_eq_zero.mp h
  have hcont : ∀ R, Continuous (v R) := fun R =>
    continuousOn_univ.mp (analytic_prop_of_mvpoly_poly_lem_6 hAn s hτ' σ ε R).continuousOn
  set U : Set (Fin g → ℂ) := {z | v Q z ≠ 0 ∧ v Q₀ z ≠ 0} with h_step_hyp_7584
  have hUopen : IsOpen U :=
    (isOpen_ne_fun (hcont Q) continuous_const).inter (isOpen_ne_fun (hcont Q₀) continuous_const)
  have h_mem_hyp_3656 : ∀ᵐ z, z ∈ U := (hae Q hQ).and (hae Q₀ h_step_hyp_43780)
  have hon : ∀ z ∈ U, mvpolyPolyDef_1036 s τ' σ ε ρ (ρ P / ρ Q) z = v P z / v Q z := by
    intro z hz
    rw [h_eq_hyp_6764]
    exact (div_eq_div_iff hz.2 hz.1).mpr (h_step_hyp_10702 z).symm
  refine ⟨hae Q hQ, ?_, ?_⟩
  · filter_upwards [h_mem_hyp_3656] with z hz
    exact hon z hz
  · filter_upwards [h_mem_hyp_3656] with z hz
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hUopen.mem_nhds hz] with w hw
    exact hon w hw

end Arithmetic2.AbelianHeights
