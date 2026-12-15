module
public import Proofs.SchemesCurves.AbelianHeightsDiffMatrixEq

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial MeasureTheory Filter Topology

variable {g M : ℕ}

private lemma mvpoly_poly_eq_lem_2150 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (CoreArithmeticNs3768 g M) L) (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
        (fun c z => matrixDef_362 M τ z c) P z =
      MvPolynomial.eval₂ i (fun c => matrixDef_362 M τ z c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Pi.add_apply, eval₂_add] at *; rw [hp, hq]
  | mul_X p c hp => simp only [map_mul, Pi.mul_apply, eval₂_mul, eval₂_X] at *; rw [hp]; simp

private lemma mvpoly_poly_iff_lem_40 {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L]
    {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F} (hρ : IsMvpolyPolyPropPred40 L i τ M F ρ)
    (P : MvPolynomial (CoreArithmeticNs3768 g M) L) :
    ρ P = 0 ↔ ∀ z, MvPolynomial.eval₂ i (fun c => matrixDef_362 M τ z c) P = 0 := by
  rw [← RingHom.mem_ker, hρ, mvpolyPolyIdealDef_176, RingHom.mem_ker, funext_iff]
  simp only [mvpoly_poly_eq_lem_2150, Pi.zero_apply]

private lemma mvpoly_poly_cont_eq_lem_22 (hAn : IsAnalyticMatrixEqPred) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) {L : Type} [Field L] (i : L →+* ℂ) (P : MvPolynomial (CoreArithmeticNs3768 g M) L) :
    Continuous fun z => MvPolynomial.eval₂ i (fun c => matrixDef_362 M τ z c) P := by
  have h : (fun z => MvPolynomial.eval₂ i (fun c => matrixDef_362 M τ z c) P) =
      fun z => MvPolynomial.eval (fun c => matrixDef_362 M τ z c) (MvPolynomial.map i P) := by
    funext z
    rw [MvPolynomial.eval_map]
  rw [h]
  exact (MvPolynomial.continuous_eval _).comp
    (continuous_pi fun c => continuousOn_univ.mp (hAn g M τ hτ c).continuousOn)

private lemma mvpoly_poly_eq_lem_1196 (hAn : IsAnalyticMatrixEqPred) (h_eq_hyp_1110 : IsMvpolyPolyMatrixNeZeroPred8)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) {L : Type} [Field L] (i : L →+* ℂ)
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F)
    (hρ : IsMvpolyPolyPropPred40 L i τ M F ρ) (P₀ Q₀ : MvPolynomial (CoreArithmeticNs3768 g M) L) :
    ∀ᵐ z, mvpolyPolyDef_1036 i τ (Equiv.refl _) (fun _ => 1) ρ (ρ P₀ / ρ Q₀) =ᶠ[𝓝 z]
      fun w => MvPolynomial.eval₂ i (fun c => matrixDef_362 M τ w c) P₀ /
        MvPolynomial.eval₂ i (fun c => matrixDef_362 M τ w c) Q₀ := by
  have zmodDef_48 : ∀ P w, mvpolyPolyDef_88 i τ (Equiv.refl _) (fun _ => (1 : ℂ)) P w =
      MvPolynomial.eval₂ i (fun c => matrixDef_362 M τ w c) P := by
    intro P w
    simp [mvpolyPolyDef_88]
  by_cases h_step_hyp_43780 : ρ Q₀ = 0
  · have h0 := (mvpoly_poly_iff_lem_40 hρ Q₀).1 h_step_hyp_43780
    refine Eventually.of_forall fun z => Eventually.of_forall fun w => ?_
    beta_reduce
    rw [h_step_hyp_43780, div_zero, h0 w, div_zero]
    unfold mvpolyPolyDef_1036
    split_ifs with h
    · obtain ⟨hQ, hk⟩ := h.choose_spec
      have hP : ρ h.choose.1 = 0 := (div_eq_zero_iff.mp hk.symm).resolve_right hQ
      rw [zmodDef_48, zmodDef_48, (mvpoly_poly_iff_lem_40 hρ _).1 hP w, zero_div]
    · rfl
  · have hrep : ∃ PQ : MvPolynomial (CoreArithmeticNs3768 g M) L × MvPolynomial (CoreArithmeticNs3768 g M) L,
        ρ PQ.2 ≠ 0 ∧ ρ P₀ / ρ Q₀ = ρ PQ.1 / ρ PQ.2 := ⟨(P₀, Q₀), h_step_hyp_43780, rfl⟩
    obtain ⟨hQ, hk⟩ := hrep.choose_spec
    have h_step_hyp_10702 : ρ (P₀ * hrep.choose.2 - hrep.choose.1 * Q₀) = 0 := by
      rw [map_sub, map_mul, map_mul, sub_eq_zero]
      exact (div_eq_div_iff h_step_hyp_43780 hQ).mp hk
    have hcz := (mvpoly_poly_iff_lem_40 hρ _).1 h_step_hyp_10702
    have hnot : ∀ Q, ρ Q ≠ 0 → Q ∉ mvpolyPolyIdealDef_176 L i τ M := by
      intro Q hQ' hmem
      rw [← hρ, RingHom.mem_ker] at hmem
      exact hQ' hmem
    filter_upwards [h_eq_hyp_1110 g M τ hτ L i _ (hnot _ hQ), h_eq_hyp_1110 g M τ hτ L i _ (hnot _ h_step_hyp_43780)]
      with z hz hz₀
    filter_upwards [(mvpoly_poly_cont_eq_lem_22 hAn hτ i _).continuousAt.eventually_ne hz,
      (mvpoly_poly_cont_eq_lem_22 hAn hτ i _).continuousAt.eventually_ne hz₀] with w hw hw₀
    have e := hcz w
    simp only [eval₂_sub, eval₂_mul] at e
    unfold mvpolyPolyDef_1036
    simp only [hrep, ↓reduceDIte, zmodDef_48]
    rw [div_eq_div_iff hw hw₀]
    linear_combination -e

private lemma polynomial_rings_ne_zero_of_mvpoly_poly_lem_58 {L : Type} [Field L] (hM : 0 < M) {F : Type}
    [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F)
    (m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g) (hg : 0 < g) :
    ρ (X (IsMatrixLinearLtPred38 hM)) ≠ 0 := by
  intro h0
  have hbot : mvpolyPolyDef_804 hM ρ = ⊥ := by
    rw [mvpolyPolyDef_804, IntermediateField.adjoin_eq_bot_iff]
    rintro _ ⟨c, rfl⟩
    have h_deriv_hyp_28 : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : CoreArithmeticNs3768 g M)) = 0 := h0
    simp only [h_deriv_hyp_28, div_zero]
    exact zero_mem _
  have hmem : ((m.coord ⟨0, hg⟩ : mvpolyPolyDef_804 hM ρ) : F) ∈ (⊥ : IntermediateField L F) :=
    hbot ▸ (m.coord ⟨0, hg⟩ : mvpolyPolyDef_804 hM ρ).2
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 hmem
  have hxa : (m.coord ⟨0, hg⟩ : mvpolyPolyDef_804 hM ρ) =
      algebraMap L (mvpolyPolyDef_804 hM ρ) a := Subtype.ext ha.symm
  apply m.isTranscendenceBasis.1.transcendental ⟨0, hg⟩
  show IsAlgebraic L ((m.coord ⟨0, hg⟩ : mvpolyPolyDef_804 hM ρ))
  rw [hxa]
  exact isAlgebraic_algebraMap a

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_102 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F)
    (hd : ρ (X (IsMatrixLinearLtPred38 hM)) ≠ 0) (c b : CoreArithmeticNs3768 g M) :
    ((IsDiffMatrixMatrixEventuallyPred hM ρ c / IsDiffMatrixMatrixEventuallyPred hM ρ b : mvpolyPolyDef_804 hM ρ) : F) =
      ρ (X c) / ρ (X b) := by
  rw [IntermediateField.coe_div]
  simp only [IsDiffMatrixMatrixEventuallyPred, IsDiffMatrixMatrixEventuallyPred]
  exact div_div_div_cancel_right₀ hd _ _

private lemma analytic_matrix_det_ne_zero_lem (hAn : IsAnalyticMatrixEqPred) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (b : CoreArithmeticNs3768 g M) (I : Fin g → CoreArithmeticNs3768 g M) :
    AnalyticOnNhd ℂ (fun z => (Matrix.of fun j k : Fin g =>
      fderiv ℂ (fun z => matrixDef_362 M τ z (I j) / matrixDef_362 M τ z b) z
        (Pi.single k 1)).det) {z | matrixDef_362 M τ z b ≠ 0} := by
  intro z hz
  have h_step_hyp_1538 : ∀ j k : Fin g, AnalyticAt ℂ (fun z =>
      fderiv ℂ (fun z => matrixDef_362 M τ z (I j) / matrixDef_362 M τ z b) z
        (Pi.single k 1)) z := by
    intro j k
    have hf : AnalyticOnNhd ℂ (fun z => matrixDef_362 M τ z (I j) / matrixDef_362 M τ z b)
        {z | matrixDef_362 M τ z b ≠ 0} :=
      ((hAn g M τ hτ (I j)).mono (Set.subset_univ _)).div
        ((hAn g M τ hτ b).mono (Set.subset_univ _)) fun _ h => h
    exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single k (1 : ℂ))).analyticAt _).comp
      (hf.fderiv z hz)
  simp only [Matrix.det_apply', Matrix.of_apply]
  refine Finset.analyticAt_fun_sum _ fun σ _ => ?_
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j _ => h_step_hyp_1538 (σ j) j)

public theorem polynomial_rings_eq_lem_1660 : IsSchemesCurvesEqPred128 := by
  intro hAn h_eq_hyp_1110 h_step_hyp_32752 h_step_hyp_35448 h_step_hyp_4060 g
  obtain ⟨M₁, hM₁, hD⟩ := h_step_hyp_35448 g
  obtain ⟨M₂, hM₂, hR⟩ := h_step_hyp_4060 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm
  obtain ⟨c, hc, h_step_hyp_2804⟩ :=
    hD M hM (dvd_trans (dvd_mul_right _ _) hdvd) τ hτ L i y hy F ρ hρ m hm
  refine ⟨c, hc, fun b I => ?_⟩
  obtain ⟨J, h_step_hyp_9462, h_step_hyp_40550⟩ := h_step_hyp_32752 g M hM τ hτ L i F ρ hρ m
    (fun j => IsDiffMatrixMatrixEventuallyPred hM ρ (I j) / IsDiffMatrixMatrixEventuallyPred hM ρ b)
  have diff_det_eq_of_matrix_lem_6 : ∀ᵐ z, (Matrix.of fun j k : Fin g =>
      fderiv ℂ (mvpolyPolyDef_1036 i τ (Equiv.refl _) (fun _ => 1) ρ
        (((IsDiffMatrixMatrixEventuallyPred hM ρ (I j) / IsDiffMatrixMatrixEventuallyPred hM ρ b : mvpolyPolyDef_804 hM ρ)) : F))
        z (Pi.single k 1)).det =
      (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun z => matrixDef_362 M τ z (I j) / matrixDef_362 M τ z b) z
          (Pi.single k 1)).det := by
    rcases Nat.eq_zero_or_pos g with hg | hg
    · subst hg
      exact Eventually.of_forall fun z => by simp [Matrix.det_isEmpty]
    have hd := polynomial_rings_ne_zero_of_mvpoly_poly_lem_58 hM ρ m hg
    have core_arithmetic_eq_lem_7230 : ∀ᵐ z, ∀ j, mvpolyPolyDef_1036 i τ (Equiv.refl _) (fun _ => 1) ρ
        (((IsDiffMatrixMatrixEventuallyPred hM ρ (I j) / IsDiffMatrixMatrixEventuallyPred hM ρ b : mvpolyPolyDef_804 hM ρ)) : F)
          =ᶠ[𝓝 z] fun z => matrixDef_362 M τ z (I j) / matrixDef_362 M τ z b := by
      rw [ae_all_iff]
      intro j
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_102 hM ρ hd]
      simpa using mvpoly_poly_eq_lem_1196 hAn h_eq_hyp_1110 hτ i ρ hρ (X (I j)) (X b)
    filter_upwards [core_arithmetic_eq_lem_7230] with z hz
    congr 1
    ext j k
    simp only [Matrix.of_apply]
    rw [(hz j).fderiv_eq]
  have key : ∀ᵐ z, c * mvpolyPolyDef_1036 i τ (Equiv.refl _) (fun _ => 1) ρ
      (((J : mvpolyPolyDef_804 hM ρ)) : F) z =
      (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun z => matrixDef_362 M τ z (I j) / matrixDef_362 M τ z b) z
          (Pi.single k 1)).det := by
    filter_upwards [h_step_hyp_2804, h_step_hyp_40550, diff_det_eq_of_matrix_lem_6] with z h1 h2 h3
    rw [← h3, ← h2, h1, mul_comm]
  refine ⟨J, hR M hM (dvd_trans (dvd_mul_left _ _) hdvd) τ hτ L i y hy F ρ hρ b J
    ⟨fun z => (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun z => matrixDef_362 M τ z (I j) / matrixDef_362 M τ z b) z
          (Pi.single k 1)).det / c,
      fun z hz => (analytic_matrix_det_ne_zero_lem hAn hτ b I z hz).div_const, ?_⟩, h_step_hyp_9462, key⟩
  filter_upwards [key] with z hz
  rw [← hz, mul_div_cancel_left₀ _ hc]

end Arithmetic2.AbelianHeights
