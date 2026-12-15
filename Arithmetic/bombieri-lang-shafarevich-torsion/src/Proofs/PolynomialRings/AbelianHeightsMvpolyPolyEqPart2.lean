module
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart39

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial MeasureTheory Filter Topology

variable {g M : ℕ}

private lemma mvpoly_poly_eq_lem_326 {L : Type} [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (CoreArithmeticNs3768 g M) L) (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
        (fun c z => matrixDef_362 M τ z c) P z =
      MvPolynomial.eval₂ i (fun c => matrixDef_362 M τ z c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Pi.add_apply, hp, hq, eval₂_add]
  | mul_X p c hp => rw [map_mul, Pi.mul_apply, hp, eval₂Hom_X', eval₂_mul, eval₂_X]

private lemma mvpoly_poly_cont_eq_lem_26 (hAn : IsAnalyticMatrixEqPred) {L : Type} [Field L] (i : L →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (P : MvPolynomial (CoreArithmeticNs3768 g M) L) :
    Continuous fun z => MvPolynomial.eval₂ i (fun c => matrixDef_362 M τ z c) P := by
  have hθ : ∀ c, Continuous fun z => matrixDef_362 M τ z c := fun c =>
    continuous_iff_continuousAt.2 fun z => (hAn g M τ hτ c z (Set.mem_univ z)).continuousAt
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval₂_C]; exact continuous_const
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p c hp => simp only [eval₂_mul, eval₂_X]; exact hp.mul (hθ c)

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_242 {L : Type} [Field L] {i : L →+* ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F}
    (hρ : IsMvpolyPolyPropPred40 L i τ M F ρ) :
    RingHom.ker ρ = mvpolyPolyIdealDef_146 L i τ M (Equiv.refl _) (fun _ => 1) := by
  rw [hρ]
  simp only [mvpolyPolyIdealDef_176, mvpolyPolyIdealDef_146, one_mul, Equiv.refl_apply]

private lemma mvpoly_poly_cont_eq_lem_24 (hAn : IsAnalyticMatrixEqPred) (h_eq_hyp_1110 : IsMvpolyPolyMatrixNeZeroPred8) (hM : 0 < M)
    {L : Type} [Field L] (i : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F}
    (hρ : IsMvpolyPolyPropPred40 L i τ M F ρ) (h0 : ρ (X (IsMatrixLinearLtPred38 hM)) ≠ 0)
    (c : CoreArithmeticNs3768 g M) :
    ∃ Q : MvPolynomial (CoreArithmeticNs3768 g M) L,
      (Continuous fun z => MvPolynomial.eval₂ i (fun c => matrixDef_362 M τ z c) Q) ∧
      (∀ᵐ z, MvPolynomial.eval₂ i (fun c => matrixDef_362 M τ z c) Q ≠ 0) ∧
      ∀ z, MvPolynomial.eval₂ i (fun c => matrixDef_362 M τ z c) Q ≠ 0 →
        matrixDef_362 M τ z (IsMatrixLinearLtPred38 hM) ≠ 0 →
        mvpolyPolyDef_1036 i τ (Equiv.refl _) (fun _ => 1) ρ
            (ρ (X c) / ρ (X (IsMatrixLinearLtPred38 hM))) z =
          matrixDef_362 M τ z c / matrixDef_362 M τ z (IsMatrixLinearLtPred38 hM) := by
  have hex : ∃ PQ : MvPolynomial (CoreArithmeticNs3768 g M) L × MvPolynomial (CoreArithmeticNs3768 g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ (X c) / ρ (X (IsMatrixLinearLtPred38 hM)) = ρ PQ.1 / ρ PQ.2 :=
    ⟨(X c, X (IsMatrixLinearLtPred38 hM)), h0, rfl⟩
  obtain ⟨hQ, hPQ⟩ := hex.choose_spec
  have h_step_hyp_27498 : hex.choose.2 ∉ mvpolyPolyIdealDef_176 L i τ M := by
    rw [← hρ]; exact fun h => hQ (RingHom.mem_ker.mp h)
  have hrel : X c * hex.choose.2 - hex.choose.1 * X (IsMatrixLinearLtPred38 hM) ∈
      mvpolyPolyIdealDef_176 L i τ M := by
    rw [← hρ, RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero]
    exact (div_eq_div_iff h0 hQ).mp hPQ
  refine ⟨hex.choose.2, mvpoly_poly_cont_eq_lem_26 hAn i hτ _, h_eq_hyp_1110 g M τ hτ L i _ h_step_hyp_27498,
    fun z hQz h_step_hyp_61844 => ?_⟩
  have hz := congrFun (RingHom.mem_ker.mp hrel) z
  rw [mvpoly_poly_eq_lem_326] at hz
  simp only [eval₂_sub, eval₂_mul, eval₂_X] at hz
  simp only [mvpolyPolyDef_1036, hex, ↓reduceDIte]
  simp only [mvpolyPolyDef_88, one_mul, Equiv.refl_apply]
  rw [div_eq_div_iff hQz h_step_hyp_61844]
  exact (sub_eq_zero.mp hz).symm

theorem polynomial_rings_eq_lem_1336 : IsCoreArithmeticExistsPred330 := by
  intro h_step_hyp_4060 h_step_hyp_9082 hAn h_eq_hyp_1110 h_step_hyp_1060 h_step_hyp_32752 g
  obtain ⟨M₁, hM₁, hS⟩ := h_step_hyp_9082 g
  obtain ⟨M₂, hM₂, hI⟩ := h_step_hyp_1060 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm => ?_⟩
  have det_exists_lem_30 := polynomial_rings_eq_of_mvpoly_poly_lem_242 hρ
  have hnorm : ∀ c : CoreArithmeticNs3768 g M, ‖(fun _ => (1 : ℂ)) c‖ = 1 := fun _ => by simp
  have hsep := hS M hM (Dvd.dvd.trans ⟨M₂, rfl⟩ hdvd) τ hτ L i y hy F ρ hρ i τ
    (Equiv.refl _) (fun _ => 1) hτ hnorm det_exists_lem_30
  obtain ⟨c, hc⟩ := h_step_hyp_4060 g M hM L F ρ i τ (Equiv.refl _) (fun _ => 1) m hτ hnorm det_exists_lem_30 hsep hm
  refine ⟨c, ?_, hc⟩
  rintro rfl
  have witt_subspace_eq_zero_lem_174 : ∀ r : Fin g → mvpolyPolyDef_804 hM ρ, ∀ᵐ z, (Matrix.of fun j k : Fin g =>
      fderiv ℂ (mvpolyPolyDef_1036 i τ (Equiv.refl _) (fun _ => 1) ρ
        ((r j : mvpolyPolyDef_804 hM ρ) : F)) z (Pi.single k 1)).det = 0 := by
    intro r
    obtain ⟨J, -, matrix_eq_zero_lem_168⟩ := h_step_hyp_32752 g M hM τ hτ L i F ρ hρ m r
    filter_upwards [matrix_eq_zero_lem_168, hc] with z hz hcz
    rw [← hz, hcz, mul_zero]
  by_cases h0 : ρ (X (IsMatrixLinearLtPred38 hM)) = 0
  · have hg : g = 0 := by
      by_contra hg
      have hbot : mvpolyPolyDef_804 hM ρ ≤ ⊥ := by
        refine IntermediateField.adjoin_le_iff.2 ?_
        rintro _ ⟨c, rfl⟩
        have h_deriv_hyp_28 : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0 := h0
        simp only [h_deriv_hyp_28, div_zero, SetLike.mem_coe]
        exact zero_mem _
      obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1
        (hbot (m.coord ⟨0, Nat.pos_of_ne_zero hg⟩ : mvpolyPolyDef_804 hM ρ).2)
      apply m.isTranscendenceBasis.1.transcendental ⟨0, Nat.pos_of_ne_zero hg⟩
      have hk : ((m.coord ⟨0, Nat.pos_of_ne_zero hg⟩ : mvpolyPolyDef_804 hM ρ)) =
          algebraMap L (mvpolyPolyDef_804 hM ρ) a := Subtype.ext ha.symm
      rw [hk]
      exact isAlgebraic_algebraMap a
    have : IsEmpty (Fin g) := by rw [hg]; infer_instance
    obtain ⟨z, -, hz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (isOpen_univ.measure_ne_zero volume Set.univ_nonempty) (ae_restrict_of_ae (witt_subspace_eq_zero_lem_174 isEmptyElim))
    simp [Matrix.det_isEmpty] at hz
  have hθ : ∀ c, Continuous fun z => matrixDef_362 M τ z c := fun c =>
    continuous_iff_continuousAt.2 fun z => (hAn g M τ hτ c z (Set.mem_univ z)).continuousAt
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, matrixDef_362 M τ z₀ (IsMatrixLinearLtPred38 hM) ≠ 0 := by
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    apply h0
    have hX : X (IsMatrixLinearLtPred38 hM) ∈ RingHom.ker ρ := by
      rw [hρ, mvpolyPolyIdealDef_176, RingHom.mem_ker]
      funext z
      rw [mvpoly_poly_eq_lem_326]
      simpa using core_arithmetic_eq_lem_7230 z
    exact RingHom.mem_ker.mp hX
  obtain ⟨I, hI⟩ :=
    hI M hM (Dvd.dvd.trans ⟨M₁, by ring⟩ hdvd) τ hτ (IsMatrixLinearLtPred38 hM) z₀ hz₀
  choose Q matrix_linear_eq_lem_12664 h_ne_zero_hyp_1366 hQ using fun j => mvpoly_poly_cont_eq_lem_24 hAn h_eq_hyp_1110 hM i hτ hρ h0 (I j)
  have h_step_hyp_3686 : ContinuousAt (fun z => (Matrix.of fun j k : Fin g => fderiv ℂ
      (fun z => matrixDef_362 M τ z (I j) / matrixDef_362 M τ z (IsMatrixLinearLtPred38 hM)) z
        (Pi.single k 1)).det) z₀ := by
    have h_eq_hyp_8270 : ContinuousAt (fun z => Matrix.of fun j k : Fin g => fderiv ℂ
        (fun z => matrixDef_362 M τ z (I j) / matrixDef_362 M τ z (IsMatrixLinearLtPred38 hM)) z
          (Pi.single k 1)) z₀ :=
      continuousAt_pi.2 fun j => continuousAt_pi.2 fun k =>
        (((hAn g M τ hτ (I j) z₀ (Set.mem_univ _)).fun_div
          (hAn g M τ hτ _ z₀ (Set.mem_univ _)) hz₀).fderiv.continuousAt).clm_apply
          continuousAt_const
    exact continuous_id.matrix_det.continuousAt.comp h_eq_hyp_8270
  obtain ⟨U, hU, hUo, h_mem_hyp_3050⟩ :=
    eventually_nhds_iff.1 (((hθ _).continuousAt.eventually_ne hz₀).and (h_step_hyp_3686.eventually_ne hI))
  obtain ⟨z, h_mem_hyp_1992, h_step_hyp_10052, h_step_hyp_31988⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hUo.measure_ne_zero volume ⟨z₀, h_mem_hyp_3050⟩)
    (ae_restrict_of_ae ((witt_subspace_eq_zero_lem_174 fun j => IsDiffMatrixMatrixEventuallyPred hM ρ (I j)).and (ae_all_iff.2 h_ne_zero_hyp_1366)))
  obtain ⟨h_step_hyp_21172, hDz⟩ := hU z h_mem_hyp_1992
  refine hDz (Eq.trans ?_ h_step_hyp_10052)
  congr 1
  ext j k
  simp only [Matrix.of_apply]
  congr 1
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [((hθ _).continuousAt.eventually_ne h_step_hyp_21172).and
    ((matrix_linear_eq_lem_12664 j).continuousAt.eventually_ne (h_step_hyp_31988 j))] with w hw
  exact (hQ j w hw.2 hw.1).symm

end Arithmetic2.AbelianHeights
