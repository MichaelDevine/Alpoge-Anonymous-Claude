module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.ArtinGaloisNs3072ArtinGaloisLePart2
public import Proofs.ArtinGalois.ArtinGaloisNs720ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs720CardLe50
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.ArtinGalois.ArtinGaloisNs36ConvexMeasureLe
public import Proofs.CoreArithmetic.ArtinGaloisNs3072AbsLe1830
public import Proofs.ArtinGalois.ArtinGaloisNs3072ArtinGaloisLe
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3072
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_2738 (E : SchemesCurvesNs564 L) (K : ℕ) (hE : E.ConvexMeasureSitesNs2 (K + 2)) : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ K)⁻¹ := by
  have he : E.sc.e ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ := E.exp_eventually_lem_18.1.1.1
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have h_prime_mem_hyp_6 : 0 < E.sc.T := lt_of_lt_of_le one_pos hT
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have hcR : K + 2 ≤ E.matrixDef_284 := hE.1
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ val_fld_588 (by omega)) hE.2.1
  have hsplit : E.sc.T ^ E.matrixDef_284 = E.sc.T ^ (E.matrixDef_284 - 2) * E.sc.T ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have h1 : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ * E.sc.T ^ 2 :=
    mul_le_mul_of_nonneg_right he (by positivity)
  rw [hsplit, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one] at h1
  refine h1.trans ((inv_anti₀ (by positivity) (pow_le_pow_right₀ hT (by omega : K ≤ E.matrixDef_284 - 2))).trans ?_)
  exact inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos val_fld_588) _) (pow_le_pow_left₀ (by linarith) hZT K)


set_option maxHeartbeats 400000 in
theorem artin_galois_le_lem_720 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r : ℕ) (a s : ConvexMeasureNs884 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ConvexMeasureNs884.ArtinGaloisNs2186 E.g m a → ConvexMeasureNs884.ArtinGaloisNs2186 E.g m s →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ τ j μ, a τ j μ ≤ s τ j μ) → E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ s → E.SchemesCurvesNs40 m r E.top →
      ∀ (D D' A : towerBound → convexMeasureDef_696 E.w.D E.top) (W : towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 E.υ)),
        MatrixLinearNs1134 D → MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 W D') → MatrixLinearNs1134 A → card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 r D ω ≠ E.tensor_liouville_le_lem_2 r D' ω) ≤ E.sc.τ / 8 →
        card_abs_prod_le_lem (fun ω => E.w.artinGaloisDef_1058 1 A ω ≠ E.w.artinGaloisDef_1058 1 W ω + 1 * E.w.artinGaloisDef_1058 1 D' ω) ≤ E.sc.τ / 8 →
        sumDef_634 m a a - (E.Z ^ k)⁻¹ ≤ tensorLiouvilleDef_126 (E.core_arithmetic_le_lem_14 a (E.artinGaloisDef_740 E.υ) W ⊞₂ E.core_arithmetic_le_lem_14 s E.top D) (E.core_arithmetic_le_lem_14 a E.top A) := by
  intro k
  obtain ⟨cF, hF⟩ := artin_galois_le_lem_3760 (L := L)
  obtain ⟨c1, h1⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.card_le_lem_1134 (L := L) 1 (k + 3)
  obtain ⟨cN, hN⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs720.artin_galois_le_lem_3040 (L := L)
  obtain ⟨cG, hG⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs720.artin_galois_le_lem_3208 (L := L)
  refine ⟨k + 3, cF + c1 + cN + cG + k + 5, ?_⟩
  intro E hE m r a s hm1 h_mem_hyp_2948 hmn h_step_hyp_6266 h_step_hyp_63406 hr hle h_mem_hyp_2456 h_step_hyp_57970 D D' A W hD h_le_hyp_4372 hA hres h_coeff_eq_hyp_48
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) IsConvexMeasureExistsPred82
  have h_step_hyp_16092 : 0 < E.Z := by linarith
  have h_ne_zero_hyp_1744 : 1 ≤ E.matrixDef_284 := le_trans (by omega) hE.1
  have h_eq_hyp_2912 : 2 ≤ E.matrixDef_284 := le_trans (by omega) hE.1
  have h_ideal_eq_hyp_18 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 3))⁻¹ := artin_galois_le_lem_2738 E (k + 3) (hE.mono (by omega))
  obtain ⟨h_step_hyp_25766, h_le_hyp_3044⟩ := hF E (hE.mono (by omega)) m r a hm1 h_mem_hyp_2948 hmn h_step_hyp_6266 hr h_step_hyp_57970
  obtain ⟨h_sum_hyp_338, h_eq_hyp_5872⟩ := hF E (hE.mono (by omega)) m r s hm1 h_mem_hyp_2948 hmn h_step_hyp_63406 hr h_step_hyp_57970
  have htA : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m a := ⟨hm1, hmn, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h_step_hyp_6266⟩
  have htS : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m s := ⟨hm1, hmn, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h_step_hyp_63406⟩
  have h_step_hyp_11974 : ConvexMeasureNs1540 E.w E.sc m E.top := h_step_hyp_25766.2.2.2.2
  have h_step_hyp_19066 : ConvexMeasureNs1540 E.w E.sc m (E.artinGaloisDef_740 E.υ) := h_le_hyp_3044.2.2.2.2
  have hD' : MatrixLinearNs1134 D' := h_le_hyp_4372.snd
  set ε : ℝ := (E.Z ^ (k + 3))⁻¹ with hε
  have hε0 : 0 ≤ ε := by positivity
  have prop_fld_734 : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_588)
  have h_step_hyp_60538 : (E.Z ^ k)⁻¹ = ε * E.Z ^ 3 := by
    rw [hε, pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  have s1 : dist (E.core_arithmetic_le_lem_14 s E.top D) (E.core_arithmetic_le_lem_14 s E.top D') ≤ ε := h_mem_hyp_2456 E.top E.top D D' h_step_hyp_57970 h_step_hyp_57970 hD hD' hres
  let matrixMatrixDef_250 : Bool → ℕ := fun b => cond b E.top (E.artinGaloisDef_740 E.υ)
  have hq : ∀ b, NeZero (matrixMatrixDef_250 b) := fun b => by
    cases b
    · exact E.val_fld_6016 _
    · exact E.val_fld_1974
  let absDef_552 : ∀ b, towerBound → convexMeasureDef_696 E.w.D (matrixMatrixDef_250 b) := fun b => Bool.rec (motive := fun b => towerBound → convexMeasureDef_696 E.w.D (matrixMatrixDef_250 b)) W D' b
  let artinGaloisDef_1592 : Bool → ConvexMeasureNs884 L := fun b => cond b s a
  have h_eq_hyp_5914 : ∀ b, E.ArtinGaloisNs1154 m (artinGaloisDef_1592 b) (matrixMatrixDef_250 b) := fun b => by
    cases b
    · exact h_le_hyp_3044
    · exact h_sum_hyp_338
  have matrix_eq_zero_lem_168 : E.IsArtinGaloisPropPred54 absDef_552 := by
    let e : (convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 E.υ) × convexMeasureDef_696 E.w.D E.top) ≃ (∀ b, convexMeasureDef_696 E.w.D (matrixMatrixDef_250 b)) :=
      { toFun := fun p b => Bool.rec (motive := fun b => convexMeasureDef_696 E.w.D (matrixMatrixDef_250 b)) p.1 p.2 b
        invFun := fun f => (f false, f true)
        left_inv := fun p => rfl
        right_inv := fun f => funext fun b => by cases b <;> rfl }
    have := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_le_hyp_4372 e
    unfold SchemesCurvesNs564.IsArtinGaloisPropPred54
    convert this using 1
    funext o b
    cases b <;> rfl
  have hcard : (Fintype.card Bool : ℝ) ≤ E.Z ^ 1 := by simp; linarith
  have s2 := h1 E (hE.mono (by omega)) m artinGaloisDef_1592 matrixMatrixDef_250 absDef_552 hcard h_eq_hyp_5914 matrix_eq_zero_lem_168
  have h_step_hyp_22674 : ∀ {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (u : Bool → X),
      core_arithmetic_prop_lem_1546 Finset.univ u = u false ⊞₂ u true := by
    intro X _ _ _ u
    rw [Fintype.univ_bool, PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878.convex_measure_eq_lem_6586 (by decide) u, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_5090]
  rw [SchemesCurvesNs564.artinGaloisDef_332, h_step_hyp_22674, h_step_hyp_22674] at s2
  change dist (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 a (E.artinGaloisDef_740 E.υ) W ⊞₂ E.ℛ.matrix_linear_exists_lem_470 s E.top D'))
    (E.core_arithmetic_le_lem_14 a (E.artinGaloisDef_740 E.υ) W ⊞₂ E.core_arithmetic_le_lem_14 s E.top D') ≤ ε at s2
  have witt_subspace_eq_lem_2272 := ArtinDedekindLSeries.ArtinGaloisNs36.convex_measure_le_of_zmod_lem_128 E.ℛ h_ne_zero_hyp_1744 htA htS hle h_step_hyp_19066 h_step_hyp_11974 h_step_hyp_11974 h_le_hyp_4372 hA 1 (Or.inl rfl) h_coeff_eq_hyp_48
  have h_le_hyp_6438 := (ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_606 E.S _ _).trans witt_subspace_eq_lem_2272
  set u := E.ℛ.matrix_linear_exists_lem_470 a E.top A with hu
  set v := E.ℛ.matrix_linear_exists_lem_470 s E.top D' with core_arithmetic_eq_lem_15176
  set x := E.ℛ.matrix_linear_exists_lem_470 a (E.artinGaloisDef_740 E.υ) W with hx
  set matrix_linear_eq_zero_lem_172 := E.core_arithmetic_le_lem_14 a (E.artinGaloisDef_740 E.υ) W ⊞₂ E.core_arithmetic_le_lem_14 s E.top D with hV0
  set Y := E.S.zmodZmodDef (u ⊞₂ v) with hY
  set U := E.core_arithmetic_le_lem_14 a E.top A with hU
  have d1 : dist matrix_linear_eq_zero_lem_172 (E.core_arithmetic_le_lem_14 a (E.artinGaloisDef_740 E.υ) W ⊞₂ E.core_arithmetic_le_lem_14 s E.top D') ≤ ε := by
    have := PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_7224 (E.core_arithmetic_le_lem_14 a (E.artinGaloisDef_740 E.υ) W) (E.core_arithmetic_le_lem_14 s E.top D) (E.core_arithmetic_le_lem_14 a (E.artinGaloisDef_740 E.υ) W)
      (E.core_arithmetic_le_lem_14 s E.top D')
    rw [dist_self, zero_add] at this
    exact this.trans s1
  have d2 : dist (E.core_arithmetic_le_lem_14 a (E.artinGaloisDef_740 E.υ) W ⊞₂ E.core_arithmetic_le_lem_14 s E.top D') (E.S.zmodZmodDef (x ⊞₂ v)) ≤ ε := by
    rw [dist_comm]; exact s2
  have d3 : dist (E.S.zmodZmodDef (x ⊞₂ v)) Y ≤ ε := by
    rw [dist_comm]; exact h_le_hyp_6438.trans h_ideal_eq_hyp_18
  have IsMvpolyPolyDerivEqPred2 : dist matrix_linear_eq_zero_lem_172 Y ≤ 3 * ε := by
    have t1 := dist_triangle matrix_linear_eq_zero_lem_172 (E.core_arithmetic_le_lem_14 a (E.artinGaloisDef_740 E.υ) W ⊞₂ E.core_arithmetic_le_lem_14 s E.top D') (E.S.zmodZmodDef (x ⊞₂ v))
    have t2 := dist_triangle matrix_linear_eq_zero_lem_172 (E.S.zmodZmodDef (x ⊞₂ v)) Y
    linarith
  have g1 : norm_integral_eq_of_measurable_lem u ^ 2 + tensorLiouvilleDef_126 u v ≤ tensorLiouvilleDef_126 Y U := artin_galois_le_lem_200 E.S u v
  have g2 := ArtinDedekindLSeries.ArtinGaloisNs36.abs_le_lem_436 E.ℛ h_ne_zero_hyp_1744 h_eq_hyp_2912 htA htA h_step_hyp_11974 hA
  rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem_266] at g2
  have coreArithmeticDef_2204 := ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_le_lem_1428 E.ℛ h_ne_zero_hyp_1744 htA htS h_step_hyp_11974 h_step_hyp_11974 hA hD'
  have mvpolyPolyDef_312 : sumDef_634 m a a - 3 * ε ≤ tensorLiouvilleDef_126 Y U := by
    have := (abs_le.mp g2).1
    linarith
  have hTi : (E.sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_trans (by norm_num) E.sc.artin_galois_le_lem_1846)
  have h_step_hyp_1252 : E.Z ^ 3 + 1 ≤ (E.Z ^ 2) ^ 2 := by nlinarith
  have wittSubspaceDef_592 : norm_integral_eq_of_measurable_lem U ≤ E.Z ^ 2 := by
    have n1 := hN E (hE.mono (by omega)) m E.top a A h_step_hyp_25766 hA
    have polynomial_rings_not_lem_24 := hG E (hE.mono (by omega)) m a h_step_hyp_6266 h_mem_hyp_2948
    have h0 : 0 ≤ norm_integral_eq_of_measurable_lem U := dist_nonneg
    exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).mp (by linarith)
  have matrixDef_726 : norm_integral_eq_of_measurable_lem (E.core_arithmetic_le_lem_14 s E.top D') ≤ E.Z ^ 2 := by
    have n1 := hN E (hE.mono (by omega)) m E.top s D' h_sum_hyp_338 hD'
    have polynomial_rings_not_lem_24 := hG E (hE.mono (by omega)) m s h_step_hyp_63406 h_mem_hyp_2948
    have h0 : 0 ≤ norm_integral_eq_of_measurable_lem (E.core_arithmetic_le_lem_14 s E.top D') := dist_nonneg
    exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).mp (by linarith)
  have core_arithmetic_le_of_norm_lem_4 : norm_integral_eq_of_measurable_lem u ≤ E.Z ^ 2 := by rw [← ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 E.S u]; exact wittSubspaceDef_592
  have h_le_hyp_2418 : norm_integral_eq_of_measurable_lem v ≤ E.Z ^ 2 := by rw [← ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 E.S v]; exact matrixDef_726
  have coreArithmeticDef_1150 : norm_integral_eq_of_measurable_lem Y ≤ 2 * E.Z ^ 2 := by
    rw [hY, ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 E.S]
    have := PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_7224 u v 0 0
    rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_2438] at this
    unfold norm_integral_eq_of_measurable_lem at core_arithmetic_le_of_norm_lem_4 h_le_hyp_2418 ⊢
    linarith
  have h_le_hyp_5518 : norm_integral_eq_of_measurable_lem matrix_linear_eq_zero_lem_172 ≤ norm_integral_eq_of_measurable_lem Y + dist matrix_linear_eq_zero_lem_172 Y := by
    unfold norm_integral_eq_of_measurable_lem
    have := dist_triangle matrix_linear_eq_zero_lem_172 Y 0
    linarith
  have Lp := abs_le_lem_1830 matrix_linear_eq_zero_lem_172 Y U
  have h_supp_mem_hyp_60 : norm_integral_eq_of_measurable_lem matrix_linear_eq_zero_lem_172 + norm_integral_eq_of_measurable_lem Y + norm_integral_eq_of_measurable_lem U ≤ 5 * E.Z ^ 2 + 3 * ε := by linarith
  have val_fld_4070 : 0 ≤ norm_integral_eq_of_measurable_lem matrix_linear_eq_zero_lem_172 + norm_integral_eq_of_measurable_lem Y + norm_integral_eq_of_measurable_lem U :=
    add_nonneg (add_nonneg dist_nonneg dist_nonneg) dist_nonneg
  have mvpoly_poly_tot_deg_le_lem_206 : dist matrix_linear_eq_zero_lem_172 Y * (norm_integral_eq_of_measurable_lem matrix_linear_eq_zero_lem_172 + norm_integral_eq_of_measurable_lem Y + norm_integral_eq_of_measurable_lem U) ≤ 3 * ε * (5 * E.Z ^ 2 + 3 * ε) :=
    mul_le_mul IsMvpolyPolyDerivEqPred2 h_supp_mem_hyp_60 val_fld_4070 (by positivity)
  have hL := (abs_le.mp Lp).1
  have hz : 3 + 15 * E.Z ^ 2 + 9 ≤ E.Z ^ 3 := by nlinarith
  have h_eq_hyp_32 : 3 + 15 * E.Z ^ 2 + 9 * ε ≤ E.Z ^ 3 := by linarith
  have key : 3 * ε + 3 * ε * (5 * E.Z ^ 2 + 3 * ε) ≤ ε * E.Z ^ 3 :=
    calc 3 * ε + 3 * ε * (5 * E.Z ^ 2 + 3 * ε) = ε * (3 + 15 * E.Z ^ 2 + 9 * ε) := by ring
      _ ≤ ε * E.Z ^ 3 := mul_le_mul_of_nonneg_left h_eq_hyp_32 hε0
  rw [h_step_hyp_60538]
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3072

end
