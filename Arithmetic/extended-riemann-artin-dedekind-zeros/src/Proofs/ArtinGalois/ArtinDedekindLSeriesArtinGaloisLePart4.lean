module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois942
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsVarConvexMeasureExistsPart2
public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticEq
public import Proofs.ConvexMeasure.ArtinGaloisNs2342LogCardLe
public import Proofs.ArtinGalois.ArtinGaloisNs2342FinrankLogEq
public import Proofs.ArtinGalois.ArtinGaloisNs498Eq8
public import Proofs.ArtinGalois.ArtinGaloisNs3036LinIndepEq
public import Proofs.ArtinGalois.QuantitativeSumMem1366
public import Proofs.CoreArithmetic.CoreArithmeticNs3434CoreArithmetic676
public import Proofs.ConvexMeasure.ConvexMeasureNs1638ZmodEqPred4

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1772

open PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

set_option maxHeartbeats 800000 in
theorem artin_galois_le_lem_1472 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ∀ (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'), R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172 →
    haveI := ArtinGaloisNs846.val_fld_724
    haveI : NeZero (Q ^ R.r') := ⟨pow_ne_zero _ R.prime_fld.ne_zero⟩
    MatrixLinearNs1134 (CombinatoricsGraphStruct34 R X artinGaloisDef_1172) ∧ MatrixLinearNs1134 (MatrixLinearNs1474 R X artinGaloisDef_1172) ∧ Real.log (Fintype.card (R.ArtinGaloisNs1844 → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q)) ≤ R.Z ∧
      Real.log (Fintype.card ((Fin ArtinGaloisNs846.I → convexMeasureDef_696 ArtinGaloisNs846.w.D (Q ^ R.r')) × (R.ArtinGaloisNs1844 → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q))) ≤ R.Z := by
  intro β₀ A a K₀ Q cH
  obtain ⟨combinatoricsGraphDef_290, h_eq_hyp_3754⟩ := ArtinGaloisNs1672.core_arithmetic_eq_lem_24 (L := L) β₀ A a K₀ Q cH
  refine ⟨combinatoricsGraphDef_290, fun h_le_hyp_6298 h_le_hyp_5986 convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  obtain ⟨core_arithmetic_le_lem_2382, h_eq_hyp_2324⟩ := h_eq_hyp_3754 h_le_hyp_6298 h_le_hyp_5986 convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) := ⟨_, rfl⟩
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by rw [hd]; exact_mod_cast Fintype.card_pos
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := by linarith
  obtain ⟨PolynomialRingsNs1206, h_step_hyp_4904⟩ : ∃ PolynomialRingsNs1206 : ℝ, PolynomialRingsNs1206 = (a + 12) * cH + 10 * (a + 8) := ⟨_, rfl⟩
  refine ⟨max core_arithmetic_le_lem_2382 16, fun ArtinGaloisNs846 R hx X artinGaloisDef_1172 h_ideal_le_hyp_2 => ?_⟩
  haveI := ArtinGaloisNs846.val_fld_724
  haveI : NeZero (Q ^ R.r') := ⟨pow_ne_zero _ R.prime_fld.ne_zero⟩
  have h_step_hyp_55622 : (16 : ℝ) ≤ ArtinGaloisNs846.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_step_hyp_31176⟩ := h_eq_hyp_2324 ArtinGaloisNs846 R (le_trans (le_max_left _ _) hx)
  have hx1 : (1 : ℝ) ≤ ArtinGaloisNs846.x := by linarith
  have hx0 : (0 : ℝ) < ArtinGaloisNs846.x := by linarith
  have h_le_hyp_3590 : 0 ≤ Real.log ArtinGaloisNs846.x := Real.log_nonneg hx1
  have h_log_lt_hyp_16 : 0 < Real.log ArtinGaloisNs846.x := Real.log_pos (by linarith)
  have h_step_hyp_15620 : Real.log ArtinGaloisNs846.x ≤ ArtinGaloisNs846.x := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have hcc : 1 ≤ c := le_trans R.prop_fld_356 R.prop_fld_2240
  have hT : (100 : ℝ) ≤ ArtinGaloisNs846.sc.T := ArtinGaloisNs846.sc.artin_galois_le_lem_1846
  have h_mem_hyp_1064 : ArtinGaloisNs846.sc.T ≤ ArtinGaloisNs846.sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
  have h_le_hyp_9990 : ArtinGaloisNs846.sc.T ≤ ArtinGaloisNs846.h := le_trans h_mem_hyp_1064 ArtinGaloisNs846.prime_val_lt_lem_2.prop_fld_1688
  have hh : 0 < ArtinGaloisNs846.h := by linarith
  have h_mem_hyp_2814 : ArtinGaloisNs846.h ≤ ArtinGaloisNs846.h * ArtinGaloisNs846.sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
  have h_le_hyp_13990 : ArtinGaloisNs846.h ≤ ArtinGaloisNs846.sc.lo :=
    le_trans h_mem_hyp_2814 (le_trans (le_self_pow₀ (by nlinarith) (by omega)) ArtinGaloisNs846.prime_val_lt_lem_2.convex_measure_le_lem_1784)
  have h_le_hyp_3136 : (1 : ℝ) ≤ ArtinGaloisNs846.sc.lo := by linarith
  have ha0 : 0 < ArtinGaloisNs846.a₀ := by show 0 < ArtinGaloisNs846.h * ArtinGaloisNs846.x; exact mul_pos hh hx0
  have h_norm_lt_hyp_98 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.prime_fld_4.pos
  have h_step_hyp_35230 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_4.one_lt.le
  have val_fld_2826 : 1 ≤ PolynomialRingsNs1206 := by
    have ha := R.prop_fld_306
    have h_le_hyp_11060 : (1 : ℝ) ≤ cH := by exact_mod_cast R.prop_fld_356
    rw [h_step_hyp_4904]; nlinarith
  have hxq : ArtinGaloisNs846.x ≤ (R.q₀ : ℝ) :=
    calc ArtinGaloisNs846.x = ArtinGaloisNs846.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ArtinGaloisNs846.x ^ PolynomialRingsNs1206 := Real.rpow_le_rpow_of_exponent_le hx1 val_fld_2826
      _ ≤ R.q₀ := by rw [h_step_hyp_4904]; exact R.prop_fld_724
  have h_log_le_hyp_652 : 2 ≤ Real.log R.q₀ := by
    rw [Real.le_log_iff_exp_le h_norm_lt_hyp_98]
    have he := Real.exp_one_lt_d9
    have he0 := Real.exp_pos 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have h_log_lt_hyp_62 : 0 ≤ Real.log R.q₀ := by linarith
  have h_eq_hyp_292 : (R.q' : ℝ) = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ ArtinGaloisNs846.sc.n := by simp [ArtinGaloisNs1672.q']
  have h_le_hyp_7746 : (0 : ℝ) < R.q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R.q')
  have h_step_hyp_3212 : (1 : ℝ) ≤ ArtinGaloisNs846.sc.lo ^ 3 := one_le_pow₀ h_le_hyp_3136
  have h_step_hyp_25678 : (R.q' : ℝ) * ArtinGaloisNs846.sc.lo ^ 3 ≤ ArtinGaloisNs846.q := by rw [h_eq_hyp_292]; exact R.prop_fld_1184
  have h_norm_le_hyp_102 : (R.q' : ℝ) ≤ ArtinGaloisNs846.q := by nlinarith
  have h_log_le_hyp_574 : Real.log R.q' ≤ Real.log ArtinGaloisNs846.q := Real.log_le_log h_le_hyp_7746 h_norm_le_hyp_102
  have h_log_hyp_70 : Real.log ArtinGaloisNs846.q ≤ 2 * ArtinGaloisNs846.x ^ 2 := ArtinGaloisNs846.log_eventually_lem_2
  have hN : (ArtinGaloisNs846.N : ℝ) ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.x := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin ArtinGaloisNs846.N)))
      (t := (Finset.univ : Finset (Fin ArtinGaloisNs846.I))) (f := ArtinGaloisNs846.core_arithmetic_eq_lem_17920) (by intro x _; exact Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at h
    have h' : (ArtinGaloisNs846.N : ℝ) = ∑ b : Fin ArtinGaloisNs846.I,
        (((Finset.univ.filter fun ν => ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ν = b).card : ℕ) : ℝ) := by exact_mod_cast h
    rw [h']
    calc ∑ b : Fin ArtinGaloisNs846.I, (((Finset.univ.filter fun ν => ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ν = b).card : ℕ) : ℝ)
        ≤ ∑ _b : Fin ArtinGaloisNs846.I, ArtinGaloisNs846.x := Finset.sum_le_sum fun b _ => ArtinGaloisNs846.card_le_fld_10 b
      _ = ArtinGaloisNs846.I * ArtinGaloisNs846.x := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpc : (R.poly_coeff_mem_of_mvpoly_lem : ℝ) ≤ 3 * Real.log R.q₀ := by
    unfold ArtinGaloisNs1672.poly_coeff_mem_of_mvpoly_lem ArtinGaloisNs1672.schemeSchemeDef_22 ArtinGaloisNs1672.coreArithmeticDef_826
    have hη : 0 < ArtinGaloisNs846.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) ArtinGaloisNs846.prop_fld_2004
    have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.val_fld_2190
    exact convex_measure_le_lem_2990 (div_pos hη (by linarith))
      (le_trans (div_le_self hη.le hM) (le_trans ArtinGaloisNs846.prop_fld_1322 (by norm_num))) h_log_le_hyp_652
  have hI0 : (0 : ℝ) ≤ ArtinGaloisNs846.I := Nat.cast_nonneg _
  have h_le_hyp_9248 : (Fintype.card R.ArtinGaloisNs1844 : ℝ) + ArtinGaloisNs846.I ≤ ArtinGaloisNs846.I * (ArtinGaloisNs846.x + 3 * Real.log R.q₀ + 1) := by
    have : Fintype.card R.ArtinGaloisNs1844 = ArtinGaloisNs846.N + ArtinGaloisNs846.I * R.poly_coeff_mem_of_mvpoly_lem := by
      simp [ArtinGaloisNs1672.ArtinGaloisNs1844, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [this]
    push_cast
    have h1 := mul_le_mul_of_nonneg_left hpc hI0
    linarith
  have h_le_hyp_12744 : (Fintype.card ArtinGaloisNs846.w.D : ℝ) = d := by rw [hd, ArtinGaloisNs3036.galois_finrank_card_eq_lem_4 ArtinGaloisNs846.w.toConvexMeasureReductionNs]
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 2 * d * (ArtinGaloisNs846.x + 3 * Real.log R.q₀ + 1) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; have := mul_nonneg core_arithmetic_exists_lem_828 (by linarith : (0 : ℝ) ≤ ArtinGaloisNs846.x + 3 * Real.log R.q₀ + 1); linarith
  have h_eq_hyp_6070 : ((Fintype.card R.ArtinGaloisNs1844 : ℝ) + ArtinGaloisNs846.I) * (d * (2 * ArtinGaloisNs846.x ^ 2)) ≤ ArtinGaloisNs846.I * (ArtinGaloisNs846.x ^ 2 * S) := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_9248 (mul_nonneg core_arithmetic_exists_lem_828 (by positivity : (0 : ℝ) ≤ 2 * ArtinGaloisNs846.x ^ 2))
    rw [hS]; linarith
  have hP0 : (0 : ℝ) ≤ Fintype.card R.ArtinGaloisNs1844 := Nat.cast_nonneg _
  have hUp : MatrixLinearNs1134 fun o => ((fun k => X k o), fun b => artinGaloisDef_1172 b o) := h_ideal_le_hyp_2
  have h_step_hyp_39754 : MatrixLinearNs1134 (fun o b => artinGaloisDef_1172 b o) := convex_measure_eq_lem_7358 (E := fun o k => X k o) hUp
  have h_step_hyp_742 : ∀ b, MatrixLinearNs1134 (artinGaloisDef_1172 b) := fun b => ((convex_measure_iff_lem_316 (E := fun b o => artinGaloisDef_1172 b o)).1 h_step_hyp_39754).1 b
  let e : (R.ArtinGaloisNs1844 → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) × (Fin ArtinGaloisNs846.I → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q') ≃
      (R.ArtinGaloisNs1844 → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) × (Fin ArtinGaloisNs846.I → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q') :=
    { toFun := fun z => (fun k => z.1 k + zmodDef_370 (ArtinGaloisNs846.w.matrix_linear_eq_of_mvpoly_poly_lem 1) ArtinGaloisNs846.q (-core_arithmetic_iff_lem_206 (ArtinGaloisNs846.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (z.2 (R.absDef_362 k))), z.2)
      invFun := fun z => (fun k => z.1 k - zmodDef_370 (ArtinGaloisNs846.w.matrix_linear_eq_of_mvpoly_poly_lem 1) ArtinGaloisNs846.q (-core_arithmetic_iff_lem_206 (ArtinGaloisNs846.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (z.2 (R.absDef_362 k))), z.2)
      left_inv := fun z => Prod.ext (funext fun k => add_sub_cancel_right _ _) rfl
      right_inv := fun z => Prod.ext (funext fun k => sub_add_cancel _ _) rfl }
  have h_mem_hyp_2146 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o k => R.artinGaloisDef_902 X artinGaloisDef_1172 k o) (fun o b => artinGaloisDef_1172 b o)) := convex_measure_eq_lem_4042 hUp e
  have h_mem_hyp_3324 : MatrixLinearNs1134 (fun o k => R.artinGaloisDef_902 X artinGaloisDef_1172 k o) := convex_measure_eq_lem_6298 h_mem_hyp_2146
  refine ⟨h_mem_hyp_3324, ?_, ?_, ?_⟩
  ·
    have hdvd : Q ^ R.r' ∣ R.q' := by unfold ArtinGaloisNs1672.q'; exact Dvd.intro _ rfl
    let φ : ZMod R.q' →+ ZMod (Q ^ R.r') := (ZMod.castHom hdvd (ZMod (Q ^ R.r'))).toAddMonoidHom
    have hφ : Function.Surjective φ := ZMod.ringHom_surjective (ZMod.castHom hdvd (ZMod (Q ^ R.r')))
    let f : (Fin ArtinGaloisNs846.I → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q') →+ (Fin ArtinGaloisNs846.I → convexMeasureDef_696 ArtinGaloisNs846.w.D (Q ^ R.r')) :=
      AddMonoidHom.compLeft (AddMonoidHom.compLeft φ ArtinGaloisNs846.w.D) (Fin ArtinGaloisNs846.I)
    have matrix_eq_lem_1888 : Function.Surjective f := fun y =>
      ⟨fun b j => (hφ (y b j)).choose, funext fun b => funext fun j => (hφ (y b j)).choose_spec⟩
    have h_step_hyp_48842 : CoreArithmeticNs118 f := ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3434.core_arithmetic_prop_of_surj_lem_14 f matrix_eq_lem_1888
    have h_step_hyp_14074 := PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.swap h_mem_hyp_2146
    have h2 := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs.combinatorics_graph_prop_lem_866 h_step_hyp_14074 h_step_hyp_48842 (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_4216 (Equiv.refl _))
    convert h2 using 1
    funext o
    refine Prod.ext ?_ rfl
    funext b j
    show zmodDef_370 (ArtinGaloisNs846.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Q ^ R.r') (ArtinGaloisNs846.w.artinGaloisDef_1058 1 (artinGaloisDef_1172 b) o) j = φ (artinGaloisDef_1172 b o j)
    simp only [AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.artinGaloisDef_1058]
    rw [ArtinDedekindLSeries.SchemesCurvesNs564.ConvexMeasureNs1638.zmod_eq_lem_922]
    simp only [φ, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, ZMod.castHom_apply, ZMod.cast_eq_val]
  ·
    have hc1 : Real.log (Fintype.card (R.ArtinGaloisNs1844 → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q)) = R.logCardDef := by
      unfold ArtinGaloisNs1672.logCardDef
      simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
      ring
    rw [hc1]; exact h_step_hyp_31176
  ·
    have norm_le_lem_26 : Real.log (Fintype.card ((Fin ArtinGaloisNs846.I → convexMeasureDef_696 ArtinGaloisNs846.w.D (Q ^ R.r')) × (R.ArtinGaloisNs1844 → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q))) =
        ArtinGaloisNs846.I * (Fintype.card ArtinGaloisNs846.w.D * (R.r' * Real.log Q)) + R.logCardDef := by
      rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
      unfold ArtinGaloisNs1672.logCardDef
      simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, Fintype.card_fin]
      ring
    rw [norm_le_lem_26]
    have h_lt_hyp_742 : (0 : ℝ) < Q := by exact_mod_cast R.prime_fld.pos
    have h_eq_hyp_6570 : (Q : ℝ) ^ R.r' ≤ R.q' := by
      rw [h_eq_hyp_292]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h_step_hyp_35230)
    have h_log_le_hyp_630 : R.r' * Real.log Q ≤ Real.log ArtinGaloisNs846.q := by
      rw [← Real.log_pow]; exact (Real.log_le_log (by positivity) h_eq_hyp_6570).trans h_log_le_hyp_574
    have h_log_le_hyp_418 : 0 ≤ Real.log ArtinGaloisNs846.q := by linarith [ArtinGaloisNs846.log_le_fld_28, sq_nonneg ArtinGaloisNs846.x]
    have h_mem_hyp_2294 : R.logCardDef = Fintype.card R.ArtinGaloisNs1844 * (Fintype.card ArtinGaloisNs846.w.D * Real.log ArtinGaloisNs846.q) := by
      unfold ArtinGaloisNs1672.logCardDef; ring
    have hD0 : (0 : ℝ) ≤ Fintype.card ArtinGaloisNs846.w.D := Nat.cast_nonneg _
    have hsum : ArtinGaloisNs846.I * (Fintype.card ArtinGaloisNs846.w.D * (R.r' * Real.log Q)) + R.logCardDef ≤
        ((Fintype.card R.ArtinGaloisNs1844 : ℝ) + ArtinGaloisNs846.I) * (d * (2 * ArtinGaloisNs846.x ^ 2)) := by
      rw [h_mem_hyp_2294, h_le_hyp_12744]
      have h1 : ArtinGaloisNs846.I * (d * (R.r' * Real.log Q)) ≤ ArtinGaloisNs846.I * (d * (2 * ArtinGaloisNs846.x ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h_log_le_hyp_630.trans h_log_hyp_70) core_arithmetic_exists_lem_828) hI0
      have h2 : (Fintype.card R.ArtinGaloisNs1844 : ℝ) * (d * Real.log ArtinGaloisNs846.q) ≤ Fintype.card R.ArtinGaloisNs1844 * (d * (2 * ArtinGaloisNs846.x ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_log_hyp_70 core_arithmetic_exists_lem_828) hP0
      linarith
    refine hsum.trans (h_eq_hyp_6070.trans ?_)
    obtain ⟨G, hG⟩ : ∃ G : ℕ, G = Fintype.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
    have val_fld_2938 : 1 ≤ G := by rw [hG]; exact Fintype.card_pos
    have norm_le_lem_540 : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_4.two_le
    have h_le_hyp_12338 : d ≤ (R.q₀ : ℝ) ^ G := by
      rw [hd, ← hG]
      calc (G : ℝ) ≤ 2 ^ G := by exact_mod_cast (Nat.lt_two_pow_self).le
        _ ≤ (R.q₀ : ℝ) ^ G := pow_le_pow_left₀ (by norm_num) norm_le_lem_540 G
    have h_log_le_hyp_608 : Real.log R.q₀ ≤ R.q₀ := (Real.log_le_sub_one_of_pos h_norm_lt_hyp_98).trans (by linarith)
    have val_fld_2704 : S ≤ 2 * d * (5 * R.q₀) := by
      have core_arithmetic_prop_lem_2620 : ArtinGaloisNs846.x + 3 * Real.log R.q₀ + 1 ≤ 5 * R.q₀ := by linarith
      rw [hS]; exact mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 (by linarith)
    have hxa : ArtinGaloisNs846.x ^ a * ArtinGaloisNs846.x ^ 2 ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith [R.prop_fld_306])
    have h_ne_zero_hyp_1046 : 10 * (R.q₀ : ℝ) ^ (G + 1) ≤ (R.q₀ : ℝ) ^ (10 * G) := by
      have h_dvd_hyp_98 : (2 : ℝ) ^ 8 ≤ (R.q₀ : ℝ) ^ (9 * G - 1) :=
        (pow_le_pow_left₀ (by norm_num) norm_le_lem_540 8).trans (pow_le_pow_right₀ (by linarith) (by omega))
      have he : (R.q₀ : ℝ) ^ (10 * G) = (R.q₀ : ℝ) ^ (G + 1) * (R.q₀ : ℝ) ^ (9 * G - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [he]
      have : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ (G + 1) := by positivity
      nlinarith
    have h_step_hyp_47066 : 0 ≤ ArtinGaloisNs846.x ^ a := Real.rpow_nonneg hx0.le _
    have h_le_hyp_11426 : 0 ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    have IsConvexMeasureExistsPred82 := R.card_le_fld_14
    rw [← hG] at IsConvexMeasureExistsPred82
    calc (ArtinGaloisNs846.I : ℝ) * (ArtinGaloisNs846.x ^ 2 * S) ≤ ArtinGaloisNs846.x ^ a * (ArtinGaloisNs846.x ^ 2 * (2 * d * (5 * R.q₀))) :=
          mul_le_mul ArtinGaloisNs846.matrix_linear_mem_lem_1192 (mul_le_mul_of_nonneg_left val_fld_2704 (by positivity)) (by positivity) h_step_hyp_47066
      _ = 10 * (d * R.q₀) * (ArtinGaloisNs846.x ^ a * ArtinGaloisNs846.x ^ 2) := by ring
      _ ≤ 10 * ((R.q₀ : ℝ) ^ G * R.q₀) * ArtinGaloisNs846.x ^ (4 * (a + 30)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_le_hyp_12338 (by linarith)) (by norm_num))
            hxa (by positivity) (by positivity)
      _ = 10 * (R.q₀ : ℝ) ^ (G + 1) * ArtinGaloisNs846.x ^ (4 * (a + 30)) := by ring
      _ ≤ (R.q₀ : ℝ) ^ (10 * G) * ArtinGaloisNs846.x ^ (4 * (a + 30)) := mul_le_mul_of_nonneg_right h_ne_zero_hyp_1046 h_le_hyp_11426
      _ ≤ R.Z := IsConvexMeasureExistsPred82

end ArtinGaloisNs1772

end ArtinDedekindLSeries
