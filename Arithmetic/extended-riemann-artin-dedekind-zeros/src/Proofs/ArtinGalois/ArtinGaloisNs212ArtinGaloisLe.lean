module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois652

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs212

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_1802 (E : SchemesCurvesNs564 L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (core_arithmetic_eq_lem_17920 : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → towerBound → convexMeasureDef_696 E.w.D q)
    (artinGaloisDef_1172 : ι → towerBound → convexMeasureDef_696 E.w.D q') (inf_place_fld_8 : ℕ) (hF : E.IsArtinGaloisPropPred136 inf_place_fld_8 core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172) (r N : ℕ)
    (hq : q' = N * E.P ^ r) : norm_integral_eq_of_measurable_lem (E.artinGaloisDef_602 core_arithmetic_eq_lem_17920 N X artinGaloisDef_1172) ≤ 2 * E.Z ^ inf_place_fld_8 := by
  obtain ⟨hm1, h_mem_hyp_2948, hU, -, -, h_step_hyp_8414, h_step_hyp_43460, -⟩ := hF
  have hcard : ∀ (n : ℕ) [NeZero n], Fintype.card (convexMeasureDef_696 E.w.D n) = n ^ Fintype.card E.w.D := by
    intro n _
    simp only [convexMeasureDef_696, Fintype.card_fun, ZMod.card]
  have h_le_hyp_11880 : MatrixLinearNs1134 (fun o => fun b => artinGaloisDef_1172 b o) :=
    convex_measure_eq_lem_7358 (E := fun o => fun k => X k o) (E' := fun o => fun b => artinGaloisDef_1172 b o) hU
  have eA : (fun o => fun k => E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k o) =
      (fun u : (κ → convexMeasureDef_696 E.w.D q) × (ι → convexMeasureDef_696 E.w.D q') =>
        fun k => coreArithmeticDef_818 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (u.1 k) (-core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (u.2 (core_arithmetic_eq_lem_17920 k)))) ∘
        (fun o => ((fun k => X k o), fun b => artinGaloisDef_1172 b o)) := rfl
  have coreArithmeticDef_782 : (fun o => fun b => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) N (E.w.artinGaloisDef_1058 1 (artinGaloisDef_1172 b) o)) =
      (fun t : ι → convexMeasureDef_696 E.w.D q' => fun b => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) N (core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (t b))) ∘
        (fun o => fun b => artinGaloisDef_1172 b o) := rfl
  have hA : Loc (fun o => fun k => E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k o) := by
    rw [eA]; exact Loc.comp hU.1 _
  have hN : Loc (fun o => fun b => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) N (E.w.artinGaloisDef_1058 1 (artinGaloisDef_1172 b) o)) := by
    rw [coreArithmeticDef_782]; exact Loc.comp h_le_hyp_11880.1 _
  have h_le_hyp_1782 : H (fun o => fun b => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) N (E.w.artinGaloisDef_1058 1 (artinGaloisDef_1172 b) o)) ≤ E.logCardDef_2 ι q' := by
    have hf : IsConvexMeasureEqPred184 (fun o => fun b => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) N (E.w.artinGaloisDef_1058 1 (artinGaloisDef_1172 b) o)) (fun o => fun b => artinGaloisDef_1172 b o) := by
      rw [coreArithmeticDef_782]
      exact fun ω ω' h =>
        congrArg (fun t : ι → convexMeasureDef_696 E.w.D q' => fun b => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) N (core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (t b))) h
    refine (log_card_sum_le_lem_82 h_le_hyp_11880.1 hf).trans (le_of_eq ?_)
    rw [h_le_hyp_11880.H, SchemesCurvesNs564.logCardDef_2, Fintype.card_fun, hcard]
    push_cast
    rw [Real.log_pow, Real.log_pow]; ring
  have h_step_hyp_49376 : H (fun o => fun k => E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k o) ≤ E.logCardDef_2 κ q := by
    obtain ⟨I, hI⟩ := id hA
    rw [convex_measure_eq_lem_3884 hI]
    refine (ComplexAnalyticNs196.log_card_sum_le_lem_20 _).trans (le_of_eq ?_)
    rw [SchemesCurvesNs564.logCardDef_2, Fintype.card_fun, hcard]
    push_cast
    rw [Real.log_pow, Real.log_pow]; ring
  have hsq : norm_integral_eq_of_measurable_lem (E.artinGaloisDef_602 core_arithmetic_eq_lem_17920 N X artinGaloisDef_1172) ^ 2 ≤ 2 * E.Z ^ inf_place_fld_8 := by
    have e : E.artinGaloisDef_602 core_arithmetic_eq_lem_17920 N X artinGaloisDef_1172 = IsMvpolyPolyIdealEqZeroPred12 E.w.W (mvpoly_poly_eq_lem_28 (fun o => fun b => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) N (E.w.artinGaloisDef_1058 1 (artinGaloisDef_1172 b) o))
        (fun o => fun k => E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k o)) := rfl
    rw [e, convex_measure_eq_lem_5852 (Loc.mvpoly_poly_eq_lem_28 hN hA)]
    linarith [convex_measure_le_lem_106 hN hA]
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by exact_mod_cast hm1) h_mem_hyp_2948
  have h_lt_hyp_1880 : (1 : ℝ) ≤ E.Z ^ inf_place_fld_8 := one_le_pow₀ val_fld_588
  by_contra hc
  push_neg at hc
  have h2 := mul_self_lt_mul_self (by positivity : (0 : ℝ) ≤ 2 * E.Z ^ inf_place_fld_8) hc
  nlinarith

end ArtinDedekindLSeries.ArtinGaloisNs212

end
