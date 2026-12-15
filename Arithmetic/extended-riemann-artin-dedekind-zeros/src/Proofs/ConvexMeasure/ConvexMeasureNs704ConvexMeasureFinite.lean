module

public import Proofs.CoreArithmetic.ArtinGaloisNs748CompMatrixEq1338
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExactPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748.ConvexMeasureNs704

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748.Closed2

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : TensorLiouvilleNs6 𝔽 O M P 𝔓)

theorem convex_measure_finite_lem_12 {Λ : B.T.Sub Unit} (h : CoreArithmeticValuesNs B.T Λ) (a : ℝ) :
    ∃ φ : ℝ, ∀ z : M.F, (Set.range z.step).Finite → ConvexMeasureExactNs z a →
      B.T.Bounded2 ((B.core_arithmetic_prop_lem_1400 Λ h).norm_iff_lem.nu_2 z).pt.1 φ := by
  set v := (B.core_arithmetic_prop_lem_1400 Λ h).norm_iff_lem with core_arithmetic_eq_lem_15176
  refine ⟨2 * a + IsMvpolyPolyCardExistsPred10 h, fun z hfin hz => ?_⟩
  have h_step_hyp_12022 : Λ ∈ B.T.C Unit := B.T.prop_fld_1106 _ h.1
  have h_step_hyp_752 : B.T.o ∈ B.T.C Unit := by
    have h0 : B.T.o.pow Unit ∈ B.T.C Unit := PlacedTensorLiouville.Closed2.convex_measure_le_lem_3976
    simpa [PlacedTensorLiouville.Closed2.matrix_mem_lem_262] using h0
  have h_eq_hyp_2112 := v.prop_fld_572 z hfin
  have h_mem_hyp_2730 : ∀ S, v.IsPolynomialRingsExistsPred102 S ∈ B.T.C Unit := fun S => (v.pure S).1
  have h_le_hyp_10794 : ∀ S, v.IsPolynomialRingsExistsPred102 S ≤ v.T.o := fun S => by
    simpa [PlacedTensorLiouville.Closed2.matrix_mem_lem_262] using (v.pure S).2.1
  have h_step_hyp_27468 : (v.val_fld_6074 z).pt.1 ∈ B.T.L Unit := (v.val_fld_6074 z).pt.2
  have hXC : (v.val_fld_6074 z).pt.1 ∈ B.T.C Unit := B.T.prop_fld_1106 _ h_step_hyp_27468
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : B.T.tensorPower a Λ ≤ (v.val_fld_6074 z).pt.1 := by
    apply h_eq_hyp_2112.1
    refine ⟨-a, ?_⟩
    dsimp only
    rw [hz.1, v.core_arithmetic_eq_lem_14748, neg_neg]
    rfl
  have mvpoly_poly_ideal_exists_lem_42 : (v.val_fld_6074 z).pt.1 ≤ B.T.tensorPower (-a) Λ := by
    apply h_eq_hyp_2112.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : a < β
    · rw [hz.2 β hβ, v.matrix_eq_lem_1346]
      change B.T.tensorPower (-β) ⊥ ≤ B.T.tensorPower (-a) Λ
      rw [PlacedTensorLiouville.Closed2.convex_measure_mem_lem_446]
      exact bot_le
    · push_neg at hβ
      change B.T.tensorPower (-β) (v.IsPolynomialRingsExistsPred102 (z.step β)) ≤ B.T.tensorPower (-a) Λ
      exact ((PlacedTensorLiouville.Closed2.submodule_abs_le_lem_32 (-β) (h_mem_hyp_2730 _) h_step_hyp_12022).2 (h_le_hyp_10794 _)).trans
        (PlacedTensorLiouville.Closed2.convex_measure_le_lem_3892 (by linarith) h_step_hyp_12022)
  have hY : (v.nu_2 z).pt.1 = B.T.tensorPower z.integrable_integral_eq_of_tendsto_lem (v.val_fld_6074 z).pt.1 := v.convex_measure_eq_lem_2114 z
  have hm := abs_le.1 (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureExactNs.abs_le_lem_2132 hz v.convex_measure_eq_lem_1214).2
  have hΛ := convex_measure_mem_lem_90 h
  rw [hY]
  refine ⟨?_, ?_⟩
  · calc B.T.tensorPower (2 * a + IsMvpolyPolyCardExistsPred10 h) B.T.o ≤ B.T.tensorPower (z.integrable_integral_eq_of_tendsto_lem + a + IsMvpolyPolyCardExistsPred10 h) B.T.o :=
          PlacedTensorLiouville.Closed2.convex_measure_le_lem_3892 (by linarith) h_step_hyp_752
      _ = B.T.tensorPower z.integrable_integral_eq_of_tendsto_lem (B.T.tensorPower a (B.T.tensorPower (IsMvpolyPolyCardExistsPred10 h) B.T.o)) := by
          rw [PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 _ _ h_step_hyp_752, PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 _ _ (B.T.submodule_lt_lem_10 _ _ h_step_hyp_752)]
      _ ≤ B.T.tensorPower z.integrable_integral_eq_of_tendsto_lem (B.T.tensorPower a Λ) :=
          (PlacedTensorLiouville.Closed2.submodule_abs_le_lem_32 _ (B.T.submodule_lt_lem_10 _ _ (B.T.submodule_lt_lem_10 _ _ h_step_hyp_752)) (B.T.submodule_lt_lem_10 _ _ h_step_hyp_12022)).2
            ((PlacedTensorLiouville.Closed2.submodule_abs_le_lem_32 _ (B.T.submodule_lt_lem_10 _ _ h_step_hyp_752) h_step_hyp_12022).2 hΛ.1)
      _ ≤ B.T.tensorPower z.integrable_integral_eq_of_tendsto_lem (v.val_fld_6074 z).pt.1 :=
          (PlacedTensorLiouville.Closed2.submodule_abs_le_lem_32 _ (B.T.submodule_lt_lem_10 _ _ h_step_hyp_12022) hXC).2 polynomial_rings_le_of_mvpoly_poly_lem_152
  · calc B.T.tensorPower z.integrable_integral_eq_of_tendsto_lem (v.val_fld_6074 z).pt.1 ≤ B.T.tensorPower z.integrable_integral_eq_of_tendsto_lem (B.T.tensorPower (-a) Λ) :=
          (PlacedTensorLiouville.Closed2.submodule_abs_le_lem_32 _ hXC (B.T.submodule_lt_lem_10 _ _ h_step_hyp_12022)).2 mvpoly_poly_ideal_exists_lem_42
      _ ≤ B.T.tensorPower z.integrable_integral_eq_of_tendsto_lem (B.T.tensorPower (-a) (B.T.tensorPower (-IsMvpolyPolyCardExistsPred10 h) B.T.o)) :=
          (PlacedTensorLiouville.Closed2.submodule_abs_le_lem_32 _ (B.T.submodule_lt_lem_10 _ _ h_step_hyp_12022) (B.T.submodule_lt_lem_10 _ _ (B.T.submodule_lt_lem_10 _ _ h_step_hyp_752))).2
            ((PlacedTensorLiouville.Closed2.submodule_abs_le_lem_32 _ h_step_hyp_12022 (B.T.submodule_lt_lem_10 _ _ h_step_hyp_752)).2 hΛ.2)
      _ = B.T.tensorPower (z.integrable_integral_eq_of_tendsto_lem + -a + -IsMvpolyPolyCardExistsPred10 h) B.T.o := by
          rw [PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 _ _ h_step_hyp_752, PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 _ _ (B.T.submodule_lt_lem_10 _ _ h_step_hyp_752)]
      _ ≤ B.T.tensorPower (-(2 * a + IsMvpolyPolyCardExistsPred10 h)) B.T.o := PlacedTensorLiouville.Closed2.convex_measure_le_lem_3892 (by linarith) h_step_hyp_752

end ArtinDedekindLSeries.ArtinGaloisNs748.ConvexMeasureNs704
