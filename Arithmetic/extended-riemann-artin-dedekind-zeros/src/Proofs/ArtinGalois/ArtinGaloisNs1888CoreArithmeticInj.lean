module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois652
public import Proofs.ArtinGalois.ArtinGaloisNs36ZmodIff8
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs1888

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem core_arithmetic_prop_of_inj_lem_2 (E : SchemesCurvesNs564 L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (core_arithmetic_eq_lem_17920 : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → towerBound → convexMeasureDef_696 E.w.D q)
    (artinGaloisDef_1172 : ι → towerBound → convexMeasureDef_696 E.w.D q') (inf_place_fld_8 : ℕ) (hF : E.IsArtinGaloisPropPred136 inf_place_fld_8 core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172) :
    MatrixLinearNs1134 (fun o => ((fun b => artinGaloisDef_1172 b o), fun k => E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k o)) ∧
    ∀ k : κ, IsConvexMeasureEqPred184 (X k) (mvpoly_poly_eq_lem_28 (artinGaloisDef_1172 (core_arithmetic_eq_lem_17920 k)) (E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k)) ∧
      card_abs_prod_le_lem (fun o => E.w.artinGaloisDef_1058 1 (X k) o ≠ E.w.artinGaloisDef_1058 1 (artinGaloisDef_1172 (core_arithmetic_eq_lem_17920 k)) o + E.w.artinGaloisDef_1058 1 (E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k) o) ≤
        E.sc.τ / 32 ∧
      ∀ r : ℕ, card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r (X k) o ≠ E.tensor_liouville_le_lem_2 r (artinGaloisDef_1172 (core_arithmetic_eq_lem_17920 k)) o + E.tensor_liouville_le_lem_2 r (E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k) o) ≤
        E.sc.τ / 32 := by
  obtain ⟨-, -, hU, -, -, -, -, -, -, h_diff_hyp_96, -, -⟩ := hF
  have hA : ∀ k o, E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k o =
      X k o + zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) q (-core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (artinGaloisDef_1172 (core_arithmetic_eq_lem_17920 k) o)) := fun _ _ => rfl
  refine ⟨?_, fun k => ?_⟩
  ·
    let s : (ι → convexMeasureDef_696 E.w.D q') → κ → convexMeasureDef_696 E.w.D q :=
      fun coreArithmeticDef_2134 k => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) q (-core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (coreArithmeticDef_2134 (core_arithmetic_eq_lem_17920 k)))
    let e : (κ → convexMeasureDef_696 E.w.D q) × (ι → convexMeasureDef_696 E.w.D q') ≃ (ι → convexMeasureDef_696 E.w.D q') × (κ → convexMeasureDef_696 E.w.D q) :=
      { toFun := fun p => (p.2, p.1 + s p.2)
        invFun := fun p => (p.2 - s p.1, p.1)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU e
  · have h_step_hyp_18170 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (X k) (artinGaloisDef_1172 (core_arithmetic_eq_lem_17920 k))) := by
      have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU
        ((Equiv.prodCongr (Equiv.piSplitAt k fun _ => convexMeasureDef_696 E.w.D q)
          (Equiv.piSplitAt (core_arithmetic_eq_lem_17920 k) fun _ => convexMeasureDef_696 E.w.D q')).trans (Equiv.prodProdProdComm _ _ _ _))
      exact CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h
    have hB : ∀ c : convexMeasureDef_696 E.w.D q', coreArithmeticDef_548 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) ((fun c => -core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) c) c) ≤ q' := by
      intro c
      have h := core_arithmetic_lt_lem_790 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) c
      have he : coreArithmeticDef_548 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (-core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) c) = coreArithmeticDef_548 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) c) := by
        unfold coreArithmeticDef_548; simp
      simp only [he]
      omega
    obtain ⟨-, hpr⟩ := ArtinDedekindLSeries.ArtinGaloisNs36.card_ne_lem_4 (X k) (artinGaloisDef_1172 (core_arithmetic_eq_lem_17920 k)) h_step_hyp_18170 (fun c => -core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) c) hB
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : card_abs_prod_le_lem (fun o => E.w.artinGaloisDef_1058 1 (X k) o ≠ E.w.artinGaloisDef_1058 1 (artinGaloisDef_1172 (core_arithmetic_eq_lem_17920 k)) o + E.w.artinGaloisDef_1058 1 (E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k) o) =
        card_abs_prod_le_lem (fun o => E.w.artinGaloisDef_1058 1 (E.w.zmodDef_188 1 (X k) ((fun c => -core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) c) ∘ artinGaloisDef_1172 (core_arithmetic_eq_lem_17920 k))) o ≠
          E.w.artinGaloisDef_1058 1 (X k) o + (fun c => -core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) c) (artinGaloisDef_1172 (core_arithmetic_eq_lem_17920 k) o)) := by
      refine CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun o => ?_
      change _ ≠ _ ↔ E.w.artinGaloisDef_1058 1 (E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k) o ≠ _
      constructor <;> intro h h' <;> apply h <;> linear_combination -h'
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    have supp_coeff_le_of_mvpoly_poly_lem_80 : (Fintype.card E.w.D : ℝ) * q' / q ≤ E.sc.τ / 32 := by
      rw [div_le_iff₀ polynomial_rings_eq_lem_1442]; linarith
    have h_eq_hyp_1670 := matrix_linear_eq_of_mvpoly_poly_lem_12 ▸ hpr.trans supp_coeff_le_of_mvpoly_poly_lem_80
    refine ⟨?_, h_eq_hyp_1670, fun r => ?_⟩
    · intro ω ω' h
      have h1 : artinGaloisDef_1172 (core_arithmetic_eq_lem_17920 k) ω = artinGaloisDef_1172 (core_arithmetic_eq_lem_17920 k) ω' := congrArg Prod.fst h
      have h2 : E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k ω = E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k ω' := congrArg Prod.snd h
      have key : ∀ o, X k o = E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k o - zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) q (-core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (artinGaloisDef_1172 (core_arithmetic_eq_lem_17920 k) o)) :=
        fun o => by rw [hA, add_sub_cancel_right]
      rw [key ω, key ω', h2, h1]
    · refine le_trans (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_iff_lem_124 ?_) h_eq_hyp_1670
      intro o h h'
      apply h
      show zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (E.P ^ r) (E.w.artinGaloisDef_1058 1 (X k) o) =
        zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (E.P ^ r) (E.w.artinGaloisDef_1058 1 (artinGaloisDef_1172 (core_arithmetic_eq_lem_17920 k)) o) +
          zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (E.P ^ r) (E.w.artinGaloisDef_1058 1 (E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k) o)
      rw [h', combinatorics_graph_eq_lem_3650]

end ArtinDedekindLSeries.ArtinGaloisNs1888

end
