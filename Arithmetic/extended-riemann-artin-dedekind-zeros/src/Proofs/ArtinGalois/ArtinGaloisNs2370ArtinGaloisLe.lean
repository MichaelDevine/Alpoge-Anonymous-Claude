module

public import Proofs.ArtinGalois.ArtinGaloisNs1214CoreArithmetic1216
public import Proofs.ArtinGalois.ArtinGaloisNs1050ArtinGaloisEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214.ArtinGaloisNs2370
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_3308 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs662,
    (E.A : ℝ) * tensorLiouvilleDef_126 F.B (coreArithmeticDef_1216 F 0) ≤ E.S.b F.B (E.S.nu_2 (E.A • coreArithmeticDef_1216 F 0)) := by
  refine ⟨0, fun E _ F => ?_⟩
  have h_eq_hyp_5914 := F.artin_galois_le_lem_3760
  have h_eq_hyp_1204 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m (E.convex_measure_ne_zero_lem_166 F.v) :=
    ⟨h_eq_hyp_5914.1, h_eq_hyp_5914.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h_eq_hyp_5914.2.2.2.1⟩
  have hu0 := F.X.matrix_linear_eq_of_zmod_lem_106 0 (Nat.zero_le _)
  have hu1 : MatrixLinearNs1134 fun ω => ((fun i : Fin (F.S.r + 1 - 0) => F.X.X (0 + (i : ℕ)) ω), F.X.U ω) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := fun ω (i : Fin 0) => F.X.X' (i : ℕ) ω) hu0
  have hu2 : MatrixLinearNs1134 fun ω (i : Fin (F.S.r + 1 - 0)) => F.X.X (0 + (i : ℕ)) ω :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E' := F.X.U) hu1
  have hu3 := (convex_measure_iff_lem_316
    (E := fun (i : Fin (F.S.r + 1 - 0)) ω => F.X.X (0 + (i : ℕ)) ω)).1 hu2 |>.1 ⟨0, by omega⟩
  have hunif : MatrixLinearNs1134 (F.X.X 0) := by simpa using hu3
  have hn : ConvexMeasureConeNs14 F.B := E.ℛ.coreArithmeticDef_824 (F.X.X 0) h_eq_hyp_1204 h_eq_hyp_5914.2.2.2.2 hunif
  have hB : F.B.integrable_integral_eq_of_tendsto_lem = 0 := ArtinGaloisNs1050.artin_galois_eq_zero_lem_352 E.w.toExt hn
  have key := (E.S.norm_iff_lem.convex_measure_eq_zero_lem_526 F.B (E.A • coreArithmeticDef_1216 F 0)).1
  rw [ArtinGaloisNs1050.artin_galois_eq_lem_1116 E.w.toExt hB, convex_measure_eq_lem_5064] at key
  exact key

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214.ArtinGaloisNs2370

end
