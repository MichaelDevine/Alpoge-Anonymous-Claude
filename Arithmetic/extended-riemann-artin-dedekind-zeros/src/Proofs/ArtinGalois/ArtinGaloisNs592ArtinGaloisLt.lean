module
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisNe
public import Proofs.ConvexMeasure.ArtinGaloisNs2494ConvexMeasureLt
public import Proofs.ArtinGalois.ArtinGaloisNs402ArtinGalois1354

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs592
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_lt_lem_424 (E : SchemesCurvesNs564 L) : (0 : ℝ) < E.A := by
  have hβ := E.g.val_fld_5168
  have IsConvexMeasureExistsPred82 : (0 : ℝ) < E.Z := by linarith [E.prop_fld_1142]
  show (0 : ℝ) < ((E.g.β * E.Z).toNNReal : ℝ)
  rw [Real.coe_toNNReal _ (mul_pos hβ IsConvexMeasureExistsPred82).le]
  exact mul_pos hβ IsConvexMeasureExistsPred82

theorem artin_galois_eq_lem_3682 (E : SchemesCurvesNs564 L) (F : E.ArtinGaloisNs3050) : E.ArtinGaloisNs1154 F.m F.c F.q := by
  have hr := F.r_le
  refine ⟨F.prop_fld_1336, F.m_le_n, F.prop_fld_72, ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_prop_lem_1750 E ?_ ?_ ?_, F.adm⟩
  · intro τ j k
    unfold SchemesCurvesNs564.IsArtinGaloisLtPred38
    split_ifs
    · exact zero_le_one
    · exact Real.toNNReal_le_one.2 ((div_le_one (artin_galois_lt_lem_424 E)).2 (F.prop_fld_866 k))
    · exact zero_le_one
  · intro τ j k
    unfold SchemesCurvesNs564.IsArtinGaloisLtPred38
    split_ifs
    all_goals first
      | exact le_rfl
      | exact bot_le
      | exact Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (F.val_fld_1466 (Nat.le_succ k)) (artin_galois_lt_lem_424 E).le)
      | (rename_i ha hb; exact absurd ⟨ha.1, ha.2.1, by omega⟩ hb)
  · intro τ j k hk
    unfold SchemesCurvesNs564.IsArtinGaloisLtPred38
    split_ifs with h0 h1
    · rfl
    · exact absurd h1.2.2 (by omega)
    · rfl

theorem artin_galois_ne_lem_162 (E : SchemesCurvesNs564 L) (F : E.ArtinGaloisNs3050) (w : Fin F.M → ℝ≥0) (j : Fin F.M) (hw : w j = 0) :
    ConvexMeasureConeNs2 (fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.CombinatoricsGraphNs270 i.1 ω)) (F.CoreArithmeticNs1612 w) := by
  obtain ⟨-, -, h_step_hyp_7792, -⟩ := artin_galois_prop_lem_638 F
  have hc := artin_galois_eq_lem_3682 E F
  have hT : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m F.c := ⟨hc.1, hc.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, hc.2.2.2.1⟩
  refine AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs402.artin_galois_eq_lem_2052 E.w Finset.univ fun i _ => ?_
  by_cases hij : i = j
  · subst hij
    rw [hw, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
    exact Chain2.zmod_eventually_lem_12 _
  · refine ConvexMeasureNs1908.convex_measure_eq_lem_7566 ?_ (w i)
    refine (E.ℛ.fix (E.mvpoly_poly_deriv_exists_lem_52 F.X (F.CombinatoricsGraphNs270 i)) hT F.adm (h_step_hyp_7792 i)).mono ?_
    intro ω ω' h
    have h1 : F.X ω = F.X ω' := congrArg Prod.fst h
    have h3 : F.CombinatoricsGraphNs270 i ω = F.CombinatoricsGraphNs270 i ω' := congrFun (congrArg Prod.snd h) ⟨i, hij⟩
    exact congrArg₂ (fun (a : convexMeasureDef_696 E.w.D F.q) (b : convexMeasureDef_696 E.w.D F.q₁) j => a j + (((b j).val : ℕ) : ZMod F.q)) h1 h3

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs592

end
