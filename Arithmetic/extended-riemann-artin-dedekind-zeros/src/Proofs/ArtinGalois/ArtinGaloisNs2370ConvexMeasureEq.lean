module

public import Proofs.ArtinGalois.ArtinGaloisNs1214CoreArithmetic1216
public import Proofs.ArtinGalois.ArtinGaloisNs776ArtinGaloisEqPart2
public import Proofs.ArtinGalois.ArtinGaloisNs776ArtinGaloisEq
public import Proofs.ConvexMeasure.ArtinGaloisNs776ConvexMeasureLe
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGaloisEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeBoxConvexMeasureLe
public import Proofs.ArtinGalois.QuantitativeZmodEventually12

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214.ArtinGaloisNs2370
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem convex_measure_eq_lem_7016 (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) {Γ : Type} (Z : towerBound → Γ) : ConvexMeasureConeNs2 Z (0 : w.W.M.F) :=
  fun g _ => convex_measure_eq_zero_lem_972 g

private theorem artin_galois_eq_zero_lem_894 (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) : ConvexMeasureConeNs14 (0 : w.W.M.F) :=
  AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2768.combinatorics_graph_eq_lem_170 w

private theorem abs_exists_lem_22 {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} (x : w.W.M.F) : tensorLiouvilleDef_126 (0 : w.W.M.F) x = 0 := by
  simp [tensorLiouvilleDef_126, norm_integral_eq_of_measurable_lem, dist_comm]

theorem abs_le_lem_114 (hH : Quantitative.IsExpGaloisExistsPred L) : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs662,
    |tensorLiouvilleDef_126 F.B (coreArithmeticDef_1216 F 0) - sumDef_634 F.m' (E.convex_measure_ne_zero_lem_166 F.v) (F.e 0)| ≤ E.sc.e * E.sc.T ^ 2 := by
  classical
  refine ⟨2, fun E h_step_hyp_2238 F => ?_⟩
  have norm_le_lem_26 : 2 ≤ E.matrixDef_284 := h_step_hyp_2238.1
  have hc : 1 ≤ E.matrixDef_284 := le_trans (by norm_num) norm_le_lem_26
  have hm' : 1 ≤ F.m' := le_trans F.prop_fld_1336 F.combinatorics_graph_le_lem_680
  have h_mem_hyp_1824 : ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m' (E.convex_measure_ne_zero_lem_166 F.v) := fun τ => by
    obtain ⟨h1, h2, h3⟩ := F.artin_galois_le_lem_3760.2.2.2.1 τ
    exact ⟨⟨h1.1, h1.2.1, h1.2.2.1, fun k hk => h1.2.2.2 k (le_trans F.combinatorics_graph_le_lem_680 hk)⟩, h2, h3⟩
  have core_arithmetic_prop_lem_2528 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m' (E.convex_measure_ne_zero_lem_166 F.v) :=
    ⟨hm', F.prop_fld_2122, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h_mem_hyp_1824⟩
  have hte : ∀ j, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m' (F.e j) := fun j =>
    ⟨hm', F.prop_fld_2122, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, ArtinGaloisNs776.convex_measure_le_lem_2688 F j⟩
  have polynomial_rings_eq_lem_1442 : ConvexMeasureNs1540 E.w E.sc F.m' (F.S.N 0) := F.adm 0 (Nat.zero_le _)
  have h_step_hyp_61424 : MatrixLinearNs1134 (F.X.X 0) := by
    have h := F.X.matrix_linear_eq_of_zmod_lem_106 0 (Nat.zero_le _)
    have h1 := ((convex_measure_iff_lem_102.1 h).2.1)
    have h2 := (convex_measure_iff_lem_102.1 h1).1
    exact (convex_measure_iff_lem_316 (E := fun (i : Fin (F.S.r + 1 - 0)) => F.X.X (0 + (i : ℕ)))).1 h2 |>.1 ⟨0, by omega⟩
  have key : tensorLiouvilleDef_126 F.B (coreArithmeticDef_1216 F 0) = tensorLiouvilleDef_126 F.B (E.ℛ.matrix_linear_exists_lem_470 (F.e 0) (F.S.N 0) (F.X.X 0)) := by
    rcases Nat.eq_zero_or_pos F.r with hr | hr
    · have hS : F.S.r = 0 := F.r_eq.trans hr
      have h_step_hyp_16344 : coreArithmeticDef_1216 F 0 = 0 := by
        have : IsEmpty (Fin F.S.r) := by rw [hS]; infer_instance
        simp [coreArithmeticDef_1216, SchemesCurvesNs564.artinGaloisDef_332, Finset.univ_eq_empty, core_arithmetic_prop_lem_1546]
      have he : F.e 0 = 0 := ArtinGaloisNs776.convex_measure_eq_zero_lem_30 F (by omega)
      rw [h_step_hyp_16344, he, E.ℛ.zero]
    · rw [ArtinGaloisNs776.artin_galois_eq_lem_7180 F (k := 0) (IsCoreArithmeticLePred110 := 0) hr (Or.inl rfl)]
      set absDef_552 : ∀ α : Option (ArtinGaloisNs776.Spec 0 F.S.r ⊕ Unit), towerBound → convexMeasureDef_696 E.w.D (F.S.N (ArtinGaloisNs776.nat_deg_exists_lem_2 0 F.S.r α)) :=
        fun α => ArtinGaloisNs776.artinGaloisDef_864 F 0 (ArtinGaloisNs776.nat_deg_exists_lem_2 0 F.S.r α) with h_fin_place_prod_eq_hyp_2
      have matrix_eq_zero_lem_168 : MatrixLinearNs1134 (fun o α => absDef_552 α o) := by
        have h3 := ArtinGaloisNs776.artin_galois_eq_lem_598 F hr
        have hp := convex_measure_iff_lem_102.1 h3
        have hN := ArtinGaloisNs776.inj_eq_lem_580 F hr
        have hind := hp.2.2.mono (Y' := fun ω (γ : ArtinGaloisNs776.Spec 0 F.S.r ⊕ Unit) => ArtinGaloisNs776.combinatoricsGraphDef_338 F 0 γ ω)
          (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (by
          intro ω ω' h
          have h1 : ArtinGaloisNs776.T₀ F 0 ω = ArtinGaloisNs776.T₀ F 0 ω' := congrArg Prod.fst h
          have h2 : F.X.X (0 + 1) ω = F.X.X (0 + 1) ω' := congrArg Prod.snd h
          funext γ
          beta_reduce
          rcases γ with (i | i) | ⟨⟩
          · exact i.elim0
          · rw [ArtinGaloisNs776.artin_galois_eq_lem_5114]
            exact congrFun (congrArg Prod.snd h1) i
          · rw [ArtinGaloisNs776.artin_galois_lt_lem_194]
            exact h2)
        have h_step_hyp_18170 := convex_measure_iff_lem_102.2 ⟨hp.1, hN, hind⟩
        have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_18170
          (Equiv.piOptionEquivProd (β := fun α => convexMeasureDef_696 E.w.D (F.S.N (ArtinGaloisNs776.nat_deg_exists_lem_2 0 F.S.r α)))).symm
        convert h using 2 with ω
        funext α
        cases α with
        | none =>
          simp only [h_fin_place_prod_eq_hyp_2, ArtinGaloisNs776.artinGaloisDef_864, ArtinGaloisNs776.nat_deg_exists_lem_2]
          rfl
        | some γ => rfl
      have hU : ∀ α, MatrixLinearNs1134 (absDef_552 α) := fun α => ((convex_measure_iff_lem_316 (E := absDef_552)).1 matrix_eq_zero_lem_168).1 α
      have hadm : ∀ α, ConvexMeasureNs1540 E.w E.sc F.m' (F.S.N (ArtinGaloisNs776.nat_deg_exists_lem_2 0 F.S.r α)) := fun α =>
        F.adm _ (ArtinGaloisNs776.core_arithmetic_le_lem_4280 F hr α)
      set y : ∀ α : Option (ArtinGaloisNs776.Spec 0 F.S.r ⊕ Unit), E.w.W.M.F := fun α =>
        E.ℛ.matrix_linear_exists_lem_470 (F.e (ArtinGaloisNs776.nat_deg_exists_lem_2 0 F.S.r α)) (F.S.N (ArtinGaloisNs776.nat_deg_exists_lem_2 0 F.S.r α)) (absDef_552 α) with hy
      set y' : ∀ α : Option (ArtinGaloisNs776.Spec 0 F.S.r ⊕ Unit), E.w.W.M.F := fun α =>
        if α = none then F.B else 0 with hy'
      have h_le_hyp_11940 : absDef_552 none = F.X.X 0 := by simp [h_fin_place_prod_eq_hyp_2, ArtinGaloisNs776.artinGaloisDef_864, ArtinGaloisNs776.nat_deg_exists_lem_2]
      have hB : F.B = core_arithmetic_prop_lem_1546 Finset.univ y' := by
        rw [AnalyticZeroFree.convex_measure_eq_lem_4108 Finset.univ y' (j := none) (Finset.mem_univ _)]
        · simp [hy']
        · intro i _ hi; simp [hy', hi]
      have h_le_hyp_5110 : ∀ α, ConvexMeasureConeNs14 (y α) := fun α => E.ℛ.coreArithmeticDef_824 (absDef_552 α) (hte _) (hadm α) (hU α)
      have polynomial_rings_eq_lem_5492 : ∀ α, ConvexMeasureConeNs2 (absDef_552 α) (y α) := fun α => E.ℛ.fix (absDef_552 α) (hte _) (hadm α) (hU α)
      have hBN : ConvexMeasureConeNs14 F.B := E.ℛ.coreArithmeticDef_824 (F.X.X 0) core_arithmetic_prop_lem_2528 polynomial_rings_eq_lem_1442 h_step_hyp_61424
      have core_arithmetic_eq_lem_21894 : ConvexMeasureConeNs2 (absDef_552 none) F.B := by rw [h_le_hyp_11940]; exact E.ℛ.fix (F.X.X 0) core_arithmetic_prop_lem_2528 polynomial_rings_eq_lem_1442 h_step_hyp_61424
      have h_step_hyp_2996 : ∀ α, ConvexMeasureConeNs14 (y' α) := fun α => by
        by_cases h : α = none
        · simp only [hy', h, if_true]; exact hBN
        · simp only [hy', h, if_false]; exact artin_galois_eq_zero_lem_894 E.w
      have h_step_hyp_54724 : ∀ α, ConvexMeasureConeNs2 (absDef_552 α) (y' α) := fun α => by
        by_cases h : α = none
        · subst h; simp only [hy', if_true]; exact core_arithmetic_eq_lem_21894
        · simp only [hy', h, if_false]; exact convex_measure_eq_lem_7016 E.w _
      have hsum := ArtinDedekindLSeries.ArtinGaloisNs36.sum_mem_lem_1902 matrix_eq_zero_lem_168 y' y h_step_hyp_2996 h_le_hyp_5110 h_step_hyp_54724 polynomial_rings_eq_lem_5492
      have h_eq_hyp_1666 : (core_arithmetic_prop_lem_1546 Finset.univ fun α : Option (ArtinGaloisNs776.Spec 0 F.S.r ⊕ Unit) =>
          E.ℛ.matrix_linear_exists_lem_470 (F.e (ArtinGaloisNs776.nat_deg_exists_lem_2 0 F.S.r α)) (F.S.N (ArtinGaloisNs776.nat_deg_exists_lem_2 0 F.S.r α))
            (ArtinGaloisNs776.artinGaloisDef_864 F 0 (ArtinGaloisNs776.nat_deg_exists_lem_2 0 F.S.r α))) = core_arithmetic_prop_lem_1546 Finset.univ y := rfl
      rw [h_eq_hyp_1666]
      conv_lhs => rw [hB]
      rw [hsum, Fintype.sum_option]
      have h_prod_mem_hyp_4 : ∑ a : ArtinGaloisNs776.Spec 0 F.S.r ⊕ Unit, tensorLiouvilleDef_126 (y' (some a)) (y (some a)) = 0 := by
        apply Finset.sum_eq_zero
        intro a _
        simp only [hy', Option.some_ne_none, if_false]
        exact abs_exists_lem_22 _
      rw [h_prod_mem_hyp_4, add_zero]
      simp only [hy', if_true, hy]
      rw [h_le_hyp_11940]
      rfl
  rw [key]
  exact ArtinDedekindLSeries.ArtinGaloisNs36.abs_le_lem_436 (R := E.ℛ) hc norm_le_lem_26 core_arithmetic_prop_lem_2528 (hte 0) polynomial_rings_eq_lem_1442 h_step_hyp_61424

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214.ArtinGaloisNs2370

end
