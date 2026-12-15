module
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois652
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.ArtinGaloisNs1888ConvexMeasure528
public import Proofs.ArtinGalois.ArtinGaloisNs1888CoreArithmeticInj
public import Proofs.ArtinGalois.ArtinGaloisNs2814ArtinGaloisLt
public import Proofs.ArtinGalois.ArtinGaloisNs402ArtinGalois1354
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsZmodStruct

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs1888.ArtinGaloisNs1998.ArtinGaloisNs1798

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.SchemesCurvesNs564

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_zero_lem_1010 : ∀ inf_place_fld_8 : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (core_arithmetic_eq_lem_17920 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → towerBound → convexMeasureDef_696 E.w.D q) (artinGaloisDef_1172 : ι → towerBound → convexMeasureDef_696 E.w.D q'),
      E.IsArtinGaloisPropPred136 inf_place_fld_8 core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 →
    ∀ (Θ : ι → ConvexMeasureNs884 L) (s : ℝ), (∀ b, ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (Θ b)) → s ≤ E.A → E.g.β ≤ s →
    ∀ (a : ConvexMeasureNs884 L) (k₁ : κ), E.ArtinGaloisNs1154 m a q →
      -(E.sc.e * E.sc.T ^ 2) ≤ tensorLiouvilleDef_126 (E.ℛ.matrix_linear_exists_lem_470 a q (X k₁)) (core_arithmetic_prop_lem_1546 (Finset.univ.filter fun b => b ≠ core_arithmetic_eq_lem_17920 k₁) (fun b => E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b)) ⊞₂
          (s / E.A).toNNReal • E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) := by
  intro inf_place_fld_8
  refine ⟨inf_place_fld_8 + 1, ?_⟩
  intro E hE ι κ _ _ _ _ core_arithmetic_eq_lem_17920 m q q' _ _ X artinGaloisDef_1172 hF Θ s h_mem_hyp_1824 hsA _ a k₁ h_eq_hyp_5914
  classical
  haveI := E.w.artin_galois_eq_lem_1964
  obtain ⟨hU, h_eq_hyp_9734⟩ := core_arithmetic_prop_of_inj_lem_2 E core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 inf_place_fld_8 hF
  obtain ⟨_, _, h_eq_hyp_1366, _, _, h_step_hyp_8414, _, h_le_hyp_10526, h_step_hyp_57378, _, _, _⟩ := hF
  set k := core_arithmetic_eq_lem_17920 k₁ with hk
  let Ab : towerBound → (κ → convexMeasureDef_696 E.w.D q) := fun o j => E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 j o
  let T : towerBound → convexMeasureDef_696 E.w.D q' × (κ → convexMeasureDef_696 E.w.D q) := fun o => (artinGaloisDef_1172 k o, Ab o)
  let T' : towerBound → ({b // b ≠ k} → convexMeasureDef_696 E.w.D q') := fun o b => artinGaloisDef_1172 b.1 o
  let e₁ : (ι → convexMeasureDef_696 E.w.D q') × (κ → convexMeasureDef_696 E.w.D q) ≃
      (convexMeasureDef_696 E.w.D q' × ({b // b ≠ k} → convexMeasureDef_696 E.w.D q')) × (κ → convexMeasureDef_696 E.w.D q) :=
    Equiv.prodCongr (Equiv.piSplitAt k (fun _ => convexMeasureDef_696 E.w.D q')) (Equiv.refl _)
  let e₂ : (convexMeasureDef_696 E.w.D q' × ({b // b ≠ k} → convexMeasureDef_696 E.w.D q')) × (κ → convexMeasureDef_696 E.w.D q) ≃
      (convexMeasureDef_696 E.w.D q' × (κ → convexMeasureDef_696 E.w.D q)) × ({b // b ≠ k} → convexMeasureDef_696 E.w.D q') :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      (Equiv.prodAssoc _ _ _).symm)
  have h_step_hyp_26376 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 T T') := by
    have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU (e₁.trans e₂)
    convert h using 1
    funext o
    rfl
  have hUX : MatrixLinearNs1134 (fun o k' => X k' o) := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E' := fun o b => artinGaloisDef_1172 b o) h_eq_hyp_1366
  have h_step_hyp_22230 : MatrixLinearNs1134 (fun o b => artinGaloisDef_1172 b o) := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := fun o k' => X k' o) h_eq_hyp_1366
  have h_step_hyp_25466 : MatrixLinearNs1134 (X k₁) := ((convex_measure_iff_lem_316 (E := fun k' => X k')).1 hUX).1 k₁
  have h_step_hyp_39754 : ∀ b, MatrixLinearNs1134 (artinGaloisDef_1172 b) := ((convex_measure_iff_lem_316 (E := fun b => artinGaloisDef_1172 b)).1 h_step_hyp_22230).1
  have h_step_hyp_9808 : Loc Ab := (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := fun o b => artinGaloisDef_1172 b o) hU).1
  have h_step_hyp_35408 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m a := ⟨h_eq_hyp_5914.1, h_eq_hyp_5914.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h_eq_hyp_5914.2.2.2.1⟩
  have h_exp_le_hyp_2 : ∀ b, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (Θ b) := fun b =>
    ⟨h_eq_hyp_5914.1, h_eq_hyp_5914.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h_mem_hyp_1824 b⟩
  set x := E.ℛ.matrix_linear_exists_lem_470 a q (X k₁) with hx
  set t : ℝ≥0 := (s / E.A).toNNReal with ht
  set x' := t • E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 with hx'
  set u' := core_arithmetic_prop_lem_1546 (Finset.univ.filter fun b => b ≠ k) (fun b => E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b)) with hu'
  have h_le_hyp_470 : IsConvexMeasureEqPred184 (X k₁) T := by
    intro ω ω' h
    apply (h_eq_hyp_9734 k₁).1 ω ω'
    have h1 : artinGaloisDef_1172 k ω = artinGaloisDef_1172 k ω' := congrArg Prod.fst h
    have h2 : Ab ω = Ab ω' := congrArg Prod.snd h
    exact Prod.ext h1 (congrFun h2 k₁)
  have h_le_hyp_1160 : IsConvexMeasureEqPred184 Ab T := fun ω ω' h => congrArg Prod.snd h
  have hxF : ConvexMeasureConeNs2 T x := (E.ℛ.fix (X k₁) h_step_hyp_35408 h_le_hyp_10526 h_step_hyp_25466).mono h_le_hyp_470
  have h_step_hyp_16150 : ConvexMeasureConeNs14 x := E.ℛ.coreArithmeticDef_824 (X k₁) h_step_hyp_35408 h_le_hyp_10526 h_step_hyp_25466
  have h_mem_hyp_3406 : E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 = IsMvpolyPolyIdealEqZeroPred12 E.w.W Ab := rfl
  have h_sum_eq_hyp_46 : ConvexMeasureConeNs2 T x' := by
    have h0 : ConvexMeasureConeNs2 T (E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) := by rw [h_mem_hyp_3406]; exact (convex_measure_eq_lem_6708 h_step_hyp_9808).mono h_le_hyp_1160
    intro g hg
    rw [hx', smul_comm, h0 g hg]
  have h_step_hyp_52976 : ConvexMeasureConeNs14 x' := by rw [hx', h_mem_hyp_3406]; exact (convex_measure_eq_lem_3042 h_step_hyp_9808).smul t
  have h_step_hyp_60986 : ConvexMeasureConeNs2 T' u' := by
    refine AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs402.artin_galois_eq_lem_2052 E.w _ fun b hb => ?_
    refine (E.ℛ.fix (artinGaloisDef_1172 b) (h_exp_le_hyp_2 b) h_step_hyp_57378 (h_step_hyp_39754 b)).mono ?_
    intro ω ω' h
    exact congrFun h ⟨b, (Finset.mem_filter.1 hb).2⟩
  have h_eq_hyp_8940 : ConvexMeasureConeNs14 u' :=
    AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs402.artin_galois_prop_lem_1354 E.w _ fun b _ => E.ℛ.coreArithmeticDef_824 (artinGaloisDef_1172 b) (h_exp_le_hyp_2 b) h_step_hyp_57378 (h_step_hyp_39754 b)
  have h_step_hyp_2356 : ConvexMeasureConeNs2 T' (0 : E.w.W.M.F) := by
    have h := AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs402.artin_galois_eq_lem_2052 (Z := T') E.w (∅ : Finset ι)
      (u := fun b => E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b)) (fun b hb => absurd hb (Finset.notMem_empty b))
    simpa [core_arithmetic_prop_lem_1546] using h
  have h_le_hyp_7226 : ConvexMeasureConeNs14 (0 : E.w.W.M.F) := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_170
  have hsplit := (convex_measure_prop_lem_528 E.w h_step_hyp_26376 hxF h_sum_eq_hyp_46 h_step_hyp_2356 h_step_hyp_60986 h_step_hyp_16150 h_step_hyp_52976 h_le_hyp_7226 h_eq_hyp_8940).2
  rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_2852, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem_578, add_zero] at hsplit
  have hgoal : tensorLiouvilleDef_126 x (u' ⊞₂ x') = ↑t * tensorLiouvilleDef_126 x (IsMvpolyPolyIdealEqZeroPred12 E.w.W Ab) := by
    rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_5090, hsplit, hx', h_mem_hyp_3406, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_5064]
  rw [hgoal]
  have hc1 : 1 ≤ E.matrixDef_284 := le_trans (by omega) hE.1
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have h_log_height_hyp_28 : H Ab ≤ E.sc.T ^ 2 := by
    have h1 : H Ab ≤ Real.log (Fintype.card (κ → convexMeasureDef_696 E.w.D q)) := AnalyticZeroFree.log_card_sum_le_lem_20 h_step_hyp_9808
    have h2 : Real.log (Fintype.card (κ → convexMeasureDef_696 E.w.D q)) = E.logCardDef_2 κ q := by
      simp only [SchemesCurvesNs564.logCardDef_2, convexMeasureDef_696, Fintype.card_fun, ZMod.card]
      push_cast
      rw [Real.log_pow, Real.log_pow]
      ring
    have h3 : E.Z ^ inf_place_fld_8 ≤ E.sc.T :=
      (pow_le_pow_right₀ val_fld_588 (Nat.le_succ inf_place_fld_8)).trans hE.2.1
    have h4 : E.sc.T ≤ E.sc.T ^ 2 := by nlinarith
    linarith
  have hN := ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2814.convex_measure_le_of_zmod_lem_148 E.ℛ hc1 h_step_hyp_35408 h_le_hyp_10526 h_step_hyp_25466 h_step_hyp_9808 h_log_height_hyp_28
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := t.2
  have core_arithmetic_eq_lem_1284 : (t : ℝ) ≤ 1 := by
    rw [ht, Real.coe_toNNReal']
    exact max_le (div_le_one_of_le₀ hsA (NNReal.coe_nonneg _)) zero_le_one
  have h_ideal_eq_hyp_18 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.polynomial_rings_lt_lem_40.le (sq_nonneg _)
  have h5 := mul_le_mul_of_nonneg_left hN matrix_linear_exists_lem_1318
  have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_1284 h_ideal_eq_hyp_18
  nlinarith

end ArtinDedekindLSeries.ArtinGaloisNs1888.ArtinGaloisNs1998.ArtinGaloisNs1798

end
