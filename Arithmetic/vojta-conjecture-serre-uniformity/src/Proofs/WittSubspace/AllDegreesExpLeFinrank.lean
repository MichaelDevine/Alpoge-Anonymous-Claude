import Proofs.CombinatoricsGraph.ArtinGaloisNs80QuotientIdeal148
import Proofs.CombinatoricsGraph.CombinatoricsGraphShiftNShiftInfPlaceFinrank
import Proofs.PolynomialRings.PolynomialRingsNs2298PolynomialRingsEq
import Proofs.WittSubspace.AllDegreesFormHelpersPolynomialRingsLe
import Proofs.AbelianHeights.AllDegreesFormFinrankLe206

noncomputable section
namespace Arithmetic2.IntegralPoints.AllDegrees
open NumberField Polynomial Arithmetic2.IntegralPoints.ArtinGaloisNs80 Arithmetic2.IntegralPoints.AllDegrees.ArtinGaloisNs80
open WittSubspaceNs70 (logHeightFinrankDef_2)
open AllDegreesForm (finrankLogDef_14)

theorem exp_le_of_finrank_lem {F : Type} [Field F] [NumberField F] {j : ℕ}
    (hj : j ≤ Module.finrank ℚ F) : 2 * ((j : ℝ) + 1) ≤ Real.exp (2 * finrankLogDef_14 F) := by
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_lt_hyp_1456 : (j : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast hj
  have diff_on_diff_exists_lem_8 := Real.log_nonneg core_arithmetic_eq_lem_3242
  have hr := AllDegreesForm.log_le_lem_1510 F
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have matrix_linear_eq_lem_6442 : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  calc 2 * ((j : ℝ) + 1) ≤ 4 * Module.finrank ℚ F := by linarith
    _ ≤ Real.exp 2 * Real.exp (Real.log (Module.finrank ℚ F)) := by
        rw [Real.exp_log (by linarith)]
        exact mul_le_mul_of_nonneg_right matrix_linear_eq_lem_6442 (by linarith)
    _ = Real.exp (2 + Real.log (Module.finrank ℚ F)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (2 * finrankLogDef_14 F) := by
        refine Real.exp_le_exp.2 ?_
        unfold finrankLogDef_14
        linarith

theorem core_arithmetic_eq_lem_21622 : ArtinGaloisNs80 := by
  intro a N l F _ _ G s t hD hirr hat
  classical
  have IsPolyCoeffNatDegLePred6 := hD.shape.deg
  have hN2 := hD.N2
  have polynomial_rings_lt_lem_106 := hD.a1
  have hN1 : 1 ≤ N := by omega
  have hD1 : Data2 a N 0 (wittSubspaceDef_454 (l : F) G) := deriv_eq_lem_218 hD
  have polynomial_rings_eq_lem_2194 : D.linearRecurrenceDef_156 (wittSubspaceDef_454 (l : F) G) t (s + l * t) = 0 := by rw [combinatorics_graph_ne_zero_lem_346]; exact hat
  have h_irred_hyp_90 := irred_prop_lem_4 (algebraMap F (AlgebraicClosure F)) hirr (l : F)
  obtain ⟨j, h_lt_hyp_170, -, hw⟩ := Arithmetic2.D.CombinatoricsGraphShiftNs.log_sum_ne_zero_lem t (1 : F[X]) one_ne_zero
  have h_le_hyp_14872 : j ≤ Module.finrank ℚ F := by simpa using h_lt_hyp_170
  obtain ⟨m, y, hm0, hlm, hy⟩ := AllDegreesForm.witt_subspace_eq_lem_2962 F ((_ : ℕ) × ℕ)
    (G.support.sigma fun i => (G.coeff i).support) (fun p => (G.coeff p.1).coeff p.2)
  have hsum : ∑ p ∈ G.support.sigma (fun i => (G.coeff i).support), AbcStatement.ht ((G.coeff p.1).coeff p.2) =
      polynomialRingsDef_30 G := by
    rw [Finset.sum_sigma]
    rfl
  rw [hsum] at hlm hy
  have hfe := AllDegreesForm.finrank_le_lem_206 (F := F)
  have h_step_hyp_25394 : ∀ f : F[X], 0 ≤ Arithmetic2.D.hU_2 f := fun f => Finset.sum_nonneg fun _ _ => Arithmetic2.D.ConvexMeasureNs2232.log_height_finrank_log_exists_lem _
  have h_le_hyp_4726 : 0 ≤ polynomialRingsDef_30 G := Finset.sum_nonneg fun i _ => h_step_hyp_25394 _
  set constantZero : ℝ := polynomialRingsDef_30 G + 2 * finrankLogDef_14 F with h_step_hyp_1038
  have hB0 : 0 ≤ constantZero := by rw [h_step_hyp_1038]; linarith
  have h0 : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  set S := (algebraMap (𝓞 F) F).range with hS
  set c : F := (m : F) with h_step_hyp_53444
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective _ _
  have hc : c ≠ 0 := fun h => hm0 (hinj (by rw [map_zero]; exact h))
  have h_le_hyp_5492 : c ∈ S := ⟨m, rfl⟩
  have h_step_hyp_17194 : house c ≤ Real.exp constantZero := (Arithmetic2.D.PolynomialRingsNs2298.finrank_exp_le_lem_14 m).trans (Real.exp_le_exp.2 hlm)
  have h_cont_hyp_150 : ∀ i k, c * (G.coeff i).coeff k ∈ S ∧ house (c * (G.coeff i).coeff k) ≤ Real.exp constantZero := by
    intro i k
    by_cases hmem : (⟨i, k⟩ : (_ : ℕ) × ℕ) ∈ G.support.sigma fun i => (G.coeff i).support
    · obtain ⟨hy1, hy2⟩ := hy _ hmem
      have h_step_hyp_23390 : (y ⟨i, k⟩ : F) = c * (G.coeff i).coeff k := hy1
      rw [← h_step_hyp_23390]
      exact ⟨⟨y _, rfl⟩, (Arithmetic2.D.PolynomialRingsNs2298.finrank_exp_le_lem_14 _).trans (Real.exp_le_exp.2 hy2)⟩
    · have hz : (G.coeff i).coeff k = 0 := by
        simp only [Finset.mem_sigma, Polynomial.mem_support_iff, not_and_or, not_not] at hmem
        rcases hmem with h | h
        · rw [h, coeff_zero]
        · exact h
      rw [hz, mul_zero, h0]
      exact ⟨S.zero_mem, (Real.exp_pos _).le⟩
  have h_nat_deg_le_hyp_76 : (C (C c) * G).natDegree ≤ N := (natDegree_C_mul_le _ _).trans IsPolyCoeffNatDegLePred6.le
  have h_step_hyp_20334 : ∀ i k, c * ((wittSubspaceDef_454 (l : F) G).coeff i).coeff k ∈ S ∧
      house (c * ((wittSubspaceDef_454 (l : F) G).coeff i).coeff k) ≤ (N + 1) * ((2 * (l + 1)) ^ N * Real.exp constantZero) := by
    intro i k
    have h := coeff_abs_le_lem_48 (l := l) S h_nat_deg_le_hyp_76 (Real.exp_pos constantZero).le
      (fun i k => by rw [coeff_C_mul, coeff_C_mul]; exact (h_cont_hyp_150 i k).1)
      (fun i k => by rw [coeff_C_mul, coeff_C_mul]; exact (h_cont_hyp_150 i k).2) i k
    rwa [polynomial_rings_eq_of_mvpoly_poly_lem_1276, mvpoly_poly_eq_lem_1848, coeff_C_mul, coeff_C_mul] at h
  set CoreArithmeticNs3954 := wittSubspaceDef_454 (l : F) G with val_fld_2938
  have h_nat_deg_hyp_56 := hD1.shape.deg
  have h_eq_hyp_3538 := hD1.shape.monic
  set r : F := -(j : F) with hr
  set MatrixLinearNs1836 : F[X][X] := (CoreArithmeticNs3954.map (shift r)).scaleRoots (C c) with hGf
  have hDf : Data2 a N 0 MatrixLinearNs1836 := combinatorics_graph_prop_lem_298 (combinatorics_graph_eq_lem_5690 hD1 r) hc
  have h_step_hyp_40776 : ∀ i k, (MatrixLinearNs1836.coeff i).coeff k = (taylor r (CoreArithmeticNs3954.coeff i)).coeff k * c ^ (N - i) := by
    intro i k
    rw [hGf, coeff_scaleRoots, coeff_map, natDegree_map_eq_of_injective (inj_prop_of_mvpoly_poly_lem_10 r), h_nat_deg_hyp_56, ← C_pow,
      coeff_mul_C, coeff_eq_lem_938]
  have hfac : ∀ i k, i < N → (MatrixLinearNs1836.coeff i).coeff k = (taylor r (C c * CoreArithmeticNs3954.coeff i)).coeff k * c ^ (N - i - 1) := by
    intro i k hi
    have hp : c ^ (N - i) = c * c ^ (N - i - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h_step_hyp_40776, taylor_mul, taylor_C, coeff_C_mul, hp]
    ring
  have hrS : r ∈ S := S.neg_mem (natCast_mem S j)
  have hint' : ∀ i k, (MatrixLinearNs1836.coeff i).coeff k ∈ S := by
    intro i k
    rcases lt_trichotomy i N with hi | hi | hi
    · rw [hfac i k hi]
      refine S.mul_mem (coeff_mem_lem_130 S hrS (fun n => ?_) k) (S.pow_mem h_le_hyp_5492 _)
      rw [coeff_C_mul]
      exact (h_step_hyp_20334 i n).1
    · have h1 : CoreArithmeticNs3954.coeff i = 1 := by rw [hi, ← h_nat_deg_hyp_56]; exact h_eq_hyp_3538.coeff_natDegree
      rw [h_step_hyp_40776, h1, taylor_one, hi, Nat.sub_self, pow_zero, mul_one, coeff_C]
      split_ifs
      · exact S.one_mem
      · exact S.zero_mem
    · rw [h_step_hyp_40776, coeff_eq_zero_of_natDegree_lt (p := CoreArithmeticNs3954) (n := i) (by omega), map_zero, coeff_zero, zero_mul]
      exact S.zero_mem
  set WittSubspaceNs1172 : ℝ := (N + 1) * ((2 * (l + 1)) ^ N * Real.exp constantZero) with hB1
  have h_le_hyp_1238 : 0 ≤ WittSubspaceNs1172 := by positivity
  have h_step_hyp_7268 : ∀ i k, i < N → house ((MatrixLinearNs1836.coeff i).coeff k) ≤
      ((a * N : ℕ) + 1) * ((2 * (j + 1)) ^ (a * N) * WittSubspaceNs1172) * Real.exp constantZero ^ (N - 1) := by
    intro i k hi
    rw [hfac i k hi]
    refine (house_mul_le _ _).trans (mul_le_mul ?_ ?_ (house_nonneg _) (by positivity))
    · refine coeff_le_of_nat_deg_lem_12 ?_ h_le_hyp_1238 (fun n => ?_) j k
      · exact (natDegree_C_mul_le _ _).trans ((hD1.shape.wt i).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
      · rw [coeff_C_mul]
        exact (h_step_hyp_20334 i n).2
    · refine (house_pow _ _).le.trans ((pow_le_pow_left₀ (house_nonneg _) h_step_hyp_17194 _).trans ?_)
      exact pow_le_pow_right₀ (Real.one_le_exp hB0) (by omega)
  set X : ℝ := polynomialRingsDef_30 G + Real.log (l + 1) + finrankLogDef_14 F with hX
  have h_log_hyp_282 : 0 ≤ Real.log ((l : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
  have hX1 : 1 ≤ X := by rw [hX]; linarith
  have hbase : ArtinGaloisStruct12 a N 1 = 30 * a * N ^ 2 * 1 := by unfold ArtinGaloisStruct12; push_cast; ring
  have h_mem_hyp_1580 : (1 : ℝ) ≤ a := by exact_mod_cast polynomial_rings_lt_lem_106
  have h_le_hyp_11796 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hPR : (0 : ℝ) ≤ a * N := by positivity
  have h_eq_zero_hyp_4 : (N : ℝ) ≤ a * N := by nlinarith
  have h_step_hyp_34044 : 9 * ((a : ℝ) * N) ≤ ArtinGaloisStruct12 a N 1 ^ 3 := by
    have hb1 : 9 * ((a : ℝ) * N) ≤ ArtinGaloisStruct12 a N 1 := by rw [hbase]; nlinarith
    have h_le_hyp_10498 : (1 : ℝ) ≤ ArtinGaloisStruct12 a N 1 := by linarith
    exact hb1.trans (le_self_pow₀ h_le_hyp_10498 (by norm_num))
  set E : ℝ := a * N + a * N * (2 * finrankLogDef_14 F) + N + N * (1 + Real.log (l + 1)) + N * constantZero with hE
  have h_step_hyp_42726 : E ≤ 9 * ((a : ℝ) * N) * X := by
    have hfX : finrankLogDef_14 F ≤ X := by rw [hX]; linarith
    have h_diff_on_diff_hyp_36 : Real.log ((l : ℝ) + 1) ≤ X := by rw [hX]; linarith
    have h_log_hyp_334 : polynomialRingsDef_30 G ≤ X := by rw [hX]; linarith
    have linear_recurrence_eq_lem_486 : (a : ℝ) * N * 1 ≤ a * N * X := mul_le_mul_of_nonneg_left hX1 hPR
    have linear_recurrence_eq_lem_500 : (a : ℝ) * N * finrankLogDef_14 F ≤ a * N * X := mul_le_mul_of_nonneg_left hfX hPR
    have linear_recurrence_eq_lem_320 : (N : ℝ) * X ≤ a * N * X := mul_le_mul_of_nonneg_right h_eq_zero_hyp_4 (by linarith)
    have linear_recurrence_eq_lem_844 : (N : ℝ) * 1 ≤ N * X := mul_le_mul_of_nonneg_left hX1 (by linarith)
    have linear_recurrence_eq_lem_372 : (N : ℝ) * Real.log (l + 1) ≤ N * X := mul_le_mul_of_nonneg_left h_diff_on_diff_hyp_36 (by linarith)
    have core_arithmetic_le_of_matrix_zmod_lem : (N : ℝ) * polynomialRingsDef_30 G ≤ N * X := mul_le_mul_of_nonneg_left h_log_hyp_334 (by linarith)
    have core_arithmetic_eq_lem_21820 : (N : ℝ) * finrankLogDef_14 F ≤ N * X := mul_le_mul_of_nonneg_left hfX (by linarith)
    rw [hE, h_step_hyp_1038]
    nlinarith
  have mvpoly_poly_tot_deg_le_lem_206 : ((a * N : ℕ) + 1) * ((2 * (j + 1)) ^ (a * N) * WittSubspaceNs1172) * Real.exp constantZero ^ (N - 1) ≤
      Real.exp (ArtinGaloisStruct12 a N 1 ^ 3 * X) := by
    have e1 : ((a * N : ℕ) : ℝ) + 1 ≤ Real.exp (a * N) := by
      have := Real.add_one_le_exp ((a * N : ℕ) : ℝ)
      push_cast at this ⊢
      exact this
    have e2 : (2 * ((j : ℝ) + 1)) ^ (a * N) ≤ Real.exp (a * N * (2 * finrankLogDef_14 F)) := by
      have h := pow_le_pow_left₀ (by positivity) (exp_le_of_finrank_lem h_le_hyp_14872) (a * N)
      rw [← Real.exp_nat_mul] at h
      push_cast at h
      exact h
    have matrix_linear_eq_lem_9940 : (N : ℝ) + 1 ≤ Real.exp N := Real.add_one_le_exp _
    have matrix_linear_eq_lem_662 : (2 * ((l : ℝ) + 1)) ^ N ≤ Real.exp (N * (1 + Real.log (l + 1))) := by
      have h2 : 2 * ((l : ℝ) + 1) ≤ Real.exp (1 + Real.log (l + 1)) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        exact mul_le_mul_of_nonneg_right he1 (by positivity)
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) h2 N
    have matrix_linear_eq_lem_8308 : Real.exp constantZero * Real.exp constantZero ^ (N - 1) = Real.exp (N * constantZero) := by
      rw [← pow_succ', Nat.sub_add_cancel hN1, Real.exp_nat_mul]
    calc ((a * N : ℕ) + 1) * ((2 * (j + 1)) ^ (a * N) * WittSubspaceNs1172) * Real.exp constantZero ^ (N - 1)
        = (((a * N : ℕ) : ℝ) + 1) * (2 * ((j : ℝ) + 1)) ^ (a * N) * ((N : ℝ) + 1) * (2 * ((l : ℝ) + 1)) ^ N *
            (Real.exp constantZero * Real.exp constantZero ^ (N - 1)) := by
          rw [hB1]
          ring
      _ ≤ Real.exp (a * N) * Real.exp (a * N * (2 * finrankLogDef_14 F)) * Real.exp N *
            Real.exp (N * (1 + Real.log (l + 1))) * Real.exp (N * constantZero) := by
          rw [matrix_linear_eq_lem_8308]
          gcongr
      _ = Real.exp E := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (ArtinGaloisStruct12 a N 1 ^ 3 * X) := by
          refine Real.exp_le_exp.2 (h_step_hyp_42726.trans ?_)
          exact mul_le_mul_of_nonneg_right h_step_hyp_34044 (by linarith)
  have h_le_hyp_11366 : 0 ≤ ArtinGaloisStruct12 a N 1 ^ 3 * X := by
    have : (0 : ℝ) ≤ ArtinGaloisStruct12 a N 1 := by rw [hbase]; positivity
    exact mul_nonneg (pow_nonneg this 3) (by linarith)
  have h_card_le_hyp_212 : ∀ i k, house ((MatrixLinearNs1836.coeff i).coeff k) ≤ Real.exp (ArtinGaloisStruct12 a N 1 ^ 3 * X) := by
    intro i k
    rcases lt_or_ge i N with hi | hi
    · exact (h_step_hyp_7268 i k hi).trans mvpoly_poly_tot_deg_le_lem_206
    · have h1 : house ((MatrixLinearNs1836.coeff i).coeff k) ≤ 1 := by
        rw [h_step_hyp_40776]
        rcases eq_or_lt_of_le hi with hi | hi
        · have h1 : CoreArithmeticNs3954.coeff i = 1 := by rw [← hi, ← h_nat_deg_hyp_56]; exact h_eq_hyp_3538.coeff_natDegree
          rw [h1, taylor_one, ← hi, Nat.sub_self, pow_zero, mul_one, coeff_C]
          split_ifs
          · rw [← Nat.cast_one (R := F), Arithmetic2.D.combinatorics_graph_eq_lem_4902, Nat.cast_one]
          · rw [h0]
            norm_num
        · rw [coeff_eq_zero_of_natDegree_lt (p := CoreArithmeticNs3954) (n := i) (by omega), map_zero, coeff_zero, zero_mul, h0]
          norm_num
      exact h1.trans (Real.one_le_exp h_le_hyp_11366)
  have hlift : MatrixLinearNs1836 ∈ lifts (mapRingHom (algebraMap (𝓞 F) F)) := by
    refine (lifts_iff_coeff_lifts MatrixLinearNs1836).2 fun i => ?_
    obtain ⟨q, hq⟩ := (mem_lifts (MatrixLinearNs1836.coeff i)).1 ((lifts_iff_coeff_lifts _).2 fun k => RingHom.mem_range.1 (hint' i k))
    exact ⟨q, hq⟩
  obtain ⟨ArtinGaloisNs1534, h_step_hyp_31806⟩ := (mem_lifts MatrixLinearNs1836).1 hlift
  have mvpoly_poly_ideal_exists_lem_42 : up ArtinGaloisNs1534 = MatrixLinearNs1836 := h_step_hyp_31806
  have h_inj_hyp_214 : Function.Injective (mapRingHom (algebraMap (𝓞 F) F)) := map_injective _ hinj
  have h_step_hyp_22504 : WittSubspaceNs8 a N ArtinGaloisNs1534 := by
    have hs := hDf.shape
    rw [← h_step_hyp_31806] at hs
    refine ⟨monic_of_injective h_inj_hyp_214 hs.monic, ?_, fun i => ?_⟩
    · rw [← natDegree_map_eq_of_injective h_inj_hyp_214 ArtinGaloisNs1534]
      exact hs.deg
    · have h := hs.wt i
      rw [coeff_map, coe_mapRingHom, natDegree_map_eq_of_injective hinj] at h
      exact h
  set ι := algebraMap F (AlgebraicClosure F) with hι
  have hcomm : (mapRingHom ι).comp (shift r) = (shift (ι r)).comp (mapRingHom ι) := by
    refine RingHom.ext fun p => ?_
    simp only [RingHom.comp_apply, coe_mapRingHom, coeff_eq_lem_938, map_taylor]
  have mvpoly_poly_coeff_eq_lem_106 : MatrixLinearNs1836.map (mapRingHom ι) = ((CoreArithmeticNs3954.map (mapRingHom ι)).map (shift (ι r))).scaleRoots (C (ι c)) := by
    have hlc : (mapRingHom ι) (CoreArithmeticNs3954.map (shift r)).leadingCoeff ≠ 0 := by
      rw [(h_eq_hyp_3538.map (shift r)).leadingCoeff, map_one]
      exact one_ne_zero
    rw [hGf, map_scaleRoots _ _ _ hlc, Polynomial.map_map, hcomm, ← Polynomial.map_map, coe_mapRingHom, map_C]
  have h_irred_hyp_82 : Irreducible (MatrixLinearNs1836.map (mapRingHom ι)) := by
    rw [mvpoly_poly_coeff_eq_lem_106]
    exact irred_prop_lem_36 (irred_eq_lem_8 h_irred_hyp_90 _)
      (Polynomial.isUnit_C.2 (Ne.isUnit ((map_ne_zero ι).2 hc)))
  have matrix_linear_exists_lem_288 : D.linearRecurrenceDef_156 MatrixLinearNs1836 (t + j) (c * (s + l * t)) = 0 := by
    have h_step_hyp_63108 : shift r (C (s + l * t)) = C (s + l * t) := taylor_C r _
    have h_step_hyp_47218 : (CoreArithmeticNs3954.eval (C (s + l * t))).eval t = 0 := polynomial_rings_eq_lem_2194
    show (MatrixLinearNs1836.eval (C (c * (s + l * t)))).eval (t + j) = 0
    rw [hGf, C_mul, scaleRoots_eval_mul, eval_map, ← h_step_hyp_63108, eval₂_at_apply, eval_mul, coeff_eq_lem_938, taylor_eval, hr,
      add_neg_cancel_right, h_step_hyp_47218, mul_zero]
  refine ⟨ArtinGaloisNs1534, j, c * (s + l * t), h_step_hyp_22504, mvpoly_poly_ideal_exists_lem_42 ▸ hDf, mvpoly_poly_ideal_exists_lem_42 ▸ h_irred_hyp_82, fun i k => ?_, mvpoly_poly_ideal_exists_lem_42 ▸ matrix_linear_exists_lem_288, h_le_hyp_14872, fun φ => ?_⟩
  · have core_arithmetic_eq_lem_15176 : (((ArtinGaloisNs1534.coeff i).coeff k : 𝓞 F) : F) = (MatrixLinearNs1836.coeff i).coeff k := by
      rw [← mvpoly_poly_ideal_exists_lem_42]
      simp only [up, coeff_map, coe_mapRingHom]
    refine Arithmetic2.D.PolynomialRingsNs2298.log_exp_le_lem_52 _ h_le_hyp_11366 ?_
    rw [core_arithmetic_eq_lem_15176]
    exact h_card_le_hyp_212 i k
  · have h := hw (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at h

end Arithmetic2.IntegralPoints.AllDegrees
