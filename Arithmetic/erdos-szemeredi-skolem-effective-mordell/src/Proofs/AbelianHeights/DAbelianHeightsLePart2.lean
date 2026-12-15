import Proofs.PolynomialRings.PolynomialRingsNs2298PolynomialRingsEq
import Proofs.WittSubspace.FDiscrAbsLe
import Proofs.WittSubspace.FFinrankLe244
import Proofs.WittSubspace.FAuxFinPlaceIdeal

noncomputable section
namespace Arithmetic2.D
open NumberField Polynomial Module Arithmetic2.D.PolynomialRingsNs2298

def IsAbelianHeightsLePred40 (a N d : ℕ) : ℕ := 100 * (a * N + d + 2) ^ 3

theorem abelian_heights_le_lem_1138 (a N d : ℕ) (ha : 1 ≤ a) :
    (2 : ℝ) * (a * N + d + 2) + 3 ≤ IsAbelianHeightsLePred40 a N d ∧
    ((d : ℝ) + 2) ^ 2 + 2 * d + 4 ≤ IsAbelianHeightsLePred40 a N d ∧
    (d : ℝ) + 2 ≤ IsAbelianHeightsLePred40 a N d ∧ (N : ℝ) + 1 ≤ IsAbelianHeightsLePred40 a N d ∧
    (2 : ℝ) ≤ IsAbelianHeightsLePred40 a N d := by
  have hK : (IsAbelianHeightsLePred40 a N d : ℝ) = 100 * ((a : ℝ) * N + d + 2) ^ 3 := by
    unfold IsAbelianHeightsLePred40; push_cast; ring
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have haN : (N : ℝ) ≤ a * N := le_mul_of_one_le_left (by positivity) ha'
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set S : ℝ := (a : ℝ) * N + d + 2 with hS
  have hS2 : 2 ≤ S := by have : (0 : ℝ) ≤ a * N := by positivity
                         linarith
  have hSd : (d : ℝ) + 2 ≤ S := by have : (0 : ℝ) ≤ a * N := by positivity
                                   linarith
  have h_le_hyp_9800 : (N : ℝ) + 1 ≤ S := by linarith
  have val_fld_3972 : 4 * S ^ 2 ≤ 100 * S ^ 3 := by nlinarith
  rw [hK]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem supp_le_lem_40 {v h c K Y : ℝ} (hY : 0 ≤ Y) (hc : c ≤ K) (core_arithmetic_eq_lem_15176 : v ≤ h + c * Y) : v ≤ 1 * (h + K * Y) := by
  have := mul_le_mul_of_nonneg_right hc hY
  linarith

theorem abelian_heights_le_lem_320 {a N Λ Y S K h : ℝ} (ha : 1 ≤ a) (hY : 1 ≤ Y) (h_le_hyp_11624 : Λ ≤ Y) (h_le_hyp_12420 : N + a * N ≤ 2 * S)
    (hS : 0 ≤ S) (hK : 2 * S + 3 ≤ K) : N + a * N + Λ + a * (h + 2 * Y) ≤ a * (h + K * Y) := by
  have h_mem_hyp_2608 : 1 ≤ a * Y := one_le_mul_of_one_le_of_one_le ha hY
  have hA : S ≤ a * Y * S := le_mul_of_one_le_left hS h_mem_hyp_2608
  have hB : Y ≤ a * Y := le_mul_of_one_le_left (by linarith) ha
  have hC : a * Y * (2 * S + 3) ≤ a * Y * K := mul_le_mul_of_nonneg_left hK (by linarith)
  nlinarith

theorem finrank_le_lem_106 : IsMvpolyPolyFinrankNeZeroPred4 IsAbelianHeightsLePred40 := by
  intro a N d F _ _ hd ArtinGaloisNs1534 s' t' Λ hΛ ha hN h_step_hyp_46990 polyCoeffSumDef_2 matrix_linear_le_lem_662 h1t matrix_linear_exists_lem_288 polynomial_rings_eq_lem_2624
  subst hd
  have core_arithmetic_eq_lem_3242 : 1 ≤ finrank ℚ F := Module.finrank_pos
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hl : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD
  have h_log_abs_hyp : 1 + Real.log |(discr F : ℝ)| ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  have h_step_hyp_25244 : Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by unfold Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6; linarith
  have h_le_hyp_11624 : Λ ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  generalize h_step_hyp_54166 : 1 + Λ + Real.log |(discr F : ℝ)| = Y at h_step_hyp_25244 h_log_abs_hyp h_le_hyp_11624 ⊢
  have h_le_hyp_11368 : 1 ≤ Y := by rw [← h_step_hyp_54166]; linarith
  have h_mem_hyp_2608 : 0 ≤ Y := by linarith
  obtain ⟨polynomialRingsDef_1050, det_le_lem_16, h_step_hyp_61206, h_step_hyp_47786, linear_recurrence_eq_lem_500⟩ := abelian_heights_le_lem_1138 a N (finrank ℚ F) ha
  generalize h_step_hyp_26958 : (IsAbelianHeightsLePred40 a N (finrank ℚ F) : ℝ) = K at polynomialRingsDef_1050 det_le_lem_16 h_step_hyp_61206 h_step_hyp_47786 linear_recurrence_eq_lem_500 ⊢
  have h_step_hyp_18352 : 2 * Y ≤ K * Y := mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_500 h_mem_hyp_2608
  have hh : 0 ≤ AbcStatement.ht t' := div_nonneg (Height.zero_le_logHeight₁ t') (Nat.cast_nonneg _)
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h_log_lt_hyp_34 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  obtain ⟨z₀, x₀, hx0, hzx, h_step_hyp_15620, h_log_norm_hyp_2, -, h_abs_le_hyp_118, hm⟩ :=
    Arithmetic2.F.finrank_lt_lem_18 Arithmetic2.F.finrank_le_lem_244 Arithmetic2.F.finrank_lt_lem_66 Arithmetic2.F.combinatorics_graph_eq_lem_1352 F t' (Real.log 2)
      h_log_lt_hyp_34 (fun w => by rw [Real.exp_log two_pos]; exact polynomial_rings_eq_lem_2624 w)
  generalize h_step_hyp_47006 : AbcStatement.ht t' = h at hh h_step_hyp_15620 h_log_norm_hyp_2 h_abs_le_hyp_118 ⊢
  have hxF : (x₀ : F) ≠ 0 := by exact_mod_cast hx0
  have hxh : house (x₀ : F) ≤ Real.exp (h + Y) :=
    (finrank_exp_le_lem_14 x₀).trans (Real.exp_le_exp.2 (by linarith))
  have h_step_hyp_22656 : house (z₀ : F) ≤ Real.exp (h + 2 * Y) :=
    (finrank_exp_le_lem_14 z₀).trans (Real.exp_le_exp.2 (by linarith))
  set I := Ideal.span {z₀, x₀} with h_step_hyp_26416
  have hI : I ≠ ⊥ := by
    intro hbot
    have : x₀ ∈ I := Ideal.subset_span (by simp)
    rw [hbot, Ideal.mem_bot] at this
    exact hx0 this
  have schemes_curves_mem_lem_272 : 1 ≤ Ideal.absNorm I := Nat.one_le_iff_ne_zero.2 (fun h0 => hI (Ideal.absNorm_eq_zero_iff.1 h0))
  set m₀ : 𝓞 F := (Ideal.absNorm I : 𝓞 F) with h_step_hyp_58014
  have h_ideal_norm_ideal_eq_hyp_12 : ((m₀ : 𝓞 F) : F) = (Ideal.absNorm I : F) := by simp [h_step_hyp_58014]
  have h_step_hyp_51952 : house ((m₀ : 𝓞 F) : F) = Ideal.absNorm I := by
    rw [h_ideal_norm_ideal_eq_hyp_12]
    have := house_intCast (K := F) (Ideal.absNorm I : ℤ)
    simpa using this
  have h_step_hyp_55956 : (finrank ℚ F : ℝ) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ≤ finrank ℚ F * Y := mul_le_mul_of_nonneg_left h_step_hyp_25244 core_arithmetic_exists_lem_828
  have h_le_hyp_5840 : house ((m₀ : 𝓞 F) : F) ≤ Real.exp (finrank ℚ F * Y) := by
    rw [h_step_hyp_51952]
    have hpos : (0 : ℝ) < Ideal.absNorm I := by exact_mod_cast schemes_curves_mem_lem_272
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.2 (hm.trans h_step_hyp_55956)
  have h_ne_zero_hyp_78 : m₀ ≠ 0 := by
    intro h0
    have := congrArg (fun w : 𝓞 F => (w : F)) h0
    simp only [h_ideal_norm_ideal_eq_hyp_12, map_zero] at this
    have coeff_ne_zero_of_val_lem : (Ideal.absNorm I : F) ≠ 0 := by exact_mod_cast (show Ideal.absNorm I ≠ 0 by omega)
    exact coeff_ne_zero_of_val_lem (by simpa using this)
  have hN1 := Arithmetic2.F.CombinatoricsGraphNs386.abs_ne_zero_lem_222 x₀ hx0
  have h_exp_hyp_128 : Real.exp (finrank ℚ F * h - finrank ℚ F) ≤ |((Algebra.norm ℤ x₀ : ℤ) : ℝ)| := by
    rw [← Real.exp_log (lt_of_lt_of_le one_pos hN1)]
    refine Real.exp_le_exp.2 (le_trans ?_ h_abs_le_hyp_118)
    have e : (finrank ℚ F : ℝ) * (h - Real.log 2) = finrank ℚ F * h - finrank ℚ F * Real.log 2 := by ring
    have := mul_le_mul_of_nonneg_left h_log_eq_hyp_6 core_arithmetic_exists_lem_828
    linarith
  obtain ⟨u₁, tensorLiouvilleDef_56, hrel, hu₂, hu₁⟩ := finrank_exp_le_of_ideal_discr_lem x₀ z₀ m₀ hx0 hh h_log_abs_hyp hxh h_step_hyp_22656 h_le_hyp_5840 h_exp_hyp_128
    (Ideal.absNorm_mem I)
  have hM : (1 : ℝ) ≤ Real.exp (h + 2 * Y) := Real.one_le_exp (by linarith)
  obtain ⟨y, polynomial_rings_eq_lem_5492, hy0, hyh⟩ := mvpoly_poly_eq_lem_1798 h_step_hyp_46990 (by omega) polyCoeffSumDef_2 matrix_linear_exists_lem_288 x₀ z₀ hzx hM
    (hxh.trans (Real.exp_le_exp.2 (by linarith))) h_step_hyp_22656
  have primeZmodDef_58 : a * N ≤ polynomialRingsDef_192 a N := by
    have h1 : a * N ≤ a * N * (a * N ^ 3) := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : a * N * (a * N ^ 3) = a ^ 2 * N ^ 4 := by ring
    show a * N ≤ polynomial_rings_ne_zero_lem_12 a N + 100 * a ^ 2 * N ^ 4 + 5
    nlinarith [Nat.zero_le (polynomial_rings_ne_zero_lem_12 a N)]
  have h_le_hyp_5516 : polynomialRingsDef_192 a N ≤ polynomialRingsDef_92 a N (finrank ℚ F) := by
    unfold polynomialRingsDef_92
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have h_le_hyp_4428 : 2 ≤ polynomialRingsDef_92 a N (finrank ℚ F) := by
    have : 2 ≤ a * N := by nlinarith
    omega
  have combinatorics_graph_ne_zero_lem_98 : Arithmetic2.artinGaloisDef (Algebra.norm ℤ x₀) = Arithmetic2.F.logNorm x₀ := by
    unfold Arithmetic2.artinGaloisDef Arithmetic2.F.logNorm
    rw [max_eq_right hN1]
  have h_log_hyp_524 : Real.log 2 ≤ K * Y := by linarith
  refine ⟨m₀, ![x₀, y, z₀, u₁, tensorLiouvilleDef_56], fun i => ?_, ?_, fun l => ?_, ?_, ?_, h_ne_zero_hyp_78, hx0, ?_⟩
  · fin_cases i
    · refine ⟨(tot_deg_le_of_mvpoly_poly_lem_252 ha h_step_hyp_46990).trans (primeZmodDef_58.trans h_le_hyp_5516), fun m => ?_, ?_⟩
      · have hc : ∀ i m, house (((ArtinGaloisNs1534.coeff i).coeff m : 𝓞 F) : F) ≤ Real.exp Λ := by
          intro i m
          have h1 := polyCoeffSumDef_2 i m
          rw [Real.log_le_iff_le_exp (by positivity)] at h1
          exact (le_max_right _ _).trans h1
        have hb := coeff_le_of_mvpoly_poly_lem_12 h_step_hyp_46990 (Real.exp_pos Λ).le hc m
        have hb' : house (((mvpolyPolyMvpolyDef_60 ArtinGaloisNs1534).coeff m : 𝓞 F) : F) ≤ Real.exp (N + Λ) := by
          refine hb.trans ?_
          rw [Real.exp_add]
          gcongr
          linarith [Real.add_one_le_exp (N : ℝ)]
        refine (log_exp_le_lem_52 _ (by positivity) hb').trans ?_
        have h_ideal_eq_hyp_24 : (N : ℝ) ≤ N * Y := le_mul_of_one_le_right (by positivity) h_le_hyp_11368
        have val_fld_532 : ((N : ℝ) + 1) * Y ≤ K * Y := mul_le_mul_of_nonneg_right h_step_hyp_47786 h_mem_hyp_2608
        have e : ((N : ℝ) + 1) * Y = N * Y + Y := by ring
        linarith
      · show MvPolynomial.eval _ (mvpolyPolyMvpolyDef_60 ArtinGaloisNs1534) = 0
        rw [mvpoly_poly_eq_lem_2048]
        exact hy0
    · refine ⟨?_, fun m => ?_, ?_⟩
      · show (MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2 :
          MvPolynomial (Fin 5) (𝓞 F)).totalDegree ≤ _
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_sub _ _).trans
          (max_le ?_ ?_)) ?_)
        · rw [MvPolynomial.totalDegree_C]; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
      · have h_mem_hyp_3122 : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
        have h_step_hyp_30444 : ∀ i j : Fin 5, house ((((MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 5) (𝓞 F)).coeff m :
            𝓞 F)) : F) ≤ 1 := by
          intro i j
          classical
          rw [MvPolynomial.coeff_X_mul']
          split_ifs
          · rw [MvPolynomial.coeff_X']
            split_ifs
            · simpa using h_mem_hyp_3122.le
            · simp [NumberField.house]
          · simp [NumberField.house]
        have hC : house ((((MvPolynomial.C m₀ : MvPolynomial (Fin 5) (𝓞 F)).coeff m : 𝓞 F)) : F) ≤
            house ((m₀ : 𝓞 F) : F) := by
          classical
          rw [MvPolynomial.coeff_C]
          split_ifs
          · exact le_rfl
          · simp [NumberField.house, house_nonneg]
        have hb : house ((((MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 *
            MvPolynomial.X 2 : MvPolynomial (Fin 5) (𝓞 F)).coeff m : 𝓞 F)) : F) ≤
            Real.exp (finrank ℚ F * Y + 2) := by
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub]
          push_cast
          have matrix_linear_eq_lem_9940 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
          have e0 : 1 ≤ Real.exp (finrank ℚ F * Y) := Real.one_le_exp (by positivity)
          have matrix_linear_eq_lem_662 : 3 * Real.exp (finrank ℚ F * Y) ≤ Real.exp 2 * Real.exp (finrank ℚ F * Y) :=
            mul_le_mul_of_nonneg_right matrix_linear_eq_lem_9940 (Real.exp_pos _).le
          calc _ ≤ house _ + house _ + house _ := by
                refine (matrix_linear_le_lem_2126 _ _).trans ?_
                gcongr
                exact matrix_linear_le_lem_2126 _ _
            _ ≤ house ((m₀ : 𝓞 F) : F) + 1 + 1 := by linarith [hC, h_step_hyp_30444 3 0, h_step_hyp_30444 4 2]
            _ ≤ Real.exp 2 * Real.exp (finrank ℚ F * Y) := by linarith
            _ = Real.exp (finrank ℚ F * Y + 2) := by rw [← Real.exp_add, add_comm]
        show Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 _ ≤ _
        refine (log_exp_le_lem_52 _ (by positivity) hb).trans ?_
        have := mul_le_mul_of_nonneg_right h_step_hyp_61206 h_mem_hyp_2608
        have e : ((finrank ℚ F : ℝ) + 2) * Y = finrank ℚ F * Y + 2 * Y := by ring
        linarith
      · show MvPolynomial.eval _ (MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 *
          MvPolynomial.X 2) = 0
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        simp only [Matrix.cons_val]
        linear_combination -hrel
  · refine (log_exp_le_lem_52 _ (by positivity) h_le_hyp_5840).trans ?_
    have := mul_le_mul_of_nonneg_right h_step_hyp_61206 h_mem_hyp_2608
    have e : ((finrank ℚ F : ℝ) + 2) * Y = finrank ℚ F * Y + 2 * Y := by ring
    linarith
  · fin_cases l
    · show Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x₀ ≤ 1 * _
      linarith
    · show Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y ≤ (a : ℝ) * _
      have hb : house ((y : 𝓞 F) : F) ≤ Real.exp (N + a * N + Λ + a * (h + 2 * Y)) := by
        refine hyh.trans ?_
        have e1 : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
        have e2 : (a : ℝ) * N + 1 ≤ Real.exp (a * N) := Real.add_one_le_exp _
        have matrix_linear_eq_lem_9940 : Real.exp (h + 2 * Y) ^ a = Real.exp (a * (h + 2 * Y)) := (Real.exp_nat_mul _ _).symm
        rw [matrix_linear_eq_lem_9940]
        calc (N : ℝ) * (((a : ℝ) * N + 1) * Real.exp Λ * Real.exp (a * (h + 2 * Y)))
            ≤ Real.exp N * (Real.exp (a * N) * Real.exp Λ * Real.exp (a * (h + 2 * Y))) := by gcongr
          _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
      refine (log_exp_le_lem_52 _ (by positivity) hb).trans ?_
      have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
      have haN : (N : ℝ) ≤ a * N := le_mul_of_one_le_left (by positivity) ha'
      exact abelian_heights_le_lem_320 ha' h_le_hyp_11368 h_le_hyp_11624 (S := (a : ℝ) * N + finrank ℚ F + 2) (by linarith) (by positivity) polynomialRingsDef_1050
    · show Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 z₀ ≤ 1 * _
      linarith
    · show Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 u₁ ≤ 1 * _
      exact supp_le_lem_40 h_mem_hyp_2608 det_le_lem_16 (log_exp_le_lem_52 _ (by positivity) hu₁)
    · show Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 tensorLiouvilleDef_56 ≤ 1 * _
      exact supp_le_lem_40 h_mem_hyp_2608 (by linarith) (log_exp_le_lem_52 _ (by positivity) hu₂)
  · show _ ≤ Arithmetic2.artinGaloisDef (Algebra.norm ℤ x₀)
    rw [combinatorics_graph_ne_zero_lem_98]
    refine le_trans ?_ h_abs_le_hyp_118
    exact mul_le_mul_of_nonneg_left (by linarith) core_arithmetic_exists_lem_828
  · show Arithmetic2.artinGaloisDef (Algebra.norm ℤ x₀) ≤ _
    rw [combinatorics_graph_ne_zero_lem_98]
    refine (Arithmetic2.F.CombinatoricsGraphNs386.finrank_le_lem_188 x₀ hx0).2.trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) core_arithmetic_exists_lem_828
  · have hΔ := mvpoly_poly_deriv_ne_zero_lem_36 (combinatorics_graph_prop_of_mvpoly_poly_lem_34 h_step_hyp_46990) hxF h1t
    have hz : (x₀ : F) * t' = (z₀ : F) := by rw [hzx, mul_comm]
    rw [hz] at hΔ
    exact hΔ

end Arithmetic2.D
