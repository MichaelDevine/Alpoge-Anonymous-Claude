import Proofs.ArtinGalois.ArtinGaloisNs2CoreArithmeticPred12

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

theorem core_arithmetic_eq_lem_224 (k : ArtinGaloisNs206) (it : IsArtinGaloisExistsPred288) (h1 : ConvexMeasureNs30) (h2 : ArtinGaloisNs8) (h3 : Uniform2) (h4 : IsPrimeSpectrumIdealNormIdealExistsPred50) (h5 : MatrixLinearNs2880)
    (core_arithmetic_eq_lem_23628 : ConvexMeasureNs1732) (h7 : MatrixLinearNs2612) (h_dvd_hyp_98 : MatrixLinearTransportNs) (h_eq_hyp_32 : ArtinGaloisNs2320) (h_step_hyp_48100 : CoreArithmeticNs144) (h_step_hyp_13094 : MatrixLinearMapsNs2) (h12 : IsSumExistsPred80) (h13 : CoreArithmeticNs2342)
    (h_step_hyp_27294 : ArtinGaloisNs2404) (h_norm_lt_hyp_10 : ArtinGaloisNs1370) (h_norm_lt_hyp_22 : MatrixLinearNs666) : PolynomialRingsNs368 := by
  intro L Ω F _ _ _ _ _ _ t hB hg C r ξ d₀ a hd hL ha hk φ hφ hc
  obtain ⟨ρ, E, η, hX, hE, hκ⟩ := h1 L Ω F t hB hg C r ξ d₀ a hd hL ha hk
  obtain ⟨hK, hn, A, A', hA, hA'⟩ := h2 L Ω F t hB hg ρ r E η ξ hE
  obtain ⟨B, hI⟩ := it L Ω (AlgebraicClosure F) t _ hB hK
  have mvpolyPolySumDef_62 := k.val_fld_1726.mean L Ω t hB
  have hχ : (0 : ℝ) < 2 * genus Ω F - 2 := by
    have : (2 : ℝ) ≤ genus Ω F := by exact_mod_cast hg
    linarith
  set χ : ℝ := 2 * genus Ω F - 2 with h_step_hyp_23934
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨y, n, hy, h_step_hyp_47584, hex⟩ := h3 L Ω F t hB hg ρ r E η ξ hE φ (ε / 2) hφ (hX ▸ hc) (by positivity)
  obtain ⟨d, hG⟩ := h4 L Ω F t hB hg ρ r E η ξ hE y n hy hex
  obtain ⟨N, -⟩ := hy.1
  obtain ⟨hN, π₀, hπ₀, -⟩ := mvpolyPolySumDef_62.card_le_lem_860 N
  obtain ⟨b₀, -⟩ := hπ₀ (@Nonempty.some _ (@Infinite.nonempty _ (k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_5518 L N.1)))
  have hadm := (hG b₀).1.adm
  obtain ⟨ν, hν, hball⟩ := h5 L Ω t hB F ρ d hadm.base.1 hadm.base.2
  have diff_on_diff_exists_lem_8 := core_arithmetic_eq_lem_23628 L Ω t hB ρ ν hν E.κ fun b => by
    obtain ⟨c, hc⟩ := (hG b).1.prop_fld_1032
    exact ⟨c, fun v core_arithmetic_eq_lem_15176 => hc v ((hball b v).1 core_arithmetic_eq_lem_15176)⟩
  obtain ⟨-, hls, hl⟩ := h7 L Ω t hB ρ ν hν r E.Ξ
  obtain ⟨n', π, κ', ν', hν', hle, hκ', h_log_hyp_218, hst, IsPolyCoeffNatDegLePred6⟩ :=
    h_dvd_hyp_98 L Ω t hB ρ ν hν r E.Ξ E.κ (ε / 2 / χ) hκ diff_on_diff_exists_lem_8 (by positivity)
  have s1 : ConvexMeasureNs18 ((1 / 3 : ℝ) • y) := mvpolyPolySumDef_62.map₂ (fun u _ => (1 / 3 : ℝ) * u) y y (by simp) hy hy
  have s2 : ConvexMeasureNs18 ((-χ / 3) • IsLogPrimeEqPred ν E.Ξ) := mvpolyPolySumDef_62.map₂ (fun u _ => (-χ / 3) * u) _ _ (by simp) hls hls
  have hz : ConvexMeasureNs18 ((1 / 3 : ℝ) • y + (-χ / 3) • IsLogPrimeEqPred ν E.Ξ) := mvpolyPolySumDef_62.map₂ (fun u v => u + v) _ _ (by simp) s1 s2
  have hm : integrable_integral_eq_of_tendsto_lem ((1 / 3 : ℝ) • y + (-χ / 3) • IsLogPrimeEqPred ν E.Ξ) = 1 / 3 * integrable_integral_eq_of_tendsto_lem y + -χ / 3 * integrable_integral_eq_of_tendsto_lem (IsLogPrimeEqPred ν E.Ξ) := by
    rw [mvpolyPolySumDef_62.val_fld_2324.add _ _ s1 s2, mvpolyPolySumDef_62.val_fld_2324.smul _ _ hy, mvpolyPolySumDef_62.val_fld_2324.smul _ _ hls]
  obtain ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := h_eq_hyp_32 L Ω F t hB hg ρ r E η ξ hE y _ n d hz hG fun b z' ⟨m, m', p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ => by
    have := hl b m m' (fun v core_arithmetic_eq_lem_15176 => p1 v ((hball b v).1 core_arithmetic_eq_lem_15176)) (fun j => ⟨(hball b _).2 (p2 j).1, (p2 j).2⟩) core_arithmetic_ne_zero_lem_70
    have := mul_le_mul_of_nonneg_left this hχ.le
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  obtain ⟨h_eq_hyp_3604, G, hS⟩ := h_step_hyp_48100 L Ω F t hB hg ρ r E η ξ hE _ hK B hI A A' n d ν hA' (fun b => (hG b).1) hν hball
  have hs : (algebraMap F (AlgebraicClosure F) ∘ fun i : d => i.1.s) ≠ 0 := fun h =>
    ((h_norm_lt_hyp_22 L Ω F t hB hg ρ r E η ξ hE).2 n d hadm).1.1 (funext fun i => by simpa using congrFun h i)
  obtain ⟨P', G', e, hS'⟩ := h_step_hyp_13094 L Ω _ t _ hB hK A A' hA ρ (n' + 1) E.κ ν _ G d _ _ _ hs hS π κ' ν' hν' hle hκ' h_log_hyp_218
  have hN := h12 L Ω F t hB hg ρ r E η ξ hE _ hK B hI n d _ e hadm hz h_eq_hyp_3604 m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914
  have e1 := h13 L Ω _ t _ hB hK A A' hA n' κ' ν' P' G' _ _ _ hS' B _ hI hN hst
  obtain ⟨-, -, e2⟩ := h_step_hyp_27294 L Ω F t hB hg ρ r E η ξ hE _ hK B hI
  have matrix_linear_eq_lem_9940 := h_norm_lt_hyp_10 L Ω F t hB hg ρ r E η ξ hE _ hK B hI C hX.symm
  have hn' : (0 : ℝ) < finrank Ω⟮E.X.x⟯ F := by exact_mod_cast hn
  have matrix_linear_eq_lem_662 := mul_le_mul_of_nonneg_left e1 hn'.le
  rw [mul_add, mul_left_comm, e2, mul_left_comm, mul_div_cancel₀ _ hn'.ne', hm] at matrix_linear_eq_lem_662
  have matrix_linear_eq_lem_8308 := mul_le_mul_of_nonneg_right IsPolyCoeffNatDegLePred6 hχ.le
  rw [add_mul, div_mul_cancel₀ _ hχ.ne'] at matrix_linear_eq_lem_8308
  linarith

theorem polynomial_rings_eq_lem_56
    (matrix_linear_eq_lem_2404 : IsMatrixLinearEqPred1726) (matrix_linear_eq_lem_9530 : IsMatrixLinearEqPred1532) (matrix_linear_eq_lem_522 : IsCoreArithmeticEqPred592) (matrix_linear_eq_lem_12272 : IsMatrixLinearEqPred1378) (matrix_linear_eq_lem_5104 : IsMatrixLinearEqPred1550)
    (matrix_linear_eq_lem_5836 : IsMatrixLinearEqPred396) (matrix_linear_eq_lem_9844 : IsMatrixLinearEqPred1418) (matrix_linear_eq_lem_3578 : IsMatrixLinearEqPred734) (matrix_linear_eq_lem_6462 : IsMatrixLinearEqPred440)
    (artin_galois_eq_lem_8378 : IsMatrixLinearEqPred1870) (artin_galois_eq_lem_10444 : IsMatrixLinearEqPred1592) (matrix_linear_eq_lem_3090 : IsMatrixLinearEqPred1820) (artin_galois_eq_lem_4108 : IsWittSubspaceEqPred886)
    (matrix_linear_eq_lem_7636 : IsMatrixLinearEqPred870) (matrix_linear_eq_lem_2904 : IsMatrixLinearEqPred794) (matrix_linear_eq_lem_806 : IsMatrixLinearEqPred934) (artin_galois_eq_lem_6486 : IsMatrixLinearEqPred714) (matrix_linear_eq_lem_11622 : IsMatrixLinearEqPred1882)
    (matrix_linear_eq_lem_12504 : IsMatrixLinearEqPred1296) (artin_galois_eq_lem_138 : IsMatrixLinearEqPred924) (artin_galois_eq_lem_9760 : WittSubspaceNs1142) (artin_galois_eq_lem_156 : IsArtinGaloisEqPred478) (artin_galois_eq_zero_lem_94 : IsCoreArithmeticEqPred48)
    (artin_galois_eq_lem_9072 : IsMatrixLinearEqPred944) (artin_galois_eq_lem_6752 : IsMatrixLinearEqPred1066) (matrix_linear_eq_lem_552 : IsMatrixLinearEqPred880) (SchemesCurvesNs170 : IsMatrixLinearEqPred1636)
    (artin_galois_eq_lem_4990 : IsMatrixLinearEqPred742) (artin_galois_le_lem_2190 : IsMatrixLinearEqPred1326) (artin_galois_eq_lem_2614 : IsMatrixLinearEqPred1136) (artin_galois_eq_lem_7216 : IsPolynomialRingsEqPred952) (artin_galois_eq_lem_5254 : IsMatrixLinearEqPred256)
    (artin_galois_eq_lem_6362 : IsMatrixLinearEqPred1810) (artin_galois_eq_lem_4212 : IsMatrixLinearEqPred810) (artin_galois_eq_lem_5274 : IsMatrixLinearEqPred1210) (artin_galois_eq_lem_3694 : IsMatrixLinearEqPred268)
    (artin_galois_eq_lem_7098 : IsMatrixLinearEqPred2010) (matrix_linear_iff_lem_990 : IsMatrixLinearEqPred1312) (artin_galois_eq_lem_4066 : IsMatrixLinearEqPred1534) (artin_galois_eq_lem_210 : IsMatrixLinearEqPred124)
    (artin_galois_eq_lem_9894 : IsMatrixLinearEqPred1742) (artin_galois_eq_lem_4336 : IsMatrixLinearEqPred1400) (matrix_linear_eq_lem_3922 : IsArtinGaloisEqPred1638) (artin_galois_eq_lem_1844 : IsMatrixLinearEqPred890)
    (artin_galois_eq_lem_6764 : IsArtinGaloisEqPred1046) (matrix_linear_eq_lem_4878 : IsArtinGaloisEqPred1134) (core_arithmetic_eq_lem_20084 : IsArtinGaloisEqPred1360) (artin_galois_subset_lem_60 : IsArtinGaloisEqPred438)
    (artin_galois_ne_zero_lem_468 : IsSchemesCurvesEqPred110) (MatrixLinearNs2210 : IsWittSubspaceEqPred1540) (artin_galois_eq_lem_6254 : IsArtinGaloisEqPred2052) (matrix_linear_eq_lem_1484 : IsWittSubspaceEqPred1080) (artin_galois_eq_lem_616 : IsWittSubspaceEqPred322)
    (matrix_linear_eq_lem_3174 : IsArtinGaloisEqPred1704) (artin_galois_eq_lem_2616 : CoreArithmeticNs2886) (artin_galois_eq_lem_10414 : IsMatrixLinearEqPred478) (matrix_linear_eq_lem_13552 : IsArtinGaloisEqPred810) (matrix_linear_eq_lem_4924 : IsArtinGaloisEqPred428)
    (artin_galois_eq_lem_2818 : IsCoreArithmeticEqPred2730) (core_arithmetic_eq_lem_12946 : IsArtinGaloisEqPred656) (artin_galois_eq_lem_3678 : IsArtinGaloisEqPred258) (artin_galois_eq_lem_7914 : IsArtinGaloisEqPred366) (artin_galois_eq_lem_3336 : IsArtinGaloisEqPred2066)
    (artin_galois_eq_lem_8686 : IsArtinGaloisEqPred1388) (artin_galois_eq_lem_1908 : IsArtinGaloisEqPred1206) :
    ArtinGaloisNs206 → MatrixLinearStruct228 → MatrixLinearNs1334.LinIndepProdStruct → IsArtinGaloisExistsPred288 → IsSubmoduleExistsPred50 → IsSumLePred102 → PolynomialRingsNs368 := by
  intro k abs_exists_lem_148 schemesCurvesDef_666 it polynomial_rings_eq_lem_2330 polynomial_rings_eq_lem
  have h_step_hyp_38854 : MatrixLinearNs2880 := matrix_linear_eq_lem_2404 k
  have h_step_hyp_29312 : ConvexMeasureNs1732 := matrix_linear_eq_lem_9530 k
  have h_step_hyp_59426 : MatrixLinearNs2612 := matrix_linear_eq_lem_522 k
  have h_step_hyp_30168 : PolynomialRingsLiftNs4 := matrix_linear_eq_lem_12272 k h_step_hyp_59426
  have h_step_hyp_38196 : MatrixLinearNs2910 := matrix_linear_eq_lem_5104 k
  have h_step_hyp_48980 : MatrixLinearLocalNs2 := matrix_linear_eq_lem_5836 k
  have h_step_hyp_54844 : MatrixLinearNs1826 := matrix_linear_eq_lem_9844 k abs_exists_lem_148 h_step_hyp_48980
  have h_step_hyp_30974 : MatrixLinearTransportNs := matrix_linear_eq_lem_3578 k h_step_hyp_30168 h_step_hyp_38196 h_step_hyp_54844
  have h_step_hyp_27788 : ArtinGaloisNs1554 := matrix_linear_eq_lem_6462 k abs_exists_lem_148
  have h_step_hyp_25106 : IsAbelianHeightsExistsPred240 := artin_galois_eq_lem_8378
  have h_step_hyp_35118 : ArtinGaloisNs1784 := artin_galois_eq_lem_10444 k abs_exists_lem_148 h_step_hyp_25106
  have h_step_hyp_21854 : MatrixLinearNs2390 := matrix_linear_eq_lem_3090 k abs_exists_lem_148 h_step_hyp_25106
  have h_step_hyp_15862 : ArtinGaloisNs960 := artin_galois_eq_lem_4108
  have h_step_hyp_11016 : MatrixLinearNs2346 := matrix_linear_eq_lem_7636
  have h_step_hyp_31220 : MatrixLinearNs2732 := matrix_linear_eq_lem_2904 schemesCurvesDef_666 h_step_hyp_15862 h_step_hyp_11016
  have h_step_hyp_33644 : MatrixLinearMapsNs2 := matrix_linear_eq_lem_806 k abs_exists_lem_148 h_step_hyp_25106
  have h_step_hyp_2380 : ArtinGaloisNs2064 := artin_galois_eq_lem_6486 k abs_exists_lem_148 h_step_hyp_25106 h_step_hyp_31220
  have h_step_hyp_23786 : MatrixLinearNs566 := matrix_linear_eq_lem_11622 k abs_exists_lem_148 h_step_hyp_25106
  have h_step_hyp_60716 : MatrixLinearNs820 := matrix_linear_eq_lem_12504 k abs_exists_lem_148 h_step_hyp_25106
  have h_step_hyp_19008 : PolynomialRingsNs1300 := artin_galois_eq_lem_138 k abs_exists_lem_148 h_step_hyp_25106 h_step_hyp_48980 h_step_hyp_35118 h_step_hyp_21854 h_step_hyp_60716
  have h_step_hyp_60330 : CoreArithmeticNs2342 := artin_galois_eq_lem_9760 k abs_exists_lem_148 h_step_hyp_25106 polynomial_rings_eq_lem_2330 polynomial_rings_eq_lem h_step_hyp_48980 h_step_hyp_27788 h_step_hyp_2380 h_step_hyp_23786 h_step_hyp_19008
  have h_step_hyp_23980 : ConvexMeasureNs := artin_galois_eq_lem_156 k abs_exists_lem_148
  have h_step_hyp_39194 : ArtinGaloisNs68 := artin_galois_eq_zero_lem_94 k abs_exists_lem_148 h_step_hyp_23980
  have h_step_hyp_28450 : ArtinGaloisNs974 := artin_galois_eq_lem_9072 k abs_exists_lem_148
  have h_step_hyp_60136 : ArtinGaloisNs2264 := artin_galois_eq_lem_6752 k abs_exists_lem_148
  have h_step_hyp_15876 : MatrixLinearMatrixNs := matrix_linear_eq_lem_552 k abs_exists_lem_148 h_step_hyp_60136
  have h_step_hyp_3910 : PointBounds := SchemesCurvesNs170 k abs_exists_lem_148
  have h_step_hyp_38694 : ArtinGaloisNs1622 := artin_galois_eq_lem_4990 k abs_exists_lem_148 h_step_hyp_60136 h_step_hyp_3910
  have h_step_hyp_25602 : ArtinGaloisNs2458 := artin_galois_le_lem_2190 k abs_exists_lem_148
  have h_step_hyp_59680 : ArtinGaloisNs2658 := artin_galois_eq_lem_2614 k abs_exists_lem_148 h_step_hyp_39194 h_step_hyp_25602
  have h_step_hyp_36196 : Span := artin_galois_eq_lem_7216 k abs_exists_lem_148 h_step_hyp_25602
  have h_step_hyp_11740 : ArtinGaloisNs6 := artin_galois_eq_lem_5254 k abs_exists_lem_148
  have h_step_hyp_5398 : ArtinGaloisNs1196 := artin_galois_eq_lem_6362 k abs_exists_lem_148
  have h_step_hyp_4858 : ArtinGaloisNs302 := artin_galois_eq_lem_4212 k abs_exists_lem_148 h_step_hyp_23980 h_step_hyp_36196 h_step_hyp_11740 h_step_hyp_5398
  have h_step_hyp_12318 : ArtinGaloisNs3212 := artin_galois_eq_lem_5274 k abs_exists_lem_148 h_step_hyp_28450
  have h_step_hyp_10446 : ArtinGaloisNs860 := artin_galois_eq_lem_3694 k abs_exists_lem_148 h_step_hyp_28450
  have h_step_hyp_41920 : ArtinGaloisNs944 := artin_galois_eq_lem_7098 k abs_exists_lem_148
  have h_step_hyp_58510 : MatrixLinearNormsNs := matrix_linear_iff_lem_990 k
  have h_step_hyp_26696 : ArtinGaloisNs1540 := artin_galois_eq_lem_4066 k abs_exists_lem_148
  have h_step_hyp_31518 : ArtinGaloisNs1198 := artin_galois_eq_lem_210 k abs_exists_lem_148 h_step_hyp_28450 h_step_hyp_26696
  have h_step_hyp_42716 : ArtinGaloisNs2744 := artin_galois_eq_lem_9894 k
  have h_step_hyp_19892 : CoreArithmeticNs194 := artin_galois_eq_lem_4336 k
  have h_step_hyp_29830 : ConvexMeasureNs30 := matrix_linear_eq_lem_3922 k abs_exists_lem_148
  have h_step_hyp_10010 : ArtinGaloisNs8 := artin_galois_eq_lem_1844 k
  have h_step_hyp_42494 : ArtinGaloisNs2536 := artin_galois_eq_lem_6764 k
  have h_step_hyp_17656 : MatrixLinearValueNs := matrix_linear_eq_lem_4878 k
  have h_step_hyp_41442 : CoreArithmeticNs3938 := core_arithmetic_eq_lem_20084 k
  have h_step_hyp_44276 : CoreArithmeticNs206 := artin_galois_subset_lem_60 k
  have h_step_hyp_34848 : CoreArithmeticNs3364 := artin_galois_ne_zero_lem_468 k
  have h_step_hyp_19266 : ArtinGaloisNs760 := artin_galois_eq_lem_616 k
  have h_step_hyp_44936 : MatrixLinearNs2872 := matrix_linear_eq_lem_3174 k abs_exists_lem_148
  have h_step_hyp_63344 : ArtinGaloisNs490 := matrix_linear_eq_lem_13552
  have h_step_hyp_7252 : MatrixLinearNs666 := matrix_linear_eq_lem_4924 k
  have h_step_hyp_34662 : HeightGap := core_arithmetic_eq_lem_12946 k abs_exists_lem_148 h_step_hyp_7252
  have h_step_hyp_9432 : IsFinrankNeZeroPred16 := artin_galois_eq_lem_3678 k h_step_hyp_63344 h_step_hyp_7252 h_step_hyp_34662
  have h_step_hyp_44984 : ArtinGaloisNs2404 := artin_galois_eq_lem_7914 k abs_exists_lem_148 h_step_hyp_7252
  have h_step_hyp_1084 : ArtinGaloisNs1370 := artin_galois_eq_lem_3336 k abs_exists_lem_148 h_step_hyp_28450 h_step_hyp_44936 h_step_hyp_7252 h_step_hyp_44984
  have h_step_hyp_10388 : IsSumExistsPred80 := artin_galois_eq_lem_1908 k h_step_hyp_10010 h_step_hyp_7252 h_step_hyp_9432 h_step_hyp_44984 h_step_hyp_1084
  have h_step_hyp_26478 : IsWittSubspaceLePred48 := matrix_linear_prop_lem_2592 h_step_hyp_15876 h_step_hyp_38694 h_step_hyp_59680 h_step_hyp_4858 h_step_hyp_12318 h_step_hyp_10446
    h_step_hyp_41920 h_step_hyp_58510 h_step_hyp_31518 h_step_hyp_42716 h_step_hyp_19892
  have h_step_hyp_59738 : Bounded2 := MatrixLinearNs2210 k abs_exists_lem_148 h_step_hyp_7252
  have h_step_hyp_55044 : ArtinGaloisNs1288 := artin_galois_eq_lem_6254 k abs_exists_lem_148 h_step_hyp_7252
  have h_step_hyp_49880 : WittSubspaceSystemNs := matrix_linear_eq_lem_1484 k abs_exists_lem_148 h_step_hyp_7252 h_step_hyp_55044
  have h_step_hyp_10126 : Uniform2 := artin_galois_eq_lem_2616 k h_step_hyp_23980 h_step_hyp_26478 h_step_hyp_42494 h_step_hyp_17656 h_step_hyp_41442 h_step_hyp_44936
  have h_step_hyp_38910 : IsPrimeSpectrumIdealNormIdealExistsPred50 := artin_galois_eq_lem_10414 k h_step_hyp_42494 h_step_hyp_17656 h_step_hyp_41442 h_step_hyp_44276 h_step_hyp_34848 h_step_hyp_59738 h_step_hyp_55044 h_step_hyp_49880 h_step_hyp_19266
  have h_step_hyp_55046 : ArtinGaloisNs2320 := artin_galois_eq_lem_2818 k h_step_hyp_42494 h_step_hyp_41442 h_step_hyp_55044 h_step_hyp_63344 h_step_hyp_7252
  have h_step_hyp_7126 : CoreArithmeticNs144 := artin_galois_eq_lem_8686 k abs_exists_lem_148 h_step_hyp_25106 h_step_hyp_7252 h_step_hyp_55044
  exact core_arithmetic_eq_lem_224 k it h_step_hyp_29830 h_step_hyp_10010 h_step_hyp_10126 h_step_hyp_38910 h_step_hyp_38854 h_step_hyp_29312 h_step_hyp_59426 h_step_hyp_30974 h_step_hyp_55046 h_step_hyp_7126 h_step_hyp_33644 h_step_hyp_10388
    h_step_hyp_60330 h_step_hyp_44984 h_step_hyp_1084 h_step_hyp_7252

end Arithmetic2.Parshin.ArtinGaloisNs2
