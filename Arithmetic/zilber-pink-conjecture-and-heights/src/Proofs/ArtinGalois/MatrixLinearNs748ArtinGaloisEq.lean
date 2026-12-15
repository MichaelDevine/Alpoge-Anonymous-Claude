import Proofs.AbelianHeights.LeMatrixLinearExists
import Proofs.MatrixLinear.MatrixLinearNs1854FinrankExists56
import Proofs.CombinatoricsGraph.ICoreArithmeticEq
import Proofs.ArtinGalois.MatrixLinearNs748CardLe158
set_option autoImplicit false
noncomputable section
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option pp.maxSteps 60
section
namespace OptimalSubvarieties.MatrixLinearNs748
open Matrix Complex NumberField MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1854
open OptimalSubvarieties.MatrixLinearNs1842 (absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred core_arithmetic_eq_lem_154 IsMatrixExistsPred38)
open MatrixLinearNs790 (artinGaloisDef_26 artinGaloisDef_98 matrix_linear_exists_lem SchemesCurvesNs116)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem artin_galois_eq_lem_3050 (idealNormIdealDiscrDef_2 : CoreArithmeticNs1418.MatrixDetCoprimeStruct2) : MatrixLinearNs790.MatrixCardAbsStruct2 :=
  have h := core_arithmetic_prop_lem_3652
  have c2 := h.val_fld_4204 h.hA1
  MatrixLinearNs790.matrix_linear_eq_lem_7108 h.val_fld_5594 MatrixLinearNs790.Z.matrix_linear_eq_lem_3956 matrix_linear_eq_lem_6040 idealNormIdealDiscrDef_2 (h.val_fld_1674 h.val_fld_802 h.hR1) (MatrixLinearNs790.matrix_linear_eq_lem_6758 (MatrixLinearNs790.core_arithmetic_eq_lem_11908 h.hA1 (h.val_fld_1540 h.hA1 (h.val_fld_2980 h.hA2)
    (h.val_fld_2448 h.hB1 h.val_fld_2436 h.val_fld_5392 h.val_fld_3474) h.val_fld_5610 c2 (h.val_fld_6038 h.val_fld_5594 c2) h.val_fld_5548) (h.val_fld_4990 h.hA1 (h.val_fld_918 h.val_fld_5760)) (h.val_fld_3622 h.hA1)) h.val_fld_802)
    (MatrixLinearNs790.matrix_linear_eq_lem_10460 h.val_fld_802 h.hR1)
theorem artin_galois_eq_lem_4088 (f : Frame) (idealNormIdealDiscrDef_2 : CoreArithmeticNs1418.MatrixDetCoprimeStruct2) : IsAbelianHeightsExistsPred104 := by
  intro g M R₀ G
  have core_arithmetic_le_lem_6338 := f.val_fld_2330
  have val_fld_3346 := f.val_fld_4048
  have abs_lt_lem_182 := matrix_linear_eq_lem_12394 f
  have d0 := MatrixLinearNs790.convex_measure_eq_zero_lem_18
  have d3 := MatrixLinearNs790.D.combinatorics_graph_eq_lem_46
  have g2 := coreArithmeticDef_14 f.val_fld_5668 f.val_fld_5600 MatrixLinearNs790.linear_recurrence_eq_lem_96
  have coreArithmeticDef_2204 := coreArithmeticDef_2204 val_fld_3346 f.val_fld_5780 abs_lt_lem_182
  have matrix_linear_eq_lem_266 := matrix_linear_eq_lem_5006 f
  obtain ⟨hB₀, β⟩ := CoreArithmeticNs1418.core_arithmetic_le_lem_2772 G
  obtain ⟨c, -, -, mvpoly_poly_eq_lem_1066, c0, h_step_hyp_57188, B, -⟩ := CoreArithmeticNs1418.exp_norm_sum_exists_lem G
  have hM := G.polynomial_rings_prop_lem_952.1
  have g1 := matrix_linear_exists_lem_1412 f.val_fld_3190 abs_lt_lem_182 (MatrixLinearNs790.IsComplexAnalyticEqPred178 MatrixLinearNs790.matrix_linear_le_lem_136) hM G.polynomial_rings_prop_lem_952.2.1 B G.galois_mem_lem_4
  have artin_galois_eq_lem_1364 := matrix_linear_eq_lem_5726 g M R₀ G
  rw [← mvpoly_poly_eq_lem_1066] at artin_galois_eq_lem_1364 ⊢
  clear B
  obtain ⟨m, rfl⟩ := G.polynomial_rings_prop_lem_952.2.1
  obtain ⟨κ, h_le_hyp_11092, artin_galois_eq_lem_4184⟩ := matrix_linear_exists_lem_66 core_arithmetic_le_lem_6338 (matrix_linear_eq_lem_13904 f.val_fld_5668 core_arithmetic_le_lem_6338) g c c0 R₀ hB₀ β h_step_hyp_57188
  obtain ⟨a, h_le_hyp_1686, matrix_linear_eq_lem_8308⟩ := artin_galois_eq_lem_3050 idealNormIdealDiscrDef_2 (artinGaloisDef_1040 g) _ (hB₀.E 1) (CoreArithmeticNs1418.card_abs_le_lem_14 hB₀ β)
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at h_le_hyp_1686
  obtain ⟨c', h_card_le_hyp_254, c1, witt_subspace_eq_lem_3180⟩ := combinatorics_graph_eq_lem_3918 g c c0 R₀ hB₀ β h_step_hyp_57188
  obtain ⟨C, polynomialRingsDef_244⟩ : ∃ C : ℝ, C = CoreArithmeticNs1418.E 4 R₀ := ⟨_, rfl⟩
  obtain ⟨n, h_finrank_hyp_72, hn⟩ : ∃ n : ℕ, n ≤ CoreArithmeticNs1418.E 5 R₀ ∧ |C| + 1 / c' ≤ n := ⟨CoreArithmeticNs1418.E 4 R₀ + CoreArithmeticNs1418.E 2 R₀,
    CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 4) hB₀ ((CoreArithmeticNs1418.Le.coreArithmeticDef_56 le_rfl).add (CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18 le_rfl (by decide))), by
      rw [polynomialRingsDef_244, Nat.abs_cast, one_div, Nat.cast_add]; exact add_le_add le_rfl h_card_le_hyp_254⟩
  rw [← polynomialRingsDef_244] at artin_galois_eq_lem_1364
  obtain ⟨e, h_le_hyp_7128, he⟩ := MatrixLinearNs776.log_le_lem (k := 13) hB₀ (f := fun x => n * x ^ 2 + g * (n + n * x ^ 2) + (x + (g + Fintype.card (artinGaloisDef_1040 g)) + n * x ^ 2 + 2) ^ a +
    ((x + (g + Fintype.card (artinGaloisDef_1040 g)) + n * x ^ 2 + 2) ^ a + 2) ^ κ) (by repeat' first | (with_reducible first | exact OptimalSubvarieties.MatrixLinearNs776.polynomial_rings_eq_lem_6 | apply OptimalSubvarieties.MatrixLinearNs776.const | apply OptimalSubvarieties.MatrixLinearNs776.add | apply OptimalSubvarieties.MatrixLinearNs776.mul | apply OptimalSubvarieties.MatrixLinearNs776.pow) | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34 | apply CoreArithmeticNs1418.Le.matrix_linear_exists_lem))
  refine ⟨2 * e, (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 14) hB₀ (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34 | apply CoreArithmeticNs1418.Le.matrix_linear_exists_lem))), ?_⟩
  clear β h_step_hyp_57188 h_le_hyp_11092 h_le_hyp_1686 h_card_le_hyp_254 h_finrank_hyp_72 h_le_hyp_7128 hB₀ polynomialRingsDef_244 mvpoly_poly_eq_lem_1066 G
  intro τ k η hr hk hh
  have matrix_eq_zero_lem_168 := artin_galois_eq_lem_1364 τ k η hr hk hh
  obtain ⟨val_fld_3528, s, s0, hs⟩ := hh
  obtain ⟨𝔩, hl⟩ := (matrix_linear_eq_lem_266 g τ hk.1).2.2.1
  obtain ⟨q, hq⟩ := (core_arithmetic_le_lem_6338 g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨T, val⟩ := (abs_lt_lem_182 g).2 τ hk.1
  have := hk.2.1
  have m0 : 0 < m := by omega
  have hI : I ∈ k := matrix_linear_ne_zero_lem_140 m0 ▸ pow_mem hk.2.2.1 _
  have D := d3 _ _ _ _ g k η ((d0 _ _ _ _ s s0).1 T) ((d0 _ _ (-artinGaloisDef_132 τ) _ s s0).2.1 g (deriv_eq_lem_18 g τ hk.1)) hI val_fld_3528 (fun c => by
    have : (s • MatrixLinearNs1854.IsArtinGaloisLePred46 τ) (MatrixLinearNs790.det_eq_lem_278 c) = s * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (4 * m) τ fun i => ⟨c i * (2 * m), by
        have := (c i).2
        nlinarith⟩ := by
      rw [matrix_linear_eq_zero_of_mvpoly_poly_lem_124, ← val, Pi.smul_apply, smul_eq_mul]
      congr 2
      ext i
      have : (m : ℝ) ≠ 0 := by exact_mod_cast m0.ne'
      simp only [MatrixLinearNs790.det_eq_lem_278]
      push_cast
      field_simp
      ring
    rw [this]
    exact hs _)
  have t0 : (2 : ℂ) ^ g ≠ 0 := pow_ne_zero _ two_ne_zero
  have h_finrank_le_hyp_128 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η + 1 := by positivity
  obtain ⟨S, N, hN, bN⟩ := matrix_linear_eq_lem_8308 _ _ _ k _ (|C| * ((Module.finrank ℚ k + 1) * η + 1)) 𝔩 q
    ((d0 _ _ _ _ _ t0).1 ((d0 _ _ _ _ s s0).1 T)) D (abs_lt_lem_182 g).1 (by positivity)
    (fun i j => by
      rw [Matrix.neg_apply, abs_neg]
      exact (matrix_eq_zero_lem_168 i j).trans (mul_le_mul_of_nonneg_right (le_abs_self C) x0))
    (fun A hA => ((val_fld_3346 g 𝔩 τ).2 hl.1).2.1 A hA)
    (fun x hx 𝔪 h => sInf_le (s := {𝔥 : Lie g | artinGaloisDef_132 τ ∈ matrixLinearDef_666 𝔥}) (neg_mem_iff.1 h) (hl.2.1 hx)) hq
    ((d0 _ _ (-artinGaloisDef_132 τ) _ _ t0).2.2 _ _ ((d0 _ _ (-artinGaloisDef_132 τ) _ s s0).2.2 _ _ fun σ hσ N MatrixLinearNs996 => by
      obtain ⟨u, mk, h4⟩ := g1 τ k σ hk hσ
      have val_iff_lem_160 : (N : ℤ) ∣ ((2 * N ^ 2 : ℕ) : ℤ) := ⟨2 * N, by push_cast; ring⟩
      refine ⟨_, (coreArithmeticDef_2204 g σ τ u N mk MatrixLinearNs996).1, fun ψ h i j => val_iff_lem_160.trans (g2 g σ τ u mk h4 _ (by positivity) ψ h i j),
        fun x hx => ?_⟩
      exact ((coreArithmeticDef_2204 g σ τ u _ mk (by positivity)).2 𝔩 hl x hx).imp fun y h => ⟨h.1, fun i j => val_iff_lem_160.trans (h.2 i j)⟩))
  replace he := (he (Module.finrank ℚ k + η + 1) (by positivity)).trans (matrix_linear_le_lem_414 (by positivity)
    (show _ ≤ (Module.finrank ℚ k + η + 2) ^ 2 by nlinarith) e)
  have coreArithmeticDef_942 := Nat.le_ceil (Module.finrank ℚ k + η + 1)
  push_cast at he
  generalize (⌈Module.finrank ℚ k + η + 1⌉₊ : ℝ) = x at he coreArithmeticDef_942
  have x1 : 0 ≤ x := by linarith
  have i0 : 0 < 1 / c' := by positivity
  have mvpoly_poly_eq_lem_1986 : |C| * ((Module.finrank ℚ k + 1) * η + 1) ≤ n * x ^ 2 :=
    mul_le_mul (by linarith) (by nlinarith) x0 (Nat.cast_nonneg _)
  have polynomial_rings_eq_lem_4406 := pow_le_pow_left₀ (by positivity) (show Module.finrank ℚ k + (η + g + Fintype.card (artinGaloisDef_1040 g)) +
    |C| * ((Module.finrank ℚ k + 1) * η + 1) + 2 ≤ x + (g + Fintype.card (artinGaloisDef_1040 g)) + n * x ^ 2 + 2 by linarith) a
  have polynomial_rings_eq_lem_3516 := pow_le_pow_left₀ (by positivity) (add_le_add_left (bN.trans polynomial_rings_eq_lem_4406) 2) κ
  replace matrix_eq_zero_lem_168 := fun i j => (matrix_eq_zero_lem_168 i j).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) x0).trans mvpoly_poly_eq_lem_1986)
  have polynomial_rings_exists_lem_690 : sumDef_590 τ ≤ g * (n + n * x ^ 2) := (Finset.sum_le_card_nsmul _ _ (n + n * x ^ 2) fun i _ => by
    have h : |artinGaloisDef_132 τ (.inl i) (.inr i) + (τ i i).im| ≤ 1 / c' := (le_div_iff₀' c1).2 ((witt_subspace_eq_lem_3180 τ hr).2 (.inl i) (.inr i))
    linarith [(abs_le.1 h).2, (abs_le.1 (matrix_eq_zero_lem_168 (.inl i) (.inr i))).1, abs_nonneg C]).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have p1 : 0 ≤ n * x ^ 2 := by positivity
  have p2 : 0 ≤ g * (n + n * x ^ 2) := by positivity
  have core_arithmetic_ne_zero_lem_70 : 0 ≤ (x + (g + Fintype.card (artinGaloisDef_1040 g)) + n * x ^ 2 + 2) ^ a := by positivity
  have matrix_linear_le_lem_512 : 0 ≤ ((x + (g + Fintype.card (artinGaloisDef_1040 g)) + n * x ^ 2 + 2) ^ a + 2) ^ κ := by positivity
  exact ⟨fun i j => by linarith [matrix_eq_zero_lem_168 i j], by linarith, core_arithmetic_le_lem_6308 S (by linarith), 𝔩, hl,
    core_arithmetic_le_lem_6308 ((artin_galois_eq_lem_4184 𝔩 τ hl.1.1).1 N hr hN) (by linarith)⟩
theorem combinatorics_graph_eq_lem_1974 (polynomial_rings_le_lem_1128 : IsArtinGaloisMemPred24) (sqrtNormIntegralDef : ArtinGaloisNs94) (d : IsArtinGaloisMemPred32) {g M : ℕ} (tac_step_4 : MatrixLinearNs1698.ArtinGaloisNs636 g M) : ∀ (τ : ArtinGaloisNs1088 g) k σ, ArtinGaloisNs846 M k τ →
    SchemesCurvesNs450 k σ → ∃ u, SchemesCurvesNs244 σ τ τ u ∧ TensorLiouvilleNs68 (2 * M) (u (2 * M)) 1 := by
  have c2 := MatrixLinearNs790.IsComplexAnalyticEqPred178 MatrixLinearNs790.matrix_linear_le_lem_136
  obtain ⟨_, 𝒯, ⟨hM, val_fld_1812, -⟩, -, B, -, a1⟩ := tac_step_4
  intro τ k σ hk hσ
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast artin_galois_eq_lem_9808 (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (linear_recurrence_mem_of_coeff_val_lem hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), matrix_linear_eq_lem_6084] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : MatrixLinearNs2372.TensorLiouvilleNs68 (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, h_ne_zero_hyp_520, h⟩ := mk.val
  replace h : ∀ c, σ (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c) = κ * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [matrix_linear_eq_zero_lem_934] at p
    rw [matrix_linear_eq_lem_14048 d hk.1, matrix_linear_eq_lem_14048 d mk.tgt, ← matrix_linear_eq_lem_10000 d hk.1, h M _ (by positivity) dvd_rfl, matrix_linear_eq_lem_10000 d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := MatrixLinearNs790.matrix_eq_lem_1104.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, MatrixLinearNs790.zmodZmodDef, MatrixLinearNs790.zmodZmodDef, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, MatrixLinearNs2180⟩ := B.polynomial_rings_prop_of_mvpoly_poly_lem_412 τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 MatrixLinearNs2180 c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ / σ (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀), div_ne_zero (mul_ne_zero h_ne_zero_hyp_520 n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [artin_galois_eq_lem_56, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have h_eq_hyp_5336 := (B.polynomial_rings_prop_of_mvpoly_poly_lem_702 γ hγ).imp (matrix_linear_eq_lem_9064 (val_fld_1812.mul_left 2)) (matrix_linear_eq_lem_9064 (val_fld_1812.mul_left 2))
  have core_arithmetic_le_lem_3474 : 2 * M ∣ 2 * M ^ 2 := ⟨M, by ring⟩
  have u4 := (matrix_zmod_iff_lem_8.1 (mk.core_arithmetic_ne_zero_lem_468 _ _ (by positivity) core_arithmetic_le_lem_3474)).trans (matrix_zmod_iff_lem_8.1 (matrix_linear_eq_lem_9064 core_arithmetic_le_lem_3474 u1))
  have mk' := (polynomial_rings_le_lem_1128 g).1 σ _ _ _ _ _ _ mk ((polynomial_rings_le_lem_1128 g).2 γ τ' mk.tgt h_eq_hyp_5336)
  obtain h | h := B.polynomial_rings_prop_of_mvpoly_poly_lem_702 γ hγ
  · exact ⟨_, mk', by simpa only [matrix_zmod_iff_lem_8, map_mul, u4, map_one, mul_one] using h⟩
  · have := (polynomial_rings_le_lem_1128 g).2 ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩ _ hk.1 (.inr fun _ _ => by simp)
    rw [(sqrtNormIntegralDef g).1 (-1), show combinatoricsGraphDef_32 (-1 : AbelianHeightsNs14 g ℤ) = -1 from (MatrixLinearNs790.matrix_eq_lem_896 1).trans (congrArg _ MatrixLinearNs790.matrix_eq_lem_350),
      ((sqrtNormIntegralDef g).2.2.1 _).2] at this
    exact ⟨_, (polynomial_rings_le_lem_1128 g).1 σ _ _ _ _ _ _ mk' this, by
      simp only [matrix_zmod_iff_lem_8, map_mul, u4, map_one, mul_one, matrix_zmod_iff_lem_8.1 h, map_neg, neg_mul_neg]⟩
end OptimalSubvarieties.MatrixLinearNs748
end
section
namespace OptimalSubvarieties.MatrixLinearNs748
open Matrix Complex NumberField MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1854
open OptimalSubvarieties.MatrixLinearNs1842 (absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred core_arithmetic_eq_lem_154 IsMatrixExistsPred38)
open MatrixLinearNs790 (artinGaloisDef_26 artinGaloisDef_98 matrix_linear_exists_lem SchemesCurvesNs116)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem artin_galois_eq_lem_2372 : Ext → IsPrimeExistsPred82 := by
  intro ⟨f, _, _, artin_galois_le_lem_818, _, b, galois_mem_lem_4⟩ g M tac_step_4 matrix_linear_prop_of_submodule_val_lem R₀ hB₀ β β'
  have d := matrix_linear_eq_lem_12394 f
  have g1 := combinatorics_graph_eq_lem_1974 f.val_fld_3190 f.hL2 d tac_step_4
  have g2 := combinatorics_graph_eq_lem_1974 f.val_fld_3190 f.hL2 d matrix_linear_prop_of_submodule_val_lem
  obtain ⟨_, _, ⟨hM, val_fld_1812, -⟩, -, -, -, -⟩ := tac_step_4
  obtain ⟨_, 𝒯, -, -, B, -, -⟩ := matrix_linear_prop_of_submodule_val_lem
  obtain ⟨C, h_le_hyp_11092, matrix_linear_lt_lem_352⟩ := T.combinatorics_graph_lt_lem_716 f.hL2 d (MatrixLinearNs790.linear_recurrence_eq_lem_6 MatrixLinearNs790.polynomial_rings_eq_lem_3572) g _ _ 𝒯 B (by positivity) _ (hB₀.E 1) (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hB₀ (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34 | apply CoreArithmeticNs1418.Le.matrix_linear_exists_lem))) (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hB₀ (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34 | apply CoreArithmeticNs1418.Le.matrix_linear_exists_lem)))
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at h_le_hyp_11092
  refine ⟨8 * (M ^ 2) ^ 2 * C, (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 2) hB₀ (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34 | apply CoreArithmeticNs1418.Le.matrix_linear_exists_lem))), fun τ k hk => ?_⟩
  clear β β' h_le_hyp_11092 hB₀
  have := hk.2.1
  obtain ⟨k₀, _, le, hz, d0⟩ := finrank_le_lem_88 k (n := 8 * (M ^ 2) ^ 2) (by positivity)
  obtain ⟨k₁, h1, d1⟩ := matrix_linear_lt_lem_352 τ k₀ {τ} inferInstance (by exact_mod_cast hz) fun σ hσ => by
    obtain ⟨u, mk, -⟩ := g1 τ k σ hk fun a ha => hσ a (le ha)
    exact ⟨τ, u, 1, mk, Finset.mem_singleton.2 (((f.hL2 g).1 _ _).trans ((congrArg (artinGaloisDef_1512 · τ) MatrixLinearNs790.matrix_eq_lem_350).trans
      ((f.hL2 g).2.2.1 τ).1))⟩
  have := h1.2.1
  refine ⟨k ⊔ k₁, inferInstance, le_sup_left, (IntermediateField.finrank_sup_le _ _).trans ((Nat.mul_le_mul_left _
    (d1.trans (Nat.mul_le_mul_right _ d0))).trans_eq (by simp; ring)), fun r v k' le core_arithmetic_eq_lem_15176 σ hσ N MatrixLinearNs996 n => ?_⟩
  obtain ⟨u₀, mk₀, u1⟩ := g2 τ k₁ σ h1 fun a ha => hσ a (le (le_sup_right (a := k) ha))
  obtain ⟨m1, e1, e2, -⟩ := (artin_galois_le_lem_818.2.2.1 g r).2.1 τ hk.1 v 0 isSymm_zero
  obtain ⟨T', u, mk, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, -⟩ := galois_mem_lem_4.1 g r σ _ τ u₀ m1 (e1.symm ▸ mk₀) 1 one_pos
  have H := fun N MatrixLinearNs996 n => artin_galois_exists_lem_474 b.2.1 mk (N := N) MatrixLinearNs996 n
  simp only [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662] at H
  obtain ⟨PolynomialRingsNs1186, MatrixLinearNs1124, -⟩ := b.1 g M hM (Dvd.dvd.trans ⟨2, rfl⟩ val_fld_1812) τ hk.1
  have : ∀ j, ∃ l : artinGaloisDef_1040 g → ℤ, (polynomial_rings_eq_lem_2610 T')ᵀ j = vᵀ j + artinGaloisDef_98 l := fun j => by
    obtain ⟨c, h⟩ := H M hM (Pi.single j 1)
    obtain ⟨s, h⟩ := h M
    have e : ∀ v : OptimalSubvarieties.MatrixLinearNs2262 g r ℝ, v *ᵥ artinGaloisDef_98 (Pi.single j 1) = vᵀ j := fun v => funext fun i => by
      simp [mulVec, dotProduct, artinGaloisDef_98, Pi.single_apply]
    rw [e, e, Int.cast_natCast, div_self (by positivity), one_smul, one_smul] at h
    replace h : ∀ a, σ (convex_measure_eq_lem_120 M τ (vᵀ j) a) = s * convex_measure_eq_lem_120 M τ ((polynomial_rings_eq_lem_2610 T')ᵀ j + artinGaloisDef_98 c) a := fun a => by
      obtain ⟨m, hm⟩ := MatrixLinearNs790.matrix_eq_lem_1104.1 u1
      rw [convex_measure_prop_of_coprime_lem, convex_measure_prop_of_coprime_lem, core_arithmetic_eq_lem_154, core_arithmetic_eq_lem_154, h, artin_galois_eq_lem_6438 ((d g).2 τ hk.1).1 hM]
      ext i
      rw [hm, add_mulVec, smul_mulVec, one_mulVec, MatrixLinearNs790.zmodZmodDef, MatrixLinearNs790.zmodZmodDef, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Int.cast_add, Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
    obtain ⟨a, n0⟩ := Function.ne_iff.1 (PolynomialRingsNs1186 (vᵀ j))
    have n1 := (map_ne_zero σ).2 n0
    obtain ⟨l, hl⟩ := MatrixLinearNs1124 ((polynomial_rings_eq_lem_2610 T')ᵀ j + artinGaloisDef_98 c) (vᵀ j) ⟨s * convex_measure_eq_lem_120 M τ (vᵀ j) a / σ (convex_measure_eq_lem_120 M τ (vᵀ j) a),
      div_ne_zero (mul_ne_zero (left_ne_zero_of_mul (h a ▸ n1)) n0) n1, funext fun i => by
        have := hσ _ (core_arithmetic_eq_lem_15176 j i a)
        rw [← convex_measure_prop_of_coprime_lem, map_div₀, h i, div_eq_div_iff n1 n0] at this
        rw [Pi.smul_apply, smul_eq_mul]
        field_simp
        linear_combination -this⟩
    exact ⟨-(c + M • l), funext fun i => by rw [hl]; simp [artinGaloisDef_98]⟩
  choose l hl using this
  obtain ⟨c, h⟩ := H N MatrixLinearNs996 n
  refine ⟨_, (of l)ᵀ *ᵥ n + c, ?_, fun a b => by
    simpa only [OptimalSubvarieties.complexAnalyticDef_42, MatrixLinearNs790.complexAnalyticDef_42, ofReal_div, ofReal_ofNat] using (coreArithmeticDef_2204 f.val_fld_4048 f.val_fld_5780 d g σ τ u₀ N mk₀ MatrixLinearNs996).1.2 a b⟩
  convert h using 7
  ext i
  simp [mulVec, dotProduct, artinGaloisDef_98, show ∀ j, polynomial_rings_eq_lem_2610 T' i j = v i j + l j i from fun j => congrFun (hl j) i, add_mul,
    Finset.sum_add_distrib, add_assoc]
end OptimalSubvarieties.MatrixLinearNs748
end
section
namespace OptimalSubvarieties.MatrixLinearNs748
open Matrix Complex NumberField MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1854
open OptimalSubvarieties.MatrixLinearNs1842 (absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred core_arithmetic_eq_lem_154 IsMatrixExistsPred38 CardStruct)
open MatrixLinearNs790 (artinGaloisDef_26 artinGaloisDef_98 matrix_linear_exists_lem SchemesCurvesNs116)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem artin_galois_eq_lem_1760 : Ext → CardStruct → AbelianHeightsNs24 → MatrixLinearNs1842.SubmoduleMatrixCardStruct10 → IsMatrixMemPred2 → SubmoduleMatrixCardStruct → ArtinGaloisNs26 → FinrankMatrixCardStruct → FinrankMatrixExpStruct → IsAbelianHeightsExistsPred104 → IsPrimeExistsPred82 → IsSubmoduleAbsExistsPred74 → IsAbsExistsPred176 := by
  intro ⟨f, linear_recurrence_eq_lem_228, _, artin_galois_le_lem_818, _, b, _⟩ h0 h1 n1 matrix_linear_eventually_of_submodule_lem_4 core_arithmetic_eq_lem_17920 pt dg matrix_linear_iff_lem_120 sum_eq_lem_1098 gp c1 g M b₀ ⟨G, lo, tac_step_4, matrix_linear_prop_of_submodule_val_lem⟩ r R₀ h_eq_hyp_1116 β'
  have hB₀ := (CoreArithmeticNs1418.core_arithmetic_le_lem_2772 G).1.mono h_eq_hyp_1116
  have h_eq_hyp_4954 := (CoreArithmeticNs1418.core_arithmetic_le_lem_2772 G).2.trans h_eq_hyp_1116
  have h_le_hyp_11642 := G.le.1.trans h_eq_hyp_1116
  obtain ⟨M0, val_fld_1812, -⟩ := G.polynomial_rings_prop_lem_952
  obtain ⟨e₁, h_le_hyp_11092, sum_eq_lem_1098⟩ := sum_eq_lem_1098 g M b₀ G
  replace h_le_hyp_11092 := h_le_hyp_11092.trans (CoreArithmeticNs1418.matrix_linear_le_lem_1746 15 h_eq_hyp_1116)
  obtain ⟨C, h_le_hyp_1686, gp⟩ := gp g M tac_step_4 matrix_linear_prop_of_submodule_val_lem R₀ hB₀ h_eq_hyp_4954 h_le_hyp_11642
  obtain ⟨C₀, C0, h_mem_hyp_624, lo⟩ : ∃ C₀ : ℝ, 0 < C₀ ∧ C₀ ≤ R₀ ∧ ∀ τ : ArtinGaloisNs1088 g, CombinatoricsGraphNs10 (1 / N.zmodZmodDef g) τ → ∀ y,
      Real.exp (-(C₀ * (1 + sumDef_590 τ))) ≤ ‖convex_measure_eq_lem_120 M τ y‖ ∧ ‖convex_measure_eq_lem_120 M τ y‖ ≤ C₀ :=
    ⟨b₀, Nat.cast_pos.2 (M0.trans_le G.le.1), Nat.cast_le.2 h_eq_hyp_1116, lo⟩
  generalize (1 / N.zmodZmodDef g : ℝ) = c at sum_eq_lem_1098 lo ⊢
  obtain ⟨m, e₂, h_card_le_hyp_254, h_finrank_hyp_72, core_arithmetic_eq_lem_17920⟩ := core_arithmetic_eq_lem_17920 (artinGaloisDef_1040 g) _ (hB₀.E 1) (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hB₀ (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34 | apply CoreArithmeticNs1418.Le.matrix_linear_exists_lem)))
  obtain ⟨e₃, h_le_hyp_7128, dg⟩ := dg (artinGaloisDef_1040 g) _ (hB₀.E 1) (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hB₀ (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34 | apply CoreArithmeticNs1418.Le.matrix_linear_exists_lem)))
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at h_card_le_hyp_254 h_finrank_hyp_72 h_le_hyp_7128
  obtain ⟨e₄, h_finrank_hyp_12, matrix_linear_iff_lem_120⟩ := matrix_linear_iff_lem_120 (artinGaloisDef_1040 g) M (m * r) val_fld_1812 M0 _ (hB₀.E 4) (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 3) hB₀ (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34 | apply CoreArithmeticNs1418.Le.matrix_linear_exists_lem))) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ h_le_hyp_11642) (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 3) hB₀ (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34 | apply CoreArithmeticNs1418.Le.matrix_linear_exists_lem)))
  obtain ⟨e₅, h_finrank_hyp_64, c1⟩ := c1 g r m _ (hB₀.E 3) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ h_eq_hyp_4954) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ β') h_card_le_hyp_254
  obtain ⟨c₁, h_eq_hyp_3008, n1⟩ := n1 (artinGaloisDef_1040 g) M val_fld_1812 M0 _ (hB₀.E 1) (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hB₀ (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34 | apply CoreArithmeticNs1418.Le.matrix_linear_exists_lem))) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ h_le_hyp_11642)
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at h_finrank_hyp_12 h_finrank_hyp_64 h_eq_hyp_3008
  obtain ⟨A₀, h_step_hyp_25274, hA⟩ : ∃ A₀ : ℕ, A₀ ≤ CoreArithmeticNs1418.E 2 R₀ ∧ max C₀ c₁ ≤ A₀ := ⟨_, le_rfl, max_le (CoreArithmeticNs1418.core_arithmetic_le_lem_154 2 h_mem_hyp_624) h_eq_hyp_3008⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun x => (x + x * x + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℕ, δ = fun x => (p x + 2) ^ e₂ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℕ, β = fun x => 2 * (2 * δ x ^ 2 * M) ^ 2 * (C * x ^ 2) * (2 * δ x ^ 2 * M + 2) ^ e₃ *
    (2 * δ x ^ 2 * M + 2) ^ e₃ := ⟨_, rfl⟩
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : ℕ → ℕ, Z = fun x => C * x ^ 2 * β x ^ Fintype.card (Fin (m * r)) + p x + 2 * (x + A₀ * (x + 1)) +
    (2 * δ x) ^ (2 * Fintype.card (artinGaloisDef_1040 g)) + A₀ * (2 + p x) := ⟨_, rfl⟩
  obtain ⟨e, h_ne_zero_hyp_1158, he⟩ := MatrixLinearNs776.core_arithmetic_eq_zero_lem_8 (k := 15) hB₀ (f := fun x => ((Z x + 2) ^ e₄ + δ x + 2) ^ e₅ + p x) (by
    subst IsConvexMeasureExistsPred82 hβ hδ hp; beta_reduce; repeat' first | (with_reducible first | exact OptimalSubvarieties.MatrixLinearNs776.polynomial_rings_eq_lem_6 | apply OptimalSubvarieties.MatrixLinearNs776.const | apply OptimalSubvarieties.MatrixLinearNs776.add | apply OptimalSubvarieties.MatrixLinearNs776.mul | apply OptimalSubvarieties.MatrixLinearNs776.pow) | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34 | apply CoreArithmeticNs1418.Le.matrix_linear_exists_lem))
  refine ⟨e, h_ne_zero_hyp_1158, fun T k X ⟨hT, hr, core_arithmetic_eq_lem_15176, _⟩ ⟨_, matrix_linear_le_lem_842, abs_mem_lem_412, rk, dX, hX⟩ => ?_⟩
  clear β' h_eq_hyp_4954 h_le_hyp_11642 h_mem_hyp_624 h_ne_zero_hyp_1158 h_le_hyp_11092 h_le_hyp_1686 h_card_le_hyp_254 h_finrank_hyp_72 h_le_hyp_7128 h_finrank_hyp_12 h_finrank_hyp_64 h_eq_hyp_3008 h_step_hyp_25274 hB₀ tac_step_4 matrix_linear_prop_of_submodule_val_lem G h_eq_hyp_1116
  replace hp := congrFun hp X
  replace hδ := congrFun hδ X
  replace hβ := congrFun hβ X
  replace IsConvexMeasureExistsPred82 := congrFun IsConvexMeasureExistsPred82 X
  replace he := he X
  beta_reduce at hp hδ hβ IsConvexMeasureExistsPred82 he
  generalize p X = p at *
  generalize δ X = δ at *
  generalize β X = β at *
  generalize Z X = Z at *
  have log_sum_prod_exists_lem : 2 ∣ M := Dvd.dvd.trans ⟨2, rfl⟩ val_fld_1812
  have d := matrix_linear_eq_lem_12394 f g
  have co := ((b.2.1 g r).1 T hT).2.2.2 M
  have ne := fun N MatrixLinearNs996 polynomial_rings_not_lem_24 y => convex_measure_prop_of_coprime_lem N _ y ▸ (b.1 g N MatrixLinearNs996 polynomial_rings_not_lem_24 _ hr.1).1 y
  simp only [convex_measure_prop_of_coprime_lem] at co
  have z0 : ∀ v : OptimalSubvarieties.MatrixLinearNs2262 g r ℝ, v *ᵥ artinGaloisDef_98 0 = 0 := fun v => by simp [show artinGaloisDef_98 (0 : Fin r → ℤ) = 0 from funext fun _ => Int.cast_zero]
  have matrix_linear_mem_lem_1776 : ∀ (v : OptimalSubvarieties.MatrixLinearNs2262 g r ℝ) j, v *ᵥ artinGaloisDef_98 (Pi.single j 1) = vᵀ j := fun v j => funext fun i => by
    simp [mulVec, dotProduct, artinGaloisDef_98, Pi.single_apply]
  have nu : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T) = core_arithmetic_eq_lem_154 (-J (Fin g) ℤ) (MatrixLinearNs1854.IsArtinGaloisLePred46 (tau_2 T)) M 0 := funext fun a => by
    rw [matrix_linear_eq_lem_14048 (matrix_linear_eq_lem_12394 f) hr.1]
    simp [core_arithmetic_eq_lem_154, SchemesCurvesNs116, artinGaloisDef_26, exp_norm_eq_lem_52]
  have s0 := artin_galois_le_lem_744 h0 h1 rk (ne M M0 log_sum_prod_exists_lem 0) (fun a => (none, a)) one_ne_zero fun a => by rw [(co (none, a)).2, nu, mul_one]
  have coeff_eq_zero_lem_232 := fun j a => (co (some ⟨(j, j), le_rfl⟩, a)).1
  simp only [submodule_matrix_le_lem_10] at coeff_eq_zero_lem_232
  have s1 := fun j => artin_galois_le_lem_744 h0 h1 rk (ne M M0 log_sum_prod_exists_lem ((polynomial_rings_eq_lem_2610 T)ᵀ j)) (fun a => (some ⟨(j, j), le_rfl⟩, a)) (CoreArithmeticNs4000.torus_fourier_ne_zero_lem_4 _) (coeff_eq_zero_lem_232 j)
  clear co coeff_eq_zero_lem_232 b artin_galois_le_lem_818 hT rk
  generalize tau_2 T = τ at *
  generalize polynomial_rings_eq_lem_2610 T = v at *
  have hk : ArtinGaloisNs846 M k τ := ⟨hr.1, matrix_linear_le_lem_842, abs_mem_lem_412, fun a b => by rw [artin_galois_eq_lem_56, nu]; exact s0.2.2 _ _⟩
  have T' := (d.2 τ hr.1).1
  have MatrixLinearNs766 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, 𝔩, hl, polynomial_rings_exists_lem_690⟩ := sum_eq_lem_1098 τ k _ hr hk (artin_galois_prop_of_finrank_lem h0 linear_recurrence_eq_lem_228 hk (nu ▸ ne M M0 log_sum_prod_exists_lem 0) dX (nu ▸ s0.2.1.trans hX))
  clear sum_eq_lem_1098
  have polynomial_rings_eq_lem_3520 : (Module.finrank ℚ k + X * X + 2 : ℝ) ^ e₁ ≤ p := by
    rw [hp]
    push_cast
    gcongr
  obtain ⟨A, D, a1, a2⟩ := core_arithmetic_eq_lem_17920 _ _ p T'.matrix_linear_eq_of_mvpoly_poly_lem_274 d.1 (Nat.cast_nonneg _) (core_arithmetic_le_lem_6308 polynomial_rings_eq_lem_3516 polynomial_rings_eq_lem_3520)
  clear core_arithmetic_eq_lem_17920
  rw [show ((p : ℝ) + 2) ^ e₂ = δ by exact_mod_cast hδ.symm] at a1
  have h_le_hyp_11232 : ∀ l, D l ≤ δ := fun l => by exact_mod_cast (a1 l).2.1
  obtain ⟨k₁, _, l1, d1, gp⟩ := gp τ k hk
  replace d1 := d1.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.cast_le.1 dX) 2))
  have nz : PolynomialRingsNs300 (MatrixLinearNs1854.IsArtinGaloisLePred46 τ) := fun P => by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 (ne 2 two_pos dvd_rfl P)
    exact ⟨a, by convert right_ne_zero_of_mul ha using 3; ext i; simp [MatrixLinearNs790.det_eq_lem_278, matrix_linear_exists_lem]⟩
  replace pt := fun l P k => pt _ _ _ _ (A l) (D l) M P k T' nz (matrix_linear_eventually_of_submodule_lem_4.2 g τ hr.1) (a1 l).1 M0 log_sum_prod_exists_lem
  have MatrixLinearNs996 : ∀ l, 0 < 2 * D l ^ 2 * M := fun l => by have := (a1 l).1.1; positivity
  obtain ⟨k₂, _, sqrtNormIntegralDef, d2, r2⟩ := finrank_card_le_lem_10 k₁ (b := β) (P := fun (i : Fin (m * r)) K => ArtinGaloisNs2632 K (core_arithmetic_eq_lem_154 (-J (Fin g) ℤ) (MatrixLinearNs1854.IsArtinGaloisLePred46 τ) M
      ((D i.divNat : ℝ)⁻¹ • toR (combinatoricsGraphDef_32 (coreArithmeticDef_1294 (A i.divNat))) *ᵥ vᵀ i.modNat))) fun i => by
    have G := fun K (le : k₁ ≤ K) σ hσ => gp r v K le (fun j a b => le (l1 ((s1 j).2.2 a b))) σ hσ _ (MatrixLinearNs996 i.divNat)
    obtain ⟨K₁, _, u1, core_arithmetic_le_lem_1694, abelianHeightsDef_260⟩ := finrank_le_lem_88 k₁ (n := 2 * (2 * D i.divNat ^ 2 * M) ^ 2) (by have := MatrixLinearNs996 i.divNat; positivity)
    have : NumberField K₁ := {}
    obtain ⟨K₂, _, core_arithmetic_eq_lem_20322, complexAnalyticDef_38, y2⟩ := dg _ _ _ K₁ _ _ T' (MatrixLinearNs996 _) fun σ hσ => G K₁ u1 σ hσ (Pi.single i.modNat 1)
    have : NumberField K₂ := {}
    obtain ⟨K₃, _, wittMvpolyPolyDef_84, complexAnalyticDef_128, h_val_hyp_172⟩ := dg _ _ _ K₂ _ _ T' (MatrixLinearNs996 _) fun σ hσ => G K₂ (u1.trans core_arithmetic_eq_lem_20322) σ hσ 0
    rw [matrix_linear_mem_lem_1776] at y2
    rw [z0] at h_val_hyp_172
    refine ⟨K₃, inferInstance, complexAnalyticDef_128.trans ((Nat.mul_le_mul_right _ (complexAnalyticDef_38.trans (Nat.mul_le_mul_right _ abelianHeightsDef_260))).trans ?_),
      fun K le a b => le ((pt _ _ K₃).2 (wittMvpolyPolyDef_84 (core_arithmetic_eq_lem_20322 core_arithmetic_le_lem_1694)) (fun a b => wittMvpolyPolyDef_84 (y2 a b)) h_val_hyp_172 a b)⟩
    have := h_le_hyp_11232 i.divNat
    rw [hβ]
    gcongr
  clear dg
  have : NumberField k₂ := {}
  obtain ⟨𝒜, polynomial_rings_not_lem_24, -, convexMeasureDef_106⟩ := n1 _ _ _ g T' (MatrixLinearNs1854.deriv_eq_lem_18 g τ hr.1) (by simp) s0.1
  clear n1
  have p0 : 0 ≤ absDef_560 (core_arithmetic_eq_lem_154 (-J (Fin g) ℤ) (MatrixLinearNs1854.IsArtinGaloisLePred46 τ) M 0) := s0.1.elim fun t h =>
    ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  have hC : c₁ * (absDef_560 (core_arithmetic_eq_lem_154 (-J (Fin g) ℤ) (MatrixLinearNs1854.IsArtinGaloisLePred46 τ) M 0) + 1) ≤ A₀ * (X + 1) :=
    mul_le_mul ((le_max_right _ _).trans hA) (by linarith [s0.2.1]) (by linarith) (Nat.cast_nonneg _)
  have submoduleDef_176 : ∀ y : ℕ, y ≤ Z → ∀ {t : ℝ}, t ≤ y → t ≤ Z := fun y h t ht => ht.trans (Nat.cast_le.2 h)
  have R := matrix_linear_iff_lem_120 _ _ _ g k₂ Z (of fun i : Fin (m * r) => (D i.divNat : ℝ)⁻¹ • toR (combinatoricsGraphDef_32 (coreArithmeticDef_1294 (A i.divNat))) *ᵥ vᵀ i.modNat)ᵀ
    T' (MatrixLinearNs1854.deriv_eq_lem_18 g τ hr.1) (by simp) d.1 (Nat.cast_le.2 (d2.trans ((Nat.mul_le_mul_right _ d1).trans (by omega))))
    (fun i j => submoduleDef_176 p (by omega) ((abs_neg _).trans_le ((mvpoly_poly_eq_lem_1986 i j).trans polynomial_rings_eq_lem_3520))) s0.1 (submoduleDef_176 X (by omega) (s0.2.1.trans hX))
    (fun i => by
      have witt_subspace_eq_lem_336 := (convexMeasureDef_106 _ ((polynomial_rings_not_lem_24 _).2 (s1 i.modNat).1)).1 _ (MatrixLinearNs996 i.divNat) (dvd_mul_left _ _)
      have core_arithmetic_exists_lem_182 := (convexMeasureDef_106 _ ((polynomial_rings_not_lem_24 _).2 s0.1)).1 _ (MatrixLinearNs996 i.divNat) (dvd_mul_left _ _)
      refine ((pt _ _ k).1 witt_subspace_eq_lem_336.1 core_arithmetic_exists_lem_182.1).imp_right fun h => submoduleDef_176 (2 * (X + A₀ * (X + 1)) +
        (2 * δ) ^ (2 * Fintype.card (artinGaloisDef_1040 g))) (by omega) (h.trans ?_)
      have := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (a1 i.divNat).2.1 zero_le_two)
        (2 * Fintype.card (artinGaloisDef_1040 g))
      push_cast
      linarith [witt_subspace_eq_lem_336.2, core_arithmetic_exists_lem_182.2, s0.2.1, (s1 i.modNat).2.1])
    (fun P x => (matrix_linear_eq_lem_5254 M0 (lo τ hr) P x).imp fun a h => h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (submoduleDef_176 (A₀ * (2 + p)) (by omega) (by
        push_cast
        nlinarith [(le_max_left _ _).trans hA, mul_le_mul_of_nonneg_left (polynomial_rings_eq_lem_4406.trans polynomial_rings_eq_lem_3520) C0.le, Nat.cast_nonneg (α := ℝ) p])))
      (norm_nonneg _))) (gp _ _ k₂ sqrtNormIntegralDef r2)
  obtain ⟨q, v₀, U, q0, core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50⟩ := c1 τ hr.1 v (fun l => coreArithmeticDef_1294 (A l)) D ((Z + 2) ^ e₄ + δ) core_arithmetic_eq_lem_15176 (fun l => ⟨(a1 l).1.1,
    (h_le_hyp_11232 l).trans (by omega), (a1 l).2.2.1, fun i j => (show |A l (i, 0) (j, 1)| ≤ δ by exact_mod_cast (a1 l).2.2.2 _ _).trans
      (by omega)⟩) a2 (R.mono (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) δ]))
  have combinatorics_graph_eq_lem_5482 : (p : ℝ) ≤ (X + 2) ^ e := by exact_mod_cast (Nat.le_add_left _ _).trans he
  replace he := (Nat.le_add_right _ _).trans he
  exact ⟨𝔩, q, v₀, U, hl, core_arithmetic_le_lem_6308 polynomial_rings_exists_lem_690 (polynomial_rings_eq_lem_3520.trans combinatorics_graph_eq_lem_5482), core_arithmetic_le_lem_6308 polynomial_rings_eq_lem_3516 (polynomial_rings_eq_lem_3520.trans combinatorics_graph_eq_lem_5482), q0, core_arithmetic_le_lem_1694.trans he,
    fun i j => (y2 i j).trans (by exact_mod_cast he), matrix_linear_eq_of_matrix_lem_1150 h_val_hyp_172 he, IsWittSubspaceLtPred50⟩
end OptimalSubvarieties.MatrixLinearNs748
end
section
namespace OptimalSubvarieties.MatrixLinearNs748
open Matrix Complex NumberField MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1854
open OptimalSubvarieties.MatrixLinearNs1842 (combinatorics_graph_mem_lem_360 PolynomialRingsNs2078 absDef_560 IsMvpolyPolyCoeffNeZeroPred ht PolynomialRingsNs1702 CardStruct)
open MatrixLinearNs790 (InjTypeclass matrixMatrixDef_106)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem finrank_exists_lem_22 (x : Ext) (h0 : CardStruct) (h1 : AbelianHeightsNs24) (hq : MatrixLinearNs1698.IsFinrankExistsPred68) {M R₀ : ℕ} (tac_step_4 : MatrixLinearNs1698.ArtinGaloisNs636 g M) (hB₀ : CoreArithmeticNs1418.ContainsSpecialLinear R₀) (β : g ≤ R₀)
    (β' : r ≤ R₀) (h_le_hyp_11642 : M ≤ R₀) : ∃ a : ℕ, a ≤ CoreArithmeticNs1418.E 4 R₀ ∧ ∀ (T : ArtinGaloisNs1088 (g + r)) (k : MatrixLinearNs1842.AlgClosureLoc10) [NumberField k]
    y (γ : IsMultiplicativeSpectrumPoint (g + r)) (X : ℕ), PolynomialRingsNs1702 M T k y → MatrixLinearNs1276 γ → arithmeticAction γ.1 T ∈ absDef_574 g r → Module.finrank ℚ k + ht y ≤ X →
      0 ≤ ht y ∧ ∃ k', IsFinrankLePred22 M (arithmeticAction γ.1 T) k' (a * X : ℕ) := by
  obtain ⟨c, h_le_hyp_11092, hq⟩ := hq g M tac_step_4 r R₀ hB₀ β β' h_le_hyp_11642
  obtain ⟨_, _, tac_step_4⟩ := tac_step_4
  have off := (x.b.2.2.2.2.1 g r M _ _ tac_step_4).off
  refine ⟨(Fintype.card (tensorLiouvilleDef_74 g r M) + 1) * 3 ^ c, (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 3) hB₀ (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34 | apply CoreArithmeticNs1418.Le.matrix_linear_exists_lem))), fun T k _ y γ X ⟨hT, abs_mem_lem_412, hy⟩ hγ hT' hX => ?_⟩
  clear β β' h_le_hyp_11642 h_le_hyp_11092 hB₀
  have ne : ∀ T ∈ absDef_574 g r, co M T ≠ 0 := fun T h => ((off T h).2 none).elim fun c h => Function.ne_iff.2 ⟨_, h⟩
  have rk : ArtinGaloisNs2632 k (co M T) := fun i j => (show _ = co M T i / co M T j from hy (i, j)) ▸ (y (i, j)).2
  obtain ⟨k', -, d, hk, b⟩ := hq T k _ 1 ⟨hT, inferInstance, abs_mem_lem_412, rk⟩ ((x.artin_galois_le_lem_818.2.1 g r).2.2.1 γ hγ).1
    ⟨one_pos, γ.1, by rw [Nat.cast_one, one_smul]; rfl⟩
  rw [← (x.fr.hL2 _).1] at hk b
  rw [show ((1 : ℕ) : ℝ) + 2 = 3 by norm_num] at b
  have sumDef_200 := (card_le_lem_158 h0 (ne T hT) hy).1
  have mvpoly_poly_eq_lem_1986 := ((h0.1 _ _).2.2.2 k y (ne T hT) hy).1
  have := hk.2.1
  have al : MatrixLinearNs1842.WittSubspaceNs1056 (co M (arithmeticAction γ.1 T)) := (h0.1 _ _).2.1.2 ⟨ne _ hT', fun i j => IntermediateField.isAlgebraic_iff.1
    (Algebra.IsAlgebraic.isAlgebraic (⟨_, hk.2.2.2 i j⟩ : k'))⟩
  have p0 : 0 ≤ absDef_560 (co M (arithmeticAction γ.1 T)) := al.elim fun t h => ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  have polynomial_rings_eq_lem_4406 := (I.convex_measure_le_lem_1734 h1 al p0).2
  have d1 : (1 : ℝ) ≤ Module.finrank ℚ k := by exact_mod_cast Module.finrank_pos
  replace d : (Module.finrank ℚ k' : ℝ) ≤ 3 ^ c * Module.finrank ℚ k := by exact_mod_cast d.trans_eq (mul_comm _ _)
  replace d := d.trans (mul_le_mul_of_nonneg_left (show _ ≤ (X : ℝ) by linarith) (by positivity))
  replace b := b.trans (mul_le_mul_of_nonneg_left (show _ ≤ (X : ℝ) by linarith) (by positivity))
  have p2 := Nat.cast_nonneg (α := ℝ) (Fintype.card (tensorLiouvilleDef_74 g r M))
  refine ⟨sumDef_200, k', hT', this, hk.2.2.1, hk.2.2.2, ?_⟩
  push_cast
  rw [mul_assoc, add_one_mul]
  constructor <;> linarith [mul_le_mul_of_nonneg_left b p2, mul_nonneg p2 (p0.trans b)]
theorem artin_galois_eq_lem_4900 : Ext → CardStruct → AbelianHeightsNs24 → MatrixLinearNs1698.IsFinrankExistsPred68 → IsFinrankExistsPred30 → IsAbsExistsPred114 → IsSubmoduleAbsExistsPred14 → IsMatrixLinearMemPred34 → IsSubmoduleAbsIffPred6 → IsSubmoduleAbsIffPred10 → IsAbsExistsPred176 → IsFinrankExistsPred164 := by
  intro x h0 h1 hq val_fld_1940 beta c2 matrix_linear_exists_of_zmod_lem matrix_linear_eq_lem_1078 val_fld_2020 sumDef_606 g M b₀ lx r R₀ β β'
  have f := x.fr
  obtain ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, -, val_fld_5106, val_fld_2816, -⟩ := x.artin_galois_le_lem_818
  obtain ⟨e₁, h_le_hyp_11092, sumDef_606⟩ := sumDef_606 g M b₀ lx r R₀ β β'
  obtain ⟨G, -, tac_step_4, -⟩ := lx
  have hB₀ := (CoreArithmeticNs1418.core_arithmetic_le_lem_2772 G).1.mono β
  have h_eq_hyp_4954 := (CoreArithmeticNs1418.core_arithmetic_le_lem_2772 G).2.trans β
  have h_le_hyp_11642 := G.le.1.trans β
  obtain ⟨c, -, -, mvpoly_poly_eq_lem_1066, -, -, -, red, -⟩ := CoreArithmeticNs1418.exp_norm_sum_exists_lem G
  rw [← mvpoly_poly_eq_lem_1066] at sumDef_606
  obtain ⟨a, h_ne_zero_hyp_1158, pr⟩ := finrank_exists_lem_22 x h0 h1 hq tac_step_4 hB₀ h_eq_hyp_4954 β' h_le_hyp_11642
  obtain ⟨e₂, h_le_hyp_1686, c2⟩ := c2 g r R₀ hB₀ h_eq_hyp_4954 β'
  obtain ⟨e₃, h_card_le_hyp_254, beta⟩ := beta g M tac_step_4 r R₀ hB₀ h_eq_hyp_4954 β' h_le_hyp_11642
  obtain ⟨e₄, h_finrank_hyp_72, val_fld_1940⟩ := val_fld_1940 (r * r) _ (hB₀.E 1) (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hB₀ (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34 | apply CoreArithmeticNs1418.Le.matrix_linear_exists_lem)))
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at h_finrank_hyp_72
  obtain ⟨e₅, h_le_hyp_7128, val_fld_2020⟩ := val_fld_2020 g r R₀ hB₀ h_eq_hyp_4954 β'
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun x => (a * x + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℕ, Y = fun x => (p x + 2) ^ e₂ + p x := ⟨_, rfl⟩
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : ℕ → ℕ, Z = fun x => a * x * (a * x * (Y x + 2) ^ e₃) ^ Fintype.card (Fin (r * r)) +
    (Y x + 2) ^ e₃ * (a * x + 1) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ, W = fun x => (Z x + 2) ^ e₄ + (Y x + 2) ^ e₃ + p x + (1 + Fintype.card (artinGaloisDef_1040 g) ^ 2 * p x) :=
    ⟨_, rfl⟩
  obtain ⟨e, h_finrank_hyp_12, he⟩ := MatrixLinearNs776.log_le_lem (k := 16) hB₀ (f := fun x => ((W x + 2) ^ e₂ + p x + 2) ^ e₅) (by subst hW IsConvexMeasureExistsPred82 hY hp; beta_reduce; repeat' first | (with_reducible first | exact OptimalSubvarieties.MatrixLinearNs776.polynomial_rings_eq_lem_6 | apply OptimalSubvarieties.MatrixLinearNs776.const | apply OptimalSubvarieties.MatrixLinearNs776.add | apply OptimalSubvarieties.MatrixLinearNs776.mul | apply OptimalSubvarieties.MatrixLinearNs776.pow) | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34 | apply CoreArithmeticNs1418.Le.matrix_linear_exists_lem))
  refine ⟨e, h_finrank_hyp_12, fun T k _ y hy => ?_⟩
  clear β β' h_eq_hyp_4954 h_le_hyp_11642 h_ne_zero_hyp_1158 h_le_hyp_11092 h_le_hyp_1686 h_card_le_hyp_254 h_finrank_hyp_72 h_le_hyp_7128 h_finrank_hyp_12 hB₀ mvpoly_poly_eq_lem_1066 G
  obtain ⟨γ, hγ, hr⟩ := (abelian_heights_eq_lem_2914 g r).2.2.2.2.2.2 c red T hy.1
  obtain ⟨sumDef_200, k', hk⟩ := pr T k y γ _ hy hγ hr.1 (Nat.le_ceil _)
  refine ⟨_, artin_galois_prop_of_submodule_lem_16 x hγ hy.1 ?_, he _ (by positivity)⟩
  clear he pr sumDef_200 tac_step_4 red hγ
  generalize ⌈Module.finrank ℚ k + ht y⌉₊ = X at hk ⊢
  generalize arithmeticAction γ.1 T = T' at hr hk ⊢
  clear hy y T γ
  replace hp := congrFun hp X
  replace hY := congrFun hY X
  replace IsConvexMeasureExistsPred82 := congrFun IsConvexMeasureExistsPred82 X
  replace hW := congrFun hW X
  beta_reduce at hp hY IsConvexMeasureExistsPred82 hW
  generalize p X = p at *
  generalize Y X = Y at *
  generalize Z X = Z at *
  generalize W X = W at *
  generalize a * X = X at *
  obtain ⟨𝔩, q, v₀, U, hl, s1', s2, q0, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, mU⟩ := sumDef_606 T' k' X hr hk
  clear sumDef_606
  rw [← hp] at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_3516
  replace polynomial_rings_eq_lem_4406 : ∀ i j, |v₀ i j| ≤ p := fun i j => (polynomial_rings_eq_lem_4406 i j).trans_eq (by exact_mod_cast hp.symm)
  have polynomial_rings_eq_lem_934 : ((X : ℝ) + 2) ^ e₁ ≤ ((W + 2) ^ e₂ + p : ℕ) := by exact_mod_cast hp.ge.trans (Nat.le_add_left p _)
  obtain ⟨χ, hχ, c2⟩ := c2 U p polynomial_rings_eq_lem_3516
  obtain ⟨n, n0, norm_iff_lem_82, beta⟩ := beta T' k' X Y q v₀ U hk q0 (by omega) (matrix_linear_eq_of_matrix_lem_1150 polynomial_rings_eq_lem_3516 (by omega))
    (matrix_linear_eq_lem_2196 f.val_fld_1586 hr.2.1.1 mU.1) mU.2.1
  replace beta := fun l => beta (χ l) (hχ l).1 fun i j => ((hχ l).2 i j).trans (by
    exact_mod_cast (hY ▸ Nat.le_add_right _ p : (p + 2) ^ e₂ ≤ Y))
  have := hk.2.1
  have dX : Module.finrank ℚ k' ≤ X := Nat.cast_le.1 hk.2.2.2.2.1
  obtain ⟨K, _, -, abelianHeightsDef_568, hK⟩ := finrank_card_le_lem_10 k' (b := X * (Y + 2) ^ e₃)
    (P := fun l K => ex (n * ((χ l).map Int.cast * idealDef_4 T' (matrixMatrixDef_222 q v₀)).trace) ∈ K) fun l => (beta l).imp fun K h =>
      ⟨h.1, h.2.2.1.trans (Nat.mul_le_mul_right _ dX), fun _ le => le h.2.2.2.1⟩
  have : NumberField K := {}
  have R := val_fld_1940 K Z _ (Nat.cast_le.2 (abelianHeightsDef_568.trans ((Nat.mul_le_mul_right _ dX).trans (by omega)))) fun l => ⟨hK l,
    (beta l).elim fun _ h => h.2.2.2.2.trans ((mul_le_mul_of_nonneg_left (add_le_add_left hk.2.2.2.2.2 1)
      (by positivity)).trans (by exact_mod_cast (by omega : (Y + 2) ^ e₃ * (X + 1) ≤ Z)))⟩
  clear beta val_fld_1940 hK abelianHeightsDef_568
  obtain ⟨q', s₀, L, witt_subspace_eq_lem_336, d1, d2, d3, matrixLinearDef_444⟩ := c2 (idealDef_4 T' (matrixMatrixDef_222 q v₀)) W n n0 (by omega) (((abelian_heights_eq_lem_2914 g r).1 T' hr.1).2.1.add
    ((((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _).map _)) (by omega)
    (fun i j => (card_abs_le_lem_46 hr q0 polynomial_rings_eq_lem_4406 i j).trans (Nat.cast_le.2 (by omega)))
    (R.mono (by exact_mod_cast (by omega : (Z + 2) ^ e₄ ≤ W)))
  clear c2 R
  have A2 := matrix_linear_eq_lem_1078 g r _ 𝔩 U L hl ⟨((f.val_fld_1586 g).2.2.2.2 _ hr.2.1.1).1.2.1, matrixLinearDef_444.2.1, mU.1, matrixLinearDef_444.2.2.1⟩
  obtain ⟨𝔢, h_step_hyp_3246⟩ : ∃ 𝔢 : Submodule ℚ (AbelianHeightsNs14 g ℚ), (𝔢 : Set (AbelianHeightsNs14 g ℚ)) = InjTypeclass (-artinGaloisDef_132 (tau_2 T')) :=
    ⟨Subalgebra.toSubmodule (Subalgebra.centralizer ℚ (matrix_linear_le_lem_32 (MatrixLinearNs2372.submoduleDef_14 (tau_2 T')))), Set.ext fun a => (matrix_linear_iff_lem_1004 f hr.2.1.1 a).symm⟩
  rw [← h_step_hyp_3246] at A2 s2
  refine val_fld_2020 𝔩.toSubmodule 𝔢 U L _ q q' v₀ s₀ _ (submodule_mem_lem_152 s1' polynomial_rings_eq_lem_934) (submodule_mem_lem_152 s2 polynomial_rings_eq_lem_934) (matrix_linear_eq_of_matrix_lem_1150 polynomial_rings_eq_lem_3516 (by omega))
    (matrix_linear_eq_of_matrix_lem_1150 d3 (by omega)) q0 (by omega) witt_subspace_eq_lem_336 (by omega) (fun i j => (polynomial_rings_eq_lem_4406 i j).trans (by exact_mod_cast Nat.le_add_left _ _))
    (fun i j => (d2 i j).trans (by exact_mod_cast Nat.le_add_right _ _)) (Matrix.ext fun i j => ?_) fun A => ?_
  · simpa [matrixMatrixDef_222, witt_subspace_eq_lem_336.ne'] using matrixLinearDef_444.1.apply i j
  · rw [combinatorics_graph_mem_lem_360, submodule_eq_lem_260 m1]
    exact (matrix_linear_prop_lem_706 val_fld_5106 val_fld_2816 (matrix_linear_eq_lem_2082 log_sum_prod_exists_lem _ matrixLinearDef_444.1) (matrix_linear_exists_of_zmod_lem g r T' hr.1 _ U _ L mU matrixLinearDef_444) A).trans (A2 _)
end OptimalSubvarieties.MatrixLinearNs748
end
