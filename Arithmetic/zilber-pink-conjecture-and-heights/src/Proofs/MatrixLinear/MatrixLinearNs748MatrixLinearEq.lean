import Proofs.MatrixLinear.MatrixLinearNs748FinrankLePred22
import Proofs.MatrixLinear.MatrixLinearNs748ArtinGaloisNs42
import Proofs.CoreArithmetic.MatrixLinearNs1854CoreArithmetic3652

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs748
open Matrix Complex NumberField MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1854
open OptimalSubvarieties.MatrixLinearNs1842 (absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred core_arithmetic_eq_lem_154 IsMatrixExistsPred38)
open MatrixLinearNs790 (artinGaloisDef_26 artinGaloisDef_98 matrix_linear_exists_lem SchemesCurvesNs116)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem matrix_linear_eq_lem_12394 (f : Frame) : IsArtinGaloisMemPred32 := abs_lt_lem_182 f.val_fld_5668 f.val_fld_4032 (convexMeasureDef_34 f.val_fld_5668)
theorem matrix_linear_eq_lem_8464 (f : Frame) : CoreArithmeticNs3954 := sum_eq_lem_26 f.val_fld_4032 f.val_fld_854 f.val_fld_3190 (matrix_linear_eq_lem_12394 f) (MatrixLinearNs790.IsComplexAnalyticEqPred178 MatrixLinearNs790.matrix_linear_le_lem_136)
theorem matrix_linear_eq_lem_2570 (f : Frame) : MatrixLinearNs628 := artin_galois_eq_lem_4184 f.val_fld_2330 f.val_fld_3632 MatrixLinearNs790.Z.matrix_linear_mem_lem_1776
theorem matrix_linear_eq_lem_5006 (f : Frame) : CombinatoricsGraphNs1000 := T.matrix_linear_eq_lem_266 f.val_fld_5668 f.val_fld_4420 f.val_fld_1586 f.val_fld_2330 f.val_fld_5750 f.val_fld_4048 f.val_fld_4274
theorem matrix_linear_eq_lem_4348 : MatrixLinearNs790.ArtinGaloisNs2428 := MatrixLinearNs790.Z.matrix_linear_ne_zero_lem_38 MatrixLinearNs790.matrixDef_4 MatrixLinearNs790.Z.matrix_linear_mem_lem_1776
theorem matrix_le_lem_224 : MatrixLinearNs790.ArtinGaloisNs896 := MatrixLinearNs790.matrix_linear_eq_lem_8308 MatrixLinearNs790.polynomial_rings_eq_lem_1542 MatrixLinearNs790.Z.matrix_linear_mem_lem_1776 matrix_linear_eq_lem_4348 MatrixLinearNs790.matrix_linear_eq_lem_4310 MatrixLinearNs790.e2 (MatrixLinearNs790.matrix_linear_eq_lem_9940 core_arithmetic_eq_lem_7254 MatrixLinearNs790.combinatorics_graph_eq_lem_3330) (MatrixLinearNs790.matrix_linear_eq_lem_662 MatrixLinearNs790.combinatorics_graph_eq_lem_3330 MatrixLinearNs790.matrixDef_4 MatrixLinearNs790.abelian_heights_eq_lem_14)

theorem core_arithmetic_le_lem_6308 {ι : Type} {U : Set (Matrix ι ι ℚ)} {X Y : ℝ} (h : MatrixLinearNs790.ConvexMeasurePermNs U X) (le : X ≤ Y) : MatrixLinearNs790.ConvexMeasurePermNs U Y :=
  h.trans (Submodule.span_mono fun _ h => ⟨h.1, h.2.imp fun _ h => ⟨h.1, fun i j => (h.2 i j).trans le⟩⟩)

theorem matrix_linear_eq_lem_9176 : IsMatrixLinearEqPred1086 := by
  intro ⟨f, _, _, _, _, _, _⟩ g c c0
  have core_arithmetic_le_lem_6338 := f.val_fld_2330
  have val_fld_3346 := f.val_fld_4048
  have abs_lt_lem_182 := matrix_linear_eq_lem_12394 f
  have d0 := MatrixLinearNs790.convex_measure_eq_zero_lem_18
  have d3 := MatrixLinearNs790.D.combinatorics_graph_eq_lem_46
  have g2 := coreArithmeticDef_14 f.val_fld_5668 f.val_fld_5600 MatrixLinearNs790.linear_recurrence_eq_lem_96
  have coreArithmeticDef_2204 := coreArithmeticDef_2204 val_fld_3346 f.val_fld_5780 abs_lt_lem_182
  have matrix_linear_eq_lem_266 := matrix_linear_eq_lem_5006 f
  refine matrix_linear_le_lem_522 (matrix_linear_eq_lem_3854 (f.val_fld_4032 g c c0) (matrix_linear_eq_lem_8464 f g)) ?_
  rintro M hM ⟨⟨⟨m, rfl⟩, 𝒯, B⟩, g1⟩
  obtain ⟨C, artin_galois_eq_lem_1364⟩ := artin_galois_eq_lem_1364 f.val_fld_1558 (MatrixLinearNs790.linear_recurrence_eq_lem_10 MatrixLinearNs790.polynomial_rings_eq_lem_3572) g _ c 𝒯 B c0
  obtain ⟨κ, artin_galois_eq_lem_4184⟩ := matrix_linear_eq_lem_2570 f g c c0
  obtain ⟨a, matrix_linear_eq_lem_8308⟩ := matrix_le_lem_224 (artinGaloisDef_1040 g)
  obtain ⟨c', c1, witt_subspace_eq_lem_3180⟩ := f.val_fld_1558 g c c0
  obtain ⟨n, hn⟩ := exists_nat_ge (|C| + 1 / c')
  obtain ⟨e, he⟩ := ArtinGaloisNs42.log_le_lem (f := fun x => n * x ^ 2 + g * (n + n * x ^ 2) + (x + (g + Fintype.card (artinGaloisDef_1040 g)) + n * x ^ 2 + 2) ^ a +
    ((x + (g + Fintype.card (artinGaloisDef_1040 g)) + n * x ^ 2 + 2) ^ a + 2) ^ κ) (by fun_prop)
  refine ⟨2 * e, ?_⟩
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

theorem matrix_linear_exists_lem_712 (base : IsConvexMeasureEqPred2) (a1 : IsArtinGaloisExistsPred268) (polynomial_rings_le_lem_1128 : IsArtinGaloisMemPred24) (sqrtNormIntegralDef : ArtinGaloisNs94) (d : IsArtinGaloisMemPred32) (g : ℕ) : ConvexMeasureNs412 fun M => ∀ (τ : ArtinGaloisNs1088 g) k σ, ArtinGaloisNs846 M k τ →
    SchemesCurvesNs450 k σ → ∃ u, SchemesCurvesNs244 σ τ τ u ∧ TensorLiouvilleNs68 (2 * M) (u (2 * M)) 1 := by
  have c2 := MatrixLinearNs790.IsComplexAnalyticEqPred178 MatrixLinearNs790.matrix_linear_le_lem_136
  refine matrix_linear_le_lem_522 (matrix_linear_eq_lem_3854 (base g 1 one_pos) (a1 g)) ?_
  rintro M hM ⟨⟨val_fld_1812, 𝒯, B⟩, a1⟩ τ k σ hk hσ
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
