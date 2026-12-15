import Proofs.CoreArithmetic.MatrixLinearNs1854CoreArithmeticExists
import Proofs.MatrixLinear.ZMatrixCardAbs
import Proofs.CombinatoricsGraph.MatrixLinearNs2372CombinatoricsGraphEq
import Proofs.MatrixLinear.MatrixLinearNs1854MatrixLinearExistsPart2

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1854
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra


theorem matrix_linear_exists_lem_66 (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (inj_eq_lem_382 : CoreArithmeticNs1418.IsAbelianHeightsLePred70) : IsCoreArithmeticExistsPred248 := by
  intro g c c0 R₀ hR hκ hcR
  obtain ⟨C, A, mvpoly_poly_eq_lem_1986, hA, inj_eq_lem_382⟩ : ∃ (C : ℝ) (A : ℕ), A ≤ CoreArithmeticNs1418.E 12 R₀ ∧ C ≤ A ∧ CoreArithmeticNs1418.MatrixLinearNs1524 g c C :=
    ⟨_, _, le_rfl, le_rfl, inj_eq_lem_382 g c R₀ hR hκ c0 hcR⟩
  obtain ⟨a, polynomial_rings_eq_lem_4406, matrix_linear_mem_lem_1776⟩ := MatrixLinearNs790.Z.matrix_linear_eq_lem_3956 (artinGaloisDef_1040 g) _ (hR.E 1) (CoreArithmeticNs1418.card_abs_le_lem_14 hR hκ)
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at polynomial_rings_eq_lem_4406
  refine ⟨A + 2 + a, CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 12) hR (by have := CoreArithmeticNs1418.up (k := 12) polynomial_rings_eq_lem_4406; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14), fun 𝔩 τ h => ⟨fun N hr hd => ?_, fun X MatrixLinearNs766 hs => ?_⟩⟩
  · obtain ⟨v, core_arithmetic_eq_lem_15176, coreArithmeticDef_584⟩ := inj_eq_lem_382 𝔩 τ N hr h hd
    have MatrixLinearNs996 : (N : ℚ) ≠ 0 := by exact_mod_cast hd.1.ne'
    have e : ∀ i j a b, (N : ℚ) * ((N : ℚ)⁻¹ • MatrixLinearNs790.MatrixLinearNs98 (MatrixLinearNs790.matrixMatrixDef_106 v)) (single i j 1) a b = v (a, b) (i, j) := by
      intro i j a b
      simp [MatrixLinearNs790.MatrixLinearNs98, MatrixLinearNs790.polynomialRingsDef_562, MatrixLinearNs790.matrixMatrixDef_106, mulVec, dotProduct, Fintype.sum_prod_type, single, ite_and, MatrixLinearNs996,
        -Fintype.sum_sum_type]
    refine MatrixLinearNs790.artin_galois_prop_of_matrix_det_lem_2 (C := 𝔩.toSubmodule) hd.1 (fun x => Submodule.smul_mem _ _ ?_) (fun x hx => ?_)
      (fun i j a b => ?_) fun i j a b => ⟨_, e i j a b⟩
    · rw [MatrixLinearNs790.card_norm_abs_eq_zero_lem]
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      rw [← MatrixLinearNs790.submodule_matrix_lt_lem_2, ← MatrixLinearNs790.matrix_eq_lem_1994]
      exact (coreArithmeticDef_584 _).1
    · obtain ⟨e, z, e0, hz⟩ := MatrixLinearNs790.core_arithmetic_exists_lem_770 x
      have : (N : ℚ) • MatrixLinearNs790.matrixMatrixDef_106 z = MatrixLinearNs790.matrixMatrixDef_106 (MatrixLinearNs790.MatrixLinearNs98 v z) := sub_eq_zero.1 (matrix_linear_eq_zero_lem_812 core_arithmetic_le_lem_6338 h _
        (sub_mem (𝔩.smul_mem _ (hz ▸ 𝔩.smul_mem _ hx)) (coreArithmeticDef_584 z).1) (coreArithmeticDef_584 z).2)
      rw [MatrixLinearNs790.matrix_eq_lem_1994, ← hz, map_smul, smul_comm] at this
      rw [LinearMap.smul_apply, ← smul_right_injective _ (show (e : ℚ) ≠ 0 by positivity) this, inv_smul_smul₀ MatrixLinearNs996]
    · have p2 : (2 : ℝ) ≤ N + 2 := by simp
      rw [← Nat.abs_cast N, ← abs_mul, Nat.abs_cast, ← Rat.cast_natCast N, ← Rat.cast_mul, e, Rat.cast_intCast,
        Rat.cast_natCast]
      refine (core_arithmetic_eq_lem_15176 _ _).trans (le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _)))
      rw [pow_add]
      exact mul_le_mul (hA.trans (MatrixLinearNs790.matrix_card_abs_le_lem_4 p2 A)) (by gcongr; linarith) (by positivity) (by positivity)
  · obtain ⟨N, h1, h2⟩ := (matrix_linear_mem_lem_1776 𝔩.toSubmodule X MatrixLinearNs766 hs).2 (matrix_linear_eq_zero_lem_812 core_arithmetic_le_lem_6338 h)
    exact ⟨N, h1, h2.trans (pow_le_pow_right₀ (by linarith) (by omega))⟩

theorem finrank_abs_le_lem_14 (f2 : MatrixLinearNs790.MatrixLinearNs1124) {g M R₀ : ℕ} (G : CoreArithmeticNs1418.CoreArithmeticNs3170 g M R₀) : ∃ C : ℝ, C ≤ CoreArithmeticNs1418.E 3 R₀ ∧ ∀ (τ : ArtinGaloisNs1088 g) k η,
    CombinatoricsGraphNs10 (1 / N.zmodZmodDef g) τ → ArtinGaloisNs846 M k τ → PolynomialRingsNs56 M k τ η → ∀ i j, |artinGaloisDef_132 τ i j| ≤ C * ((Module.finrank ℚ k + 1) * η + 1) := by
  obtain ⟨hR, hκ⟩ := CoreArithmeticNs1418.core_arithmetic_le_lem_2772 G
  obtain ⟨c, C, δ, mvpoly_poly_eq_lem_1066, c0, hcR, B, -, C0, δ0, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, de⟩ := CoreArithmeticNs1418.exp_norm_sum_exists_lem G
  rw [← mvpoly_poly_eq_lem_1066]
  obtain ⟨c', core_arithmetic_le_lem_4402, c1, witt_subspace_eq_lem_3180⟩ := combinatorics_graph_eq_lem_3918 g c c0 R₀ hR hκ hcR
  refine ⟨1 / c' + (|Real.log C - (4 ^ g : ℕ) * Real.log δ| + (4 ^ g : ℕ)) / δ / c, CoreArithmeticNs1418.core_arithmetic_le_lem_968 (k := 2) hR (by
    have := CoreArithmeticNs1418.core_arithmetic_le_lem_154 2 mvpoly_poly_eq_lem_1986; have := CoreArithmeticNs1418.core_arithmetic_le_lem_154 2 polynomial_rings_eq_lem_4406; have := CoreArithmeticNs1418.core_arithmetic_le_lem_154 2 polynomial_rings_eq_lem_3516; have := CoreArithmeticNs1418.core_arithmetic_le_lem_154 2 polynomial_rings_exists_lem_690
    have := CoreArithmeticNs1418.core_arithmetic_le_lem_154 2 hcR; have := CoreArithmeticNs1418.core_arithmetic_le_lem_5026 2 hκ; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14),
    fun τ k η hr hk ⟨val_fld_3528, s, s0, hs⟩ i j => ?_⟩
  clear mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690 core_arithmetic_le_lem_4402 hcR hκ hR mvpoly_poly_eq_lem_1066 G
  obtain ⟨⟨l, hl⟩, -, de⟩ := de τ hr
  obtain ⟨T, hT, MatrixLinearNs2180⟩ := B.polynomial_rings_prop_of_mvpoly_poly_lem_412 τ hk.1
  have := hk.2.1
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η := by positivity
  have h1 : ∀ i ∈ T, δ * Real.exp (-((Module.finrank ℚ k + 1) * η)) ≤ ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i‖ := fun i hi => by
    have a := f2 k _ η (hs i).1 (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 MatrixLinearNs2180 i hi)) val_fld_3528 (hs i).2.1 (hs i).2.2
    have b : ‖s * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ l‖ ≤ _ := (hs l).2.2 (RingEquiv.refl ℂ)
    rw [norm_mul] at a b
    rw [add_one_mul, neg_add', Real.exp_sub, ← mul_div_assoc, div_le_iff₀ (Real.exp_pos η)]
    calc _ ≤ ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ l‖ * (‖s‖ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i‖) := mul_le_mul hl a (Real.exp_pos _).le (norm_nonneg _)
      _ = ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i‖ * (‖s‖ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ l‖) := by ring
      _ ≤ _ := by gcongr
  generalize (Module.finrank ℚ k + 1) * η = x at x0 h1 ⊢
  have h2 := (Finset.prod_le_prod₀ (fun _ _ => by positivity) h1).trans ((norm_prod _ _).symm.trans_le (de T hT))
  rw [Finset.prod_const, B.card T hT] at h2
  have C0 : 0 < C := (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 (lt_of_lt_of_le (by positivity) h2)
  replace h2 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_mul δ0.ne' (Real.exp_ne_zero _), Real.log_mul C0.ne' (Real.exp_ne_zero _), Real.log_exp,
    Real.log_exp] at h2
  have sumDef_200 := fun i (_ : i ∈ Finset.univ) => c0.le.trans (hr.2.1 i)
  have h3 : |witt_subspace_exists_lem_2 (τ.map im) i j| ≤ (∑ i, (τ i i).im) / c := by
    have := div_nonneg (Finset.sum_nonneg sumDef_200) c0.le
    obtain i | i := i <;> obtain j | j := j
    exacts [abs_zero.trans_le this, (le_div_iff₀' c0).2 ((hr.2.2.1 i j).trans
      (Finset.single_le_sum sumDef_200 (Finset.mem_univ i))), abs_zero.trans_le this, abs_zero.trans_le this]
  have h4 := (le_div_iff₀' c1).2 ((witt_subspace_eq_lem_3180 τ hr).2 i j)
  have h5 := abs_sub (artinGaloisDef_132 τ i j + witt_subspace_exists_lem_2 (τ.map im) i j) (witt_subspace_exists_lem_2 (τ.map im) i j)
  rw [add_sub_cancel_right] at h5
  rw [add_mul]
  refine h5.trans (add_le_add (h4.trans (le_mul_of_one_le_right (by positivity) (by linarith))) (h3.trans ?_))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  gcongr
  rw [le_div_iff₀' δ0]
  nlinarith [le_abs_self (Real.log C - (4 ^ g : ℕ) * Real.log δ), Nat.cast_nonneg (α := ℝ) (4 ^ g),
    mul_nonneg (abs_nonneg (Real.log C - (4 ^ g : ℕ) * Real.log δ)) x0]

theorem matrix_linear_eq_lem_10822 (f2 : MatrixLinearNs790.MatrixLinearNs1124) : CoreArithmeticNs1418.IsFinrankAbsLePred4 := fun _ _ _ G τ k η h1 h2 h3 i j =>
  let ⟨_, b, H⟩ := finrank_abs_le_lem_14 f2 G
  (H τ k η h1 h2 h3 i j).trans (mul_le_mul_of_nonneg_right (CoreArithmeticNs1418.core_arithmetic_le_lem_6560 b) (by have := h3.1; positivity))

theorem matrix_linear_le_of_log_lem_6 (a d N : ℕ) (h : (N : ℝ) ≤ (d * Real.log (3 * N) + 2) ^ a) :
    N ≤ (d + 2) ^ ((2 + (2 * (a + 1) + 1) * (a + 1)) * 2) := by
  obtain rfl | MatrixLinearNs996 := N.eq_zero_or_pos
  · exact Nat.zero_le _
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast MatrixLinearNs996
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  obtain ⟨y, core_arithmetic_le_lem_1694, hy⟩ : ∃ y : ℝ, 1 ≤ y ∧ y ^ (2 * (a + 1)) = 3 * N :=
    ⟨_, Real.one_le_rpow (by linarith) (by positivity), Real.rpow_inv_natCast_pow (by positivity) (by omega)⟩
  have convexMeasureDef_642 := Real.log_nonneg core_arithmetic_le_lem_1694
  have l1 := Real.log_le_self (zero_le_one.trans core_arithmetic_le_lem_1694)
  have p2 : (2 : ℝ) ≤ d + 2 := by linarith
  have m1 := MatrixLinearNs790.matrix_card_abs_le_lem_4 p2 (2 * (a + 1))
  have log_sum_prod_exists_lem : (1 : ℝ) ≤ (2 * (a + 1) : ℕ) := by exact_mod_cast (by omega)
  rw [← hy, Real.log_pow] at h
  have h1 : d * ((2 * (a + 1) : ℕ) * Real.log y) + 2 ≤ (d + 2) ^ (2 * (a + 1) + 1) * y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m1 (by linarith)) (by linarith))
    generalize ((2 * (a + 1) : ℕ) : ℝ) = m at log_sum_prod_exists_lem
    nlinarith [mul_le_mul_of_nonneg_left l1 (mul_nonneg d0 (zero_le_one.trans log_sum_prod_exists_lem)), one_le_mul_of_one_le_of_one_le log_sum_prod_exists_lem core_arithmetic_le_lem_1694]
  replace h := h.trans ((pow_le_pow_right₀ (by nlinarith [mul_nonneg d0 (mul_nonneg (zero_le_one.trans log_sum_prod_exists_lem) convexMeasureDef_642)])
    a.le_succ).trans (pow_le_pow_left₀ (by positivity) h1 _))
  rw [mul_pow, ← pow_mul] at h
  rw [pow_mul'] at hy
  have h2 : y ^ (a + 1) ≤ (d + 2) ^ (2 + (2 * (a + 1) + 1) * (a + 1)) := by
    refine le_of_mul_le_mul_right ?_ (show 0 < y ^ (a + 1) by positivity)
    rw [← sq, hy, pow_add, mul_assoc]
    exact mul_le_mul (by nlinarith) h (by linarith) (by positivity)
  exact_mod_cast (show (N : ℝ) ≤ _ by linarith).trans (hy.symm.trans_le (matrix_linear_le_lem_414 (by positivity) h2 2))

open MatrixLinearNs790 in
theorem matrix_linear_exists_lem_1412 (polynomial_rings_le_lem_1128 : IsArtinGaloisMemPred24) (d : IsArtinGaloisMemPred32) (c2 : MatrixLinearNs790.MatrixStruct112) {g M : ℕ} {c' : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (hM : 0 < M) (val_fld_1812 : 4 ∣ M)
    (B : Base g M c' 𝒯) (a1 : IsMatrixLinearExistsPred524 g M) (τ : ArtinGaloisNs1088 g) (k : AlgClosureLoc10) (σ : ℂ ≃+* ℂ) (hk : ArtinGaloisNs846 M k τ) (hσ : ConvexMeasureConeNs2 k σ) :
    ∃ u, SchemesCurvesNs244 σ τ τ u ∧ (MatrixLinearNs2372.TensorLiouvilleNs68 4 (u 4) 1 ∨ MatrixLinearNs2372.TensorLiouvilleNs68 4 (u 4) (-1)) := by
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
    obtain ⟨m, hm⟩ := matrix_eq_lem_1104.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, zmodZmodDef, zmodZmodDef, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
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
  have core_arithmetic_le_lem_3474 : 4 ∣ 2 * M ^ 2 := (val_fld_1812.pow two_ne_zero).mul_left 2
  have u4 := (matrix_zmod_iff_lem_8.1 (mk.core_arithmetic_ne_zero_lem_468 4 _ (by positivity) core_arithmetic_le_lem_3474)).trans (matrix_zmod_iff_lem_8.1 (matrix_linear_eq_lem_9064 core_arithmetic_le_lem_3474 u1))
  refine ⟨_, (polynomial_rings_le_lem_1128 g).1 σ _ _ _ _ _ _ mk ((polynomial_rings_le_lem_1128 g).2 γ τ' mk.tgt h_eq_hyp_5336), ?_⟩
  simpa only [matrix_zmod_iff_lem_8, map_mul, u4, map_one, mul_one] using h_eq_hyp_5336

end MatrixLinearNs2372.MatrixLinearNs1854
