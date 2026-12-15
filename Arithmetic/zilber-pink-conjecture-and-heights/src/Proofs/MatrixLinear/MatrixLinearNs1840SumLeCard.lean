import Proofs.MatrixLinear.MatrixLinearNs1840CoreArithmetic42
import Proofs.PolynomialRings.ComplexAnalyticNs108PolynomialRingsExists
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 MatrixLinearNs2678 CoreArithmeticNs908 MatrixLinearNs42 ConvexMeasureNs1988 ConvexMeasureNs104 Eqv complexAnalyticDef_72)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MatrixLinearNs2372.ComplexAnalyticNs108.G

theorem sum_le_of_card_lem_18 (c₀ p : ℕ) : ∃ m c : ℕ, ∀ Y Z R : ℝ, 2 ≤ Y → Y ≤ Z → Real.exp (-Y) ≤ R → ∃ Q J : ℕ, 0 < Q ∧ J ≤ Q ∧
    (∀ j < J, (j : ℝ) / Q ≤ R / 18) ∧ (Y + Real.log Q) ^ c₀ ≤ Z ^ c ∧ (Y + Real.log Q) ^ c₀ ≤ Real.exp Z ^ (m + 1) ∧
    (Real.exp Z ^ (m + 1)) ^ p * Real.exp Z ≤ J := by
  obtain ⟨k, hk⟩ := ComplexAnalyticNs108.polynomial_rings_exists_lem_188 (c₀ * p) (c₀ * p + p + 7)
  obtain ⟨D, hD⟩ : ∃ D, D = ((k + 1) * c₀ + 1) * p + 1 := ⟨_, rfl⟩
  have h_eq_hyp_8532 : (D + 6 : ℝ) ≤ 2 ^ k := by
    have : D + 6 ≤ 2 ^ k := le_trans (le_of_eq (by rw [hD]; ring)) hk
    exact_mod_cast this
  obtain ⟨c, hc⟩ := core_arithmetic_le_lem_288 ((D + 6) ^ c₀) c₀
  refine ⟨(k + 1) * c₀, c, fun Y Z R hY h_step_hyp_5020 polynomial_rings_eq_lem_3516 => ?_⟩
  have hR : 0 < R := (Real.exp_pos _).trans_le polynomial_rings_eq_lem_3516
  set E := Real.exp Z with h_exp_le_hyp_114
  have h_step_hyp_29334 : Z + 1 ≤ E := Real.add_one_le_exp Z
  have val_fld_2826 : 1 ≤ E := by linarith
  have hYE : Real.exp Y ≤ E := Real.exp_le_exp.2 h_step_hyp_5020
  set q := ⌈18 * E⌉₊ with hq
  set J := ⌈E ^ D⌉₊ with matrix_eq_zero_lem_168
  have witt_subspace_eq_lem_336 : 18 * E ≤ q := Nat.le_ceil _
  have q0 : 0 < q := Nat.ceil_pos.2 (by positivity)
  have ConvexMeasureNs1902 : 0 < J := Nat.ceil_pos.2 (by positivity)
  have h_ne_zero_hyp_604 : (0 : ℝ) < (q * J : ℕ) := by exact_mod_cast mul_pos q0 ConvexMeasureNs1902
  have hQ : Real.log (q * J : ℕ) ≤ (D + 5) * Z := by
    have core_arithmetic_exists_lem_182 : (q : ℝ) ≤ E ^ 4 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have h4 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [pow_succ]
      nlinarith
    have CoreArithmeticNs820 : (J : ℝ) ≤ E ^ (D + 1) := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ E ^ D by positivity)).le
      have h4 : 1 ≤ E ^ D := one_le_pow₀ val_fld_2826
      rw [pow_succ]
      nlinarith
    rw [Real.log_le_iff_le_exp h_ne_zero_hyp_604, show (D + 5 : ℝ) = (4 + (D + 1) : ℕ) by push_cast; ring, Real.exp_nat_mul,
      pow_add, Nat.cast_mul]
    exact mul_le_mul core_arithmetic_exists_lem_182 CoreArithmeticNs820 (Nat.cast_nonneg _) (by positivity)
  have polynomial_rings_le_lem_1128 : (Y + Real.log (q * J : ℕ)) ^ c₀ ≤ ((D + 6) * Z) ^ c₀ :=
    pow_le_pow_left₀ (add_nonneg (by linarith) (Real.log_natCast_nonneg _)) (by linarith) _
  refine ⟨q * J, J, mul_pos q0 ConvexMeasureNs1902, Nat.le_mul_of_pos_left J q0, fun j hj => ?_, polynomial_rings_le_lem_1128.trans ?_, polynomial_rings_le_lem_1128.trans ?_, ?_⟩
  · have h4 : 1 ≤ R * E := by
      have : Real.exp (-Y) * Real.exp Y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact this.ge.trans (mul_le_mul polynomial_rings_eq_lem_3516 hYE (Real.exp_pos _).le hR.le)
    have h5 : (j : ℝ) ≤ J := by exact_mod_cast hj.le
    rw [div_le_iff₀ h_ne_zero_hyp_604, Nat.cast_mul, ← mul_assoc]
    refine h5.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
    nlinarith
  · rw [mul_pow]
    exact hc Z (by linarith)
  · refine le_trans ?_ (pow_le_pow_right₀ val_fld_2826 (Nat.le_succ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith)) ?_ _
    rw [pow_succ]
    exact mul_le_mul (h_eq_hyp_8532.trans (pow_le_pow_left₀ zero_le_two (by linarith) k)) (by linarith) (by linarith)
      (by positivity)
  · rw [← pow_mul, ← pow_succ, ← hD]
    exact Nat.le_ceil _

theorem matrix_linear_eq_of_matrix_lem_1150 {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N N' : ℕ} (h : MatrixLinearNs1724 U N) (hN : N ≤ N') : MatrixLinearNs1724 U N' :=
  h.trans (Submodule.span_mono fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (by exact_mod_cast hN), c⟩)
theorem MatrixLinearNs1280.mono {N N' q v₀ s₀ 𝔥 B L} {𝔮 : Lie (g + r)} (h : MatrixLinearNs1280 N q v₀ s₀ 𝔥 B L 𝔮) (hN : N ≤ N') :
    MatrixLinearNs1280 N' q v₀ s₀ 𝔥 B L 𝔮 := by
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7, core_arithmetic_le_lem_6554, artin_galois_le_lem_2288, h_step_hyp_32394⟩ := h
  exact ⟨a1, a2.trans hN, a3, fun i j => (polynomial_rings_le_lem_1128 i j).trans (by exact_mod_cast hN),
    fun i j => (polynomial_rings_le_lem_1056 i j).trans (by exact_mod_cast hN), polynomial_rings_exists_lem_148, a7, matrix_linear_eq_of_matrix_lem_1150 core_arithmetic_le_lem_6554 hN, matrix_linear_eq_of_matrix_lem_1150 artin_galois_le_lem_2288 hN, matrix_linear_eq_of_matrix_lem_1150 h_step_hyp_32394 hN⟩
theorem matrix_linear_exists_lem_260 (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (prop_fld_68 : MatrixLinearNs1428.CoreArithmeticNs2978) {G : ℕ} {a : MatrixLinearNs2678 G} (h : a.IsAnalyticLtPred) (γ : IsMultiplicativeSpectrumPoint G) : (a.map (complexAnalyticDef_36 γ)).IsAnalyticLtPred :=
  ⟨h.1, ((prop_fld_68 G).2.2 γ).1.comp h.2.1 h.2.2, fun _ ht => ((core_arithmetic_eq_lem_9840 G).2.2.2 γ _ (h.2.2 ht)).2.1⟩

theorem matrix_linear_exists_lem_1394 (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (val_fld_2816 : IsMatrixLinearMemPred62) (val_fld_4138 : IsMatrixLinearIffPred74) (ms : IsSubmoduleAbsExistsPred44) (g r : ℕ) (c : ℝ) (hc : 0 < c) : ∃ e : ℕ,
    ∀ (𝔩 : Lie (g + r)) T N, IsSubmoduleMatrixAbsLePred c T → OptimalSubvarieties.ArtinGaloisNs1668 𝔩 T → OptimalSubvarieties.ConvexMeasureNs1540 𝔩 T → MatrixLinearNs466 𝔩 N →
      ∃ q v₀ s₀ 𝔥 U L, MatrixLinearNs1280 ((N + 2) ^ e) q v₀ s₀ 𝔥 U L 𝔩 := by
  obtain ⟨e, he⟩ := ms g r c hc
  refine ⟨e, fun 𝔩 T N h1 h2 h3 h4 => ?_⟩
  obtain ⟨q, v₀, s₀, h_step_hyp_27536, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7, core_arithmetic_le_lem_6554, artin_galois_le_lem_2288, h_step_hyp_32394, h_eq_hyp_9562⟩ := he 𝔩 T N h1 h2 h4
  have hα : IsMatrixLinearMemPred2 (combinatorics_graph_eq_lem_20 1 (matrixMatrixDef_222 q v₀) (matrixMatrixDef_222 q s₀)) := (((log_sum_prod_exists_lem g r).1 ℚ).1 _).2 ⟨1, one_mem _, _, _, (a3.map _).smul _, rfl⟩
  have hu : IsUnit (combinatorics_graph_eq_lem_20 1 (matrixMatrixDef_222 q v₀) (matrixMatrixDef_222 q s₀)).det := SymplecticGroup.symplectic_det hα.1
  have h_eq_hyp_5934 : MatrixLinearNs2372.CoreArithmeticNs3204 (combinatorics_graph_eq_lem_20 1 (matrixMatrixDef_222 q v₀) (matrixMatrixDef_222 q s₀)) h_step_hyp_27536 𝔩 := polynomial_rings_exists_lem_148
  have mvpoly_poly_eq_lem_1986 := (((val_fld_2816 g r _ (val_fld_2816 g r _ hα).1).2.2.2 𝔩 h_step_hyp_27536 fun A => by
    rw [h_eq_hyp_5934, nonsing_inv_nonsing_inv _ hu, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu,
      Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]).2.2 T h1.1).2.1 h3
  obtain ⟨polynomial_rings_eq_lem_4406, -, polynomial_rings_eq_lem_3516, -⟩ := (val_fld_4138 g r T h1.1).2.2.1 h_step_hyp_27536 mvpoly_poly_eq_lem_1986.2.1 a7
  exact ⟨q, v₀, s₀, _, _, _, a1, a2, a3, fun i j => by exact_mod_cast polynomial_rings_le_lem_1128 i j, fun i j => by exact_mod_cast polynomial_rings_le_lem_1056 i j, polynomial_rings_eq_lem_4406,
    polynomial_rings_eq_lem_3516 (core_arithmetic_le_lem_6554 h3) ▸ h_eq_hyp_5934, artin_galois_le_lem_2288, h_step_hyp_32394, h_eq_hyp_9562⟩

theorem matrix_linear_prop_lem_1626 (red : IsArtinGaloisExistsPred504) (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (prop_fld_68 : MatrixLinearNs1428.CoreArithmeticNs2978) (matrix_linear_eq_lem_2406 : ComplexAnalyticNs108.IsNormMemPred2) (matrix_linear_le_lem_506 : ComplexAnalyticNs108.IsComplexAnalyticExistsPred14) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_5106 : IsMatrixLinearIffPred6)
    (val_fld_2816 : IsMatrixLinearMemPred62) (val_fld_4138 : IsMatrixLinearIffPred74) (ms : IsSubmoduleAbsExistsPred44) (matrix_linear_eq_lem_2898 : IsMatrixLinearMemPred68) (core_arithmetic_lt_lem_330 : MvpolyPolyTotDegStruct32) (IsCoreArithmeticEqPred2272 : IsMatrixExistsPred128) (matrixLinearDef_1320 : IsSubmoduleProdEventuallyPred2) (card_le_of_mvpoly_poly_lem_20 : TensorLiouvilleNs22) : IsSubmoduleAbsExistsPred46 := by
  classical
  intro g r c₀
  obtain ⟨c, hc, h_step_hyp_26672⟩ := red g
  obtain ⟨_, -, hE⟩ := matrix_linear_le_lem_506 (g + r)
  obtain ⟨artinGaloisDef_92, hB⟩ := core_arithmetic_lt_lem_330 g r
  obtain ⟨coreArithmeticDef_1016, hR⟩ := IsCoreArithmeticEqPred2272 g r c hc
  obtain ⟨core_arithmetic_le_lem_5014, hM⟩ := matrix_linear_exists_lem_1394 log_sum_prod_exists_lem val_fld_2816 val_fld_4138 ms g r c hc
  obtain ⟨e, s1, s2⟩ := matrixLinearDef_1320 g r
  obtain ⟨polynomialRingsDef_244, hC⟩ := card_le_of_mvpoly_poly_lem_20 (artinGaloisDef_1040 (g + r)) (artinGaloisDef_1040 (g + r))
  obtain ⟨a1, polynomial_rings_lt_lem_106⟩ : ∃ a, a = 2 * (artinGaloisDef_92 + 1) * coreArithmeticDef_1016 + 2 * core_arithmetic_le_lem_5014 := ⟨_, rfl⟩
  obtain ⟨a3, polynomial_rings_eq_lem_5864⟩ : ∃ a, a = ((a1 + 1 + 2) * (e + 1) + 2) * (e + 1) := ⟨_, rfl⟩
  obtain ⟨m, c1, hp⟩ := sum_le_of_card_lem_18 c₀ ((a3 + 2) * polynomialRingsDef_244)
  obtain ⟨c2, h2⟩ := core_arithmetic_le_lem_288 (((m + 1) * a3 : ℕ) : ℝ) 1
  refine ⟨c1 + c2, fun Γ _ ρ π 𝒯 A a lam Y Z δ D hδ hb h_step_hyp_5020 => ?_⟩
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := D.base
  have hY := D.two
  have val_fld_588 : 1 ≤ Z := by linarith
  obtain ⟨Q, J, q0, witt_subspace_eq_lem_336, ht, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := hp Y Z a.R hY h_step_hyp_5020 polynomial_rings_eq_lem_3516
  have h_step_hyp_29334 := Real.add_one_le_exp Z
  have x1 : Real.exp Z ≤ Real.exp Z ^ (m + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have core_arithmetic_le_lem_5742 : (Real.exp Z ^ (m + 1)) ^ a3 ≤ Real.exp (Z ^ (c1 + c2)) := by
    rw [← pow_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
    have := h2 Z (by linarith)
    rw [pow_one] at this
    exact this.trans (pow_le_pow_right₀ val_fld_588 (by omega))
  generalize Real.exp Z ^ (m + 1) = X at matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208 x1 core_arithmetic_le_lem_5742
  have hX : 2 ≤ X := by linarith
  have hYX : Real.exp Y ≤ X := (Real.exp_le_exp.2 h_step_hyp_5020).trans x1
  have st : ∀ (N k l : ℕ), (N : ℝ) ≤ X ^ k → (((N + 2) ^ l : ℕ) : ℝ) ≤ X ^ ((k + 2) * l) := fun N k l h => by
    have h1 : 1 ≤ X ^ k := one_le_pow₀ (by linarith)
    have h2 := matrix_card_le_lem_32 hX k
    have h3 := matrix_card_le_lem_32 hX (k + 1)
    push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith) l
  have matrix_linear_le_lem_2210 : ∀ N : ℕ, N ≤ (N + 2) ^ (e + 1) ∧ (N + 2) ^ e ≤ (N + 2) ^ (e + 1) := fun N =>
    ⟨(Nat.le_add_right N 2).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _), Nat.pow_le_pow_right (by omega) (by omega)⟩
  obtain ⟨WittSubspaceWeightNs10, n1, polynomial_rings_not_lem_24⟩ : ∃ N : ℕ, X ^ a1 ≤ N ∧ (N : ℝ) ≤ X ^ (a1 + 1) :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans
      (le_trans (by linarith [one_le_pow₀ (n := a1) (show (1 : ℝ) ≤ X by linarith)]) (matrix_card_le_lem_32 hX a1))⟩
  have convexMeasureDef_106 := st _ _ (e + 1) (st WittSubspaceWeightNs10 _ (e + 1) polynomial_rings_not_lem_24)
  rw [← polynomial_rings_eq_lem_5864] at convexMeasureDef_106
  have polynomial_rings_le_lem_1608 := (matrix_linear_le_lem_2210 WittSubspaceWeightNs10).1
  have polynomial_rings_le_lem_1756 := (matrix_linear_le_lem_2210 ((WittSubspaceWeightNs10 + 2) ^ (e + 1))).1
  have hnm : ∀ j : ℕ, ‖(j : ℂ) / Q - a.c‖ = (j : ℝ) / Q := fun j => by
    rw [polynomial_rings_eq_lem_4406, sub_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have key : ∀ j < J, sum_mem_lem_1990 lam (a.β (j / Q)) ∈ 𝒯 ∧
      MatrixLinearNs1724 (combinatorics_graph_mem_lem_360 ⊥ (arithmeticAction δ.1 (sum_mem_lem_1990 lam (a.β (j / Q))))).toSubmodule (((WittSubspaceWeightNs10 + 2) ^ (e + 1) + 2) ^ (e + 1)) ∧
      ∃ (N : ℕ) (γ : IsMultiplicativeSpectrumPoint (g + r)), (N : ℝ) ≤ Z ^ (c1 + c2) ∧ MatrixLinearNs466 (combinatorics_graph_mem_lem_360 ⊥ (sum_mem_lem_1990 lam (a.β (j / Q)))) N ∧ MatrixLinearNs1276 γ ∧ AbelianHeightsNs314 WittSubspaceWeightNs10 γ.1 ∧
        AbelianHeightsNs314 WittSubspaceWeightNs10 γ⁻¹.1 ∧ ∃ q v₀ s₀ 𝔥 U L, MatrixLinearNs1280 WittSubspaceWeightNs10 q v₀ s₀ 𝔥 U L (combinatorics_graph_mem_lem_360 ⊥ (arithmeticAction γ.1 (arithmeticAction δ.1 (sum_mem_lem_1990 lam (a.β (j / Q)))))) := by
    intro j hj
    have t1 := ht j hj
    have t0 : 0 ≤ (j : ℝ) / Q := by positivity
    have h_step_hyp_14068 := mvpoly_poly_eq_lem_1986.1
    obtain ⟨m1, N, h_step_hyp_59498, h_le_hyp_7724⟩ := D.norm_le_lem_740 j Q q0 (hj.le.trans witt_subspace_eq_lem_336) (by linarith)
    have hball : (j : ℂ) / Q ∈ ball a.c a.R := by rw [mem_ball, dist_eq_norm, hnm]; linarith
    have ok := matrix_linear_exists_lem_260 core_arithmetic_eq_lem_9840 prop_fld_68 mvpoly_poly_eq_lem_1986 δ
    have e1 : Eqv ((a.R + ‖(j : ℂ) / Q - a.c‖) / (a.R - ‖(j : ℂ) / Q - a.c‖)) (sym (complexAnalyticDef_36 δ (a.β a.c)))
      (sym (complexAnalyticDef_36 δ (a.β (j / Q)))) := matrix_linear_eq_lem_2406 _ _ ok _ hball
    have polynomial_rings_lt_lem_158 : sym (complexAnalyticDef_36 δ (a.β a.c)) ∈ absDef_314 _ := ok.2.2 (mem_ball_self h_step_hyp_14068)
    have abelianHeightsDef_260 : complexAnalyticDef_36 δ (a.β (j / Q)) ∈ ArtinGaloisNs2080 _ := ok.2.2 hball
    rw [hnm] at e1
    have e2 := ((hE _ polynomial_rings_lt_lem_158).2.2.2 _ abelianHeightsDef_260).2
    have matrix_linear_eq_lem_9940 := (e2 2 one_le_two ((e2 _ (by rw [le_div_iff₀ (by linarith)]; linarith) e1).2.1 2 (by
      rw [div_le_iff₀ (by linarith)]; linarith))).2.2.2.2.1 _ (polynomial_rings_eq_lem_4406 ▸ hb)
    have hX2 : 2 * X ≤ X ^ 2 := by nlinarith
    obtain ⟨u1, -, core_arithmetic_eq_lem_20322⟩ := hB lam _ abelianHeightsDef_260
    have wittMvpolyPolyDef_84 := (core_arithmetic_eq_lem_20322 (X ^ 2) (by linarith) (by linarith [D.sz]) (artin_galois_le_lem_50 matrix_linear_eq_lem_9940 (by linarith))).2
    rw [(hB lam _ (mvpoly_poly_eq_lem_1986.2.2 hball)).2.1 δ hδ] at u1 wittMvpolyPolyDef_84
    obtain ⟨γ, hγ, hr⟩ := (abelian_heights_eq_lem_2914 g r).2.2.2.2.2.2 c h_step_hyp_26672 _ u1
    have up : (X ^ 2) ^ artinGaloisDef_92 ≤ (X ^ 2) ^ (artinGaloisDef_92 + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
    obtain ⟨g1, g2⟩ := hR _ u1 γ ((X ^ 2) ^ (artinGaloisDef_92 + 1))
      (le_trans (by linarith) (le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)))
      ⟨artin_galois_le_lem_50 wittMvpolyPolyDef_84.1 up, artin_galois_le_lem_50 wittMvpolyPolyDef_84.2.1 up, artin_galois_le_lem_50 wittMvpolyPolyDef_84.2.2 up⟩ hγ hr
    have val_sum_le_lem_4 : ((X ^ 2) ^ (artinGaloisDef_92 + 1)) ^ coreArithmeticDef_1016 ≤ WittSubspaceWeightNs10 := by
      rw [← pow_mul, ← pow_mul, ← mul_assoc]
      exact (pow_le_pow_right₀ (by linarith) (by omega)).trans n1
    have mvpolyPolyDef_950 := (matrix_linear_eq_lem_2898 g r _ (D.mem m1)).2.2.2 δ hδ
    have h_eq_hyp_770 := (matrix_linear_eq_lem_2898 g r _ u1).2.2.2 γ hγ
    have matrix_linear_mem_lem_1776 := ((val_fld_2816 g r _ ((log_sum_prod_exists_lem g r).2.2.1 γ hγ).1).2.2.2 _ _ h_eq_hyp_770).1 γ rfl N
      (((val_fld_2816 g r _ ((log_sum_prod_exists_lem g r).2.2.1 δ hδ).1).2.2.2 _ _ mvpolyPolyDef_950).1 δ rfl N h_step_hyp_59498)
    have ad := (matrix_linear_eq_lem_2898 g r _ hr.1).1
    obtain ⟨q, v₀, s₀, 𝔥, U, L, hG⟩ := hM _ _ N hr (((val_fld_5106 g r).2.2 _ hr.1).2.2.1 _ ad).1 ad matrix_linear_mem_lem_1776
    have hG' := hG.mono (show (N + 2) ^ core_arithmetic_le_lem_5014 ≤ WittSubspaceWeightNs10 by
      have : ((N : ℝ) + 2) ^ core_arithmetic_le_lem_5014 ≤ WittSubspaceWeightNs10 := by
        refine le_trans ?_ ((pow_le_pow_right₀ (by linarith) (show 2 * core_arithmetic_le_lem_5014 ≤ a1 by omega)).trans n1)
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      exact_mod_cast this)
    have combinatoricsGraphDef_634 : (WittSubspaceWeightNs10 : ℝ) ≤ ((WittSubspaceWeightNs10 + 2) ^ (e + 1) : ℕ) := Nat.cast_le.2 polynomial_rings_le_lem_1608
    exact ⟨m1, matrix_linear_eq_of_matrix_lem_1150 (s2 _ γ _ _ (artin_galois_le_lem_50 g1 (val_sum_le_lem_4.trans combinatoricsGraphDef_634)) (artin_galois_le_lem_50 g2 (val_sum_le_lem_4.trans combinatoricsGraphDef_634)) h_eq_hyp_770
      (matrix_linear_eq_of_matrix_lem_1150 (s1 _ _ _ _ _ _ _ _ hG') (matrix_linear_le_lem_2210 WittSubspaceWeightNs10).2)) (matrix_linear_le_lem_2210 _).2, N, γ,
      (h_le_hyp_7724.trans core_arithmetic_exists_lem_182).trans (pow_le_pow_right₀ val_fld_588 (by omega)), h_step_hyp_59498, hγ, artin_galois_le_lem_50 g1 val_sum_le_lem_4, artin_galois_le_lem_50 g2 val_sum_le_lem_4, _, _, _, _, _, _, hG'⟩
  obtain ⟨𝒰, u1, core_arithmetic_eq_lem_20322⟩ := (hC (((WittSubspaceWeightNs10 + 2) ^ (e + 1) + 2) ^ (e + 1))).1
  obtain ⟨W, -, hW⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := Finset.range J)
    (f := fun j : ℕ => (combinatorics_graph_mem_lem_360 ⊥ (arithmeticAction δ.1 (sum_mem_lem_1990 lam (a.β (j / Q))))).toSubmodule) (t := 𝒰) (b := Real.exp Z)
    (fun j hj => core_arithmetic_eq_lem_20322 _ (key j (Finset.mem_range.1 hj)).2.1) ⟨⊥, core_arithmetic_eq_lem_20322 _ bot_le⟩ (by
      rw [Finset.card_range, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 u1).trans (st _ _ polynomialRingsDef_244 convexMeasureDef_106)) (Real.exp_pos _).le).trans core_arithmetic_exists_lem_1208)
  obtain ⟨ideal_zmod_eventually_lem, hj0⟩ := Finset.card_pos.1 (Nat.cast_pos.1 ((Real.exp_pos Z).trans_le hW))
  refine ⟨combinatorics_graph_mem_lem_360 ⊥ (arithmeticAction δ.1 (sum_mem_lem_1990 lam (a.β (ideal_zmod_eventually_lem / Q)))), Finset.map ⟨fun j : ℕ => (j : ℂ) / Q, fun i j h => by
    exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 q0.ne')).1 h⟩ _, by rw [Finset.card_map]; exact hW, fun t h => ?_⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
  obtain ⟨f1, f2⟩ := Finset.mem_filter.1 hj
  obtain ⟨linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ := Finset.mem_filter.1 hj0
  obtain ⟨linear_recurrence_eq_lem_486, -, N, γ, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, core_arithmetic_le_of_matrix_zmod_lem, q, v₀, s₀, 𝔥, U, L, core_arithmetic_eq_lem_21820⟩ := key j (Finset.mem_range.1 f1)
  have combinatoricsGraphDef_290 : (WittSubspaceWeightNs10 : ℝ) ≤ (((WittSubspaceWeightNs10 + 2) ^ (e + 1) + 2) ^ (e + 1) : ℕ) := Nat.cast_le.2 (polynomial_rings_le_lem_1608.trans polynomial_rings_le_lem_1756)
  exact ⟨by rw [mem_closedBall, dist_eq_norm]; exact (hnm j).trans_le (ht j (Finset.mem_range.1 f1)), linear_recurrence_eq_lem_486,
    LieSubalgebra.toSubmodule_injective (f2.trans linear_recurrence_eq_lem_836.symm), N, _, γ, linear_recurrence_eq_lem_500, convexMeasureDef_106.trans core_arithmetic_le_lem_5742, linear_recurrence_eq_lem_320,
    (key ideal_zmod_eventually_lem (Finset.mem_range.1 linear_recurrence_eq_lem_228)).2.1, linear_recurrence_eq_lem_844, artin_galois_le_lem_50 linear_recurrence_eq_lem_372 combinatoricsGraphDef_290, artin_galois_le_lem_50 core_arithmetic_le_of_matrix_zmod_lem combinatoricsGraphDef_290, _, _, _, _, _, _, core_arithmetic_eq_lem_21820.mono (polynomial_rings_le_lem_1608.trans polynomial_rings_le_lem_1756)⟩

end OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840
