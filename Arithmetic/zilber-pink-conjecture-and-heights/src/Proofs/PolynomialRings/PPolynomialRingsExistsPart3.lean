import Proofs.ComplexAnalytic.PAnalyticDerivEq
import Proofs.CoreArithmetic.CoreArithmeticEqPart35
import Proofs.CoreArithmetic.CoreArithmeticNs484MatrixAbsExists
import Proofs.ComplexAnalytic.CMatrixAbsExists

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace CoreArithmeticNs1418.P
open MatrixLinearNs2372 Matrix Complex Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 complexAnalyticDef_106 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080)
variable {g : ℕ}

theorem polynomial_rings_exists_lem_850 (core_arithmetic_iff_lem_726 : IsConvexLtPred) (sum_eq_lem_1098 : IsDetNeZeroPred8) (deriv_sum_eq_of_coeff_lem : IsAnalyticDerivExistsPred) (alg : IsMvpolyPolyTotDegExistsPred40) {M b : ℕ} (tac_step_4 : CoreArithmeticNs3170 g M b) :
    ∃ (φ : Option (MatrixLinearNs996 g M) → complexAnalyticDef_90 g → ℂ), ∃ δ s, (∀ a, φ (some a) = absDef_232 M a) ∧ AbelianHeightsStruct182 M (E 2 b) φ (IsSuppAbsLePred M) δ (SchemesCurvesNs400 M) s := by
  classical
  have hM : MatrixLinearNs1324 g M := ⟨tac_step_4.low, dvd_trans ⟨16, rfl⟩ tac_step_4.dvd⟩
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940⟩ := sum_eq_lem_1098 g M hM
  obtain ⟨matrix_linear_eq_lem_6810, d⟩ := deriv_sum_eq_of_coeff_lem g M hM
  have op : IsOpen (ConvexMeasureNs1340 g) := (core_arithmetic_iff_lem_726 g).2.2.2.2.1
  have abs_lt_lem_418 := tac_step_4.matrix_linear_mem_of_mvpoly_poly_lem_134
  have gb := tac_step_4.core_arithmetic_le_lem_1050
  set N := Fintype.card (complexAnalyticDef_106 g)
  have hN : N ≤ g * g := by simpa using Fintype.card_subtype_le fun p : Fin g × Fin g => p.1 ≤ p.2
  have h_le_hyp_4398 : N * 200 ≤ b := by
    have h1 : g < 2 ^ g := Nat.lt_two_pow_self
    have h2 : 2 ^ (g + g + 8) ≤ absDef_436 2 (g + 8) := Nat.pow_le_pow_right two_pos (by
      show _ ≤ 2 ^ (g + 8); rw [pow_add]; omega)
    have h3 := (core_arithmetic_le_lem_1846 (show 2 ≤ 3 by norm_num) (g + 8)).trans (tac_step_4.low.trans tac_step_4.le.1)
    rw [pow_add, pow_add] at h2
    nlinarith
  have polynomial_rings_eq_lem_3516 : ∀ {a}, a ≤ b * 9 → a ≤ E 2 b := fun h => up (matrix_linear_prop_of_surj_lem_4 abs_lt_lem_418 (((Le.coreArithmeticDef_56 le_rfl).mul Le.abelian_heights_le_lem_14).core_arithmetic_le_lem_78 h))
  have matrix_linear_eq_lem_4104 : 65536 ≤ b := abs_lt_lem_418
  let φ : Option (MatrixLinearNs996 g M) → complexAnalyticDef_90 g → ℂ := fun o => o.elim (fun v => (matrixDerivDef_4 M v).det⁻¹) (absDef_232 M)
  have combinatoricsGraphDef_88 : ∀ {k f}, CoreArithmeticNs226 (absDef_232 M) k f → CoreArithmeticNs226 φ k f := fun h => h.rename some fun _ => rfl
  have pd : CoreArithmeticNs226 (absDef_232 M) (N * 200) fun v => (matrixDerivDef_4 M v).det := CoreArithmeticNs226.det fun p k => (d p).2.1 k
  have prop_fld_2348 : ∀ v ∈ ConvexMeasureNs1340 g, (matrixDerivDef_4 M v).det ≠ 0 := fun v core_arithmetic_eq_lem_15176 => (matrix_linear_eq_lem_9940 v core_arithmetic_eq_lem_15176).2.2.1
  have polynomial_rings_eq_lem_4420 : ∀ k p, CoreArithmeticNs226 φ (1 + N * 200) fun v => (matrixDerivDef_4 M v)⁻¹ k p := fun k p =>
    ((CoreArithmeticNs226.polynomialRingsDef_42 (φ := φ) none).mul (combinatoricsGraphDef_88 (CoreArithmeticNs226.det (A := fun v => (matrixDerivDef_4 M v).updateRow p (Pi.single k 1)) fun i j => by
      simp only [updateRow_apply]; split_ifs
      exacts [CoreArithmeticNs226.const _, (d i).2.1 j]))).congr fun v _ => det_eq_of_matrix_lem_104 _ k p
  let δ : complexAnalyticDef_106 g → complexAnalyticDef_90 g → complexAnalyticDef_90 g := fun k v => ∑ p, (matrixDerivDef_4 M v)⁻¹ k p • matrixDef_688 M p v
  have fd : ∀ (f : complexAnalyticDef_90 g → ℂ) k v, fderiv ℂ f v (δ k v) = ∑ p, (matrixDerivDef_4 M v)⁻¹ k p * fderiv ℂ f v (matrixDef_688 M p v) := fun f k v => by
    simp only [δ, map_sum, map_smul, smul_eq_mul]
  have ad := (analytic_deriv_eq_lem (X := 0) (b' := 0) op matrix_linear_eq_lem_6810 (fun a => (CoreArithmeticNs226.const 0).congr fun _ _ => by simp) pd).1
  choose Ω h_step_hyp_32878 h_step_hyp_61992 using fun p => (d p).2.2
  refine ⟨φ, δ, fun v => (MatrixLinearNs2180 M v)⁻¹, fun _ => rfl, ?_, ?_, e1, fun k v core_arithmetic_eq_lem_15176 => ?_,
    fun a k => ?_, fun k => ⟨fun v => ∑ p, (matrixDerivDef_4 M v)⁻¹ k p • Ω p v, fun i j => ?_, fun v core_arithmetic_eq_lem_15176 i j => ?_⟩, fun v core_arithmetic_eq_lem_15176 => ?_,
    fun i j v core_arithmetic_eq_lem_15176 => ?_, ?_, fun c => ⟨some (.inl c), fun v core_arithmetic_eq_lem_15176 => ⟨inv_ne_zero (core_arithmetic_ne_zero_lem_236 sum_eq_lem_1098 hM core_arithmetic_eq_lem_15176 0), ?_⟩⟩⟩
  · have hm : M ^ (g + g) ≤ b := by rw [← two_mul]; exact tac_step_4.le.2
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    refine up (matrix_linear_prop_of_surj_lem_4 abs_lt_lem_418 ?_)
    repeat' first | exact Le.coreArithmeticDef_56 hm | exact Le.coreArithmeticDef_56 gb | (apply Le.core_arithmetic_eq_lem_126; decide) | apply Le.add | apply Le.mul
  · rintro (_ | a)
    exacts [fun v core_arithmetic_eq_lem_15176 => (ad v core_arithmetic_eq_lem_15176).fun_inv (prop_fld_2348 v core_arithmetic_eq_lem_15176), matrix_linear_eq_lem_6810 a]
  · funext k'
    have := congrFun (congrFun (nonsing_inv_mul _ (prop_fld_2348 v core_arithmetic_eq_lem_15176).isUnit) k) k'
    rw [Matrix.one_apply] at this
    rw [Pi.single_apply, if_congr eq_comm rfl rfl, ← this, Matrix.mul_apply]
    simp only [δ, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  · have : ∀ p, CoreArithmeticNs226 φ (N * 200 + 200 + 2) fun v => fderiv ℂ (φ a) v (matrixDef_688 M p v) := fun p => by
      rcases a with _ | a
      · refine (((combinatoricsGraphDef_88 (analytic_deriv_eq_lem op matrix_linear_eq_lem_6810 (d p).1 pd).2).mul ((CoreArithmeticNs226.polynomialRingsDef_42 none).mul (CoreArithmeticNs226.polynomialRingsDef_42 none))).mvpoly_poly_eq_lem_14).congr fun v core_arithmetic_eq_lem_15176 => ?_
        exact (MatrixLinearNs78.comp ⟨ad v core_arithmetic_eq_lem_15176, rfl⟩ (analyticAt_inv (prop_fld_2348 v core_arithmetic_eq_lem_15176)) (hasDerivAt_inv (prop_fld_2348 v core_arithmetic_eq_lem_15176))).2.trans (by
          simp only [φ, Option.elim]; ring)
      · exact (combinatoricsGraphDef_88 ((d p).1 a)).mono (by omega)
    exact ((CoreArithmeticNs226.core_arithmetic_prop_lem_8 Finset.univ fun p => (polynomial_rings_eq_lem_4420 k p).mul (this p)).mono (polynomial_rings_eq_lem_3516 (by omega))).congr fun v _ => fd _ k v
  · exact ((CoreArithmeticNs226.core_arithmetic_prop_lem_8 Finset.univ fun p => (polynomial_rings_eq_lem_4420 k p).mul (combinatoricsGraphDef_88 (h_step_hyp_32878 p i j))).mono (polynomial_rings_eq_lem_3516 (by omega))).congr fun v _ => by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  · rw [fd, Matrix.mul_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun p _ => by rw [h_step_hyp_61992 p v core_arithmetic_eq_lem_15176, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  · have matrix_linear_le_lem_1332 := (matrix_linear_eq_lem_9940 v core_arithmetic_eq_lem_15176).2.1
    have h2 := mul_nonsing_inv _ matrix_linear_le_lem_1332.isUnit
    have h3 : (complexAnalyticDef_78 M v)⁻¹ᵀ * (complexAnalyticDef_78 M v)ᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
    have hm : (complexAnalyticDef_6 M v)ᵀ = complexAnalyticDef_6 M v := by ext i j; simp [complexAnalyticDef_6, mul_comm]
    refine ⟨SymplecticGroup.mem_iff'.1 (mul_mem (mul_mem ?_ ?_) ?_), ?_, ?_⟩
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, core_arithmetic_eq_lem_16472]
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, hm]
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, h2, h3]
    · simp [SchemesCurvesNs400, fromBlocks_multiply]
    · simpa [SchemesCurvesNs400, fromBlocks_multiply] using matrix_linear_le_lem_1332
  · obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := e2 i j v core_arithmetic_eq_lem_15176
    have : (4 : ℝ) ≤ E 2 b := by exact_mod_cast polynomial_rings_eq_lem_3516 (a := 4) (by omega)
    exact ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500.trans this, fun Δ => (linear_recurrence_eq_lem_320 Δ).trans
      (mul_le_mul_of_nonneg_right this (Finset.sum_nonneg fun _ _ => by positivity))⟩
  · rintro (_ | a)
    · obtain ⟨P, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := alg g M b tac_step_4 _ _ (CoreArithmeticNs226.const 1) (pd.mono h_le_hyp_4398) prop_fld_2348
      exact ⟨P, linear_recurrence_eq_lem_486, up linear_recurrence_eq_lem_500, fun v core_arithmetic_eq_lem_15176 => by have := linear_recurrence_eq_lem_320 v core_arithmetic_eq_lem_15176; simp only [one_div] at this; exact this⟩
    · obtain ⟨P, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := alg g M b tac_step_4 _ _ ((CoreArithmeticNs226.polynomialRingsDef_42 a).mono (by omega)) (CoreArithmeticNs226.const 1) fun _ _ => one_ne_zero
      exact ⟨P, linear_recurrence_eq_lem_486, up linear_recurrence_eq_lem_500, fun v core_arithmetic_eq_lem_15176 => by have := linear_recurrence_eq_lem_320 v core_arithmetic_eq_lem_15176; simp only [div_one] at this; exact this⟩
  · rw [← ((core_arithmetic_iff_lem_726 g).2.2.2.2.2.2.2 M c v).2.1, mul_comm]; rfl

theorem matrix_linear_eq_lem_14054 (M : ℕ) (v : complexAnalyticDef_90 g) (i j : Fin g) : complexAnalyticDef_78 M v i j = SchemesCurvesNs400 M v (.inr j) (.inr i) ∧
    complexAnalyticDef_2 M v i j = (2 * Real.pi * I)⁻¹ * ((SchemesCurvesNs400 M v).toBlocks₂₂.det⁻¹ * ((SchemesCurvesNs400 M v).toBlocks₂₂.adjugate * (SchemesCurvesNs400 M v).toBlocks₂₁) i j) := by
  have a : (SchemesCurvesNs400 M v).toBlocks₂₂ = (complexAnalyticDef_78 M v)ᵀ := by simp [SchemesCurvesNs400, fromBlocks_multiply]
  have b : (SchemesCurvesNs400 M v).toBlocks₂₁ = (2 * Real.pi * I : ℂ) • (complexAnalyticDef_6 M v * (complexAnalyticDef_78 M v)⁻¹) := by simp [SchemesCurvesNs400, fromBlocks_multiply]
  refine ⟨(congrFun₂ a j i).symm, ?_⟩
  rw [a, b, complexAnalyticDef_2, transpose_nonsing_inv, Matrix.mul_assoc, Matrix.inv_def (complexAnalyticDef_78 M v)ᵀ, Ring.inverse_eq_inv', Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm,
    inv_mul_cancel_left₀ two_pi_I_ne_zero]

end CoreArithmeticNs1418.P

namespace ArtinGaloisNs298.C
open MatrixLinearNs2372 CoreArithmeticNs1418 CoreArithmeticNs1418.P CoreArithmeticNs1418.CoreArithmeticNs484 Matrix
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 complexAnalyticDef_106 sym)

theorem matrix_linear_eq_lem_5826 {g : ℕ} {u v : complexAnalyticDef_90 g} (e : sym u = sym v) : u = v :=
  funext fun p => (core_arithmetic_eq_lem_15258 _ p.2).symm.trans ((congrFun₂ e _ _).trans (core_arithmetic_eq_lem_15258 _ p.2))

theorem matrix_abs_le_lem_34 {g : ℕ} (t : CoreArithmeticNs484.CoreArithmeticNs2664 g → ℝ) : sumDef_8 t ∈ ConvexMeasureNs1340 g := (core_arithmetic_le_lem_562 (Metric.mem_closedBall_self (by positivity))).1

theorem polynomial_rings_mem_lem_372 (g : ℕ) (v : complexAnalyticDef_90 g) (h : IsMatrixAbsExistsPred14 (sym v)) : v ∈ ConvexMeasureNs1340 g := by
  obtain ⟨t, e⟩ := core_arithmetic_exists_lem_1270 (ψ := fun _ => 0) (T := sumDef_8) (fun p u _ => ⟨analyticAt_const, by simp, fun Δ => by
    rw [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, norm_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)⟩) (fun t => ⟨matrix_abs_le_lem_34 t, add_zero _⟩) h
  exact matrix_linear_eq_lem_5826 e ▸ matrix_abs_le_lem_34 t

theorem polynomial_rings_eq_lem_2578 (core_arithmetic_iff_lem_726 : IsConvexLtPred) (sum_eq_lem_1098 : IsDetNeZeroPred8) (deriv_sum_eq_of_coeff_lem : IsAnalyticDerivExistsPred) (alg : IsMvpolyPolyTotDegExistsPred40) (core_arithmetic_eq_lem_10912 : CoreArithmeticNs3114) : IsDerivInjCardExistsPred := by
  refine ⟨polynomial_rings_mem_lem_372, fun g M b₀ tac_step_4 => ?_⟩
  obtain ⟨IsNormNormLePred, adj, lin, -, h_step_hyp_3546⟩ := ConvexMeasureNs2090.all
  obtain ⟨φ, δ, s, hφ, h⟩ := polynomial_rings_exists_lem_850 core_arithmetic_iff_lem_726 sum_eq_lem_1098 deriv_sum_eq_of_coeff_lem alg tac_step_4
  obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ := polynomial_rings_le_lem_496 (core_arithmetic_le_lem_5026 2 (tac_step_4.low.trans tac_step_4.le.1))
  have abs_lt_lem_418 : 65536 ≤ E 2 b₀ := tac_step_4.matrix_linear_mem_of_mvpoly_poly_lem_134.E 2
  have polynomial_rings_exists_lem_690 : E (1 + 2) b₀ ≤ E 4 b₀ := up le_rfl
  rw [abs_le_lem_1444] at convexMeasureDef_106 polynomial_rings_le_lem_1608
  change _ ≤ E 3 b₀ at convexMeasureDef_106 polynomial_rings_le_lem_1608
  change E 3 b₀ ≤ _ at polynomial_rings_exists_lem_690
  generalize E 3 b₀ = B at convexMeasureDef_106 polynomial_rings_le_lem_1608 polynomial_rings_exists_lem_690 ⊢
  generalize E 4 b₀ = B' at polynomial_rings_exists_lem_690 ⊢
  generalize E 2 b₀ = b at h n1 polynomial_rings_not_lem_24 convexMeasureDef_106 polynomial_rings_le_lem_1608 abs_lt_lem_418
  have mvpoly_poly_eq_lem_1986 : 500 * b ≤ B := by nlinarith
  obtain ⟨T, MatrixLinearNs862, ArtinGaloisNs3102, matrixLinearDef_1426, Ti, MatrixLinearNs2504, MatrixLinearNs1736⟩ := matrix_linear_prop_of_matrix_det_lem_96 h.small h.dual
  obtain ⟨L₁, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := core_arithmetic_prop_lem_2390 IsNormNormLePred adj h_step_hyp_3546 h n1 convexMeasureDef_106 MatrixLinearNs862 ArtinGaloisNs3102 MatrixLinearNs2504
  obtain ⟨L₂, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := core_arithmetic_prop_lem_2588 lin h_step_hyp_3546 h n1 polynomial_rings_not_lem_24 convexMeasureDef_106 polynomial_rings_le_lem_1608 MatrixLinearNs862 ArtinGaloisNs3102 MatrixLinearNs2504 (fun t ξ =>
    have k := fun l => Finset.single_le_sum (f := fun l => |fderiv ℝ (lin_indep_exists_lem g l) t ξ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    MatrixLinearNs1736 t ξ _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun p => k (.inl p)) (fun i j => k (.inr (.inl (i, j))))
      fun i => k (.inr (.inr i))) a1 a2 a3 polynomial_rings_le_lem_1128
  have g2 : ∀ i j, CoreArithmeticNs2090 L₂ 4 fun t => (SchemesCurvesNs400 M (T t)).toBlocks₂₂ i j := fun i j => c2 _ _
  have sp := fun t => (h.sp _ (ArtinGaloisNs3102 t).1).2
  obtain ⟨L₃, d1, d2, d3, core_arithmetic_le_lem_3474⟩ := core_arithmetic_exists_lem_1192 adj h_step_hyp_3546 (by omega) (show 4 * b ≤ B by omega)
    (core_arithmetic_mem_lem_1240 (det_card_eq_lem g2) (by rw [Fintype.card_fin]; omega)) (fun t => (sp t).2) matrix_linear_eq_lem_12938 combinatoricsGraphDef_634
  refine ⟨CoreArithmeticNs484.CoreArithmeticNs2664 g, inferInstance, inferInstance, L₃, T, by rw [Fintype.card_sum, two_mul], core_arithmetic_le_lem_3474, fun f hf => (d3 f hf).1,
    fun t => ⟨(ArtinGaloisNs3102 t).1, Ti t⟩, fun v core_arithmetic_eq_lem_15176 => (matrixLinearDef_1426 _ core_arithmetic_eq_lem_15176).imp fun _ => matrix_linear_eq_lem_5826, fun p => ?_, fun a => ?_⟩
  · have e : ∀ t, T t p = ((SchemesCurvesNs400 M (T t)).toBlocks₂₂.det)⁻¹ *
        ((SchemesCurvesNs400 M (T t)).toBlocks₁₂ * (SchemesCurvesNs400 M (T t)).toBlocks₂₂.adjugate) p.1.1 p.1.2 := fun t => by
      rw [(sp t).1, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
        inv_mul_cancel_left₀ (sp t).2, core_arithmetic_eq_lem_15258 _ p.2]
    rw [funext e]
    exact core_arithmetic_mem_lem_1240 (core_arithmetic_eq_lem_24750 d2 (core_arithmetic_eq_lem_20576 d1 (core_arithmetic_eq_of_matrix_lem_288 (fun i j => c2 (.inl i) (.inr j)) (card_abs_eq_lem_22 g2) _ _)))
      (by rw [Fintype.card_fin]; omega)
  · obtain ⟨P, p1, p2⟩ := core_arithmetic_eq_lem_10912 g M ⟨tac_step_4.low, dvd_trans ⟨16, rfl⟩ tac_step_4.dvd⟩ a.1 a.2.1 a.2.2 none none
    have e : ∀ t, mvpolyPolyDef_182 M a (T t, 0) = MvPolynomial.eval (fun c => complexAnalyticDef_138 M c (T t)) P := fun t => by
      rw [← p2 _ (ArtinGaloisNs3102 t).1]
      simp only [mvpolyPolyDef_182, complexAnalyticDef_58, dotProduct_zero, Complex.exp_zero, mul_one, show ∀ u, mvpolyPolySumDef_62 (g := g) none u = 1 from fun _ => rfl]
    rw [funext e]
    refine core_arithmetic_mem_lem_1240 ((h_step_hyp_3546 _ L₃ (5 * b) 100 0 0).2.2.2.1 _ (fun c t => complexAnalyticDef_138 M c (T t)) P ?_ p1) (by omega)
    rintro (c | c | c)
    · exact core_arithmetic_mem_lem_1240 (core_arithmetic_eq_lem_20576 d1 (core_arithmetic_eq_lem_20576 c1 (hφ c ▸ a2 (some c)))) (by omega)
    · simp only [complexAnalyticDef_138, Sum.elim_inr, Sum.elim_inl, (matrix_linear_eq_lem_14054 M _ c.1 c.2).1]
      exact core_arithmetic_mem_lem_1240 (core_arithmetic_eq_lem_20576 d1 (c2 _ _)) (by omega)
    · simp only [complexAnalyticDef_138, Sum.elim_inr, (matrix_linear_eq_lem_14054 M _ c.1 c.2).2]
      exact core_arithmetic_mem_lem_1240 (sum_mem_lem_2050 _ (core_arithmetic_eq_lem_24750 d2 (core_arithmetic_eq_lem_20576 d1 (core_arithmetic_eq_of_matrix_lem_288 (card_abs_eq_lem_22 g2) (fun i j => c2 (.inr i) (.inl j)) _ _))))
        (by rw [Fintype.card_fin]; omega)

end ArtinGaloisNs298.C
