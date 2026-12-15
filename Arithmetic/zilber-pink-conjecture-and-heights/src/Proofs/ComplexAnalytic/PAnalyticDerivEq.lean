import Proofs.CoreArithmetic.PCoreArithmeticEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.P
open MatrixLinearNs2372 Matrix Complex Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 complexAnalyticDef_106 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080)
variable {g : ℕ}

theorem analytic_deriv_eq_lem {ν : Type} [Fintype ν] {φ : ν → complexAnalyticDef_90 g → ℂ} {b b' : ℕ} {X : complexAnalyticDef_90 g → complexAnalyticDef_90 g} {f : complexAnalyticDef_90 g → ℂ} (op : IsOpen (ConvexMeasureNs1340 g))
    (matrix_linear_eq_lem_6810 : ∀ a, AnalyticOnNhd ℂ (φ a) (ConvexMeasureNs1340 g)) (hX : ∀ a, CoreArithmeticNs226 φ b' fun v => fderiv ℂ (φ a) v (X v)) (h : CoreArithmeticNs226 φ b f) :
    AnalyticOnNhd ℂ f (ConvexMeasureNs1340 g) ∧ CoreArithmeticNs226 φ (b + b') fun v => fderiv ℂ f v (X v) := by
  classical
  obtain ⟨P, h1, h2⟩ := h
  have k : ∀ (Q : MvPolynomial ν ℂ), ∀ v ∈ ConvexMeasureNs1340 g, MatrixLinearNs78 v (X v) (fun u => MvPolynomial.eval (fun a => φ a u) Q)
      (∑ a, MvPolynomial.eval (fun a => φ a v) (MvPolynomial.pderiv a Q) * fderiv ℂ (φ a) v (X v)) := by
    intro Q v core_arithmetic_eq_lem_15176
    induction Q using MvPolynomial.induction_on with
    | C z => simpa using MatrixLinearNs78.const z
    | add p q hp hq => simpa [add_mul, Finset.sum_add_distrib] using hp.add hq
    | mul_X p a hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      refine (hp.mul ⟨matrix_linear_eq_lem_6810 a v core_arithmetic_eq_lem_15176, rfl⟩).eq ?_
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul, MvPolynomial.eval_X, add_mul,
        Finset.sum_add_distrib, Pi.single_apply, apply_ite (MvPolynomial.eval _), map_one, map_zero, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul]
      rw [add_comm]; congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
  have k' := fun v core_arithmetic_eq_lem_15176 => (k P v core_arithmetic_eq_lem_15176).congr (h := f) (mem_of_superset (op.mem_nhds core_arithmetic_eq_lem_15176) fun u hu => (h2 u hu).symm)
  refine ⟨fun v core_arithmetic_eq_lem_15176 => (k' v core_arithmetic_eq_lem_15176).1, (CoreArithmeticNs226.core_arithmetic_prop_lem_8 Finset.univ fun a => CoreArithmeticNs226.mul ⟨MvPolynomial.pderiv a P, ?_, fun _ _ => rfl⟩ (hX a)).congr
    fun v core_arithmetic_eq_lem_15176 => (k' v core_arithmetic_eq_lem_15176).2⟩
  refine le_trans ?_ h1
  conv_lhs => rw [P.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  rw [MvPolynomial.pderiv_monomial]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans (le_trans ?_ (MvPolynomial.le_totalDegree hm))
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Finsupp.sum_fintype _ _ fun _ => rfl]
  exact Finset.sum_le_sum fun i _ => Nat.sub_le _ _

theorem complex_analytic_eq_lem_184 : IsComplexAnalyticEqPred70 := by
  intro core_arithmetic_iff_lem_726 sum_eq_lem_1098 deriv_sum_eq_of_coeff_lem alg g M b tac_step_4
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
  refine ⟨Option (MatrixLinearNs996 g M), inferInstance, φ, IsSuppAbsLePred M, δ, SchemesCurvesNs400 M, fun v => (MatrixLinearNs2180 M v)⁻¹, ?_, ?_, e1, fun k v core_arithmetic_eq_lem_15176 => ?_,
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

end CoreArithmeticNs1418.P
