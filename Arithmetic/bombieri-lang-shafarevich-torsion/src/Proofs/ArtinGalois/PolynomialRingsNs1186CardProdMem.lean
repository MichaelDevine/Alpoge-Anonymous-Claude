import Proofs.PolynomialRings.ComplexAnalyticNs108PolynomialRingsStruct336
import Proofs.PolynomialRings.CurveReductionOpPolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsNs1186
open MatrixLinearNs2372.CurveReduction MvPolynomial Filter Topology

theorem card_prod_mem_lem_46 {σ ι : Type} (s : Finset ι) {f : ι → MvPolynomial σ ℤ} {D : ℕ} {B : ℝ} (h : ∀ i, MatrixLinearNs1270 (f i) D B) :
    MatrixLinearNs1270 (∏ i ∈ s, f i) (s.card * D) (B ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MatrixLinearNs1270.mvpoly_poly_eq_lem
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_mul, one_mul, add_comm, pow_succ']
    exact (h a).mul ih

def mvpolyPolyInjDef_2 (n : ℕ) : MvPolynomial (Fin (n + 1)) ℤ →+* MvPolynomial (Option (Fin n)) ℂ :=
  (MvPolynomial.map (Int.castRingHom ℂ)).comp (rename (finSuccEquiv n)).toRingHom
theorem inj_eq_lem_238 (n : ℕ) : Function.Injective (mvpolyPolyInjDef_2 n) :=
  (map_injective _ Int.cast_injective).comp (rename_injective _ (finSuccEquiv n).injective)
theorem artin_galois_eq_lem_6452 {n : ℕ} (t : Fin (n + 1) → ℂ) : (eval (mvpolyPolyDef_574 t)).comp (mvpolyPolyInjDef_2 n) = mvpolyPolyDef_146 t :=
  ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [mvpolyPolyInjDef_2, mvpolyPolyDef_574]

theorem mvpoly_poly_exists_lem_76 (core_arithmetic_ne_zero_lem_70 : CurveReduction.MatrixLinearNs1854) (h3 : CurveReduction.MatrixLinearNs1458) (matrix_linear_eq_lem_10600 : CurveReduction.IsMatrixLinearEqPred1560) : IsMvpolyPolyCardExistsPred32 := by
  intro n q
  refine ⟨q + 4, ?_⟩
  intro L _ _ _ T hT κ _ b N e Y hq hY h
  classical
  have := hT.isAlgebraic_field
  have one : (1 : ℝ) ≤ 2 ^ Y := one_le_pow₀ one_le_two
  let s : κ → MvPolynomial (Fin (n + 1)) ℤ := fun k => (N k : MvPolynomial (Fin (n + 1)) ℤ) * X 0 ^ e k
  have prodDef_92 : ∀ {F : Type} [Field F] (t : Fin (n + 1) → F) k, mvpolyPolyDef_146 t (s k) = N k * t 0 ^ e k := fun t k => by simp [s]
  have s0 : ∀ k, s k ≠ 0 := fun k => mul_ne_zero (Nat.cast_ne_zero.2 (h k).1.ne') (pow_ne_zero _ (X_ne_zero _))
  have submoduleMatrixSubmoduleDef : ∀ k, (N k * T 0 ^ e k : L) ∈ CoreArithmeticNs98 T := fun k => mul_mem (natCast_mem _ _) (pow_mem (artin_galois_mem_lem_278 T 0) _)
  set u : κ → L := fun k => N k * T 0 ^ e k * b k with hu
  have du : ∀ k, CurveReduction.deg_ne_lem T (u k) ≤ Y := fun k => by
    refine le_trans ?_ (h k).2.2
    unfold CurveReduction.deg_ne_lem
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := CoreArithmeticNs98 T) (b k))
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _),
      ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
    exact IntermediateField.finrank_le_of_le_right (IntermediateField.adjoin_simple_le_iff.2
      (mul_mem ((IntermediateField.adjoin (CoreArithmeticNs98 T) {b k}).algebraMap_mem ⟨_, submoduleMatrixSubmoduleDef k⟩)
         (IntermediateField.mem_adjoin_simple_self _ _)))
  choose p pm pd combinatorics_graph_eq_lem_5482 _ using fun k => h3 _ L T hT (u k) (h k).2.1.1
  choose Δ h_ne_zero_hyp_52 h_step_hyp_39518 h_step_hyp_27720 h_step_hyp_46342 using fun k => (matrix_linear_eq_lem_10600 _ L T hT (u k) Y _ one (h k).2.1).2
  obtain ⟨a₀, J, h_step_hyp_43616, matrix_eq_zero_lem_168⟩ := (core_arithmetic_ne_zero_lem_70 _ (∏ k, Δ k) 0 0 0).2.2 (Finset.prod_ne_zero_iff.2 fun k _ => h_ne_zero_hyp_52 k)
  have ConvexMeasureNs1902 : J ≠ 0 := fun h => matrix_eq_zero_lem_168 (h ▸ dvd_zero _)
  have h_dvd_hyp_58 : ∀ k, Δ k ∣ X 0 ^ a₀ * J := fun k => h_step_hyp_43616 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  let a := a₀ + ∑ k, e k * (Y + 1)
  have matrix_linear_eq_lem_13958 : ∀ k, e k * (Y + 1) + a₀ ≤ a := fun k => by
    have := Finset.single_le_sum (f := fun k => e k * (Y + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  have sd : ∀ k, mvpolyPolyInjDef_2 n (s k) ∣ mvpolyPolyInjDef_2 n (X 0) ^ e k := fun k => by
    have : IsUnit (mvpolyPolyInjDef_2 n (N k)) := by
      rw [map_natCast, ← map_natCast (C : ℂ →+* _)]
      exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (h k).1.ne')).map _
    simp only [s]
    rw [map_mul, map_pow, this.mul_left_dvd]
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ k i, i ≤ Y + 1 → mvpolyPolyInjDef_2 n (s k) ^ i * mvpolyPolyInjDef_2 n (Δ k) ∣ mvpolyPolyInjDef_2 n (X 0 * J) ^ (a + 1) := fun k i hi => by
    refine (mul_dvd_mul (pow_dvd_pow_of_dvd (sd k) i) (map_dvd _ (h_dvd_hyp_58 k))).trans ?_
    rw [map_mul, map_mul, map_pow, ← pow_mul, ← mul_assoc, ← pow_add, mul_pow]
    refine mul_dvd_mul (pow_dvd_pow _ ?_) (dvd_pow_self _ (by omega))
    have := Nat.mul_le_mul_left (e k) hi
    have := matrix_linear_eq_lem_13958 k
    omega
  have fs : ∀ k, mvpolyPolyInjDef_2 n (s k) ≠ 0 := fun k => (map_ne_zero_iff _ (inj_eq_lem_238 n)).2 (s0 k)
  have nd : ∀ k, (Polynomial.C (mvpolyPolyInjDef_2 n (s k)) * Polynomial.X).natDegree = 1 := fun k =>
    Polynomial.natDegree_C_mul_X _ (fs k)
  let mvpolyPolyDef_1070 : MvPolynomial (Fin (n + 1)) ℤ →+* mvpolyPolyDef_588 T := (mvpolyPolyDef_146 T).codRestrict _ (artin_galois_mem_of_mvpoly_poly_lem_90 _ (artin_galois_mem_lem_198 T))
  have ev : ∀ k (x : mvpolyPolyDef_588 T), ((((p k).map mvpolyPolyDef_1070).eval x : mvpolyPolyDef_588 T) : L) = Polynomial.aeval (x : L) (minpoly (CoreArithmeticNs98 T) (u k)) ∧
      (((Polynomial.derivative ((p k).map mvpolyPolyDef_1070)).eval x : mvpolyPolyDef_588 T) : L) =
        Polynomial.aeval (x : L) (Polynomial.derivative (minpoly (CoreArithmeticNs98 T) (u k))) := fun k x => by
    rw [← Polynomial.eval_map_algebraMap, ← Polynomial.eval_map_algebraMap, ← Polynomial.derivative_map, ← combinatorics_graph_eq_lem_5482,
      Polynomial.derivative_map, Polynomial.derivative_map]
    simp only [Polynomial.eval_map]
    exact ⟨Polynomial.hom_eval₂ _ mvpolyPolyDef_1070 (mvpolyPolyDef_588 T).subtype x, Polynomial.hom_eval₂ _ mvpolyPolyDef_1070 (mvpolyPolyDef_588 T).subtype x⟩
  have IsMvpolyPolyCoeffNeZeroPred : ∀ k, ((p k).map mvpolyPolyDef_1070).eval ⟨u k, (h k).2.1.artin_galois_le_lem_2152⟩ = 0 := fun k =>
    Subtype.ext ((ev k _).1.trans (minpoly.aeval _ _))
  refine ⟨J, a, ⟨fun k => ((p k).map (mvpolyPolyInjDef_2 n)).comp (Polynomial.C (mvpolyPolyInjDef_2 n (s k)) * Polynomial.X),
    mvpolyPolyInjDef_2 n (X 0 * J) ^ (a + 1), pow_ne_zero _ ((map_ne_zero_iff _ (inj_eq_lem_238 n)).2 (mul_ne_zero (X_ne_zero _) ConvexMeasureNs1902)),
    fun k => ?_, fun k => ?_⟩, matrix_eq_zero_lem_168, ?_, rfl, fun k => ?_, fun φ k y hy => ?_, fun g k hg => ?_⟩
  · rw [Polynomial.leadingCoeff_comp (by rw [nd]; exact one_ne_zero), ((pm k).map _).leadingCoeff, one_mul,
      Polynomial.leadingCoeff_C_mul_X, (pm k).natDegree_map, pd]
    exact (Dvd.intro _ rfl).trans (matrix_linear_mem_of_mvpoly_poly_lem_134 k _ ((du k).trans (Nat.le_succ _)))
  · obtain ⟨A, B, hAB⟩ := h_step_hyp_46342 k (p k) (combinatorics_graph_eq_lem_5482 k)
    obtain ⟨c, hc⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 k 1 (by omega)
    have := congrArg (fun r => (r.map (mvpolyPolyInjDef_2 n)).comp (Polynomial.C (mvpolyPolyInjDef_2 n (s k)) * Polynomial.X)) hAB
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.C_comp] at this
    refine ⟨Polynomial.C c * Polynomial.C (mvpolyPolyInjDef_2 n (s k)) * (A.map (mvpolyPolyInjDef_2 n)).comp (Polynomial.C (mvpolyPolyInjDef_2 n (s k)) * Polynomial.X),
      Polynomial.C c * (B.map (mvpolyPolyInjDef_2 n)).comp (Polynomial.C (mvpolyPolyInjDef_2 n (s k)) * Polynomial.X), ?_⟩
    rw [Polynomial.derivative_comp, Polynomial.derivative_C_mul_X, Polynomial.derivative_map, hc, pow_one,
      Polynomial.C_mul, Polynomial.C_mul, ← this]
    ring
  · have mvpoly_poly_eq_lem_1986 : ∀ k, MatrixLinearNs1270 (Δ k) (Y ^ 4) (2 ^ Y ^ 4) := fun k => by
      have d2 : CurveReduction.deg_ne_lem T (u k) ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left (du k) 2
      have y2 : Y + 1 ≤ Y ^ 2 := by nlinarith
      have := Nat.mul_le_mul y2 d2
      refine (h_step_hyp_39518 k).mono (by nlinarith) ?_
      rw [← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ one_le_two (by nlinarith)
    have polynomial_rings_eq_lem_4406 : Fintype.card κ * Y ^ 4 ≤ Y ^ (q + 4) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (hq.trans (Nat.lt_pow_self (by omega)).le)
    refine (core_arithmetic_ne_zero_lem_70 _ J _ _ 0).2.1 a₀ (h_step_hyp_43616 ▸ (card_prod_mem_lem_46 Finset.univ mvpoly_poly_eq_lem_1986).mono polynomial_rings_eq_lem_4406 ?_)
    rw [← pow_mul, mul_comm]
    exact pow_le_pow_right₀ one_le_two polynomial_rings_eq_lem_4406
  · simp only []
    rw [Polynomial.natDegree_comp, nd, mul_one, (pm k).natDegree_map, pd]; exact du k
  · have e1 : φ.comp mvpolyPolyDef_1070 = mvpolyPolyDef_146 fun i => val φ (T i) := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      rw [artin_galois_iff_of_mvpoly_poly_lem_54, aeval_X, artin_galois_eq_lem_2930 φ (artin_galois_mem_lem_198 T i)]; exact congrArg φ (Subtype.ext (aeval_X (R := ℤ) T i))
    have e2 := congrArg φ (IsMvpolyPolyCoeffNeZeroPred k)
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, e1, ← artin_galois_eq_lem_2930 φ (h k).2.1.artin_galois_le_lem_2152, ← hy, map_zero] at e2
    have matrix_linear_eq_lem_9940 : eval (mvpolyPolyDef_574 fun i => val φ (T i)) (mvpolyPolyInjDef_2 n (s k)) = N k * val φ (T 0) ^ e k :=
      (RingHom.congr_fun (artin_galois_eq_lem_6452 _) _).trans (prodDef_92 _ k)
    simp only [MatrixLinearNs1428.zmodDef_250, Polynomial.map_comp, Polynomial.eval_comp, Polynomial.map_map, artin_galois_eq_lem_6452, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, matrix_linear_eq_lem_9940]
    rwa [Polynomial.eval_map]
  · have cont_mem_lem_4 : g (u k) ∈ mvpolyPolyDef_588 T := abs_lt_lem_94 (g : L →+* L) (artin_galois_eq_lem_5568 g) (h k).2.1.artin_galois_le_lem_2152
    have det_eq_lem_344 : g (u k) - u k = (g (b k) - b k) * (N k * T 0 ^ e k) := by
      simp only [hu, map_mul, map_natCast, map_pow, artin_galois_eq_lem_5568]; ring
    have matrixLinearDef_936 : g (u k) - u k ≠ 0 := by
      rw [det_eq_lem_344, ← prodDef_92]; exact mul_ne_zero (sub_ne_zero.2 hg) ((mvpoly_poly_val_eq_lem hT.1).matrix_linear_ne_zero_of_matrix_lem_2 (s0 k))
    obtain ⟨c, hc⟩ := ((p k).map mvpolyPolyDef_1070).binomExpansion ⟨u k, (h k).2.1.artin_galois_le_lem_2152⟩ (⟨_, cont_mem_lem_4⟩ - ⟨u k, (h k).2.1.artin_galois_le_lem_2152⟩)
    rw [add_sub_cancel, IsMvpolyPolyCoeffNeZeroPred] at hc
    have hc' := congrArg Subtype.val hc
    push_cast at hc'
    rw [(ev k _).1, (ev k _).2, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero] at hc'
    have polynomial_rings_prop_lem_664 : CurveReduction.abelian_heights_lt_lem_46 T (u k) = -(c * (g (u k) - u k)) :=
      mul_right_cancel₀ matrixLinearDef_936 (by unfold CurveReduction.abelian_heights_lt_lem_46; linear_combination -hc')
    obtain ⟨b', hb', artin_galois_le_lem_2990⟩ := h_step_hyp_27720 k
    obtain ⟨r, hr⟩ := h_dvd_hyp_58 k
    have matrix_linear_eq_lem_662 := congrArg (mvpolyPolyDef_146 T) hr
    simp only [map_mul, map_pow, artin_galois_iff_of_mvpoly_poly_lem_54, aeval_X] at matrix_linear_eq_lem_662
    refine ⟨-(mvpolyPolyDef_146 T (s k * r * X 0 * J ^ a₀) * c * b'), neg_mem (mul_mem (mul_mem (artin_galois_mem_of_mvpoly_poly_lem_90 _ (artin_galois_mem_lem_198 T) _) c.2) hb'.artin_galois_le_lem_2152),
      a₀ + 1, ?_⟩
    rw [polynomial_rings_prop_lem_664, det_eq_lem_344] at artin_galois_le_lem_2990
    simp only [map_mul, map_pow, prodDef_92]
    simp only [artin_galois_iff_of_mvpoly_poly_lem_54, aeval_X]
    linear_combination (aeval T r * T 0 * aeval T J ^ a₀) * artin_galois_le_lem_2990 - (T 0 * aeval T J ^ a₀) * matrix_linear_eq_lem_662

end MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsNs1186
