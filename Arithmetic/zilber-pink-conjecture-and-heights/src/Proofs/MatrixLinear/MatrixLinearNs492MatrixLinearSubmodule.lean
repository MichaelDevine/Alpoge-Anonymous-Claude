import Proofs.MatrixLinear.MatrixLinearNs1846NormSum14

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1846.MatrixLinearNs492
export PureShimura.MatrixLinearNs1846 (CombinatoricsGraphNs186 CoreArithmeticNs86 FinrankSubmoduleAbsStruct2 CombinatoricsGraphNs12 CoreArithmeticNs3798 MvpolyPolyStruct108 IsDetExistsPred2 IsSubmoduleExistsPred60 CardStruct2 IsSubmoduleLogAbsExistsPred coreArithmeticDef_2398 MatrixLinearNs70 PolynomialRingsNs852 IsMatrixLinearExistsPred276 IsValExistsPred110 IsMatrixLinearLtPred50 IsMatrixLinearExistsPred270 ConvexMeasureNs1988 IsArtinGaloisExistsPred38 IsDetAbsExistsPred2 IsMatrixLinearExistsPred560 IsLinIndepExistsPred22)
open Matrix Complex
theorem matrix_linear_prop_of_submodule_lem_10 {m : ℕ} {A : CoreArithmeticNs1920 m ℝ} {U : Set (CoreArithmeticNs1920 m ℤ)} (h3 : A ^ 3 = -A) (s : A ∈ Submodule.span ℝ (MatrixLinearNs2372.matrixMatrixDef_80 '' U))
    (c : ∀ u ∈ U, ∀ u' ∈ U, u * u' = u' * u) {B : ℝ} {d : ℕ} {i j} (h : W.CombinatoricsGraphNs186 B (d * (I * A i j))) (l : (3 ^ m ^ 2 : ℕ) ≤ B) :
    CombinatoricsGraphNs186 B (d * (I * A i j)) := by
  classical
  obtain ⟨T, t1, t2⟩ := polyDef_8 m ((Int.castRingHom ℂ).mapMatrix '' U) (by
    rintro _ ⟨u, a, rfl⟩ _ ⟨v, b, rfl⟩
    rw [← map_mul, ← map_mul, c u a v b])
  obtain ⟨L, l1, -, sqrtNormIntegralDef⟩ := combinatorics_graph_eq_lem_1490.abelian_heights_le_lem_94 ext h.1.tower_top (T.image fun X => d * X i j) (y := B) (le_trans (Nat.cast_le.2
    (Finset.card_image_le.trans t1)) (by linarith [core_arithmetic_eq_zero_lem_780 B])) fun σ _ => by
      let f := (σ.toRingHom.comp ofRealHom).mapMatrix (m := Fin m)
      refine Finset.mem_image.2 ⟨σ I • f A, t2 _ (Submodule.smul_mem _ _ ?_) ?_, by simp [f]⟩
      · refine Submodule.span_induction (p := fun X _ => f X ∈ _) ?_ (by simp) (fun _ _ _ _ a b => map_add f _ _ ▸ add_mem a b)
          (fun t X _ a => ?_) s
        · rintro _ ⟨u, a, rfl⟩
          exact Submodule.subset_span ⟨u, a, Matrix.ext fun i j => by simp [f, MatrixLinearNs2372.matrixMatrixDef_80]⟩
        · rw [show f (t • X) = σ t • f X from Matrix.ext fun i j => by simp [f]]
          exact Submodule.smul_mem _ _ a
      · rw [smul_pow, ← map_pow, ← map_pow, h3, I_pow_three, map_neg, map_neg, neg_smul_neg]
  exact .convexMeasureDef_16 h l1 sqrtNormIntegralDef (by linarith [core_arithmetic_eq_zero_lem_780 B])
theorem matrix_linear_eq_lem_3320 (h : CoreArithmeticNs3740.IsSubmoduleLogAbsExistsPred) : IsSubmoduleLogAbsExistsPred := fun m => by
  obtain ⟨c, h⟩ := h m
  refine ⟨c + 2 * 3 ^ m ^ 2, fun Q A U B q a s u => (h Q A U B q a s u).imp fun d e => ⟨e.1, e.2.1.trans
    (Nat.pow_le_pow_right (by omega) (by omega)), fun i j => ⟨?_, (e.2.2 i j).2⟩⟩⟩
  have l : Real.log 2 ≤ Real.log (B + 2) := Real.log_le_log two_pos (le_add_of_nonneg_left B.cast_nonneg)
  have sqrtNormIntegralDef := Real.log_two_gt_d9
  have c0 : (0 : ℝ) ≤ c * Real.log (B + 2) := mul_nonneg c.cast_nonneg (by linarith)
  have c1 : (3 : ℝ) ^ m ^ 2 ≤ 2 * 3 ^ m ^ 2 * Real.log (B + 2) := by nlinarith [show (0 : ℝ) < 3 ^ m ^ 2 by positivity]
  have c2 : (0 : ℝ) < 3 ^ m ^ 2 := by positivity
  exact matrix_linear_prop_of_submodule_lem_10 a s (fun v b => (u v b).2.1) (W.MatrixLinearNs852.mono (e.2.2 i j).1 (by push_cast; linarith)) (by push_cast; linarith)

end PureShimura.MatrixLinearNs1846.MatrixLinearNs492
