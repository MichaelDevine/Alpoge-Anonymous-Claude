module
public import Proofs.CoreArithmetic.CoreArithmeticNs2854MonoMem10
public import Proofs.MatrixLinear.CoreArithmeticNs2854MatrixLinearEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticEqPart9
public import Proofs.CoreArithmetic.CoreArithmeticNs2854CoeffSumMem
import Proofs.MatrixLinear.MatrixLinearNs938MatrixLinearEqPart2

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace AnalyticZeroFree.Field.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026

variable {𝔽 : Type} [Field 𝔽] {M : ConvexMeasureNs826.{0} 𝔽} {T : Closed2} (b : CoreArithmeticStruct330 M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]


theorem matrix_le_lem_128 (J : ℕ) : matrixDef_240 J J = 1 := by
  ext r i
  simp [matrixDef_240, Matrix.one_apply, Fin.ext_iff]

theorem matrix_ne_lem_8 {J N : ℕ} (h : J ≤ N) : matrixDef_240 J (N + 1) = matrixDef_240 N (N + 1) * matrixDef_240 J N := by
  ext r i
  simp only [matrixDef_240, Matrix.mul_apply]
  rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin N)]
  · simp
  · intro j _ hj
    have hji : (j : ℕ) ≠ i := fun e => hj (Fin.ext e)
    simp [hji]
  · simp

theorem matrix_eq_lem_1078 (N : ℕ) : matrixDef_240 N (N + 1) = matrixDef_328 (1 : ℤ) 1 N - matrixDef_328 (1 : ℤ) 0 N := by
  ext r i
  simp [matrixDef_240, matrixDef_328]

theorem matrix_eq_lem_312 {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    matrixMatrixDef_262 𝔽 (s * t) = matrixMatrixDef_262 𝔽 s * matrixMatrixDef_262 𝔽 t :=
  Matrix.map_mul (f := Int.castRingHom 𝔽)

theorem core_arithmetic_le_lem_778 (G : MatrixLinearNs130 M) (N : ℕ) :
    (G.S N).map (matrixMatrixDef_262 𝔽 (matrixDef_240 N (N + 1))) ≤ G.S (N + 1) := by
  have h0 : (G.S N).map (matrixMatrixDef_262 𝔽 (matrixDef_328 (1 : ℤ) 0 N)) ≤ G.S (N + 1) := by
    have e := G.tensor_liouville_eventually_lem_86 N 0
    simp only [neg_zero] at e
    rw [← e]
    exact inf_le_left
  have h1 : (G.S N).map (matrixMatrixDef_262 𝔽 (matrixDef_328 (1 : ℤ) 1 N)) ≤ G.S (N + 1) := by
    have e := G.tensor_liouville_eventually_lem_86 N (-1)
    simp only [neg_neg] at e
    rw [← e]
    exact inf_le_left
  have hc : matrixMatrixDef_262 𝔽 (matrixDef_240 N (N + 1)) = matrixMatrixDef_262 𝔽 (matrixDef_328 (1 : ℤ) 1 N) - matrixMatrixDef_262 𝔽 (matrixDef_328 (1 : ℤ) 0 N) := by
    rw [matrix_eq_lem_1078]
    ext r i
    simp [matrixMatrixDef_262]
  rw [hc]
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem] at h0 h1 ⊢
  intro y hy
  obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hy
  rw [matrix_eq_lem_788]
  exact (G.S (N + 1)).1.sub_mem (h1 (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨x, hx, rfl⟩)) (h0 (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨x, hx, rfl⟩))

theorem core_arithmetic_le_lem_5990 (G : MatrixLinearNs130 M) (J : ℕ) :
    ∀ N, J ≤ N → (G.S J).map (matrixMatrixDef_262 𝔽 (matrixDef_240 J N)) ≤ G.S N := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    have h1 : matrixMatrixDef_262 𝔽 (matrixDef_240 J J) = 1 := by
      rw [matrix_le_lem_128]
      ext r i
      simp [matrixMatrixDef_262, Matrix.one_apply]
    rw [h1, CoreArithmeticNs170.Sub.matrix_eq_lem]
  | succ N h_le_hyp_5780 ih =>
    rw [matrix_ne_lem_8 h_le_hyp_5780, matrix_eq_lem_312, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
    exact (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ ih).trans (core_arithmetic_le_lem_778 G N)

theorem core_arithmetic_le_lem_5220 {S S' : M.Sub ι} (h : S ≤ S') : core_arithmetic_prop_lem_2 b n E S ≤ core_arithmetic_prop_lem_2 b n E S' :=
  inf_le_inf_left _ ((Closed2.submodule_abs_le_lem_32 (-E) (b.pure S).1.1 (b.pure S').1.1).2 (b.IsPolynomialRingsExistsPred102.monotone h))

theorem core_arithmetic_le_lem_4878 (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_le_hyp_6690 : n ≤ T.tensorPower (-E) T.o) (G : MatrixLinearNs130 M) (v : ℤ) {P : ℕ} (hP : 0 < P) (J k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    s * (J * G.rk - G.dg) ≤
      (T.rel ((core_arithmetic_prop_lem_2 b n E (G.S (k + J))).map (matrixCoeffDef_14 (prodZmodDef_2 v P J) J (k + J)))
        (T.tensorPower s (n.pow (Fin J)))).toReal := by
  obtain ⟨-, hRI, -, -⟩ := core_arithmetic_eq_zero_lem_732 v P J k
  have hle : core_arithmetic_prop_lem_2 b n E (G.S J) ≤ (core_arithmetic_prop_lem_2 b n E (G.S (k + J))).map (matrixCoeffDef_14 (prodZmodDef_2 v P J) J (k + J)) := by
    calc core_arithmetic_prop_lem_2 b n E (G.S J)
        = ((core_arithmetic_prop_lem_2 b n E (G.S J)).map (matrixDef_240 J (k + J))).map (matrixCoeffDef_14 (prodZmodDef_2 v P J) J (k + J)) := by
          rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, hRI, CoreArithmeticNs170.Sub.matrix_eq_lem]
      _ ≤ (core_arithmetic_prop_lem_2 b n E ((G.S J).map (matrixMatrixDef_262 𝔽 (matrixDef_240 J (k + J))))).map
            (matrixCoeffDef_14 (prodZmodDef_2 v P J) J (k + J)) :=
          CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (matrix_linear_le_of_matrix_lem_56 b hE hn _ _)
      _ ≤ (core_arithmetic_prop_lem_2 b n E (G.S (k + J))).map (matrixCoeffDef_14 (prodZmodDef_2 v P J) J (k + J)) :=
          CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (core_arithmetic_le_lem_5220 b (core_arithmetic_le_lem_5990 G J (k + J) (by omega)))
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ENNReal.ofReal (s * ConvexMeasureNs826.matrixLinearDef_900 (G.S J)) ≤
      T.rel ((core_arithmetic_prop_lem_2 b n E (G.S (k + J))).map (matrixCoeffDef_14 (prodZmodDef_2 v P J) J (k + J))) (T.tensorPower s (n.pow (Fin J))) := by
    rw [← core_arithmetic_eq_lem_24202 b hE hn hon h_le_hyp_6690 (G.S J) hs]
    exact PlacedTensorLiouville.MatrixLinearNs938.convex_measure_le_lem_2076 _ hle _
  have mvpoly_poly_ideal_exists_lem_42 : T.rel ((core_arithmetic_prop_lem_2 b n E (G.S (k + J))).map (matrixCoeffDef_14 (prodZmodDef_2 v P J) J (k + J)))
      (T.tensorPower s (n.pow (Fin J))) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := T.rel (core_arithmetic_prop_lem_2 b n E ((G.S (k + J)).map
      (matrixMatrixDef_262 𝔽 (matrixCoeffDef_14 (prodZmodDef_2 v P J) J (k + J))))) (T.tensorPower s (n.pow (Fin J)))) ?_ ?_
    · rw [core_arithmetic_eq_lem_24202 b hE hn hon h_le_hyp_6690 _ hs]
      exact ENNReal.ofReal_ne_top
    · exact PlacedTensorLiouville.MatrixLinearNs938.convex_measure_le_lem_2076 _ (matrix_linear_le_of_matrix_lem_56 b hE hn _ _) _
  calc s * (J * G.rk - G.dg) ≤ s * ConvexMeasureNs826.matrixLinearDef_900 (G.S J) := mul_le_mul_of_nonneg_left (G.prop_fld_1546 J) hs
    _ ≤ (ENNReal.ofReal (s * ConvexMeasureNs826.matrixLinearDef_900 (G.S J))).toReal := by
        rw [ENNReal.toReal_ofReal']
        exact le_max_left _ _
    _ ≤ _ := ENNReal.toReal_mono mvpoly_poly_ideal_exists_lem_42 polynomial_rings_le_of_mvpoly_poly_lem_152

end AnalyticZeroFree.Field.CoreArithmeticNs2854
