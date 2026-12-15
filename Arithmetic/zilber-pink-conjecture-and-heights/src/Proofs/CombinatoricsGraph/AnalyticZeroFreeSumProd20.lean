module

public import Proofs.CoreArithmetic.AnalyticZeroFreeArtinGaloisEq
public import Proofs.MatrixLinear.AnalyticZeroFreeMatrixLinearIff
public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure4
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3
public import Proofs.MatrixLinear.MatrixLinearOneNsOneSurjMatrixCardPart2

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 MatrixLinearNs370 ConvexMeasureNs2026 MatrixLinearNs1020

open Polynomial in
def sumProdDef_20 {A : MatrixLinearNs110} {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 A k) (s : Fin k → ℕ) : ℚ[X] :=
  ∏ v, (C (E.g v 0 0) * X + C (E.g v 0 1)) ^ s v

theorem sum_eq_lem_1812 {A : MatrixLinearNs110} {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 A k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) :
    CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (ConvexMeasureNs2026.matrixCoeffDef_6 (sumProdDef_20 E s) e (e + ∑ v, s v)) (polyDef_126 E s (n + 1) (e + ∑ v, s v)) =
      polyDef_126 E s n e := by
  classical
  have hinf : ∀ X : Fin k → A.M.Sub (Fin (e + ∑ v, s v)),
      CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (ConvexMeasureNs2026.matrixCoeffDef_6 (sumProdDef_20 E s) e (e + ∑ v, s v)) (⨅ v, X v) =
        ⨅ v, CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (ConvexMeasureNs2026.matrixCoeffDef_6 (sumProdDef_20 E s) e (e + ∑ v, s v)) (X v) := by
    intro X
    ext x
    show arithmeticAction A.M.W _ x ∈ (⨅ v, X v).1 ↔ x ∈ (⨅ v, CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 _ (X v)).1
    rw [MatrixLinearNs254.matrix_linear_iff_lem_2, MatrixLinearNs254.matrix_linear_iff_lem_2]
    rfl
  unfold polyDef_126
  rw [hinf]
  congr 1
  funext v
  have coreArithmeticDef_2740 : ∀ (a : ℤ) (e' : ℕ),
      artinGaloisDef_416 E v a e' = coreArithmeticDef_22 (E.g v) (fun j : ℕ => (E.z v).step ((a : ℝ) - (j : ℝ))) e' := fun _ _ => rfl
  rw [coreArithmeticDef_2740, coreArithmeticDef_2740]
  have hmono : ∀ a : ℤ, Monotone fun j : ℕ => (E.z v).step ((a : ℝ) - (j : ℝ)) := by
    intro a i j hij
    apply (E.z v).anti
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have mvpoly_poly_tot_deg_le_lem_206 : sumProdDef_20 E s =
      matrixMatrixDef_274 (E.g v) 0 ^ s v * ∏ w ∈ Finset.univ.erase v, matrixMatrixDef_274 (E.g w) 0 ^ s w :=
    (Finset.mul_prod_erase _ (fun w => matrixMatrixDef_274 (E.g w) 0 ^ s w) (Finset.mem_univ v)).symm
  have hsum : ∑ w, s w = s v + ∑ w ∈ Finset.univ.erase v, s w :=
    (Finset.add_sum_erase _ s (Finset.mem_univ v)).symm
  have hp : (∏ w ∈ Finset.univ.erase v, matrixMatrixDef_274 (E.g w) 0 ^ s w).natDegree + e ≤
      e + ∑ w ∈ Finset.univ.erase v, s w := by
    have h1 := Polynomial.natDegree_prod_le (Finset.univ.erase v) (fun w => matrixMatrixDef_274 (E.g w) 0 ^ s w)
    have h2 : ∑ w ∈ Finset.univ.erase v, (matrixMatrixDef_274 (E.g w) 0 ^ s w).natDegree ≤
        ∑ w ∈ Finset.univ.erase v, s w :=
      Finset.sum_le_sum fun w _ => MatrixLinearOneNs.matrix_nat_deg_le_lem_4 _ 0 _
    omega
  have hoff : ∀ w ∈ Finset.univ.erase v, E.g v 0 0 * E.g w 0 1 - E.g v 0 1 * E.g w 0 0 ≠ 0 := by
    intro w hw
    exact sub_ne_zero.mpr (E.IsMatrixLePred24 (Ne.symm (Finset.ne_of_mem_erase hw)))
  rw [mvpoly_poly_tot_deg_le_lem_206, ← MatrixLinearNs254.core_arithmetic_eq_of_nat_deg_lem_4 _ hp (e + ∑ w, s w), ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem,
    matrix_linear_eq_of_matrix_det_lem_112 (E.det v) (s v) _ (e + ∑ w ∈ Finset.univ.erase v, s w) (e + ∑ w, s w)
      (by omega),
    sum_prod_mem_of_matrix_det_lem (E.det v) (fun i j hij => hmono _ (Nat.add_le_add_right hij (s v))) E.g s
      (Finset.univ.erase v) hoff e _ rfl]
  congr 1
  funext j
  congr 1
  push_cast
  ring

theorem sum_le_lem_118 {A : MatrixLinearNs110} {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 A k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) :
    ConvexMeasureNs826.matrixLinearDef_900 (polyDef_126 E s (n + 1) (e + ∑ v, s v)) ≤
      ConvexMeasureNs826.matrixLinearDef_900 (polyDef_126 E s n e) + ∑ v, ∑ i ∈ Finset.range (s v),
        ConvexMeasureNs826.matrixLinearDef_900 ((E.z v).step (((n + 1 : ℤ) : ℝ) * s v - i)) := by
  classical
  have H := matrix_sum_prop_of_det_lem (M := A.M) E.g E.det E.IsMatrixLePred24 s e
  dsimp only at H
  obtain ⟨-, matrix_eq_zero_lem_168⟩ := H
  have hq : (∏ v, matrixMatrixDef_274 (E.g v) 0 ^ s v) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (MatrixLinearOneNs.matrix_linear_ne_zero_of_det_lem (E.det v))
  have IsPolyCoeffNatDegLePred6 : (∏ v, matrixMatrixDef_274 (E.g v) 0 ^ s v).natDegree ≤ ∑ v, s v :=
    (Polynomial.natDegree_prod_le _ _).trans
      (Finset.sum_le_sum fun v _ => MatrixLinearOneNs.matrix_nat_deg_le_lem_4 _ 0 _)
  have ht := matrix_linear_prop_of_nat_deg_lem_2 (M := A.M) hq e (∑ v, s v) IsPolyCoeffNatDegLePred6
  have hlg := MatrixLinearNs254.matrix_linear_eq_of_matrix_lem_210 ht matrix_eq_zero_lem_168 (polyDef_126 E s (n + 1) (e + ∑ v, s v))
  have hc : CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixCoeffDef_6 (∏ v, matrixMatrixDef_274 (E.g v) 0 ^ s v) e (e + ∑ v, s v))
      (polyDef_126 E s (n + 1) (e + ∑ v, s v)) = polyDef_126 E s n e := sum_eq_lem_1812 E s n e
  rw [hlg, hc, add_comm]
  gcongr
  set U : Fin k → ℕ → A.M.Sub Unit :=
    fun v j => (E.z v).step ((((n + 1) * (s v : ℤ) : ℤ) : ℝ) - (j : ℝ)) with hU
  have hmono : ∀ v, Monotone (U v) := by
    intro v i j hij
    apply (E.z v).anti
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have hle : CoreArithmeticNs170.Sub.map (fun i j => matrixMatrixDef_86 (E.g i.1) (s i.1) (e + ∑ v, s v) i.2 j)
      (polyDef_126 E s (n + 1) (e + ∑ v, s v)) ≤
      MatrixLinearNs254.IsMatrixLinearIffPred68 (fun v (i : Fin (s v)) => (⟨v, i⟩ : Σ w, Fin (s w)))
        (fun v => complex_analytic_mem_lem (U v) (s v)) := by
    apply MatrixLinearNs254.matrix_linear_le_of_matrix_lem_20
    intro v
    have hsub : (Matrix.submatrix (fun i j => matrixMatrixDef_86 (E.g i.1) (s i.1) (e + ∑ v, s v) i.2 j)
        (fun i : Fin (s v) => (⟨v, i⟩ : Σ w, Fin (s w))) id) = matrixMatrixDef_86 (E.g v) (s v) (e + ∑ v, s v) := by
      ext i j; rfl
    rw [hsub]
    have hF : IsUnit (matrixDef_736 (E.g v) (e + ∑ v, s v)).det := (det_ne_zero_of_matrix_lem_50 (E.det v) _).isUnit
    have h_eq_hyp_5496 : matrixMatrixDef_86 (E.g v) (s v) (e + ∑ v, s v) * matrixDef_736 (E.g v) (e + ∑ v, s v) =
        trunc ℚ (s v) (e + ∑ v, s v) := by
      unfold matrixMatrixDef_86
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hF, Matrix.mul_one]
    calc CoreArithmeticNs170.Sub.map (matrixMatrixDef_86 (E.g v) (s v) (e + ∑ v, s v)) (polyDef_126 E s (n + 1) (e + ∑ v, s v))
        ≤ CoreArithmeticNs170.Sub.map (matrixMatrixDef_86 (E.g v) (s v) (e + ∑ v, s v))
            (artinGaloisDef_416 E v ((n + 1) * s v) (e + ∑ v, s v)) := CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (iInf_le _ v)
      _ = CoreArithmeticNs170.Sub.map (trunc ℚ (s v) (e + ∑ v, s v)) (complex_analytic_mem_lem (U v) (e + ∑ v, s v)) := by
          show CoreArithmeticNs170.Sub.map _ (CoreArithmeticNs170.Sub.map (matrixDef_736 (E.g v) _) (complex_analytic_mem_lem (U v) _)) = _
          rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, h_eq_hyp_5496]
      _ ≤ complex_analytic_mem_lem (U v) (s v) := mono_le_lem_56 (hmono v) _ _
  refine (ConvexMeasureNs826.core_arithmetic_le_lem_1328 hle).trans (le_of_eq ?_)
  rw [MatrixLinearNs254.sum_mem_lem_1420 (f := fun v (i : Fin (s v)) => (⟨v, i⟩ : Σ w, Fin (s w))) Function.bijective_id]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold complex_analytic_mem_lem
  rw [ConvexMeasureNs2026.sum_eq_lem_2432, Fin.sum_univ_eq_sum_range (fun i => ConvexMeasureNs826.matrixLinearDef_900 (U v i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hU]
  congr 2
  push_cast
  ring

theorem sum_le_lem_1468 {A : MatrixLinearNs110} {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 A k) {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit}
    (hW : CoreArithmeticNs3414 E s W) (hk : 1 ≤ k) (n : ℤ) :
    ConvexMeasureNs826.matrixLinearDef_900 (polyDef_126 E s n (2 * ∑ v, s v + 1)) ≤ (2 * ∑ v, s v + 1) * ConvexMeasureNs826.matrixLinearDef_900 (W (n - 3)) := by
  classical
  have core_arithmetic_exists_lem_630 : ∀ (v : Fin k) (m : ℤ) (i : ℕ), i < s v →
      ConvexMeasureNs826.matrixLinearDef_900 ((E.z v).step ((m : ℝ) * s v - i)) ≤ ConvexMeasureNs826.matrixLinearDef_900 (W (m - 2)) := by
    intro v m i hi
    apply ConvexMeasureNs826.core_arithmetic_le_lem_1328
    have h1 : (E.z v).step ((m : ℝ) * s v - i) ≤ (E.z v).step (((m - 1 : ℤ) : ℝ) * s v) := by
      apply (E.z v).anti
      have : (i : ℝ) ≤ s v := by exact_mod_cast hi.le
      push_cast
      nlinarith
    have h2 := hW.ge v (m - 1)
    rw [show m - 1 - 1 = m - 2 by ring] at h2
    exact h1.trans h2
  have hsum : ∀ m : ℤ, n - 1 ≤ m →
      ∑ v, ∑ i ∈ Finset.range (s v), ConvexMeasureNs826.matrixLinearDef_900 ((E.z v).step ((m : ℝ) * s v - i)) ≤
        (∑ v, (s v : ℝ)) * ConvexMeasureNs826.matrixLinearDef_900 (W (n - 3)) := by
    intro m hm
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    calc ∑ i ∈ Finset.range (s v), ConvexMeasureNs826.matrixLinearDef_900 ((E.z v).step ((m : ℝ) * s v - i))
        ≤ ∑ i ∈ Finset.range (s v), ConvexMeasureNs826.matrixLinearDef_900 (W (n - 3)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          refine (core_arithmetic_exists_lem_630 v m i (Finset.mem_range.mp hi)).trans (ConvexMeasureNs826.core_arithmetic_le_lem_1328 (hW.anti (by omega)))
      _ = (s v : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 (W (n - 3)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hbot : ConvexMeasureNs826.matrixLinearDef_900 (polyDef_126 E s (n - 2) 1) ≤ ConvexMeasureNs826.matrixLinearDef_900 (W (n - 3)) := by
    let v0 : Fin k := ⟨0, hk⟩
    have hle : polyDef_126 E s (n - 2) 1 ≤ artinGaloisDef_416 E v0 ((n - 2) * s v0) 1 := iInf_le _ v0
    refine (ConvexMeasureNs826.core_arithmetic_le_lem_1328 hle).trans ?_
    unfold artinGaloisDef_416
    rw [MatrixLinearNs254.core_arithmetic_prop_of_matrix_lem_88 (MatrixLinearNs254.matrix_det_ne_zero_lem_46 (det_ne_zero_of_matrix_lem_50 (E.det v0) 1)), ConvexMeasureNs2026.sum_eq_lem_2432,
      Fin.sum_univ_one]
    apply ConvexMeasureNs826.core_arithmetic_le_lem_1328
    have h2 := hW.ge v0 (n - 2)
    rw [show n - 2 - 1 = n - 3 by ring] at h2
    convert h2 using 2
    push_cast
    simp
  have h1 := sum_le_lem_118 E s (n - 1) (∑ v, s v + 1)
  have h2 := sum_le_lem_118 E s (n - 2) 1
  rw [show n - 1 + 1 = n by ring] at h1
  rw [show n - 2 + 1 = n - 1 by ring, show 1 + ∑ v, s v = ∑ v, s v + 1 by ring] at h2
  rw [show 2 * ∑ v, s v + 1 = ∑ v, s v + 1 + ∑ v, s v by ring]
  have h3 := hsum n (by omega)
  have h4 := hsum (n - 1) le_rfl
  push_cast at h1 h2 h3 h4 ⊢
  nlinarith

end AnalyticZeroFree
