module
public import Proofs.CoreArithmetic.CoreArithmeticNs460CoreArithmetic1000
public import Proofs.ConvexMeasure.MatrixLinearNs370CoeffSum16Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleDirectedCoreArithmeticEq

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.CoreArithmeticNs460
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026 PlacedTensorLiouville.MatrixLinearNs370 ArtinDedekindLSeries.MatrixLinearNs760

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem matrix_le_lem_180 (g : GL (Fin 2) K) (a : ConvexMeasureNs1988 M) (e : ℕ) :
    (a.IsMatrixProdNeZeroPred e).map (matrixDef_736 (g : Matrix (Fin 2) (Fin 2) K) e) ≤
      ConvexMeasureNs1988.IsMatrixProdNeZeroPred (fun e => (a e).map (matrixDef_736 (g : Matrix (Fin 2) (Fin 2) K) e)) e := by
  rw [CoreArithmeticDirectedNs.core_arithmetic_eq_lem_14254, ConvexMeasureNs826.matrix_linear_eq_of_matrix_lem_12]
  refine iSup_le fun x => ?_
  obtain ⟨⟨q, m⟩, hq⟩ := x
  simp only [CoreArithmeticDirectedNs.convexMeasureDef_638]
  have h_eq_hyp_8270 : matrixCoeffDef_6 q e (e + m) * matrixDef_736 ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) e =
      matrixDef_736 ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) (e + m) *
        matrixCoeffDef_6 (coreArithmeticDef_1000 m (matrixMatrixDef_274 (g : Matrix (Fin 2) (Fin 2) K) 0) (matrixMatrixDef_274 (g : Matrix (Fin 2) (Fin 2) K) 1) q) e
          (e + m) := by
    have IsPolyCoeffNatDegLePred6 := nat_deg_le_lem_218 (D := m) (matrix_nat_deg_le_lem_10 (g : Matrix (Fin 2) (Fin 2) K) 0)
      (matrix_nat_deg_le_lem_10 (g : Matrix (Fin 2) (Fin 2) K) 1) q
    rw [core_arithmetic_eq_of_matrix_nat_deg_lem_2 _ (by omega), show e + m - e = m by omega]
    have := matrix_eq_of_nat_deg_lem_4 g⁻¹ (D := m) (u := q) hq.nat_deg_abs_le_lem_2
    rw [inv_inv] at this
    rw [this]
  rw [CoreArithmeticDirectedNs.matrix_eq_lem_2570, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, h_eq_hyp_8270, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem,
    ← CoreArithmeticDirectedNs.matrix_eq_lem_2570]
  exact CoreArithmeticDirectedNs.core_arithmetic_le_lem_5246 (a := fun e => (a e).map (matrixDef_736 (g : Matrix (Fin 2) (Fin 2) K) e))
    (matrix_prop_lem_40 g hq) rfl

theorem matrix_eq_lem_672 (g : GL (Fin 2) K) (a : ConvexMeasureNs1988 M) (e : ℕ) :
    (a.IsMatrixProdNeZeroPred e).map (matrixDef_736 (g : Matrix (Fin 2) (Fin 2) K) e) =
      ConvexMeasureNs1988.IsMatrixProdNeZeroPred (fun e => (a e).map (matrixDef_736 (g : Matrix (Fin 2) (Fin 2) K) e)) e := by
  refine le_antisymm (matrix_le_lem_180 g a e) ?_
  have h1 := matrix_le_lem_180 g⁻¹ (fun e => (a e).map (matrixDef_736 (g : Matrix (Fin 2) (Fin 2) K) e)) e
  have h2 : (fun e => ((a e).map (matrixDef_736 (g : Matrix (Fin 2) (Fin 2) K) e)).map
      (matrixDef_736 ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) e)) = a := by
    funext e
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← polynomial_rings_eq_of_matrix_lem_104, ← Units.val_mul, mul_inv_cancel, Units.val_one, matrix_det_coeff_ne_zero_lem,
      CoreArithmeticNs170.Sub.matrix_eq_lem]
  simp only [h2] at h1
  calc ConvexMeasureNs1988.IsMatrixProdNeZeroPred (fun e => (a e).map (matrixDef_736 (g : Matrix (Fin 2) (Fin 2) K) e)) e
      = ((ConvexMeasureNs1988.IsMatrixProdNeZeroPred (fun e => (a e).map (matrixDef_736 (g : Matrix (Fin 2) (Fin 2) K) e)) e).map
          (matrixDef_736 ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) e)).map
          (matrixDef_736 (g : Matrix (Fin 2) (Fin 2) K) e) := by
        rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← polynomial_rings_eq_of_matrix_lem_104, ← Units.val_mul, inv_mul_cancel, Units.val_one, matrix_det_coeff_ne_zero_lem,
          CoreArithmeticNs170.Sub.matrix_eq_lem]
    _ ≤ (a.IsMatrixProdNeZeroPred e).map (matrixDef_736 (g : Matrix (Fin 2) (Fin 2) K) e) := CoreArithmeticNs170.Sub.matrix_le_lem_6 _ h1

theorem matrix_linear_prop_of_matrix_nat_deg_lem (α β : GL (Fin 2) K) {F G F' G' : K[X]} {δ : ℕ} (hF : F.natDegree ≤ δ)
    (hG : G.natDegree ≤ δ)
    (hF' : F' = C ((α⁻¹ : GL (Fin 2) K) 1 0) * coreArithmeticDef_1000 δ (matrixMatrixDef_274 (β : Matrix (Fin 2) (Fin 2) K) 0)
        (matrixMatrixDef_274 (β : Matrix (Fin 2) (Fin 2) K) 1) G +
      C ((α⁻¹ : GL (Fin 2) K) 1 1) * coreArithmeticDef_1000 δ (matrixMatrixDef_274 (β : Matrix (Fin 2) (Fin 2) K) 0)
        (matrixMatrixDef_274 (β : Matrix (Fin 2) (Fin 2) K) 1) F)
    (hG' : G' = C ((α⁻¹ : GL (Fin 2) K) 0 0) * coreArithmeticDef_1000 δ (matrixMatrixDef_274 (β : Matrix (Fin 2) (Fin 2) K) 0)
        (matrixMatrixDef_274 (β : Matrix (Fin 2) (Fin 2) K) 1) G +
      C ((α⁻¹ : GL (Fin 2) K) 0 1) * coreArithmeticDef_1000 δ (matrixMatrixDef_274 (β : Matrix (Fin 2) (Fin 2) K) 0)
        (matrixMatrixDef_274 (β : Matrix (Fin 2) (Fin 2) K) 1) F)
    (a : ConvexMeasureNs1988 M) (e : ℕ) :
    (IsNatDegLePred26 F G δ a e).map (matrixDef_736 (β : Matrix (Fin 2) (Fin 2) K) e) =
      IsNatDegLePred26 F' G' δ (fun n => (a n).map (matrixDef_736 (α : Matrix (Fin 2) (Fin 2) K) n)) e := by
  subst hF' hG'
  simp only [IsNatDegLePred26, ConvexMeasureNs826.matrix_linear_eq_of_matrix_lem_12, CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => ?_
    have hd := nat_deg_le_lem_218 (D := e - (δ * (n - 1) + 1))
      (matrix_nat_deg_le_lem_10 (β : Matrix (Fin 2) (Fin 2) K) 0) (matrix_nat_deg_le_lem_10 (β : Matrix (Fin 2) (Fin 2) K) 1) u
    refine le_iSup_of_le n (le_iSup_of_le (coreArithmeticDef_1000 (e - (δ * (n - 1) + 1)) (matrixMatrixDef_274 (β : Matrix (Fin 2) (Fin 2) K) 0)
      (matrixMatrixDef_274 (β : Matrix (Fin 2) (Fin 2) K) 1) u) (le_iSup_of_le (by omega) (le_of_eq ?_)))
    rw [matrix_eq_of_nat_deg_lem α β hF hG hu]
  · refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => ?_
    have hd := nat_deg_le_lem_218 (D := e - (δ * (n - 1) + 1))
      (matrix_nat_deg_le_lem_10 ((β⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0)
      (matrix_nat_deg_le_lem_10 ((β⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1) u
    have hu2 : (coreArithmeticDef_1000 (e - (δ * (n - 1) + 1)) (matrixMatrixDef_274 ((β⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0)
        (matrixMatrixDef_274 ((β⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1) u).natDegree + (δ * (n - 1) + 1) ≤ e := by
      omega
    refine le_iSup_of_le n (le_iSup_of_le _ (le_iSup_of_le hu2 (le_of_eq ?_)))
    rw [matrix_eq_of_nat_deg_lem α β hF hG hu2, matrix_eq_of_nat_deg_lem_4 β (by omega)]


theorem matrix_linear_eq_lem_9834 [DecidableEq K] (t : OnePoint K) :
    ∃ g : GL (Fin 2) K, g • ((0 : K) : OnePoint K) = t := by
  cases t with
  | infty =>
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp [Matrix.det_fin_two]), ?_⟩
    rw [OnePoint.smul_some_eq_ite]
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]
  | coe v =>
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, v; 0, 1] (by simp [Matrix.det_fin_two]), ?_⟩
    rw [OnePoint.smul_some_eq_ite]
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem matrix_linear_eq_lem_5916 {ι : Type} (a : ι → ℕ) (b l : ι → OnePoint K) (f g : K[X]) :
    sumDef_72 a ∅ b l f g = -(2 * (natDegDef_16 f g : ℤ)) := by
  simp [sumDef_72]

theorem matrix_linear_eq_lem_9436 (a : Unit → ℕ) (b l : Unit → OnePoint K) (f g : K[X]) :
    sumDef_72 a Finset.univ b l f g = convex_measure_eq_lem_1400 (a ()) (b ()) (l ()) f g - 2 * (natDegDef_16 f g : ℤ) := by
  simp [sumDef_72]

theorem matrix_linear_ne_zero_of_coprime_lem_4 {f g : K[X]} (h : IsCoprime f g) (hδ : 1 ≤ natDegDef_16 f g) (l : OnePoint K) :
    convexMeasureDef_430 l f g ≠ 0 := by
  have key : ¬ (f.natDegree = 0 ∧ g.natDegree = 0) := by
    rintro ⟨h1, h2⟩
    simp [natDegDef_16, h1, h2] at hδ
  intro h0
  cases l with
  | infty =>
    have hf : f = 0 := h0
    subst hf
    exact key ⟨natDegree_zero, natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 h)⟩
  | coe v =>
    have hg : g = C v * f := sub_eq_zero.1 h0
    subst hg
    have h1 := natDegree_eq_zero_of_isUnit (isCoprime_self.1 h.of_mul_right_right)
    exact key ⟨h1, Nat.le_zero.1 ((natDegree_C_mul_le v f).trans h1.le)⟩

theorem matrix_linear_eq_lem_7026 {f g f' g' : K[X]} {b l b' l' : OnePoint K} (h : convexMeasureDef_430 l f g ≠ 0)
    (h' : convexMeasureDef_430 l' f' g' ≠ 0)
    (hc : convex_measure_eq_lem_1400 (valPrimeSpectrumDef_6 b (natDegDef_16 f g) (convexMeasureDef_430 l f g) + valPrimeSpectrumDef_6 b' (natDegDef_16 f' g') (convexMeasureDef_430 l' f' g')) b l f g =
      convex_measure_eq_lem_1400 (valPrimeSpectrumDef_6 b (natDegDef_16 f g) (convexMeasureDef_430 l f g) + valPrimeSpectrumDef_6 b' (natDegDef_16 f' g') (convexMeasureDef_430 l' f' g')) b' l' f' g') :
    valPrimeSpectrumDef_6 b (natDegDef_16 f g) (convexMeasureDef_430 l f g) = valPrimeSpectrumDef_6 b' (natDegDef_16 f' g') (convexMeasureDef_430 l' f' g') := by
  simp only [convex_measure_eq_lem_1400, h, h', ite_false] at hc
  rw [min_eq_right (by push_cast; omega), min_eq_right (by push_cast; omega)] at hc
  omega

end ArtinDedekindLSeries.CoreArithmeticNs460
