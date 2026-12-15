module

public import Proofs.CoreArithmetic.CoreArithmeticNs2144Matrix712
public import Proofs.WittSubspace.CoreArithmeticNs1810ConvexMeasure306
public import Proofs.MatrixLinear.PlacedTensorLiouvilleExtPart2
public import Proofs.CombinatoricsGraph.CoreArithmeticNs2144AbelianHeightsEq
public import Proofs.CombinatoricsGraph.MatrixLinearNs370SumMem750Part2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs3950.CoreArithmeticNs2144

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs1810 ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs3950

variable {A : MatrixLinearNs110} {k : ℕ}

private theorem coeff_prop_of_poly_lem_2 (c : ℤ) (f : ℤ[X]) {N : ℕ} (hf : f.natDegree < N) (m : ℕ) :
    (Polynomial.taylor c f).coeff m =
      ∑ n : Fin N, c ^ ((n : ℕ) - m) * ((n : ℕ).choose m : ℤ) * f.coeff n := by
  conv_lhs => rw [f.as_sum_range' N hf]
  simp only [map_sum, Polynomial.taylor_monomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_add_C_pow]
  rw [← Fin.sum_univ_eq_sum_range (fun n => f.coeff n * (c ^ (n - m) * (n.choose m : ℤ))) N]
  exact Finset.sum_congr rfl fun n _ => by ring

private theorem poly_nat_deg_le_lem (node : Fin k → ℤ) : (polyProdDef_16 node).natDegree ≤ k := by
  unfold polyProdDef_16
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun w _ => Polynomial.natDegree_X_sub_C_le (node w)).trans ?_
  simp

private theorem poly_nat_deg_lt_lem (node : Fin k → ℤ) {R : ℕ} (p : Fin (2 * R) × Fin k) :
    ((Polynomial.X : ℤ[X]) ^ (p.2 : ℕ) * polyProdDef_16 node ^ (p.1 : ℕ)).natDegree < 2 * R * k := by
  have h1 := Polynomial.natDegree_mul_le (p := (Polynomial.X : ℤ[X]) ^ (p.2 : ℕ)) (q := polyProdDef_16 node ^ (p.1 : ℕ))
  have h2 : ((Polynomial.X : ℤ[X]) ^ (p.2 : ℕ)).natDegree ≤ p.2 := Polynomial.natDegree_X_pow_le _
  have h3 : (polyProdDef_16 node ^ (p.1 : ℕ)).natDegree ≤ (p.1 : ℕ) * k :=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (poly_nat_deg_le_lem node))
  have h4 : (p.1 : ℕ) * k + k ≤ 2 * R * k := by
    have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt p.1.2)
    rwa [Nat.succ_mul] at this
  have h5 := p.2.2
  omega

private theorem sum_eq_lem_2522 (node : Fin k → ℤ) {R : ℕ} (v : Fin k) (m : Fin (2 * R * k)) (m' : Fin (2 * R))
    (hm : (m : ℕ) = m') (p : Fin (2 * R) × Fin k) :
    ∑ n, sumDef_528 (node v) (2 * R * k) m n * matrixDef_336 node R n p = IsPolynomialRingsExistsPred124 node R (m', v) p := by
  simp only [sumDef_528, matrixDef_336, IsPolynomialRingsExistsPred124, Matrix.of_apply]
  rw [coeff_prop_of_poly_lem_2 (node v) _ (poly_nat_deg_lt_lem node p), hm]

private theorem sum_eq_of_matrix_lem_36 {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (i : μ) (j : ι) :
    (matrixMatrixDef_262 ℚ s * matrixMatrixDef_262 ℚ t) i j = ((∑ n, s i n * t n j : ℤ) : ℚ) := by
  simp [matrixMatrixDef_262, Matrix.mul_apply]

theorem core_arithmetic_eq_lem_9688 (E : WittSubspaceNs624 A k) (node : Fin k → ℤ) (hg : ∀ v, E.submoduleZmodDef_2 v = convexMeasureDef_306 (node v)) {R : ℕ}
    (hR : ∀ v, E.R v = R) :
    pull node R (coreArithmeticDef_778 E.z R) = (E.polynomialRingsDef_1168 (2 * R * k)).tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (matrixDef_336 node R)) := by
  ext x
  rw [pull, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, matrix_linear_iff_lem_268 E node hg hR]
  simp only [coreArithmeticDef_778, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6, ConvexMeasureNs2026.matrix_linear_iff_lem_502, core_arithmetic_eq_lem_6568]
  have key : ∀ (v : Fin k) (m : Fin (2 * R * k)) (m' : Fin (2 * R)), (m : ℕ) = m' →
      arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (sumDef_528 (node v) (2 * R * k)) * matrixMatrixDef_262 ℚ (matrixDef_336 node R)) x m =
        arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (IsPolynomialRingsExistsPred124 node R)) x (m', v) := by
    intro v m m' hm
    rw [matrix_sum_iff_lem_12, matrix_sum_iff_lem_12]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [sum_eq_of_matrix_lem_36, sum_eq_lem_2522 node v m m' hm p]
    simp [matrixMatrixDef_262]
  constructor
  · intro h v m
    by_cases hm : (m : ℕ) < 2 * R
    · rw [key v m ⟨m, hm⟩ rfl]
      exact h v ⟨m, hm⟩
    · have hle : ((R : ℝ) - ((m : ℕ) : ℝ)) ≤ -(E.R v : ℝ) := by
        rw [hR v]
        have : ((2 * R : ℕ) : ℝ) ≤ ((m : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_not_lt hm
        push_cast at this
        linarith
      rw [MatrixLinearNs370.PolynomialRingsNs356.sum_mem_lem_880 (E.int v) hle]
      trivial
  · intro h v m'
    have hk : 0 < k := Fin.pos v
    have hm : (m' : ℕ) < 2 * R * k := by
      have := m'.2
      have : 2 * R ≤ 2 * R * k := Nat.le_mul_of_pos_right _ hk
      omega
    have := h v ⟨m', hm⟩
    rwa [key v ⟨m', hm⟩ m' rfl] at this


end ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs3950.CoreArithmeticNs2144
