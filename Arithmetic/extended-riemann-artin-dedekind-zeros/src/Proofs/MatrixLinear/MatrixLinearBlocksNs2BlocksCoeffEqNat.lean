module
public import Proofs.ArtinGalois.ArtinGaloisSubstNsSubstSumProdMem
public import Proofs.MatrixLinear.MatrixLinearOneNsCoeffEq6
public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure4
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleBlocksMatrixLinearIff

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048.MatrixLinearBlocksNs2

open PlacedTensorLiouville AnalyticZeroFree AnalyticZeroFree.Field CoreArithmeticNs3666

theorem coeff_eq_of_nat_deg_sum_lem {K : Type} [CommRing K] (Q F : K[X]) {n r : ℕ} (hr : r < n) :
    ∑ j : Fin n, (Q * X ^ (j : ℕ)).coeff r * F.coeff j = (Q * F).coeff r := by
  rw [mul_comm Q F, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => F.coeff a * Q.coeff c)]
  simp only [Fin.sum_univ_eq_sum_range (fun j => (Q * X ^ j).coeff r * F.coeff j) n]
  simp_rw [coeff_mul_X_pow', ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hs : (Finset.range n).filter (fun j => j ≤ r) = Finset.range (r + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem artin_galois_eq_lem_8186 {K : Type} [CommRing K] (Q R : K[X]) (n : ℕ) :
    ConvexMeasureNs2026.matrixCoeffDef_6 Q n n * ConvexMeasureNs2026.matrixCoeffDef_6 R n n = ConvexMeasureNs2026.matrixCoeffDef_6 (Q * R) n n := by
  ext r i
  simp only [Matrix.mul_apply, ConvexMeasureNs2026.matrixCoeffDef_6]
  rw [coeff_eq_of_nat_deg_sum_lem Q (R * X ^ (i : ℕ)) r.2, mul_assoc]

theorem artin_galois_eq_of_coeff_lem_10 {K : Type} [Field K] (Q : K[X]) (hQ : Q.coeff 0 ≠ 0) (n : ℕ) :
    ∃ R : K[X], ConvexMeasureNs2026.matrixCoeffDef_6 Q n n * ConvexMeasureNs2026.matrixCoeffDef_6 R n n = 1 := by
  have hX : IsCoprime (X ^ n : K[X]) Q := by
    apply IsCoprime.pow_left
    rw [Irreducible.coprime_iff_not_dvd irreducible_X, X_dvd_iff]
    exact hQ
  obtain ⟨a, c, hac⟩ := hX
  refine ⟨c, ?_⟩
  rw [artin_galois_eq_lem_8186]
  have matrix_linear_eq_lem_12664 : Q * c = 1 - a * X ^ n := by rw [← hac]; ring
  ext r i
  simp only [ConvexMeasureNs2026.matrixCoeffDef_6, Matrix.one_apply]
  rw [matrix_linear_eq_lem_12664, sub_mul, one_mul, coeff_sub, mul_assoc, ← pow_add, coeff_mul_X_pow', coeff_X_pow]
  have hr : ¬ (n + (i : ℕ) ≤ r) := by omega
  rw [if_neg hr, sub_zero]; simp only [Fin.ext_iff]

section Blocks

variable {L : Type} [Field L] {k m : ℕ}

def core_arithmetic_eq_lem_17920 (f : Fin k → Matrix (Fin m) (Fin m) L) : Matrix (Fin k × Fin m) (Fin k × Fin m) L :=
  Matrix.of fun p p' => if p.1 = p'.1 then f p.1 p.2 p'.2 else 0

theorem sum_mem_lem_1478 (f g : Fin k → Matrix (Fin m) (Fin m) L) : core_arithmetic_eq_lem_17920 f * core_arithmetic_eq_lem_17920 g = core_arithmetic_eq_lem_17920 fun v => f v * g v := by
  ext p p'
  simp only [core_arithmetic_eq_lem_17920, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p.1]
  · by_cases hp : p.1 = p'.1
    · simp [hp, Matrix.mul_apply]
    · simp [hp]
  · intro w _ hw
    simp [Ne.symm hw]
  · simp

theorem matrix_eq_lem_250 : core_arithmetic_eq_lem_17920 (fun _ : Fin k => (1 : Matrix (Fin m) (Fin m) L)) = 1 := by
  ext p p'
  simp only [core_arithmetic_eq_lem_17920, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : p.1 = p'.1 <;> by_cases h2 : p.2 = p'.2 <;> simp [h1, h2]

end Blocks

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {k : ℕ}

theorem artin_galois_eq_lem_6760 (E : h.ArtinGaloisNs1830 k) (b : ℕ) :
    (ArtinGaloisSubstNs.matrixDef_344 E b).map (algebraMap (𝓞 L) L) =
      core_arithmetic_eq_lem_17920 fun v => ConvexMeasureNs2026.matrixCoeffDef_6 ((ArtinGaloisSubstNs.matrix_linear_eq_lem_11738 E b v).map (algebraMap (𝓞 L) L)) (2 * b) (2 * b) := by
  ext p p'
  simp only [ArtinGaloisSubstNs.matrixDef_344, core_arithmetic_eq_lem_17920, Matrix.map_apply, Matrix.of_apply]
  split_ifs
  · simp only [ConvexMeasureNs2026.matrixCoeffDef_6, ← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  · simp

theorem matrix_eq_lem_578 (E : h.ArtinGaloisNs1830 k) (b : ℕ) :
    (toF (ArtinGaloisStruct2 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (artin_galois_le_lem_2990 k b)) L) *
      (toF (polynomialRingsDef_2 E b) : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin k × Fin (2 * b)) L) =
      core_arithmetic_eq_lem_17920 fun v => ConvexMeasureNs2026.matrixCoeffDef_6 ((ArtinGaloisSubstNs.matrix_linear_eq_lem_11738 E b v).map (algebraMap (𝓞 L) L)) (2 * b) (2 * b) := by
  rw [← Matrix.map_mul, ArtinGaloisSubstNs.matrix_eq_lem_2540, artin_galois_eq_lem_6760]

theorem artin_galois_le_lem_1268 (z : Fin k → h.W.M.F) (b : ℕ) (q : Fin k → L[X]) :
    CoreArithmeticNs170.Sub.map (core_arithmetic_eq_lem_17920 fun v => ConvexMeasureNs2026.matrixCoeffDef_6 (q v) (2 * b) (2 * b)) (primeDef_2 h z b) ≤ primeDef_2 h z b := by
  rw [CoreArithmeticNs170.Sub.matrix_iff_lem_18, CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro x hx
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem]
  unfold primeDef_2 at hx ⊢
  rw [ConvexMeasureNs2026.matrix_linear_iff_lem_502] at hx ⊢
  intro p
  rw [matrix_sum_iff_lem_12]
  have e : (fun _ : Unit => ∑ p', (core_arithmetic_eq_lem_17920 fun v => ConvexMeasureNs2026.matrixCoeffDef_6 (q v) (2 * b) (2 * b)) p p' • x p') =
      ∑ p', (core_arithmetic_eq_lem_17920 fun v => ConvexMeasureNs2026.matrixCoeffDef_6 (q v) (2 * b) (2 * b)) p p' • (fun _ : Unit => x p') := by
    funext u; simp [Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun p' _ => ?_
  by_cases hp : p.1 = p'.1 ∧ (p'.2 : ℕ) ≤ p.2
  · refine Submodule.smul_mem _ _ ?_
    have hle : (z p'.1).step ((b : ℝ) - (p'.2 : ℝ)) ≤ (z p.1).step ((b : ℝ) - (p.2 : ℝ)) := by
      rw [hp.1]
      apply (z p'.1).anti
      have : ((p'.2 : ℕ) : ℝ) ≤ (p.2 : ℕ) := by exact_mod_cast hp.2
      linarith
    exact CoreArithmeticNs170.Sub.convex_measure_iff_lem.mp hle (hx p')
  · have h0 : (core_arithmetic_eq_lem_17920 fun v => ConvexMeasureNs2026.matrixCoeffDef_6 (q v) (2 * b) (2 * b)) p p' = 0 := by
      simp only [core_arithmetic_eq_lem_17920, Matrix.of_apply, ConvexMeasureNs2026.matrixCoeffDef_6]
      split_ifs with h1
      · rw [coeff_mul_X_pow', if_neg fun hle => hp ⟨h1, hle⟩]
      · rfl
    rw [h0, zero_smul]; exact Submodule.zero_mem _

theorem matrix_le_lem_78 (E : h.ArtinGaloisNs1830 k) (z : Fin k → h.W.M.F) (b : ℕ) :
    CoreArithmeticNs170.Sub.map ((toF (ArtinGaloisStruct2 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (artin_galois_le_lem_2990 k b)) L) *
      (toF (polynomialRingsDef_2 E b) : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin k × Fin (2 * b)) L)) (primeDef_2 h z b) ≤ primeDef_2 h z b := by
  rw [matrix_eq_lem_578]
  exact artin_galois_le_lem_1268 z b _

theorem matrix_det_ne_zero_lem_2 (E : h.ArtinGaloisNs1830 k) (b : ℕ) :
    ((toF (ArtinGaloisStruct2 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (artin_galois_le_lem_2990 k b)) L) *
      (toF (polynomialRingsDef_2 E b) : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin k × Fin (2 * b)) L)).det ≠ 0 := by
  choose R hR using fun v => artin_galois_eq_of_coeff_lem_10 ((ArtinGaloisSubstNs.matrix_linear_eq_lem_11738 E b v).map (algebraMap (𝓞 L) L))
    (by rw [Polynomial.coeff_map]; exact NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (ArtinGaloisSubstNs.poly_coeff_ne_zero_lem_6 E b v))
    (2 * b)
  have h1 : (toF (ArtinGaloisStruct2 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (artin_galois_le_lem_2990 k b)) L) *
      (toF (polynomialRingsDef_2 E b) : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin k × Fin (2 * b)) L) *
        core_arithmetic_eq_lem_17920 (fun v => ConvexMeasureNs2026.matrixCoeffDef_6 (R v) (2 * b) (2 * b)) = 1 := by
    rw [matrix_eq_lem_578, sum_mem_lem_1478]
    simp only [hR]
    exact matrix_eq_lem_250
  intro h0
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h2
  exact zero_ne_one h2

theorem matrix_linear_eq_of_matrix_det_lem_144 {ι : Type} [Fintype ι] [DecidableEq ι] {t : Matrix ι ι L} (ht : t.det ≠ 0)
    {X : h.W.M.Sub ι} (hX : CoreArithmeticNs170.Sub.map t X ≤ X) : CoreArithmeticNs170.Sub.map t X = X := by
  refine ConvexMeasureNs2026.MatrixLinearNs254.matrix_linear_eq_lem_3872 hX ?_
  rw [ConvexMeasureNs2026.MatrixLinearNs254.core_arithmetic_prop_of_matrix_lem_88 (ConvexMeasureNs2026.MatrixLinearNs254.matrix_det_ne_zero_lem_46 ht)]

theorem coeff_ne_zero_lem_16 (E : h.ArtinGaloisNs1830 k) (h₀ : E.MatrixLinearNs2764 (0, 1)) :
    algebraMap (𝓞 L) L ((primeZmodPrimeDef E).coeff 0) ≠ 0 := by
  have hc : (primeZmodPrimeDef E).coeff 0 = ∏ v, E.submoduleZmodDef_2 v 0 1 := by
    simp [primeZmodPrimeDef, coeffAbsSumDef, ConvexMeasureNs2026.matrixMatrixDef_274, coeff_zero_prod]
  rw [hc, map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  have core_arithmetic_eq_lem_15176 := h₀.2 v
  simp only [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, mul_zero, mul_one, zero_add] at core_arithmetic_eq_lem_15176
  rw [E.cast v] at core_arithmetic_eq_lem_15176
  simpa only [toF, Matrix.map_apply] using core_arithmetic_eq_lem_15176

end ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048.MatrixLinearBlocksNs2
