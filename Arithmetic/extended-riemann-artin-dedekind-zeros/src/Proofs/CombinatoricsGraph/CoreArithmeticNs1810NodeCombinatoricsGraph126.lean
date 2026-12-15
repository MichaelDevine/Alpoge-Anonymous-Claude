module

public import Proofs.CoreArithmetic.CoreArithmeticNs1810CoreArithmetic12

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666

namespace CombinatoricsGraphNodeNs

def combinatoricsGraphDef_126 (t : ℚ) (i : ℕ) : PowerSeries ℚ :=
  PowerSeries.C (t⁻¹ ^ i) * PowerSeries.rescale (-t⁻¹) (PowerSeries.mk 1 ^ i)

theorem combinatorics_graph_eq_lem_2202 {t : ℚ} (ht : t ≠ 0) (i : ℕ) :
    (PowerSeries.C t + PowerSeries.X) ^ i * combinatoricsGraphDef_126 t i = 1 := by
  have h1 : PowerSeries.C t + PowerSeries.X =
      PowerSeries.C t * PowerSeries.rescale (-t⁻¹) (1 - PowerSeries.X) := by
    rw [map_sub, map_one, PowerSeries.rescale_X, mul_sub, mul_one, ← mul_assoc, ← map_mul,
      mul_neg, mul_inv_cancel₀ ht, map_neg, map_one]
    ring
  rw [h1, combinatoricsGraphDef_126, _root_.mul_pow, ← map_pow, ← map_pow]
  calc _ = PowerSeries.C (t ^ i * t⁻¹ ^ i) *
        PowerSeries.rescale (-t⁻¹) ((1 - PowerSeries.X) ^ i * PowerSeries.mk 1 ^ i) := by
        rw [map_mul, map_mul]; ring
    _ = 1 := by
        rw [← _root_.mul_pow, ← _root_.mul_pow, mul_inv_cancel₀ ht, mul_comm (1 - PowerSeries.X),
          PowerSeries.mk_one_mul_one_sub_eq_one]
        simp

theorem coeff_eq_lem_160 (t : ℚ) {i : ℕ} (hi : 1 ≤ i) (o : ℕ) :
    PowerSeries.coeff o (combinatoricsGraphDef_126 t i) =
      (-1) ^ o * ((i + o - 1).choose o : ℚ) * t ^ (-((i + o : ℕ) : ℤ)) := by
  obtain ⟨d, rfl⟩ : ∃ d, i = d + 1 := ⟨i - 1, by omega⟩
  rw [combinatoricsGraphDef_126, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk,
    show d + 1 + o - 1 = d + o by omega, Nat.choose_symm_add, _root_.zpow_neg, _root_.zpow_natCast, ← _root_.inv_pow,
    pow_add, _root_.neg_pow]
  ring

def mvpolyPolyCoeffDef_48 {e : ℕ} (f : Fin e → ℚ) : ℚ[X] := ∑ i : Fin e, C (f i) * Polynomial.X ^ (i : ℕ)

theorem coeff_deg_nat_deg_eq_zero_lem_2 {e : ℕ} (he : 1 ≤ e) (f : Fin e → ℚ) : (mvpolyPolyCoeffDef_48 f).natDegree < e := by
  by_cases h : mvpolyPolyCoeffDef_48 f = 0
  · rw [h, natDegree_zero]; omega
  · exact (natDegree_lt_iff_degree_lt h).2 (degree_sum_fin_lt f)

theorem coeff_eq_lem_994 (q : ℚ[X]) {e e' : ℕ} (f : Fin e → ℚ) (r : Fin e') :
    (matrixCoeffDef_6 q e e').mulVec f r = (q * mvpolyPolyCoeffDef_48 f).coeff r := by
  simp only [Matrix.mulVec, dotProduct, matrixCoeffDef_6, mvpolyPolyCoeffDef_48, Finset.mul_sum, finset_sum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, coeff_C_mul, mul_comm]

theorem combinatorics_graph_eq_lem_4852 {x y : ℚ} (hy : y ≠ 0) {e : ℕ} (f : Fin e → ℚ) :
    (matrixDef_770 (x, y) e).mulVec f () = y ^ (e - 1) * (mvpolyPolyCoeffDef_48 f).eval (x / y) := by
  simp only [Matrix.mulVec, dotProduct, matrixDef_770, mvpolyPolyCoeffDef_48, eval_finset_sum, eval_mul, eval_C,
    eval_pow, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : y ^ (e - 1) = y ^ (e - 1 - i) * y ^ (i : ℕ) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hi, div_pow]
  field_simp

section Node

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

def polyProdDef_2 (v : Fin k) : ℚ[X] := ∏ w ∈ Finset.univ.erase v, (Polynomial.X - C (F.node w : ℚ))

def polyProdDef : ℚ[X] := ∏ w, (Polynomial.X - C (F.node w : ℚ))

theorem poly_eq_lem_16 (v : Fin k) : polyProdDef F = (Polynomial.X - C (F.node v : ℚ)) * polyProdDef_2 F v :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ v)).symm

def sum_eq_lem_32 (a : ℕ) (IsNormLePred22 : Fin (2 * F.MatrixLinearNs1918) × Fin k → ℚ) : ℚ[X] :=
  ∑ artinGaloisDef_1574 : Fin (2 * F.MatrixLinearNs1918) × Fin k, C ((a : ℚ) ^ (-((2 * F.MatrixLinearNs1918 - artinGaloisDef_1574.1 : ℕ) : ℤ)) * IsNormLePred22 artinGaloisDef_1574) *
    ((Polynomial.X - C (F.node artinGaloisDef_1574.2 : ℚ)) ^ (artinGaloisDef_1574.1 : ℕ) * polyProdDef_2 F artinGaloisDef_1574.2 ^ (2 * F.MatrixLinearNs1918))

theorem coeff_eq_lem_816 (a : ℕ) (IsNormLePred22 : Fin (2 * F.MatrixLinearNs1918) × Fin k → ℚ) (r : Fin (k * (2 * F.MatrixLinearNs1918))) :
    (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a).mulVec IsNormLePred22 r = (sum_eq_lem_32 F a IsNormLePred22).coeff r := by
  have mvpoly_poly_coeff_eq_lem_106 : ∀ artinGaloisDef_1574 : Fin (2 * F.MatrixLinearNs1918) × Fin k,
      (((Polynomial.X - C (F.node artinGaloisDef_1574.2)) ^ (artinGaloisDef_1574.1 : ℕ) * F.polyProdDef_6 artinGaloisDef_1574.2 ^ (2 * F.MatrixLinearNs1918) : ℤ[X]).map (Int.castRingHom ℚ)) =
        (Polynomial.X - C (F.node artinGaloisDef_1574.2 : ℚ)) ^ (artinGaloisDef_1574.1 : ℕ) * polyProdDef_2 F artinGaloisDef_1574.2 ^ (2 * F.MatrixLinearNs1918) := by
    intro artinGaloisDef_1574
    simp [WittSubspaceNs1028.polyProdDef_6, polyProdDef_2, Polynomial.map_prod]
  rw [← Matrix.mulVec_mulVec]
  have hd : (F.PolynomialRingsNs64 a).mulVec IsNormLePred22 = fun artinGaloisDef_1574 => (a : ℚ) ^ (-((2 * F.MatrixLinearNs1918 - artinGaloisDef_1574.1 : ℕ) : ℤ)) * IsNormLePred22 artinGaloisDef_1574 := by
    funext artinGaloisDef_1574
    simp [WittSubspaceNs1028.PolynomialRingsNs64, Matrix.mulVec_diagonal]
  rw [hd]
  simp only [Matrix.mulVec, dotProduct, sum_eq_lem_32, finset_sum_coeff, coeff_C_mul]
  refine Finset.sum_congr rfl fun artinGaloisDef_1574 _ => ?_
  rw [← mvpoly_poly_coeff_eq_lem_106 artinGaloisDef_1574, coeff_map]
  simp only [matrixMatrixDef_262, Matrix.map_apply, WittSubspaceNs1028.MatrixLinearNs16, Matrix.of_apply, eq_intCast]
  ring

theorem nat_deg_lt_lem_18 (a : ℕ) (IsNormLePred22 : Fin (2 * F.MatrixLinearNs1918) × Fin k → ℚ) :
    (sum_eq_lem_32 F a IsNormLePred22).natDegree < k * (2 * F.MatrixLinearNs1918) := by
  have hpi : ∀ v, (polyProdDef_2 F v).natDegree ≤ k - 1 := by
    intro v
    refine (natDegree_prod_le _ _).trans ?_
    rw [Finset.sum_congr rfl fun w _ => natDegree_X_sub_C (F.node w : ℚ), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  have hR := F.prop_fld_2390
  have hk := F.two_le
  have hle : (sum_eq_lem_32 F a IsNormLePred22).natDegree ≤ (2 * F.MatrixLinearNs1918 - 1) + 2 * F.MatrixLinearNs1918 * (k - 1) := by
    refine natDegree_sum_le_of_forall_le _ _ fun artinGaloisDef_1574 _ => ?_
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (add_le_add ?_ ?_))
    · refine natDegree_pow_le.trans ?_
      rw [natDegree_X_sub_C, mul_one]
      omega
    · exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hpi artinGaloisDef_1574.2))
  have h2 : k * (2 * F.MatrixLinearNs1918) = 2 * F.MatrixLinearNs1918 * (k - 1) + 2 * F.MatrixLinearNs1918 := by
    obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  rw [h2]
  generalize 2 * F.MatrixLinearNs1918 * (k - 1) = M at hle ⊢
  omega

def polyDef_14 (a : ℕ) (w : Fin k) : ℚ := F.node w + (a : ℚ)⁻¹

theorem poly_eq_lem_116 {a : ℕ} (ha : (a : ℚ) ≠ 0) (c : Fin k) (m : ℕ) :
    F.PolynomialRingsChainNs4 a c m = C (a : ℚ) * (Polynomial.X - C (polyDef_14 F a (F.coreArithmeticDef_12 c m))) := by
  rw [WittSubspaceNs1028.PolynomialRingsChainNs4, polyDef_14, mul_sub, ← C_mul, mul_add, mul_inv_cancel₀ ha]

theorem combinatorics_graph_eq_lem_2670 {a : ℕ} (ha : (a : ℚ) ≠ 0) (c : Fin k) (m : ℕ) (w : Fin k) :
    (F.PolynomialRingsChainNs4 a c m).eval (polyDef_14 F a w) = a * ((F.node w : ℚ) - F.node (F.coreArithmeticDef_12 c m)) := by
  rw [WittSubspaceNs1028.PolynomialRingsChainNs4, polyDef_14]
  simp only [eval_sub, eval_mul, eval_C, eval_X]
  rw [mul_add, mul_inv_cancel₀ ha]
  ring

theorem nat_deg_prod_mem_lem {a : ℕ} (ha : (a : ℚ) ≠ 0) (c : Fin k) (n : ℕ) :
    (∏ m ∈ Finset.range n, F.PolynomialRingsChainNs4 a c m).natDegree = n := by
  rw [natDegree_prod _ _ (fun m _ => ?_)]
  · have h1 : ∀ m ∈ Finset.range n, (F.PolynomialRingsChainNs4 a c m).natDegree = 1 := fun m _ => by
      rw [poly_eq_lem_116 F ha, natDegree_C_mul ha, natDegree_X_sub_C]
    rw [Finset.sum_congr rfl h1]
    simp
  · rw [poly_eq_lem_116 F ha]
    exact mul_ne_zero (C_ne_zero.2 ha) (X_sub_C_ne_zero _)

theorem prod_ne_zero_lem_16 {a : ℕ} (ha : (a : ℚ) ≠ 0) (c : Fin k) (n : ℕ) :
    (∏ m ∈ Finset.range n, F.PolynomialRingsChainNs4 a c m) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun m _ => by
    rw [poly_eq_lem_116 F ha]
    exact mul_ne_zero (C_ne_zero.2 ha) (X_sub_C_ne_zero _)

theorem combinatorics_graph_eq_lem_4002 {a : ℕ} (ha : (a : ℚ) ≠ 0) (w v : Fin k) :
    polyDef_14 F a w - F.node v = (F.u a w v : ℚ) / a := by
  simp only [polyDef_14, WittSubspaceNs1028.u]
  push_cast
  field_simp
  ring

theorem prod_eq_lem_412 {a : ℕ} (ha : (a : ℚ) ≠ 0) (w : Fin k) :
    (polyProdDef F).eval (polyDef_14 F a w) = ∏ v, (F.u a w v : ℚ) / a := by
  rw [polyProdDef, eval_prod]
  exact Finset.prod_congr rfl fun v _ => by rw [eval_sub, eval_X, eval_C, combinatorics_graph_eq_lem_4002 F ha]

theorem combinatorics_graph_ne_zero_lem_490 {a : ℕ} (ha : (a : ℚ) ≠ 0) {w : Fin k} (hu : ∀ v, F.u a w v ≠ 0) :
    (polyProdDef F).eval (polyDef_14 F a w) ≠ 0 := by
  rw [prod_eq_lem_412 F ha]
  exact Finset.prod_ne_zero_iff.2 fun v _ => div_ne_zero (Int.cast_ne_zero.2 (hu v)) ha

def shift (s : ℚ) : ℚ[X] →+* PowerSeries ℚ :=
  Polynomial.coeToPowerSeries.ringHom.comp (taylorAlgHom s).toRingHom

theorem coeff_eq_lem_938 (s : ℚ) (p : ℚ[X]) : shift s p = ((taylor s p : ℚ[X]) : PowerSeries ℚ) := rfl

theorem mvpoly_poly_eq_lem_2276 (s r : ℚ) : shift s (C r) = PowerSeries.C r := by
  rw [coeff_eq_lem_938, taylor_C, Polynomial.coe_C]

theorem poly_eq_lem_186 (s r : ℚ) :
    shift s (Polynomial.X - C r) = PowerSeries.C (s - r) + PowerSeries.X := by
  rw [map_sub, mvpoly_poly_eq_lem_2276, coeff_eq_lem_938, taylor_X, Polynomial.coe_add, Polynomial.coe_X,
    Polynomial.coe_C, map_sub]
  ring

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1346 (s : ℚ) (p : ℚ[X]) :
    PowerSeries.constantCoeff (shift s p) = p.eval s := by
  rw [coeff_eq_lem_938, Polynomial.constantCoeff_coe, taylor_coeff_zero]

def finPlaceMatrixSumDef (a : ℕ) (w : Fin k) (o : ℕ) (IsNormLePred22 : Fin (2 * F.MatrixLinearNs1918) × Fin k → ℚ) : ℚ :=
  ∑ artinGaloisDef_1574 : Fin (2 * F.MatrixLinearNs1918) × Fin k, (-1 : ℚ) ^ o * ((2 * F.MatrixLinearNs1918 - artinGaloisDef_1574.1 + o - 1).choose o : ℚ) *
    (F.u a w artinGaloisDef_1574.2 : ℚ) ^ (-((2 * F.MatrixLinearNs1918 - artinGaloisDef_1574.1 + o : ℕ) : ℤ)) * IsNormLePred22 artinGaloisDef_1574

theorem combinatorics_graph_eq_lem_2424 (a : ℕ) (c : Fin k) (IsNormLePred22 : Fin (2 * F.MatrixLinearNs1918) × Fin k → ℚ)
    (n : Fin (k * (2 * F.MatrixLinearNs1918))) : (F.core_arithmetic_prop_of_matrix_log_lem a c).mulVec IsNormLePred22 n = finPlaceMatrixSumDef F a (F.coreArithmeticDef_12 c n) (n / k) IsNormLePred22 := by
  simp only [Matrix.mulVec, dotProduct, WittSubspaceNs1028.core_arithmetic_prop_of_matrix_log_lem, Matrix.of_apply, finPlaceMatrixSumDef]

def core_arithmetic_eq_lem_24118 (a : ℕ) (w : Fin k) (IsNormLePred22 : Fin (2 * F.MatrixLinearNs1918) × Fin k → ℚ) : PowerSeries ℚ :=
  ∑ artinGaloisDef_1574 : Fin (2 * F.MatrixLinearNs1918) × Fin k, PowerSeries.C ((a : ℚ) ^ (-((2 * F.MatrixLinearNs1918 - artinGaloisDef_1574.1 : ℕ) : ℤ)) * IsNormLePred22 artinGaloisDef_1574) *
    combinatoricsGraphDef_126 ((F.u a w artinGaloisDef_1574.2 : ℚ) / a) (2 * F.MatrixLinearNs1918 - artinGaloisDef_1574.1)

theorem coeff_eq_lem_408 {a : ℕ} (ha : (a : ℚ) ≠ 0) (w : Fin k) (IsNormLePred22 : Fin (2 * F.MatrixLinearNs1918) × Fin k → ℚ)
    (o : ℕ) : PowerSeries.coeff o (core_arithmetic_eq_lem_24118 F a w IsNormLePred22) = (a : ℚ) ^ o * finPlaceMatrixSumDef F a w o IsNormLePred22 := by
  rw [core_arithmetic_eq_lem_24118, map_sum, finPlaceMatrixSumDef, Finset.mul_sum]
  refine Finset.sum_congr rfl fun artinGaloisDef_1574 _ => ?_
  have hi : 1 ≤ 2 * F.MatrixLinearNs1918 - artinGaloisDef_1574.1 := by omega
  have deriv_coeff_nat_deg_le_lem_6 : (a : ℚ) ^ (-((2 * F.MatrixLinearNs1918 - artinGaloisDef_1574.1 : ℕ) : ℤ)) * (a : ℚ) ^ (((2 * F.MatrixLinearNs1918 - artinGaloisDef_1574.1 + o : ℕ) : ℤ)) =
      (a : ℚ) ^ o := by
    rw [← _root_.zpow_add₀ ha, ← _root_.zpow_natCast]
    congr 1
    push_cast
    ring
  rw [PowerSeries.coeff_C_mul, coeff_eq_lem_160 _ hi, div_eq_mul_inv, _root_.mul_zpow, _root_.inv_zpow', neg_neg, ← deriv_coeff_nat_deg_le_lem_6]
  ring

theorem combinatorics_graph_eq_lem_6280 (c T P I : PowerSeries ℚ) {j i R : ℕ} (hR : R = j + i) (h : T ^ i * I = 1) :
    c * (T ^ j * P ^ R) = (T * P) ^ R * (c * I) := by
  subst hR
  linear_combination (-(c * (T ^ j * P ^ (j + i)))) * h

theorem matrix_linear_eq_of_supp_lem_32 {a : ℕ} (ha : (a : ℚ) ≠ 0) {w : Fin k} (hu : ∀ v, F.u a w v ≠ 0)
    (IsNormLePred22 : Fin (2 * F.MatrixLinearNs1918) × Fin k → ℚ) :
    shift (polyDef_14 F a w) (sum_eq_lem_32 F a IsNormLePred22) = shift (polyDef_14 F a w) (polyProdDef F ^ (2 * F.MatrixLinearNs1918)) * core_arithmetic_eq_lem_24118 F a w IsNormLePred22 := by
  rw [sum_eq_lem_32, map_sum, core_arithmetic_eq_lem_24118, Finset.mul_sum]
  refine Finset.sum_congr rfl fun artinGaloisDef_1574 _ => ?_
  have ht : (F.u a w artinGaloisDef_1574.2 : ℚ) / a ≠ 0 := div_ne_zero (Int.cast_ne_zero.2 (hu artinGaloisDef_1574.2)) ha
  have key := combinatorics_graph_eq_lem_2202 ht (2 * F.MatrixLinearNs1918 - artinGaloisDef_1574.1)
  rw [poly_eq_lem_16 F artinGaloisDef_1574.2]
  simp only [map_mul, map_pow, poly_eq_lem_186, mvpoly_poly_eq_lem_2276, combinatorics_graph_eq_lem_4002 F ha]
  exact combinatorics_graph_eq_lem_6280 _ _ _ _ (by omega) key

end Node

end CombinatoricsGraphNodeNs

end ArtinDedekindLSeries.CoreArithmeticNs1810
