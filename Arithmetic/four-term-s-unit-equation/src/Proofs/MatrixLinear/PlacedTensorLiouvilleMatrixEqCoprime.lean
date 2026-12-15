module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleWittSubspaceLe
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrix76
import Proofs.CoreArithmetic.CoreArithmeticUnitPart16
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666
namespace WittSubspaceNs838
open MatrixLinearNs110 ConvexMeasureNs2026 CoreArithmeticNs170.Sub

theorem matrix_eq_of_coprime_lem {α β : ℤ} (h : IsCoprime α β) (e : ℕ) :
    ∃ s : Matrix (Fin e) (Fin (e + 1)) ℤ, s * matrixDef_328 α β e = 1 := by
  have low : ((matrixDef_328 α β e).submatrix Fin.castSucc id).det = β ^ e := by
    rw [Matrix.det_of_isLowerTriangular _ fun i j hij => ?_]
    · simp [matrixDef_328]
    · have : (i : ℕ) < j := hij
      simp [matrixDef_328, this.ne, show (i : ℕ) ≠ j + 1 by omega]
  have high : ((matrixDef_328 α β e).submatrix Fin.succ id).det = α ^ e := by
    rw [Matrix.det_of_isUpperTriangular fun i j hij => ?_]
    · simp [matrixDef_328]
    · have : (j : ℕ) < i := hij
      simp [matrixDef_328, this.ne', show (i : ℕ) + 1 ≠ j by omega]
  obtain ⟨a, b, hab⟩ := h.pow (m := e) (n := e)
  have polynomial_rings_eq_lem_4394 : ∀ f : Fin e → Fin (e + 1), ∃ s : Matrix (Fin e) (Fin (e + 1)) ℤ,
      s * matrixDef_328 α β e = ((matrixDef_328 α β e).submatrix f id).det • (1 : Matrix (Fin e) (Fin e) ℤ) := fun f =>
    ⟨_, (Matrix.mul_assoc (Matrix.adjugate _) (matrixDef_76 ℤ f) _).trans (by rw [core_arithmetic_eq_of_matrix_lem_92, Matrix.adjugate_mul])⟩
  obtain ⟨s, hs⟩ := polynomial_rings_eq_lem_4394 Fin.succ
  obtain ⟨s', hs'⟩ := polynomial_rings_eq_lem_4394 Fin.castSucc
  refine ⟨a • s + b • s', ?_⟩
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hs, hs', low, high, smul_smul, smul_smul, ← add_smul, hab,
    one_smul]

theorem matrix_linear_eq_of_matrix_det_lem_122 {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (e : ℕ) :
    matrixDef_736 g.adjugate e * matrixDef_736 g e = 1 := by
  rw [← polynomial_rings_eq_of_matrix_lem_104, Matrix.mul_adjugate, hg, one_smul, matrix_det_coeff_ne_zero_lem]

theorem matrix_linear_eq_lem_1740 (p : ℤ × ℤ) (e : ℕ) : matrixMatrixDef_262 ℚ (matrixDef_770 p e) = matrixDef_770 (primeDef p) e :=
  matrix_linear_eq_lem_11462 (Int.castRingHom ℚ) p e

theorem matrix_eq_lem_198 (α β : ℤ) (e : ℕ) : matrixMatrixDef_262 ℚ (matrixDef_328 α β e) = matrixDef_328 (α : ℚ) β e :=
  matrix_linear_eq_lem_4606 (Int.castRingHom ℚ) α β e

theorem matrix_mem_lem_134 (g : Matrix (Fin 2) (Fin 2) ℤ) (e : ℕ) : matrixMatrixDef_262 ℚ (matrixDef_736 g e) = matrixDef_736 (matrixMatrixDef_262 ℚ g) e :=
  polynomial_rings_eq_of_matrix_lem_174 (Int.castRingHom ℚ) g e

theorem polynomial_rings_mem_lem_578 {R : Type} [CommRing R] {M : CoreArithmeticNs170.{0} R} {ι κ : Type} [Fintype ι] {t : Matrix κ ι R} {x : ι → M.W}
    {N : M.Sub Unit} {i : κ} (h : ∀ j, (t i j • fun _ : Unit => x j) ∈ N.1) :
    (fun _ : Unit => arithmeticAction M.W t x i) ∈ N.1 := by
  have sum : (fun _ : Unit => arithmeticAction M.W t x i) = ∑ j, t i j • fun _ : Unit => x j := by
    funext
    simp [matrix_sum_iff_lem_12]
  exact sum ▸ N.1.sum_mem fun j _ => h j

theorem matrix_linear_mem_lem_1678 {R : Type} [CommRing R] {M : CoreArithmeticNs170.{0} R} {N : M.Sub Unit} {a : R} {x : Unit → M.W}
    (h : a • x ∈ N.1) (b : R) : (a * b) • x ∈ N.1 := by
  rw [mul_comm, mul_smul]
  exact N.1.smul_mem b h

theorem matrix_mem_lem_148 {R : Type} [CommRing R] {M : CoreArithmeticNs170.{0} R} {N : M.Sub Unit} {x : Unit → M.W} (h : x ∈ N.1) (a : R) :
    a • x ∈ (N.map (a • (1 : Matrix Unit Unit R))).1 :=
  ⟨x, h, by rw [convex_measure_eq_lem_5700, core_arithmetic_eq_lem_248]⟩

variable {A : MatrixLinearNs110} {k : ℕ} (E : WittSubspaceNs624 A k) {p : ℤ × ℤ}

theorem matrix_linear_ne_zero_lem_476 (v : Fin k) (p : ℤ × ℤ) : (E.u v p : ℚ) = E.matrix_linear_prop_of_mvpoly_poly_lem_16 v (primeDef p) := by
  simp [WittSubspaceNs624.u, Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, E.cast, matrixMatrixDef_262, primeDef]

theorem matrix_linear_ne_zero_lem_648 (hp : E.MatrixLinearNs2764 (primeDef p)) (v : Fin k) : E.u v p ≠ 0 := fun h =>
  hp.2 v (by rw [← matrix_linear_ne_zero_lem_476, h, Int.cast_zero])

theorem matrix_linear_eq_lem_1350 (hp : E.MatrixLinearNs2764 (primeDef p)) (j : ℕ) :
    card_eq_lem_12 (matrixDef_770 p (j + 1)) (E.polynomialRingsDef_1168 (j + 1)) = IsAbsExistsPred156 (matrixDef_328 p.2 (-p.1) j) (E.polynomialRingsDef_1168 j) := by
  have off : E.MatrixLinearNs2764 (((-p.1 : ℤ) : ℚ), -(p.2 : ℚ)) := by
    refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
    · simpa [primeDef, Prod.ext_iff] using h
    · simp only [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, primeDef, Int.cast_neg] at h ⊢
      linarith
  rw [card_eq_lem_12, IsAbsExistsPred156, matrix_linear_eq_lem_1740, matrix_linear_prop_lem_1500 hp.1, matrix_eq_lem_198, ← E.det_eq_lem_368 off j, matrix_linear_eq_lem_28, inf_comm,
    Int.cast_neg]
  rfl

theorem matrix_linear_eq_lem_11474 (hp : E.MatrixLinearNs2764 (primeDef p)) (j : ℕ) :
    IsAbsExistsPred156 (matrixDef_770 p (j + 1)) (E.polynomialRingsDef_1168 (j + 1)) = (E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j) := by
  have idx : E.IsArtinGaloisLtPred2 (E.PolynomialRingsNs1248 - j) = j + 1 := by
    rw [Data2.IsArtinGaloisLtPred2, show (E.PolynomialRingsNs1248 - j : ℝ) = ((E.PolynomialRingsNs1248 - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  rw [E.matrix_linear_eq_lem_7882 hp, IsAbsExistsPred156, matrix_linear_eq_lem_1740]
  exact congrArg (fun e => (E.polynomialRingsDef_1168 e).map (matrixDef_770 (primeDef p) e)) idx.symm

theorem convex_measure_eq_lem_882 (hp : E.MatrixLinearNs2764 (primeDef p)) : ConvexMeasureNs836 (E.convex_measure_eq_lem_120 (primeDef p)) E.PolynomialRingsNs1248 := E.convex_measure_ne_zero_lem_170 hp ▸ E.convex_measure_eq_lem_882 hp.1

theorem sum_eq_lem_2154 (hp : E.MatrixLinearNs2764 (primeDef p)) : (E.convex_measure_eq_lem_120 (primeDef p)).integrable_integral_eq_of_tendsto_lem = ∑ v, (E.z v).integrable_integral_eq_of_tendsto_lem :=
  E.convex_measure_ne_zero_lem_170 hp ▸ E.sum_eq_lem_2154 hp.1

theorem sum_mem_lem_2088 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => (R - i).toNat) (fun j => R - j) (fun i hi => ?_) (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R - i : ℤ).toNat, Int.toNat_of_nonneg (by omega)]
    simp

theorem sum_mem_lem_1156 {y : A.M.F} {R : ℕ} (hy : ConvexMeasureNs836 y R) :
    ∑ j ∈ Finset.range (2 * R), ConvexMeasureNs826.matrixLinearDef_900 (y.step (R - j)) = R + y.integrable_integral_eq_of_tendsto_lem := by
  rw [← hy.integral_eq_lem_234, A.mass, mul_one, add_comm]

theorem sum_mem_lem_1626 (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_mem_lem_1194 (hp : E.MatrixLinearNs2764 (primeDef p)) :
    ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), (ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 j) - j * ConvexMeasureNs826.matrixLinearDef_900 ((E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j))) =
      norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef p)) ^ 2 - E.PolynomialRingsNs1248 ^ 2 := by
  simp only [E.sum_mem_lem_2044 hp.1, E.convex_measure_ne_zero_lem_170 hp]
  rw [(convex_measure_eq_lem_882 E hp).finrank_abs_zmod_eq_lem, A.mass, mul_one, add_sub_cancel_left, Finset.sum_sub_distrib, sum_mem_lem_1626,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

theorem abs_le_lem_1222 {y : A.M.F} {R : ℕ} (hy : ConvexMeasureNs836 y R) : |y.integrable_integral_eq_of_tendsto_lem| ≤ R := by
  have sum := sum_mem_lem_1156 hy
  have low : 0 ≤ ∑ j ∈ Finset.range (2 * R), ConvexMeasureNs826.matrixLinearDef_900 (y.step (R - j)) :=
    Finset.sum_nonneg fun _ _ => ConvexMeasureNs826.matrix_le_lem_220 _
  have high := Finset.sum_le_card_nsmul (Finset.range (2 * R)) (fun j => ConvexMeasureNs826.matrixLinearDef_900 (y.step (R - j))) 1
    fun _ _ => (ConvexMeasureNs826.core_arithmetic_le_lem_1328 le_top).trans_eq A.mass
  rw [Finset.card_range, nsmul_one, Nat.cast_mul, Nat.cast_two] at high
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem matrix_linear_le_lem_668 {y : A.M.F} {R : ℕ} (hy : ConvexMeasureNs836 y R) : norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ R := by
  have hy' := convex_measure_iff_lem_166.2 hy
  have computable_exists_lem_38 : y.ConvexMeasureNs78 R := ⟨fun _ ha => top_le_iff.1 (hy'.2.1 ▸ y.anti ha), hy'.2.2⟩
  have one : mass_2 (A.M.Sub Unit) = 1 := A.mass
  exact (FilteredRingGrading.matrix_linear_le_lem_668 one y).trans (computable_exists_lem_38.abs_le_lem_2132 R.cast_nonneg one.le)

end WittSubspaceNs838
end PlacedTensorLiouville
