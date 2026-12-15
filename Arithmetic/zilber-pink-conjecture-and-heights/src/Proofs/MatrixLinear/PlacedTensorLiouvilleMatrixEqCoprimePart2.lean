module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleWittSubspaceLePart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76
import Proofs.CoreArithmetic.CoreArithmeticUnitPart16
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666
namespace WittSubspaceNs838
open MatrixLinearNs110 ConvexMeasureNs2026 CoreArithmeticNs170.Sub

theorem matrix_eq_of_coprime_lem {α β : ℤ} (h : IsCoprime α β) (e : ℕ) :
    ∃ s : Matrix (Fin e) (Fin (e + 1)) ℤ, s * matrixDef_328 α β e = 1 := by
  obtain ⟨x, y, hxy⟩ := h.pow (m := e) (n := e)
  set m := matrixDef_328 α β e
  set U : Matrix (Fin e) (Fin e) ℤ := m.submatrix Fin.succ id
  set L : Matrix (Fin e) (Fin e) ℤ := m.submatrix Fin.castSucc id
  have hU : U.det = α ^ e := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [U, m, matrixDef_328]
    · intro i j hij
      simp only [U, m, matrixDef_328, Matrix.submatrix_apply, id, Fin.val_succ]
      have : (j : ℕ) < i := hij
      split_ifs <;> omega
  have hL : L.det = β ^ e := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [L, m, matrixDef_328]
    · intro i j hij
      simp only [L, m, matrixDef_328, Matrix.submatrix_apply, id, Fin.val_castSucc]
      have : (i : ℕ) < j := hij
      split_ifs <;> omega
  let IsCoeffNatDegLePred6 : Matrix (Fin e) (Fin (e + 1)) ℤ := matrixDef_76 ℤ Fin.succ
  let PolynomialRingsStruct220 : Matrix (Fin e) (Fin (e + 1)) ℤ := matrixDef_76 ℤ Fin.castSucc
  have h_eq_hyp_6392 : IsCoeffNatDegLePred6 * m = U := core_arithmetic_eq_of_matrix_lem_92 _ _
  have hPL : PolynomialRingsStruct220 * m = L := core_arithmetic_eq_of_matrix_lem_92 _ _
  refine ⟨(x • U.adjugate) * IsCoeffNatDegLePred6 + (y • L.adjugate) * PolynomialRingsStruct220, ?_⟩
  rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, h_eq_hyp_6392, hPL, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.adjugate_mul, Matrix.adjugate_mul, hU, hL, smul_smul, smul_smul,
    ← add_smul, hxy, one_smul]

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
  have hx : (fun _ : Unit => arithmeticAction M.W t x i) = ∑ j, t i j • fun _ : Unit => x j := by
    funext u
    simp [matrix_sum_iff_lem_12]
  exact hx ▸ N.1.sum_mem fun j _ => h j

theorem matrix_linear_mem_lem_1678 {R : Type} [CommRing R] {M : CoreArithmeticNs170.{0} R} {N : M.Sub Unit} {a : R} {x : Unit → M.W}
    (h : a • x ∈ N.1) (b : R) : (a * b) • x ∈ N.1 := by
  rw [mul_comm, ← smul_smul]
  exact N.1.smul_mem b h

theorem matrix_mem_lem_148 {R : Type} [CommRing R] {M : CoreArithmeticNs170.{0} R} {N : M.Sub Unit} {x : Unit → M.W} (h : x ∈ N.1) (a : R) :
    a • x ∈ (N.map (a • (1 : Matrix Unit Unit R))).1 :=
  ⟨x, h, by funext u; simp [matrix_sum_iff_lem_12]⟩

variable {A : MatrixLinearNs110} {k : ℕ} (E : WittSubspaceNs624 A k) {p : ℤ × ℤ}

theorem matrix_linear_ne_zero_lem_476 (v : Fin k) (p : ℤ × ℤ) : (E.u v p : ℚ) = E.matrix_linear_prop_of_mvpoly_poly_lem_16 v (primeDef p) := by
  simp [WittSubspaceNs624.u, ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, E.cast v, primeDef]

theorem matrix_linear_ne_zero_lem_648 (hp : E.MatrixLinearNs2764 (primeDef p)) (v : Fin k) : E.u v p ≠ 0 := fun h =>
  hp.2 v (by rw [← matrix_linear_ne_zero_lem_476, h, Int.cast_zero])

theorem matrix_linear_eq_lem_1350 (hp : E.MatrixLinearNs2764 (primeDef p)) (j : ℕ) :
    card_eq_lem_12 (matrixDef_770 p (j + 1)) (E.polynomialRingsDef_1168 (j + 1)) = IsAbsExistsPred156 (matrixDef_328 p.2 (-p.1) j) (E.polynomialRingsDef_1168 j) := by
  have hneg : E.MatrixLinearNs2764 (-(p.1 : ℚ), -(p.2 : ℚ)) := by
    refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
    · simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h
      simp [primeDef, Prod.ext_iff, h.1, h.2]
    · simp only [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, primeDef] at h ⊢
      linear_combination -h
  have hm : matrixMatrixDef_262 ℚ (matrixDef_328 p.2 (-p.1) j) = matrixDef_328 (p.2 : ℚ) (-(p.1 : ℚ)) j := by
    rw [matrix_eq_lem_198, Int.cast_neg]
  rw [card_eq_lem_12, IsAbsExistsPred156, matrix_linear_eq_lem_1740, hm, matrix_linear_prop_lem_1500 hp.1, ← ConvexMeasureNs2026.Data2.det_eq_lem_368 E.toData2 hneg j,
      matrix_linear_eq_lem_28, inf_comm]
  rfl

theorem matrix_linear_eq_lem_11474 (hp : E.MatrixLinearNs2764 (primeDef p)) (j : ℕ) :
    IsAbsExistsPred156 (matrixDef_770 p (j + 1)) (E.polynomialRingsDef_1168 (j + 1)) = (E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j) := by
  have hidx : E.IsArtinGaloisLtPred2 ((E.PolynomialRingsNs1248 : ℝ) - j) = j + 1 := by
    have hc : ⌈((E.PolynomialRingsNs1248 : ℝ) - j)⌉ = (E.PolynomialRingsNs1248 : ℤ) - j := by
      exact_mod_cast Int.ceil_intCast ((E.PolynomialRingsNs1248 : ℤ) - j)
    simp only [ConvexMeasureNs2026.Data2.IsArtinGaloisLtPred2, hc]
    omega
  rw [ConvexMeasureNs2026.Data2.matrix_linear_eq_lem_7882 E.toData2 hp, hidx, IsAbsExistsPred156, matrix_linear_eq_lem_1740]

theorem convex_measure_eq_lem_882 (hp : E.MatrixLinearNs2764 (primeDef p)) : ConvexMeasureNs836 (E.convex_measure_eq_lem_120 (primeDef p)) E.PolynomialRingsNs1248 :=
  ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 E.toData2 hp ▸ ConvexMeasureNs2026.Data2.convex_measure_eq_lem_882 E.toData2 hp.1

theorem sum_eq_lem_2154 (hp : E.MatrixLinearNs2764 (primeDef p)) : (E.convex_measure_eq_lem_120 (primeDef p)).integrable_integral_eq_of_tendsto_lem = ∑ v, (E.z v).integrable_integral_eq_of_tendsto_lem :=
  ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 E.toData2 hp ▸ ConvexMeasureNs2026.Data2.sum_eq_lem_2154 E.toData2 hp.1

theorem sum_mem_lem_2088 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  symm
  refine Finset.sum_nbij' (fun j : ℕ => (R : ℤ) - j)
      (fun i : ℤ => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_range, Finset.mem_Ioc] at hj ⊢
    omega
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Ioc] at hi ⊢
    omega
  · intro j _
    simp
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    push_cast
    rfl

theorem sum_mem_lem_1156 {y : A.M.F} {R : ℕ} (hy : ConvexMeasureNs836 y R) :
    ∑ j ∈ Finset.range (2 * R), ConvexMeasureNs826.matrixLinearDef_900 (y.step (R - j)) = R + y.integrable_integral_eq_of_tendsto_lem := by
  rw [← hy.integral_eq_lem_234, A.mass, mul_one, add_comm]

theorem sum_mem_lem_1626 (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ n, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n : ℝ) + 1 - 1 - n = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_mem_lem_1194 (hp : E.MatrixLinearNs2764 (primeDef p)) :
    ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), (ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 j) - j * ConvexMeasureNs826.matrixLinearDef_900 ((E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j))) =
      norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef p)) ^ 2 - E.PolynomialRingsNs1248 ^ 2 := by
  have hl (j : ℕ) :
      ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 j) = ∑ i ∈ Finset.range j, ConvexMeasureNs826.matrixLinearDef_900 ((E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - i)) := by
    rw [ConvexMeasureNs2026.Data2.sum_mem_lem_2044 E.toData2 hp.1 j, ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 E.toData2 hp]
  have hn := (convex_measure_eq_lem_882 E hp).finrank_abs_zmod_eq_lem
  rw [A.mass, mul_one] at hn
  simp only [hl, Finset.sum_sub_distrib, sum_mem_lem_1626]
  rw [hn, add_sub_cancel_left, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    push_cast
    ring

theorem abs_le_lem_1222 {y : A.M.F} {R : ℕ} (hy : ConvexMeasureNs836 y R) : |y.integrable_integral_eq_of_tendsto_lem| ≤ R := by
  have hs := sum_mem_lem_1156 hy
  have hlo : 0 ≤ ∑ j ∈ Finset.range (2 * R), ConvexMeasureNs826.matrixLinearDef_900 (y.step (R - j)) :=
    Finset.sum_nonneg fun j _ => ConvexMeasureNs826.matrix_le_lem_220 _
  have hhi :
      ∑ j ∈ Finset.range (2 * R), ConvexMeasureNs826.matrixLinearDef_900 (y.step (R - j)) ≤ ∑ j ∈ Finset.range (2 * R), (1 : ℝ) :=
    Finset.sum_le_sum fun j _ => (ConvexMeasureNs826.core_arithmetic_le_lem_1328 le_top).trans_eq A.mass
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hhi
  push_cast at hhi
  rw [abs_le]
  constructor <;> linarith

theorem matrix_linear_le_lem_668 {y : A.M.F} {R : ℕ} (hy : ConvexMeasureNs836 y R) : norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ R := by
  have hw : y.ConvexMeasureNs78 R :=
    { low := fun a ha => top_le_iff.1 (hy.2.1.ge.trans (y.anti ha))
      high := fun a ha => by
        have h2 : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
        have h3 : (R : ℝ) + 1 ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast h2
        exact le_bot_iff.1 ((hy.1 a).le.trans ((y.anti h3).trans hy.2.2.le)) }
  exact (FilteredRingGrading.matrix_linear_le_lem_668 (L := A.M.Sub Unit) A.mass y).trans
      (hw.abs_le_lem_2132 (Nat.cast_nonneg R) A.mass.le)

end WittSubspaceNs838
end PlacedTensorLiouville
