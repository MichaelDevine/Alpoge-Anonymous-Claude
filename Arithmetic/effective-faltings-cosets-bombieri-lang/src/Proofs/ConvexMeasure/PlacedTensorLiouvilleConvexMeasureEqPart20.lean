module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleLogAbsLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart46
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart2

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticFieldNs48
open CoreArithmeticNs3666 MatrixLinearNs110 ConvexMeasureNs2026 CoreArithmeticNs170.Sub
variable {A : MatrixLinearNs110} {k : ℕ} (E : WittSubspaceNs624 A k) {P : Nat.Primes} {E' E'' : Data2 (A.res P).M k}

theorem convex_measure_eq_lem_1596 (h : E.ArtinGaloisNs1788 P E') (h' : E.ArtinGaloisNs1788 P E'') : E' = E'' := by
  obtain ⟨g, _, _, z, R, _⟩ := E'
  obtain ⟨g', _, _, z', R', _⟩ := E''
  obtain rfl : g = g' := funext fun v => (h.1 v).trans (h'.1 v).symm
  obtain rfl : z = z' := funext fun v => (h.2.1 v).trans (h'.2.1 v).symm
  obtain rfl : R = R' := h.2.2.trans h'.2.2.symm
  rfl

theorem convex_measure_eq_lem_2842 (h : E.ArtinGaloisNs1788 P E') : E'.PolynomialRingsNs1248 = E.PolynomialRingsNs1248 := by rw [Data2.PolynomialRingsNs1248, h.2.2, Data2.PolynomialRingsNs1248]

theorem convex_measure_eq_zero_lem_900 (h : E.ArtinGaloisNs1788 P E') {p : ℤ × ℤ} (hp : E'.MatrixLinearNs2764 (p.1, p.2)) : E.MatrixLinearNs2764 (primeDef p) := by
  refine ⟨fun h₀ => hp.1 ?_, fun v h₀ => hp.2 v ?_⟩
  · obtain ⟨h₁, h₂⟩ : p.1 = 0 ∧ p.2 = 0 := by simpa [primeDef, Prod.ext_iff] using h₀
    simp [h₁, h₂]
  · have int : E.submoduleZmodDef_2 v 0 0 * p.1 + E.submoduleZmodDef_2 v 0 1 * p.2 = 0 := by
      simp only [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, E.cast, primeDef, Matrix.map_apply] at h₀
      exact_mod_cast h₀
    simpa [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, h.1] using congrArg (Int.cast : ℤ → PrimeZmodPrimeStruct P) int

def defect (E' : Data2 (A.res P).M k) (e : ℕ) : ℝ := ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e)

theorem prime_le_lem_114 (h : E.ArtinGaloisNs1788 P E') (e : ℕ) : 0 ≤ defect E E' e :=
  sub_nonneg.2 (A.convex_measure_eq_lem_6836 P (E.polynomialRingsDef_1168 e) ▸ ConvexMeasureNs826.core_arithmetic_le_lem_1328 (core_arithmetic_le_of_prime_lem_86 E h e))

open Classical in
def IsSumPrimeExistsPred2 (P : Nat.Primes) : ℝ :=
  if h : ∃ E', E.ArtinGaloisNs1788 P E' then ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), defect E h.choose (j + 1) else 0

theorem sum_exists_lem_348 (h : E.ArtinGaloisNs1788 P E') : IsSumPrimeExistsPred2 E P = ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), defect E E' (j + 1) := by
  have ex : ∃ E', E.ArtinGaloisNs1788 P E' := ⟨E', h⟩
  rw [IsSumPrimeExistsPred2, dite_eq_left ex, convex_measure_eq_lem_1596 E ex.choose_spec h]

theorem prime_sum_le_lem_24 (P : Nat.Primes) : 0 ≤ IsSumPrimeExistsPred2 E P := by
  rw [IsSumPrimeExistsPred2]
  split_ifs with h
  exacts [Finset.sum_nonneg fun j _ => prime_le_lem_114 E h.choose_spec _, le_rfl]

theorem sum_le_of_prime_lem_10 (d : ConvexMeasureNs62 A) (P : Nat.Primes) :
    IsSumPrimeExistsPred2 E P ≤ ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), A.matrixMatrixPrimeDef_2 P (artin_galois_prop_lem_36 E (j + 1)) (core_arithmetic_mem_lem_2 E (j + 1)) := by
  rw [IsSumPrimeExistsPred2]
  split_ifs with h
  exacts [Finset.sum_le_sum fun j _ => core_arithmetic_le_of_prime_lem_78 E d h.choose_spec _,
    Finset.sum_nonneg fun j _ => ENNReal.toReal_nonneg]

theorem convex_measure_eq_lem_6788 (h : E.ArtinGaloisNs1788 P E') {p : ℚ × ℚ} {p' : PrimeZmodPrimeStruct P × PrimeZmodPrimeStruct P} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    norm_integral_eq_of_measurable_lem (E'.matrixLinearDef_38.convex_measure_eq_lem_120 p') ^ 2 = norm_integral_eq_of_measurable_lem (E.matrixLinearDef_38.convex_measure_eq_lem_120 p) ^ 2 + 2 * IsSumPrimeExistsPred2 E P := by
  have below := E.sum_mem_lem_1246 hp
  have above := E'.sum_mem_lem_1246 hp'
  simp only [convex_measure_eq_lem_2842 E h, h.2.1, convex_measure_eq_lem_1674, (A.res P).mass] at above
  rw [A.mass] at below
  simp only [sum_exists_lem_348 E h, defect, Finset.sum_sub_distrib]
  linarith

theorem padic_val_le_lem_10 (h : E.ArtinGaloisNs1788 P E') (p : ℤ × ℤ) (e : ℕ) :
    ConvexMeasureNs2062.rel ((E'.polynomialRingsDef_1168 e).map (matrixDef_770 ((p.1 : PrimeZmodPrimeStruct P), (p.2 : PrimeZmodPrimeStruct P)) e) : (A.res P).M.Sub Unit)
      (A.red P ((E.polynomialRingsDef_1168 e).map (matrixDef_770 (primeDef p) e))) ≤ defect E E' e := by
  have low := (A.convex_measure_le_of_matrix_lem_34 P (matrixDef_770 p e) (E.polynomialRingsDef_1168 e)).1
  rw [show matrixMatrixDef_262 ℚ (matrixDef_770 p e) = matrixDef_770 (primeDef p) e from matrix_linear_eq_lem_11462 (Int.castRingHom ℚ) p e,
    show matrixMatrixDef_262 (PrimeZmodPrimeStruct P) (matrixDef_770 p e) = matrixDef_770 ((p.1 : PrimeZmodPrimeStruct P), (p.2 : PrimeZmodPrimeStruct P)) e from
      matrix_linear_eq_lem_11462 (Int.castRingHom (PrimeZmodPrimeStruct P)) p e] at low
  refine (ConvexMeasureNs2062.convex_measure_le_lem_3936 _ low).trans ?_
  rw [← ConvexMeasureNs826.core_arithmetic_eq_lem_10086, defect, ← A.convex_measure_eq_lem_6836 P (E.polynomialRingsDef_1168 e), ← ConvexMeasureNs826.core_arithmetic_le_lem_3296 (core_arithmetic_le_of_prime_lem_86 E h e)]
  exact ENNReal.toReal_mono (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _) (CoreArithmeticNs3730.convex_measure_le_of_mono_lem _ _ _ _)

theorem convex_measure_eq_lem_3294 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (D : Data2 M k) {p : K × K} (hp : D.MatrixLinearNs2764 p) (j : ℕ) :
    (D.convex_measure_eq_lem_120 p).step (D.PolynomialRingsNs1248 - j) = (D.polynomialRingsDef_1168 (j + 1)).map (matrixDef_770 p (j + 1)) := by
  have idx : D.IsArtinGaloisLtPred2 (D.PolynomialRingsNs1248 - j) = j + 1 := by
    rw [Data2.IsArtinGaloisLtPred2, show (D.PolynomialRingsNs1248 - j : ℝ) = ((D.PolynomialRingsNs1248 - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  rw [D.matrix_linear_eq_lem_7882 hp]
  exact congrArg (fun e => (D.polynomialRingsDef_1168 e).map (matrixDef_770 p e)) idx

theorem convex_measure_le_lem_1270 (h : E.ArtinGaloisNs1788 P E') {p : ℤ × ℤ} (hp' : E'.MatrixLinearNs2764 (p.1, p.2)) :
    dist (A.primeDef_126 P (E.convex_measure_eq_lem_120 (primeDef p))) (E'.convex_measure_eq_lem_120 (p.1, p.2)) ^ 2 ≤ 4 * E.PolynomialRingsNs1248 * IsSumPrimeExistsPred2 E P := by
  have hp := convex_measure_eq_zero_lem_900 E h hp'
  have hx : ConvexMeasureNs1194 (E'.convex_measure_eq_lem_120 (p.1, p.2)) 1 E.PolynomialRingsNs1248 :=
    convex_measure_iff_lem_166.2 (convex_measure_eq_lem_2842 E h ▸ E'.convex_measure_ne_zero_lem_170 hp' ▸ E'.convex_measure_eq_lem_882 hp'.1)
  have hy : ConvexMeasureNs1194 (A.primeDef_126 P (E.convex_measure_eq_lem_120 (primeDef p))) 1 E.PolynomialRingsNs1248 :=
    abs_sum_integral_mem_lem_2 P (convex_measure_iff_lem_166.2 (E.convex_measure_ne_zero_lem_170 hp ▸ E.convex_measure_eq_lem_882 hp.1))
  have mean : (E'.convex_measure_eq_lem_120 (p.1, p.2)).integrable_integral_eq_of_tendsto_lem = (A.primeDef_126 P (E.convex_measure_eq_lem_120 (primeDef p))).integrable_integral_eq_of_tendsto_lem := by
    rw [convex_measure_eq_lem_1674, ← E.convex_measure_ne_zero_lem_170 hp, ← E'.convex_measure_ne_zero_lem_170 hp', E.sum_eq_lem_2154 hp.1, E'.sum_eq_lem_2154 hp'.1]
    simp only [h.2.1, convex_measure_eq_lem_1674]
  have l1 : ∫ a, ConvexMeasureNs2062.rel ((E'.convex_measure_eq_lem_120 (p.1, p.2)).step a) ((A.primeDef_126 P (E.convex_measure_eq_lem_120 (primeDef p))).step a) ≤ IsSumPrimeExistsPred2 E P := by
    rw [sum_integral_mem_lem_2 one_pos (r := E.PolynomialRingsNs1248) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 (by rw [hy.computable_exists_lem_38.low a (mul_one (E.PolynomialRingsNs1248 : ℝ) ▸ ha)]; exact le_top))
      (fun a ha => ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 (by rw [hx.2.2 a (mul_one (E.PolynomialRingsNs1248 : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [sum_mem_lem_2178 _ fun a => ConvexMeasureNs2062.rel ((E'.convex_measure_eq_lem_120 (p.1, p.2)).step a) ((A.primeDef_126 P (E.convex_measure_eq_lem_120 (primeDef p))).step a), sum_exists_lem_348 E h]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [convex_measure_eq_lem_2754, convex_measure_eq_lem_3294 E.toData2 hp, ← convex_measure_eq_lem_2842 E h, convex_measure_eq_lem_3294 E' hp']
    exact padic_val_le_lem_10 E h p _
  have law := (FilteredRingGrading.abs_integral_le_lem_4 hx.computable_exists_lem_38 hy.computable_exists_lem_38).1
  rw [FilteredRingGrading.abs_integral_eq_lem_4 mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.PolynomialRingsNs1248.cast_nonneg (α := ℝ))]

end CoreArithmeticFieldNs48
end PlacedTensorLiouville
