module
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleLogAbsLePart2
import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasureEqPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticFieldNs48
open CoreArithmeticNs3666 MatrixLinearNs110 ConvexMeasureNs2026 CoreArithmeticNs170.Sub
variable {A : MatrixLinearNs110} {k : ℕ} (E : WittSubspaceNs624 A k) {P : Nat.Primes} {E' E'' : Data2 (A.res P).M k}

theorem convex_measure_eq_lem_1596 (h : E.ArtinGaloisNs1788 P E') (h' : E.ArtinGaloisNs1788 P E'') : E' = E'' := by
  obtain ⟨hg, hz, hR⟩ := h
  obtain ⟨hg', hz', hR'⟩ := h'
  cases E'
  cases E''
  congr
  exacts [funext fun v => (hg v).trans (hg' v).symm, funext fun v => (hz v).trans (hz' v).symm,
    hR.trans hR'.symm]

private theorem convex_measure_prop_lem_690 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {z : M.F} {r : ℕ} (h : ConvexMeasureNs836 z r) :
    z.ConvexMeasureNs78 r := by
  obtain ⟨hc, hlo, hhi⟩ := h
  refine ⟨fun a ha => eq_top_iff.2 (hlo.ge.trans (z.anti ha)), fun a ha => eq_bot_iff.2 ?_⟩
  have hr : (r : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  rw [hc a, ← hhi]
  exact z.anti (by exact_mod_cast hr)

theorem convex_measure_eq_lem_2842 (h : E.ArtinGaloisNs1788 P E') : E'.PolynomialRingsNs1248 = E.PolynomialRingsNs1248 := by simp only [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, h.2.2]

theorem convex_measure_eq_zero_lem_900 (h : E.ArtinGaloisNs1788 P E') {p : ℤ × ℤ} (hp : E'.MatrixLinearNs2764 (p.1, p.2)) : E.MatrixLinearNs2764 (primeDef p) := by
  obtain ⟨hp0, matrix_linear_eq_lem_8968⟩ := hp
  refine ⟨fun h0 => hp0 ?_, fun v core_arithmetic_eq_lem_15176 => matrix_linear_eq_lem_8968 v ?_⟩
  · simp only [primeDef, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Int.cast_eq_zero] at h0
    simp [h0.1, h0.2]
  · simp only [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, primeDef, E.cast v, matrixMatrixDef_262, Matrix.map_apply] at core_arithmetic_eq_lem_15176
    have hu : E.submoduleZmodDef_2 v 0 0 * p.1 + E.submoduleZmodDef_2 v 0 1 * p.2 = 0 := by exact_mod_cast core_arithmetic_eq_lem_15176
    simp only [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, h.1 v, matrixMatrixDef_262, Matrix.map_apply]
    exact_mod_cast congrArg (Int.cast : ℤ → PrimeZmodPrimeStruct P) hu

def defect (E' : Data2 (A.res P).M k) (e : ℕ) : ℝ := ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e)

theorem prime_le_lem_114 (h : E.ArtinGaloisNs1788 P E') (e : ℕ) : 0 ≤ defect E E' e :=
  sub_nonneg.2 (by simpa [A.convex_measure_eq_lem_6836] using ConvexMeasureNs826.core_arithmetic_le_lem_1328 (core_arithmetic_le_of_prime_lem_86 E h e))

open Classical in
def IsSumPrimeExistsPred2 (P : Nat.Primes) : ℝ :=
  if h : ∃ E', E.ArtinGaloisNs1788 P E' then ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), defect E h.choose (j + 1) else 0

theorem sum_exists_lem_348 (h : E.ArtinGaloisNs1788 P E') : IsSumPrimeExistsPred2 E P = ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), defect E E' (j + 1) := by
  have hex : ∃ E'', E.ArtinGaloisNs1788 P E'' := ⟨E', h⟩
  rw [IsSumPrimeExistsPred2, dite_eq_left hex, convex_measure_eq_lem_1596 E hex.choose_spec h]

theorem prime_sum_le_lem_24 (P : Nat.Primes) : 0 ≤ IsSumPrimeExistsPred2 E P := by
  unfold IsSumPrimeExistsPred2
  split_ifs with h
  exacts [Finset.sum_nonneg fun j _ => prime_le_lem_114 E h.choose_spec (j + 1), le_rfl]

theorem sum_le_of_prime_lem_10 (d : ConvexMeasureNs62 A) (P : Nat.Primes) :
    IsSumPrimeExistsPred2 E P ≤ ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), A.matrixMatrixPrimeDef_2 P (artin_galois_prop_lem_36 E (j + 1)) (core_arithmetic_mem_lem_2 E (j + 1)) := by
  unfold IsSumPrimeExistsPred2
  split_ifs with h
  exacts [Finset.sum_le_sum fun j _ => core_arithmetic_le_of_prime_lem_78 E d h.choose_spec (j + 1),
    Finset.sum_nonneg fun j _ => ENNReal.toReal_nonneg]

theorem convex_measure_eq_lem_6788 (h : E.ArtinGaloisNs1788 P E') {p : ℚ × ℚ} {p' : PrimeZmodPrimeStruct P × PrimeZmodPrimeStruct P} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    norm_integral_eq_of_measurable_lem (E'.matrixLinearDef_38.convex_measure_eq_lem_120 p') ^ 2 = norm_integral_eq_of_measurable_lem (E.matrixLinearDef_38.convex_measure_eq_lem_120 p) ^ 2 + 2 * IsSumPrimeExistsPred2 E P := by
  have hE := E.sum_mem_lem_1246 hp
  have h_exp_le_hyp_114 := E'.sum_mem_lem_1246 hp'
  simp only [convex_measure_eq_lem_2842 E h, h.2.1, MatrixLinearNs110.convex_measure_eq_lem_1674, (A.res P).mass] at h_exp_le_hyp_114
  rw [A.mass] at hE
  simp only [sum_exists_lem_348 E h, defect, Finset.sum_sub_distrib]
  linarith

theorem padic_val_le_lem_10 (h : E.ArtinGaloisNs1788 P E') (p : ℤ × ℤ) (e : ℕ) :
    ConvexMeasureNs2062.rel ((E'.polynomialRingsDef_1168 e).map (matrixDef_770 ((p.1 : PrimeZmodPrimeStruct P), (p.2 : PrimeZmodPrimeStruct P)) e) : (A.res P).M.Sub Unit)
      (A.red P ((E.polynomialRingsDef_1168 e).map (matrixDef_770 (primeDef p) e))) ≤ defect E E' e := by
  have hq : matrixMatrixDef_262 ℚ (matrixDef_770 p e) = matrixDef_770 (primeDef p) e := matrix_linear_eq_lem_11462 (Int.castRingHom ℚ) p e
  have hK : matrixMatrixDef_262 (PrimeZmodPrimeStruct P) (matrixDef_770 p e) = matrixDef_770 ((p.1 : PrimeZmodPrimeStruct P), (p.2 : PrimeZmodPrimeStruct P)) e :=
    matrix_linear_eq_lem_11462 (Int.castRingHom (PrimeZmodPrimeStruct P)) p e
  rw [← hq, ← hK]
  refine (ConvexMeasureNs2062.convex_measure_le_lem_3936 _ (A.convex_measure_le_of_matrix_lem_34 P _ _).1).trans ?_
  rw [← ConvexMeasureNs826.core_arithmetic_eq_lem_10086]
  refine (ENNReal.toReal_mono (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _) (CoreArithmeticNs3730.convex_measure_le_of_mono_lem _ _ _ _)).trans_eq ?_
  rw [ConvexMeasureNs826.core_arithmetic_le_lem_3296 (core_arithmetic_le_of_prime_lem_86 E h e), A.convex_measure_eq_lem_6836]
  rfl

theorem convex_measure_eq_lem_3294 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (D : Data2 M k) {p : K × K} (hp : D.MatrixLinearNs2764 p) (j : ℕ) :
    (D.convex_measure_eq_lem_120 p).step (D.PolynomialRingsNs1248 - j) = (D.polynomialRingsDef_1168 (j + 1)).map (matrixDef_770 p (j + 1)) := by
  have hc : ⌈((D.PolynomialRingsNs1248 : ℝ) - j)⌉ = (D.PolynomialRingsNs1248 : ℤ) - j := by
    exact_mod_cast Int.ceil_intCast ((D.PolynomialRingsNs1248 : ℤ) - j)
  rw [ConvexMeasureNs2026.Data2.matrix_linear_eq_lem_7882 D hp, show D.IsArtinGaloisLtPred2 (D.PolynomialRingsNs1248 - j) = j + 1 by simp only [ConvexMeasureNs2026.Data2.IsArtinGaloisLtPred2, hc]; omega]

theorem convex_measure_le_lem_1270 (h : E.ArtinGaloisNs1788 P E') {p : ℤ × ℤ} (hp' : E'.MatrixLinearNs2764 (p.1, p.2)) :
    dist (A.primeDef_126 P (E.convex_measure_eq_lem_120 (primeDef p))) (E'.convex_measure_eq_lem_120 (p.1, p.2)) ^ 2 ≤ 4 * E.PolynomialRingsNs1248 * IsSumPrimeExistsPred2 E P := by
  have hoff := convex_measure_eq_zero_lem_900 E h hp'
  have h_eq_hyp_1778 := convex_measure_eq_lem_2842 E h
  have hxl : ConvexMeasureNs836 (E'.convex_measure_eq_lem_120 ((p.1 : PrimeZmodPrimeStruct P), (p.2 : PrimeZmodPrimeStruct P))) E.PolynomialRingsNs1248 :=
    h_eq_hyp_1778 ▸ E'.convex_measure_ne_zero_lem_170 hp' ▸ E'.convex_measure_eq_lem_882 hp'.1
  have artin_galois_eq_lem_3756 : ConvexMeasureNs836 (A.primeDef_126 P (E.convex_measure_eq_lem_120 (primeDef p))) E.PolynomialRingsNs1248 :=
    E.convex_measure_ne_zero_lem_170 hoff ▸ MatrixLinearNs110.convex_measure_eq_lem_2164 P (E.convex_measure_eq_lem_882 hoff.1)
  have h_eq_hyp_8354 : FilteredRingGrading.integrable_integral_eq_of_tendsto_lem (E'.convex_measure_eq_lem_120 ((p.1 : PrimeZmodPrimeStruct P), (p.2 : PrimeZmodPrimeStruct P))) =
      FilteredRingGrading.integrable_integral_eq_of_tendsto_lem (A.primeDef_126 P (E.convex_measure_eq_lem_120 (primeDef p))) := by
    rw [MatrixLinearNs110.convex_measure_eq_lem_1674, ← E.convex_measure_ne_zero_lem_170 hoff, E.sum_eq_lem_2154 hoff.1, ← E'.convex_measure_ne_zero_lem_170 hp',
      E'.sum_eq_lem_2154 hp'.1]
    simp only [h.2.1, MatrixLinearNs110.convex_measure_eq_lem_1674]
  have hxw := convex_measure_prop_lem_690 hxl
  have hyw := convex_measure_prop_lem_690 artin_galois_eq_lem_3756
  set x := E'.convex_measure_eq_lem_120 ((p.1 : PrimeZmodPrimeStruct P), (p.2 : PrimeZmodPrimeStruct P))
  set y := A.primeDef_126 P (E.convex_measure_eq_lem_120 (primeDef p)) with hy
  have hsum : ∫ a, ConvexMeasureNs2062.rel (x.step a) (y.step a) ≤ IsSumPrimeExistsPred2 E P := by
    have h_log_eq_hyp_4 := sum_integral_mem_lem_2 (f := fun a => ConvexMeasureNs2062.rel (x.step a) (y.step a)) one_pos
      (r := E.PolynomialRingsNs1248) (fun a => by simp only [div_one, one_mul]; rw [hxl.1 a, artin_galois_eq_lem_3756.1 a])
      (fun a ha => ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 ((hyw.low a (by simpa using ha)).symm ▸ le_top))
      (fun a ha => ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 ((hxw.high a (by simpa using ha)).symm ▸ bot_le))
    simp only [one_mul, mul_one] at h_log_eq_hyp_4
    rw [h_log_eq_hyp_4.trans (sum_mem_lem_2178 E.PolynomialRingsNs1248 fun a => ConvexMeasureNs2062.rel (x.step a) (y.step a)), sum_exists_lem_348 E h]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← h_eq_hyp_1778, convex_measure_eq_lem_3294 E' hp' j, hy, MatrixLinearNs110.convex_measure_eq_lem_2754, h_eq_hyp_1778, convex_measure_eq_lem_3294 E.toData2 hoff j]
    exact padic_val_le_lem_10 E h p (j + 1)
  have hd := (FilteredRingGrading.abs_integral_le_lem_4 hxw hyw).1
  rw [FilteredRingGrading.abs_integral_eq_lem_4 h_eq_hyp_8354] at hd
  rw [dist_comm]
  nlinarith [(Nat.cast_nonneg E.PolynomialRingsNs1248 : (0 : ℝ) ≤ E.PolynomialRingsNs1248)]

end CoreArithmeticFieldNs48
end PlacedTensorLiouville
