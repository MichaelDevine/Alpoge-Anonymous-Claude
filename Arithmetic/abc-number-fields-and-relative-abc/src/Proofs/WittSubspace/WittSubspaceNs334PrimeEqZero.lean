import Proofs.WittSubspace.WittSubspaceNs334SumPrime2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMem
import Proofs.ConvexMeasure.PlacedTensorLiouvilleComputableExists38
import Proofs.CoreArithmetic.CoreArithmeticNs2226TensorLiouvilleLtPart2
import Proofs.WittSubspace.WittSubspaceNs528PolynomialRingsEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47

section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026

namespace ConvexMeasureNs1670

variable (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k)

theorem prime_eq_zero_lem_42 (ℓ : Nat.Primes) (n : A.X ℓ) : A.B.primePrimeDef_26 ℓ (⊥ : A.M.Sub Unit) n = 0 := by
  rw [CoreArithmeticNs2482.primePrimeDef_26, A.B.prop_fld_2220, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).matrix_eq_lem_1346, Closed2.card_abs_eq_zero_lem_12 n.pt.2]

theorem witt_subspace_eq_zero_of_prime_lem (ℓ : Nat.Primes) {n : A.X ℓ} (hn : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).convex_measure_eq_lem_7024 n = 0) :
    A.B.primePrimeDef_26 ℓ (⊤ : A.M.Sub Unit) n = 0 := by
  have top := Closed2.card_mem_lem_6 (ι := Unit) n.pt.2
  rw [Closed2.matrix_mem_lem_262] at top
  rw [CoreArithmeticNs2482.primePrimeDef_26, A.B.prop_fld_2220, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).core_arithmetic_eq_lem_14748, top]
  exact mul_eq_zero_of_right _ hn

theorem sum_mem_of_prime_lem_12 (ℓ : Nat.Primes) {y : A.M.F} {R : ℕ} (hy : ConvexMeasureNs836 y R) {n : A.X ℓ}
    (hn : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).convex_measure_eq_lem_7024 n = 0) :
    (A.mvpoly_poly_coeff_ne_zero_lem ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.B.primePrimeDef_26 ℓ (y.step i) n := by
  rw [(A.mvpoly_poly_coeff_ne_zero_lem ℓ).integral_eq_lem_404 y ((convex_measure_iff_lem_166.2 hy).convex_measure_eq_lem_52 one_pos) n hn]
  simp only [← A.B.prop_fld_2220]
  exact hy.sum_integral_mem_lem_10 (fun S => A.B.primePrimeDef_26 ℓ S n) (prime_eq_zero_lem_42 A ℓ n) (witt_subspace_eq_zero_of_prime_lem A ℓ hn)

theorem sum_mem_lem_1328 (u : ℤ) (e : ℕ) : matrixMatrixDef_262 A.F (WittSubspaceNs806.ev u e) = matrixDef_770 ((u : A.F), 1) e := by
  ext r i
  simp [matrixDef_770]

theorem sum_mem_lem_272 (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.PolynomialRingsNs1248 : ℤ)) E.PolynomialRingsNs1248, f (E.IsArtinGaloisLtPred2 i) =
    ∑ e ∈ Finset.range (2 * E.PolynomialRingsNs1248), f (e + 1) := by
  refine Finset.sum_nbij' (fun i => (E.PolynomialRingsNs1248 - i).toNat) (fun e => E.PolynomialRingsNs1248 - e) ?_ ?_ ?_ ?_ fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range, Data2.IsArtinGaloisLtPred2, Int.ceil_intCast] at *
  all_goals first | (intros; omega) | (congr 1; omega)

theorem sum_mem_lem_1678 : ∑ e ∈ Finset.range (2 * E.PolynomialRingsNs1248), E.rho (e + 1) = E.PolynomialRingsNs1248 + ∑ v, (E.z v).integrable_integral_eq_of_tendsto_lem := by
  have abs_le_lem_2164 := E.sum_eq_lem_2284 0
  have zero : ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 0) = 0 := by rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11300 (E.polynomialRingsDef_1168 0) ⊥, ConvexMeasureNs826.convex_measure_eq_zero_lem_754]
  rw [zero_add (2 * E.PolynomialRingsNs1248)] at abs_le_lem_2164
  refine (Finset.sum_range_sub (fun e => ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e)) _).trans ?_
  rw [zero, abs_le_lem_2164, A.mass_2, Finset.sum_add_distrib]
  simp [Data2.PolynomialRingsNs1248, add_comm]

theorem convex_measure_eq_zero_lem_272 (z : A.M.F) (R : ℕ) : (E.matrixLinearDef_1052 0).matrixDef_630 1 z R = 0 := by
  have e : E.matrixLinearDef_1052 0 = MatrixLinearNs1896.const ⊥ := MatrixLinearNs1896.ext
      (funext fun e' => (E.matrix_linear_eq_lem_8132 e').trans (MatrixLinearNs1896.convex_measure_eq_lem_694 e').symm)
  rw [e, MatrixLinearNs1896.matrixDef_630, MatrixLinearNs1896.convex_measure_eq_of_matrix_det_lem_18 _ (by simp), MatrixLinearNs1896.convex_measure_eq_zero_lem_842, matrix_linear_eq_lem_10586, bot_inf_eq, ConvexMeasureNs826.convex_measure_eq_zero_lem_754,
      ConvexMeasureNs826.convex_measure_eq_zero_lem_754,
    mul_zero, sub_zero]

theorem convex_measure_eq_lem_5724 {z : A.M.F} {R : ℕ} (hz : ConvexMeasureNs836 z R) {e : ℕ} (he : 2 * E.PolynomialRingsNs1248 < e) :
    (E.matrixLinearDef_1052 e).matrixDef_630 1 z R = z.integrable_integral_eq_of_tendsto_lem := by
  have top : E.matrixLinearDef_1052 e = MatrixLinearNs1896.const ⊤ := MatrixLinearNs1896.ext
      (funext fun e' => (E.abs_le_lem_1034 he e').trans (MatrixLinearNs1896.convex_measure_eq_lem_7372 e').symm)
  rw [top, MatrixLinearNs1896.matrixDef_630, MatrixLinearNs1896.convex_measure_eq_of_matrix_det_lem_18 _ (by simp), MatrixLinearNs1896.convex_measure_eq_zero_lem_842, convex_measure_eq_lem_6178, top_inf_eq, matrixDef_52, sum_eq_lem_2432,
    Fin.sum_univ_eq_sum_range fun i => ConvexMeasureNs826.matrixLinearDef_900 (z.step (R - i)), ← hz.integral_eq_lem_234, ConvexMeasureNs826.mass_2,
        add_sub_cancel_right]

theorem sum_mem_lem_1984 {z : A.M.F} {R : ℕ} (hz : ConvexMeasureNs836 z R) : (E.h A.mass_2).matrixDef_630 1 z R =
    ∑ e ∈ Finset.range (2 * E.PolynomialRingsNs1248), (E.matrixLinearDef_1052 (e + 1)).matrixDef_630 1 z R - E.PolynomialRingsNs1248 * z.integrable_integral_eq_of_tendsto_lem := by
  have ae : (fun a : ℝ => (E.matrixLinearDef_1052 (E.IsArtinGaloisLtPred2 a)).matrixDef_630 1 z R - if a < 0 then z.integrable_integral_eq_of_tendsto_lem else 0) =ᵐ[volume]
      fun a => (E.matrixLinearDef_1052 (E.IsArtinGaloisLtPred2 a)).matrixDef_630 1 z R - if a ≤ 0 then z.integrable_integral_eq_of_tendsto_lem else 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
    simp only [le_iff_lt_or_eq, ha, or_false]
  have count : ∑ i ∈ Finset.Ioc (-(E.PolynomialRingsNs1248 : ℤ)) E.PolynomialRingsNs1248, (if (i : ℝ) ≤ 0 then z.integrable_integral_eq_of_tendsto_lem else 0) =
      E.PolynomialRingsNs1248 * z.integrable_integral_eq_of_tendsto_lem := by
    have : (Finset.Ioc (-(E.PolynomialRingsNs1248 : ℤ)) E.PolynomialRingsNs1248).filter (fun i : ℤ => (i : ℝ) ≤ 0) =
        Finset.Ioc (-(E.PolynomialRingsNs1248 : ℤ)) 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]
      omega
    rw [← Finset.sum_filter, this]
    simp
  refine (integral_congr_ae ae).trans ?_
  rw [sum_integral_mem_lem_2 one_pos (r := E.PolynomialRingsNs1248) (fun a => ?_) (fun a ha => ?_) fun a ha => ?_]
  · simp only [mul_one, one_mul]
    rw [Finset.sum_sub_distrib, count, sum_mem_lem_272 A E fun e => (E.matrixLinearDef_1052 e).matrixDef_630 1 z R]
  · simp only [div_one, one_mul, Data2.IsArtinGaloisLtPred2, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_nonpos]
  · have : ⌈a⌉ ≤ -(E.PolynomialRingsNs1248 : ℤ) := Int.ceil_le.2 (by simpa using ha)
    rw [convex_measure_eq_lem_5724 A E hz (by rw [Data2.IsArtinGaloisLtPred2]; omega), ite_eq_left (ha.trans (by simp)),
        sub_self]
  · have : (E.PolynomialRingsNs1248 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [show E.IsArtinGaloisLtPred2 a = 0 by rw [Data2.IsArtinGaloisLtPred2]; omega, convex_measure_eq_zero_lem_272,
      ite_eq_right (not_le.2 (lt_of_le_of_lt (by positivity) ha)), sub_self]

end ConvexMeasureNs1670

open ConvexMeasureNs1670 in
theorem convex_measure_eq_lem_556 (h : WittSubspaceNs1064) : ConvexMeasureNs1670 := by
  intro A k E ℓ u z R h₀ hu hoff fin hz
  have convexMeasureDef_462 := E.convex_measure_eq_lem_882 hoff.1
  rw [E.convex_measure_ne_zero_lem_170 hoff] at convexMeasureDef_462
  have steps := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * E.PolynomialRingsNs1248)) =>
    h A E ℓ h₀ hu hoff fin hz (e + 1)
  rw [sum_mem_of_prime_lem_12 A ℓ convexMeasureDef_462 ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).abs_eq_zero_lem_218 _ 0).2.1]
  simp only [E.matrix_linear_eq_lem_7882 hoff, ← sum_mem_lem_1328]
  rw [sum_mem_lem_272 A E fun e => A.B.primePrimeDef_26 ℓ ((E.polynomialRingsDef_1168 e).map (matrixMatrixDef_262 A.F (WittSubspaceNs806.ev u e))) _,
      sum_mem_lem_1984 A E hz, sumPrimeDef_2]
  refine le_trans (le_of_eq ?_) steps
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum,
    sum_mem_lem_1678 A E]
  ring

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026 CoreArithmeticNs3666 PlacedTensorLiouville.CoreArithmeticNs170.Sub Arithmetic2.AllDegreesForm

theorem matrix_eq_lem_892 : IsCoreArithmeticLePred132 := by
  intro A k E s j hk hs
  set g : Matrix (Fin 2) (Fin 2) A.F := !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, Matrix.det_fin_two]
  have pt : matrixMatrixDef_62 g = (s, 1) := by simp [hg, matrixMatrixDef_62]
  have idx : E.IsArtinGaloisLtPred2 ((E.PolynomialRingsNs1248 : ℝ) - j) = j + 1 := by
    rw [Data2.IsArtinGaloisLtPred2, show ((E.PolynomialRingsNs1248 : ℝ) - j : ℝ) =
        ((E.PolynomialRingsNs1248 - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  have mvpoly_poly_ideal_eq_zero_lem_10 := CoreArithmeticNs112.matrix_linear_eq_of_matrix_det_lem_156 E.toData2 hk det (pt ▸ hs) ((E.PolynomialRingsNs1248 : ℝ) - j) (j + 1)
  rw [pt, E.convex_measure_ne_zero_lem_170 hs, show E.matrixLinearDef_38.step ((E.PolynomialRingsNs1248 : ℝ) - j) =
      E.matrixLinearDef_1052 (j + 1) from congrArg E.matrixLinearDef_1052 idx] at mvpoly_poly_ideal_eq_zero_lem_10
  have one : trunc A.F (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.polynomialRingsDef_1168 (j + 1)).tensorLiouvilleDef_10 (matrixDef_736 g (j + 1)) ≤ (E.matrixLinearDef_1052 (j + 1)).mvpoly_poly_ideal_eq_zero_lem_10 g (j + 1) :=
    le_iSup_of_le (j + 1) (by rw [one, CoreArithmeticNs170.Sub.matrix_eq_lem]; exact matrix_le_lem_8 _ (E.matrix_linear_ne_zero_lem_210 le_rfl))
  have unit := (det_ne_zero_of_matrix_lem_50 det (j + 1)).isUnit
  have back : E.polynomialRingsDef_1168 (j + 1) = ((E.polynomialRingsDef_1168 (j + 1)).tensorLiouvilleDef_10 (matrixDef_736 g (j + 1))).map
      (matrixDef_736 g (j + 1)) := by
    rw [matrix_linear_eq_of_matrix_lem_1352 (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), submodule_matrix_abs_lt_lem,
      Matrix.mul_nonsing_inv _ unit, matrix_eq_lem_2506]
  refine back.le.trans (matrix_le_lem_6 _ ((low.trans mvpoly_poly_ideal_eq_zero_lem_10).trans (convex_measure_le_lem_480 fun i => FilteredRingGrading.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CoreArithmeticNs2316

theorem matrix_eq_lem_1198 {R : Type} [CommRing R] {ι : Type} [Fintype ι] (a : R)
    (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => a) * t = a • t := by
  ext x i
  simp [Matrix.mul_apply]

theorem core_arithmetic_eq_of_matrix_lem_816 {R : Type} [CommRing R] (a b : R) :
    (Matrix.of fun _ _ : Unit => a * b) = (Matrix.of fun _ _ : Unit => a) * Matrix.of fun _ _ :
        Unit => b := by
  ext x y
  simp [Matrix.mul_apply]

theorem core_arithmetic_prop_of_sum_lem_88 {R : Type} [CommRing R] (a : R) (e : ℕ) :
    ConvexMeasureNs2026.matrixDef_770 (a, 1) e = ∑ i : Fin e, a ^ (i : ℕ) • ConvexMeasureNs2026.artinGaloisDef_50 R e i := by
  ext x c
  simp [ConvexMeasureNs2026.matrixDef_770, ConvexMeasureNs2026.artinGaloisDef_50, Matrix.sum_apply, Fin.val_inj]

theorem core_arithmetic_le_lem_5976 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {e : ℕ} (V : Fin e → M.Sub Unit)
    (i : Fin e) :
    (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem V).map (ConvexMeasureNs2026.artinGaloisDef_50 K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (ConvexMeasureNs2026.matrix_linear_iff_lem_502 V x).1 hx i
  convert hx' using 1
  funext k
  simp [matrix_sum_iff_lem_12, ConvexMeasureNs2026.artinGaloisDef_50, Fin.val_inj]

variable (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes)

theorem core_arithmetic_le_of_matrix_prime_lem_2 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.CoreArithmeticNs16) {S S' : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

theorem core_arithmetic_le_of_matrix_lem_60 {ι : Type} [Fintype ι] (t : Matrix Unit ι A.CoreArithmeticNs16) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.IsPolynomialRingsExistsPred102 ℓ S) ≤ (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o := by
  refine (A.B.matrix_fld_12 ℓ t S).trans ?_
  rw [← (A.mvpoly_poly_coeff_ne_zero_lem ℓ).core_arithmetic_eq_lem_14748, ← A.B.prop_fld_2220]
  exact (A.B.IsPolynomialRingsExistsPred102 ℓ).mono le_top

theorem matrix_le_lem_238 (a : A.CoreArithmeticNs16) (V : A.M.Sub Unit) :
    V.map (matrixLinearDef_18 (Matrix.of fun _ _ : Unit => a)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : arithmeticAction A.M.W (matrixLinearDef_18 (Matrix.of fun _ _ : Unit => a)) x = (a : A.F) • x := by
    funext k
    simp [matrix_sum_iff_lem_12]
  rw [e]
  exact V.1.smul_mem _ hx

end CoreArithmeticNs2316

open CoreArithmeticNs2316 in
theorem core_arithmetic_eq_lem_15298 : ∀ (h : IsCoreArithmeticLePred132), CoreArithmeticNs2316 := by
  intro h A k E ℓ s u j G hk hs hus h₀ hs'
  set V : Fin (j + 1) → A.M.Sub Unit := fun i =>
      (E.convex_measure_eq_lem_120 ((s : A.F), 1)).step ((E.PolynomialRingsNs1248 : ℝ) - j - (i : ℕ) * k)
  set Y := A.B.IsPolynomialRingsExistsPred102 ℓ ((E.convex_measure_eq_lem_120 ((s : A.F), 1)).step ((E.PolynomialRingsNs1248 : ℝ) - j - G * k)) ⊔
    A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o
  set g : Matrix (Fin 2) (Fin 2) A.CoreArithmeticNs16 := !![1, s; 0, 1]
  set C : Fin (j + 1) → Matrix Unit (Fin (j + 1)) A.CoreArithmeticNs16 :=
      fun i => ConvexMeasureNs2026.artinGaloisDef_50 A.CoreArithmeticNs16 (j + 1) i * ConvexMeasureNs2026.matrixDef_736 g (j + 1)
  have hΓ := h A E (s : A.F) j hk hs'
  have coef : ∀ i, A.B.op ℓ (C i) (A.B.IsPolynomialRingsExistsPred102 ℓ (E.polynomialRingsDef_1168 (j + 1))) ≤ A.B.IsPolynomialRingsExistsPred102 ℓ (V i) := by
    intro i
    refine (A.B.matrix_fld_12 ℓ _ _).trans ((A.B.IsPolynomialRingsExistsPred102 ℓ).mono ((CoreArithmeticNs170.Sub.matrix_le_lem_6 _ hΓ).trans ?_))
    have hg : (!![1, -(s : A.F); 0, 1] : Matrix (Fin 2) (Fin 2) A.F) * g.map
        (algebraMap A.CoreArithmeticNs16 A.F) = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : (ConvexMeasureNs2026.artinGaloisDef_50 A.CoreArithmeticNs16 (j + 1) i).map (algebraMap A.CoreArithmeticNs16 A.F) = ConvexMeasureNs2026.artinGaloisDef_50 A.F (j + 1) i := by
      ext x c
      simp [ConvexMeasureNs2026.artinGaloisDef_50, apply_ite (algebraMap A.CoreArithmeticNs16 A.F)]
    have ht : matrixLinearDef_18 (C i) * ConvexMeasureNs2026.matrixDef_736 !![1, -(s : A.F); 0, 1] (j + 1) =
        ConvexMeasureNs2026.artinGaloisDef_50 A.F (j + 1) i := by
      rw [matrixLinearDef_18, Matrix.map_mul, hc, ConvexMeasureNs2026.polynomial_rings_eq_of_matrix_lem_174, Matrix.mul_assoc, ← ConvexMeasureNs2026.polynomial_rings_eq_of_matrix_lem_104, hg,
          ConvexMeasureNs2026.matrix_det_coeff_ne_zero_lem,
        Matrix.mul_one]
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ht]
    exact core_arithmetic_le_lem_5976 _ i
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : matrixMatrixDef_262 A.CoreArithmeticNs16 (WittSubspaceNs806.ev 0 (j + 1)) =
      ∑ i : Fin (j + 1), (Matrix.of fun _ _ : Unit => (-s) ^ (i : ℕ)) * C i := by
    have h1 : ConvexMeasureNs2026.matrixDef_736 !![1, -s; 0, 1] (j + 1) * ConvexMeasureNs2026.matrixDef_736 g (j + 1) = 1 := by
      rw [← ConvexMeasureNs2026.polynomial_rings_eq_of_matrix_lem_104]
      have : g * !![1, -s; 0, 1] = 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, ConvexMeasureNs2026.matrix_det_coeff_ne_zero_lem]
    have h0 : matrixMatrixDef_262 A.CoreArithmeticNs16 (WittSubspaceNs806.ev 0 (j + 1)) = ConvexMeasureNs2026.matrixDef_770 ((0 : A.CoreArithmeticNs16), 1) (j + 1) := by
      simpa [matrixMatrixDef_262] using ConvexMeasureNs2026.matrix_linear_eq_lem_11462 (Int.castRingHom A.CoreArithmeticNs16) ((0 : ℤ), (1 : ℤ)) (j + 1)
    calc matrixMatrixDef_262 A.CoreArithmeticNs16 (WittSubspaceNs806.ev 0 (j + 1))
        = ConvexMeasureNs2026.matrixDef_770 ((0 : A.CoreArithmeticNs16), 1) (j + 1) * ConvexMeasureNs2026.matrixDef_736 !![1, -s; 0, 1] (j + 1) * ConvexMeasureNs2026.matrixDef_736 g
            (j + 1) := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one, h0]
      _ = ConvexMeasureNs2026.matrixDef_770 (-s, 1) (j + 1) * ConvexMeasureNs2026.matrixDef_736 g (j + 1) := by
          rw [ConvexMeasureNs2026.polynomial_rings_eq_of_matrix_lem_176]
          simp
      _ = _ := by
          rw [core_arithmetic_prop_of_sum_lem_88, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, matrix_eq_lem_1198]
  have key : (A.B.IsPolynomialRingsExistsPred102 ℓ (E.polynomialRingsDef_1168 (j + 1))).map (WittSubspaceNs806.ev 0 (j + 1)) ≤ Y := by
    rw [← A.B.matrix_eq_fld_2, matrix_linear_eq_of_mvpoly_poly_lem_12]
    refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.IsPolynomialRingsExistsPred102 ℓ (E.polynomialRingsDef_1168 (j + 1))) ≤ Y)
      (fun a b ha hb => (A.B.op_add ℓ a b _).trans (sup_le ha hb)) ?_ fun i _ => ?_
    · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => u ^ G : Matrix Unit Unit A.CoreArithmeticNs16))
          (o := Fin (j + 1)),
        A.B.op_mul]
      exact le_sup_of_le_right (core_arithmetic_le_of_matrix_prime_lem_2 A ℓ _ (core_arithmetic_le_of_matrix_lem_60 A ℓ _ _))
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · rw [A.B.op_mul]
      refine le_sup_of_le_left ((core_arithmetic_le_of_matrix_prime_lem_2 A ℓ _ (coef i)).trans ((A.B.matrix_fld_12 ℓ _ _).trans
        ((A.B.IsPolynomialRingsExistsPred102 ℓ).mono ((matrix_le_lem_238 A _ _).trans (FilteredRingGrading.anti _ ?_)))))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨b, hb⟩ : u ^ G ∣ (-s) ^ (i : ℕ) :=
        (pow_dvd_pow_of_dvd (dvd_neg.2 hus) G).trans (pow_dvd_pow _ hi)
      rw [hb, core_arithmetic_eq_of_matrix_lem_816, Matrix.mul_assoc, A.B.op_mul, A.B.op_mul]
      refine le_sup_of_le_right (core_arithmetic_le_of_matrix_prime_lem_2 A ℓ _ ?_)
      rw [← A.B.op_mul]
      exact core_arithmetic_le_of_matrix_lem_60 A ℓ _ _
  have e0 : (E.convex_measure_eq_lem_120 (0, 1)).step ((E.PolynomialRingsNs1248 : ℝ) - j) =
      (E.polynomialRingsDef_1168 (j + 1)).map (matrixMatrixDef_262 A.F (WittSubspaceNs806.ev 0 (j + 1))) := by
    rw [CoreArithmeticFieldNs48.convex_measure_eq_lem_3294 E.toData2 h₀ j]
    congr 1
    simpa [matrixMatrixDef_262] using (ConvexMeasureNs2026.matrix_linear_eq_lem_11462 (Int.castRingHom A.F) ((0 : ℤ), (1 : ℤ)) (j + 1)).symm
  calc (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ ((E.convex_measure_eq_lem_120 (0, 1)).step ((E.PolynomialRingsNs1248 : ℝ) - j))) Y
      ≤ (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ ((E.convex_measure_eq_lem_120 (0, 1)).step ((E.PolynomialRingsNs1248 : ℝ) - j)))
          ((A.B.IsPolynomialRingsExistsPred102 ℓ (E.polynomialRingsDef_1168 (j + 1))).map (WittSubspaceNs806.ev 0 (j + 1))) +
        (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel ((A.B.IsPolynomialRingsExistsPred102 ℓ (E.polynomialRingsDef_1168 (j + 1))).map (WittSubspaceNs806.ev 0 (j + 1))) Y :=
        CoreArithmeticNs3730.convex_measure_le_lem_2974 _ _ _ _
    _ = A.B.matrixMatrixPrimeDef ℓ (WittSubspaceNs806.ev 0 (j + 1)) (E.polynomialRingsDef_1168 (j + 1)) := by
        rw [(A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.convex_measure_eq_zero_lem_766 key, add_zero, e0]
        rfl

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace WittSubspaceNs374

theorem sum_mem_lem_308 (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) {p : A.F × A.F} (hp : E.MatrixLinearNs2764 p) :
    norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 p).matrix_linear_eq_lem_3254 ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * E.PolynomialRingsNs1248), ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 (e + 1)) -
        (2 * E.PolynomialRingsNs1248 + 1) * ∑ v, (E.z v).integrable_integral_eq_of_tendsto_lem - E.PolynomialRingsNs1248 *
            (E.PolynomialRingsNs1248 + 1) * A.M.mass_2 - (∑ v, (E.z v).integrable_integral_eq_of_tendsto_lem) ^ 2 := by
  have a := ConvexMeasureNs2026.Data2.sum_mem_lem_1246 E.toData2 hp.1
  have b := ConvexMeasureNs2026.Data2.sum_eq_lem_2154 E.toData2 hp.1
  rw [ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 E.toData2 hp] at a b
  have hm : mass_2 (A.M.Sub Unit) = 1 := A.mass_2
  rw [FilteredRingGrading.convex_measure_eq_lem_4926 hm, b]
  linarith

theorem witt_subspace_eq_lem_2240 (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) {p p' : A.F × A.F} (hp : E.MatrixLinearNs2764 p)
    (hp' : E.MatrixLinearNs2764 p') :
    norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 p).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 p').matrix_linear_eq_lem_3254 := by
  rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 (E.convex_measure_eq_lem_120 p).matrix_linear_eq_lem_3254), ← Real.sqrt_sq (convex_measure_eq_zero_lem_728 (E.convex_measure_eq_lem_120 p').matrix_linear_eq_lem_3254),
    sum_mem_lem_308 A E hp, sum_mem_lem_308 A E hp']

end WittSubspaceNs374

open WittSubspaceNs374 in
theorem witt_subspace_lt_lem_108 (h_step_hyp_6654 : WittSubspaceNs334.CombinatoricsGraphNs806) (h_eq_hyp_4186 : WittSubspaceNs334.ConvexMeasureNs1670) : IsPrimeSumExistsPred4 := by
  intro A k R H N z C hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_eq_hyp_1778 : C.E.PolynomialRingsNs1248 = k * R := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, C.range]
  have hs0 : ∀ v, (0 : A.CoreArithmeticNs16) ≠ N v := fun v h => by
    have e : (0 : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have h_step_hyp_21498 : C.E.MatrixLinearNs2764 (0, 1) := by simpa using CoreArithmeticNs2226.CoreArithmeticNs606.IsTensorLiouvilleLtPred C hs0
  have matrix_log_supp_eq_lem : A.ConvexMeasureReductionNs2 (C.E.convex_measure_eq_lem_120 (0, 1)) := by
    simpa [ConvexMeasureReductionNs.CoreArithmeticNs2430.convex_measure_eq_lem_120] using CoreArithmeticNs2226.CoreArithmeticNs606.fin C hs0
  have matrix_linear_eq_of_mvpoly_poly_lem_206 : ConvexMeasureNs2026.ConvexMeasureNs836 (C.E.convex_measure_eq_lem_120 (0, 1)) (k * R) := by
    simpa [ConvexMeasureReductionNs.CoreArithmeticNs2430.convex_measure_eq_lem_120] using CoreArithmeticNs2226.CoreArithmeticNs606.abs_lt_lem_104 C hs0
  refine ⟨WittSubspaceNs334.sumPrimeDef_2 A C.E, ⟨fun ℓ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg,
      fun s => ?_⟩,
    fun q m => ?_⟩
  · refine (h_step_hyp_6654 A C.E h_step_hyp_21498 s).trans ?_
    have hD := A.convex_measure_eq_zero_lem_348 matrix_log_supp_eq_lem
    have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (2 * H * (k * R : ℝ)) := by
      have h := Real.log_natCast_nonneg (2 * H * (k * R))
      push_cast at h
      exact h
    simp only [logDef_84, C.convexMeasureDef_462, h_eq_hyp_1778, C.convex_measure_eq_lem_4866]
    push_cast
    nlinarith [mul_nonneg (sq_nonneg ((k : ℝ) * R)) diff_on_diff_exists_lem_8]
  have := Fact.mk q.2
  set u : ℤ := (((q : ℕ) ^ m : ℕ) : ℤ) with hu
  have submodule_abs_mem_lem_42 : (0 : ℤ) < u := by rw [hu]; exact_mod_cast pow_pos q.2.pos m
  have hvu : padicValInt q u = m := by rw [hu, padicValInt.of_nat, padicValNat.prime_pow]
  have artin_galois_eq_lem_9628 : ∀ v, (((q : ℕ) ^ m : ℕ) : A.CoreArithmeticNs16) ≠ N v := fun v h => by
    have e : (((q : ℕ) ^ m : ℕ) : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have h_eq_hyp_1732 : C.E.MatrixLinearNs2764 ((u : A.F), 1) := by simpa [hu] using CoreArithmeticNs2226.CoreArithmeticNs606.IsTensorLiouvilleLtPred C artin_galois_eq_lem_9628
  have e0 : C.convex_measure_eq_lem_120 0 = C.E.convex_measure_eq_lem_120 (0, 1) := by simp [ConvexMeasureReductionNs.CoreArithmeticNs2430.convex_measure_eq_lem_120]
  have e1 : C.convex_measure_eq_lem_120 ((q : ℕ) ^ m) = C.E.convex_measure_eq_lem_120 ((u : A.F), 1) := by simp [ConvexMeasureReductionNs.CoreArithmeticNs2430.convex_measure_eq_lem_120, hu]
  obtain ⟨z', abelianHeightsDef_16, IsPolynomialRingsIffPred36, -, mvpoly_poly_tot_deg_le_lem_236⟩ := A.convex_measure_exists_lem_386 matrix_log_supp_eq_lem (ConvexMeasureNs2026.ConvexMeasureNs836.computable_exists_lem_38 matrix_linear_eq_of_mvpoly_poly_lem_206) ((k : ℝ≥0)⁻¹)
  have h_step_hyp_39540 : ConvexMeasureNs2026.ConvexMeasureNs836 z' (R + 1) := by
    have e : ⌈(((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ)⌉₊ = R := by
      rw [show (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ) = R by push_cast; field_simp]
      exact Nat.ceil_natCast R
    rwa [e] at IsPolynomialRingsIffPred36
  have G := h_eq_hyp_4186 A C.E q h_step_hyp_21498 submodule_abs_mem_lem_42.ne' h_eq_hyp_1732 abelianHeightsDef_16 h_step_hyp_39540
  rw [hvu] at G
  push_cast at G
  have matrix_linear_le_lem_368 := ConvexMeasureNs2026.matrix_linear_le_lem_368 A.mass_2 C.E.toData2 hk 1 (by simp) (by simpa using h_step_hyp_21498) k (by simp)
    (by exact_mod_cast (show k ≠ 0 by omega)) z' (R + 1) h_step_hyp_39540
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
      neg_zero,
    NNReal.coe_natCast] at matrix_linear_le_lem_368
  have hm : mass_2 (A.M.Sub Unit) = 1 := A.mass_2
  have short := FilteredRingGrading.abs_le_lem_1176 hm z' ((k : ℝ≥0)⁻¹ • C.E.convex_measure_eq_lem_120 (0, 1))
  rw [FilteredRingGrading.abs_eq_lem_792] at short
  have IsPolynomialRingsExistsPred146 : 0 ≤ norm_integral_eq_of_measurable_lem (C.E.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 := convex_measure_eq_zero_lem_728 _
  have hQ : norm_integral_eq_of_measurable_lem (C.E.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 ^ 2 / k - 2 * norm_integral_eq_of_measurable_lem (C.E.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 ≤
      (C.E.h A.mass_2).matrixDef_630 1 z' (R + 1) - z'.integrable_integral_eq_of_tendsto_lem * ∑ v, (C.E.z v).integrable_integral_eq_of_tendsto_lem := by
    nlinarith [matrix_linear_le_lem_368, mul_le_mul_of_nonneg_right (short.trans mvpoly_poly_tot_deg_le_lem_236) IsPolynomialRingsExistsPred146]
  have hb : ((m : ℝ≥0) : ℝ) * ((norm_integral_eq_of_measurable_lem (C.E.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 / k) ^ 2 - 2 *
      (norm_integral_eq_of_measurable_lem (C.E.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 / k)) -
      2 * ((R : ℝ) + 1) * WittSubspaceNs334.sumPrimeDef_2 A C.E q / k ≤
      (A.mvpoly_poly_coeff_ne_zero_lem q).b ((k : ℝ≥0)⁻¹ • C.E.convex_measure_eq_lem_120 ((u : A.F), 1)) ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • z')) := by
    have h := (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_1024 (k : ℝ≥0)⁻¹ 0 (C.E.convex_measure_eq_lem_120 ((u : A.F), 1)) ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • z'))
    rw [FilteredRingGrading.convex_measure_eq_lem_2798, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, NNReal.coe_natCast]
    have hm1 := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) m)
    have hG := (sub_le_sub_right hm1 (2 * ((R : ℝ) + 1) * WittSubspaceNs334.sumPrimeDef_2 A C.E q)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have h_step_hyp_61424 : norm_integral_eq_of_measurable_lem ((k : ℝ≥0)⁻¹ • C.E.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem (C.E.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 / k := by
    rw [FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_lem_6884, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : norm_integral_eq_of_measurable_lem ((k : ℝ≥0)⁻¹ • C.E.convex_measure_eq_lem_120 ((u : A.F), 1)).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem (C.E.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 / k := by
    rw [FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_lem_6884, witt_subspace_eq_lem_2240 A C.E h_eq_hyp_1732 h_step_hyp_21498, NNReal.coe_inv,
        NNReal.coe_natCast,
      inv_mul_eq_div]
  have hX : norm_integral_eq_of_measurable_lem (C.E.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 / k ≤ R := by
    rw [div_le_iff₀ kpos]
    have h := ConvexMeasureNs118.convex_measure_le_lem_1234 hm (Nat.cast_nonneg _) (convex_measure_iff_lem_166.2 matrix_linear_eq_of_mvpoly_poly_lem_206)
    push_cast at h
    linarith
  have step := Arithmetic2.E.CoreArithmeticNs216.CombinatoricsGraphNs812.WittSubspaceNs528.polynomial_rings_eq_lem_2166 (A.mvpoly_poly_coeff_ne_zero_lem q) _ _ z' (m : ℝ≥0) _ _ h_step_hyp_61424 hX1 mvpoly_poly_tot_deg_le_lem_236 hb
  rw [NNReal.coe_natCast] at step
  rw [e0, e1]
  refine step.trans ?_
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have core_arithmetic_prop_lem_2620 : (m : ℝ) ^ 2 * (8 * (norm_integral_eq_of_measurable_lem (C.E.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 / k) + 4) +
      2 * m * (2 * ((R : ℝ) + 1) * WittSubspaceNs334.sumPrimeDef_2 A C.E q / k) ≤
      (m : ℝ) ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * WittSubspaceNs334.sumPrimeDef_2 A C.E q / k := by
    have h1 : (m : ℝ) ^ 2 * (8 * (norm_integral_eq_of_measurable_lem (C.E.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 / k) + 4) ≤
        (m : ℝ) ^ 2 * (8 * R + 4) := by gcongr
    have h2 : 2 * (m : ℝ) * (2 * ((R : ℝ) + 1) * WittSubspaceNs334.sumPrimeDef_2 A C.E q / k) =
        4 * m * (R + 1) * WittSubspaceNs334.sumPrimeDef_2 A C.E q / k := by ring
    linarith
  linarith [Real.sqrt_le_sqrt core_arithmetic_prop_lem_2620]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134

end

end
