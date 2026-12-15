module
public import Proofs.CoreArithmetic.FieldCoreArithmetic198
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure428Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleRingConvexMeasure370Part2
import Proofs.CoreArithmetic.TensorLiouvilleNs6AbsEq1348
import Proofs.CoreArithmetic.TensorLiouvilleNs6ArtinGaloisEq
import Proofs.MatrixLinear.TensorLiouvilleNs6CoreArithmeticEq
import Proofs.CoreArithmetic.TensorLiouvilleNs6CoreArithmeticEqPart2
import Proofs.MatrixLinear.PlacedTensorLiouvilleRingPolynomialRingsEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart59
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearLePart4
import Proofs.MatrixLinear.MatrixLinearNs938MatrixLinearEqPart2
import Proofs.MatrixLinear.PlacedTensorLiouvilleExtPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart41
import Proofs.WittSubspace.WittSubspaceNs806MatrixSumLePart2
import Proofs.WittSubspace.WittSubspaceNs806AbsLe760Part2

@[expose] public section

noncomputable section
open scoped ENNReal NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026 Polynomial

namespace TensorLiouvilleNs6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : TensorLiouvilleNs6 𝔽 O M P 𝔓)

theorem matrix_linear_finite_lem_6 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {z : M.F} {R : ℕ} (hz : ConvexMeasureNs836 z R) :
    (Set.range z.step).Finite := by
  classical
  refine ((Finset.Icc (-(R : ℤ)) (R + 1)).image fun i : ℤ => z.step (i : ℝ)).finite_toSet.subset ?_
  rintro _ ⟨a, rfl⟩
  simp only [Finset.coe_image, Finset.coe_Icc, Set.mem_image, Set.mem_Icc]
  rw [hz.1 a]
  by_cases h1 : ⌈a⌉ ≤ -(R : ℤ)
  · refine ⟨-(R : ℤ), ⟨le_rfl, by omega⟩, ?_⟩
    have hle : ((⌈a⌉ : ℤ) : ℝ) ≤ ((-(R : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1
    have e1 : z.step (((-(R : ℤ)) : ℤ) : ℝ) = ⊤ := by simpa using hz.2.1
    rw [e1]
    exact (top_le_iff.1 (e1 ▸ z.anti hle)).symm
  by_cases h2 : (R : ℤ) + 1 ≤ ⌈a⌉
  · refine ⟨(R : ℤ) + 1, ⟨by omega, le_rfl⟩, ?_⟩
    have hle : (((R : ℤ) + 1 : ℤ) : ℝ) ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast h2
    have e1 : z.step ((((R : ℤ) + 1 : ℤ)) : ℝ) = ⊥ := by simpa using hz.2.2
    rw [e1]
    exact (le_bot_iff.1 (e1 ▸ z.anti hle)).symm
  · exact ⟨⌈a⌉, ⟨by omega, by omega⟩, rfl⟩

theorem padic_val_le_lem_30 {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) {s u : O} (artin_galois_eq_lem_9628 : s ≠ u) (hP : s - u ∈ 𝔓)
    {z : M.F} {R : ℕ} (hz : ConvexMeasureNs836 z R) :
    (B.val (s - u) : ℝ) * (𝔟.matrixDef_630 (toF (coreArithmeticDef_198 u)) z R - z.integrable_integral_eq_of_tendsto_lem * 𝔟.artinGaloisDef_56 - B.IsConvexMeasureLePred90 𝔟 s (2 * R)) ≤
      B.T.convexMeasureDef_562 (B.IsPolynomialRingsExistsPred102 (𝔟.convex_measure_eq_lem_120 (algebraMap O 𝔽 s, 1))) (B.norm_iff_lem.nu_2 ((B.val (s - u) : ℝ≥0) • z)).pt.1 := by
  classical
  set T := B.T with hT
  set n := 2 * R with hn
  set w : ℕ := B.val (s - u) with h_step_hyp_24272
  set artinGaloisDef_94 : ℝ≥0 := (w : ℝ≥0) with matrix_linear_lt_lem_254
  have h_step_hyp_39262 : s - u ≠ 0 := sub_ne_zero.2 artin_galois_eq_lem_9628
  have hw1 : 1 ≤ w := by
    have h := (B.matrix_linear_prop_lem_254 (s - u) h_step_hyp_39262 1).1 (by rw [pow_one]; exact hP)
    exact h
  set I := B.IsPolynomialRingsExistsPred102 (𝔟.convex_measure_eq_lem_120 (algebraMap O 𝔽 s, 1)) with hI
  have hp : (algebraMap O 𝔽 s, (1 : 𝔽)) ≠ 0 := by simp [Prod.ext_iff]
  have hpure := B.prop_fld_224 (𝔟.convex_measure_eq_lem_120 (algebraMap O 𝔽 s, 1))
  have hrk : T.artinGaloisDef_56 I = 𝔟.artinGaloisDef_56 := by rw [hpure.2, MatrixLinearNs1896.convex_measure_ne_zero_lem_90 𝔟 hp]
  have h_eq_hyp_1614 : I ≤ T.o.pow Unit := hpure.1.2.1
  have hg : (toF (coreArithmeticDef_198 u) : Matrix (Fin 2) (Fin 2) 𝔽).det ≠ 0 := by
    simp [coreArithmeticDef_198, Matrix.det_fin_two]
  set h_step_hyp_52500 : M.Sub (Fin n) := 𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (toF (coreArithmeticDef_198 u)) n with h_step_hyp_43610
  have hN : h_step_hyp_52500.map (ConvexMeasureNs2026.matrixCoeffDef_6 (Polynomial.X : 𝔽[X]) n n) ≤ h_step_hyp_52500 := MatrixLinearNs1896.matrix_le_lem_232 𝔟 hg Polynomial.X n
  have h_step_hyp_31016 : ConvexMeasureNs826.matrixLinearDef_900 h_step_hyp_52500 = n * 𝔟.artinGaloisDef_56 := MatrixLinearNs1896.convex_measure_eq_lem_3672 𝔟 hg n
  have hfin : (Set.range z.step).Finite := matrix_linear_finite_lem_6 hz
  let U : ℕ → M.Sub Unit := fun i => z.step ((R : ℝ) - (i : ℝ))
  have mono : Monotone U := by
    intro i j hij
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact z.anti (by linarith)
  have top : U n = ⊤ := by
    have hc : (R : ℝ) - ((2 * R : ℕ) : ℝ) = -(R : ℝ) := by push_cast; ring
    simp only [U, hn, hc]
    exact hz.2.1
  have hqr : ((artinGaloisDef_94 : ℝ≥0) : ℝ) = (w : ℝ) := by simp [matrix_linear_lt_lem_254]
  set N := T.tensorPower ((R : ℝ) * (artinGaloisDef_94 : ℝ)) (B.norm_iff_lem.val_fld_6074 (artinGaloisDef_94 • z)).pt.1 with h_step_hyp_57466
  have hnq : ∀ i : ℕ, T.tensorPower ((i * w : ℕ) : ℝ) (B.IsPolynomialRingsExistsPred102 (U i)) ≤ N := by
    intro i
    have h' := WittSubspaceNs806.witt_subspace_le_lem_42 B.norm_iff_lem hfin artinGaloisDef_94 (R : ℝ) (i : ℝ)
    have e : ((i * w : ℕ) : ℝ) = (i : ℝ) * (artinGaloisDef_94 : ℝ) := by rw [hqr]; push_cast; ring
    rw [e]
    exact h'
  set Y := T.tensorPower ((n * w : ℕ) : ℝ) (T.o.pow Unit) with h_step_hyp_54166
  have h_eq_zero_hyp_34 : Y ≤ N := by
    have h' := hnq n
    rwa [top, B.core_arithmetic_eq_lem_14748] at h'
  have core_arithmetic_eq_lem_23628 := B.padic_val_prop_lem h_step_hyp_39262 mono top hnq hN
  set abelianHeightsDef_156 := B.polynomial_rings_le_of_nat_deg_lem (ConvexMeasureNs2026.matrixDef_770 (s - u, 1) n) (B.IsPolynomialRingsExistsPred102 h_step_hyp_52500) with h_step_hyp_25070
  have key : ∀ e : ℕ, T.rel I N ≤ (w : ENNReal) *
      T.rel I (B.polynomial_rings_le_of_nat_deg_lem (ConvexMeasureNs2026.matrixDef_770 (s, 1) e) (B.IsPolynomialRingsExistsPred102 (𝔟.b e)) ⊔ T.tensorPower (2 * R) I) + T.rel abelianHeightsDef_156 N := by
    intro e
    set F' : Matrix (Fin e) (Fin e) O := ConvexMeasureNs2026.matrixDef_736 !![1, u; 0, 1] e with hF'
    set G' : M.Sub (Fin e) := (𝔟.b e).map (toF F') with hG'
    have h_step_hyp_62446 : toF F' = ConvexMeasureNs2026.matrixDef_736 ((!![1, u; 0, 1] : Matrix (Fin 2) (Fin 2) O).map (algebraMap O 𝔽)) e :=
      ConvexMeasureNs2026.polynomial_rings_eq_of_matrix_lem_174 (algebraMap O 𝔽) _ e
    have mvpoly_poly_tot_deg_le_lem_206 : ((!![1, u; 0, 1] : Matrix (Fin 2) (Fin 2) O).map (algebraMap O 𝔽)) *
        (toF (coreArithmeticDef_198 u) : Matrix (Fin 2) (Fin 2) 𝔽) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [coreArithmeticDef_198, Matrix.mul_apply, Fin.sum_univ_two]
    have h_step_hyp_16948 : G'.map (ConvexMeasureNs2026.matrixDef_736 (toF (coreArithmeticDef_198 u)) e) = 𝔟.b e := by
      rw [hG', h_step_hyp_62446, CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← ConvexMeasureNs2026.polynomial_rings_eq_of_matrix_lem_104, mvpoly_poly_tot_deg_le_lem_206, ConvexMeasureNs2026.matrix_det_coeff_ne_zero_lem, CoreArithmeticNs170.Sub.matrix_eq_lem]
    have matrix_eq_zero_lem_168 : G'.map (ConvexMeasureNs2026.trunc 𝔽 n e) ≤ h_step_hyp_52500 := by
      have h_le_hyp_14222 : G' ≤ (𝔟.b e).tensorLiouvilleDef_10 (ConvexMeasureNs2026.matrixDef_736 (toF (coreArithmeticDef_198 u)) e) := by
        rw [← CoreArithmeticNs170.Sub.matrix_iff_lem_18, h_step_hyp_16948]
      exact le_trans (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ h_le_hyp_14222) (le_iSup (fun e' =>
        ((𝔟.b e').tensorLiouvilleDef_10 (ConvexMeasureNs2026.matrixDef_736 (toF (coreArithmeticDef_198 u)) e')).map (ConvexMeasureNs2026.trunc 𝔽 n e')) e)
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ConvexMeasureNs2026.matrixDef_770 (s - u, 1) e * F' = ConvexMeasureNs2026.matrixDef_770 (s, 1) e := by
      rw [hF', ConvexMeasureNs2026.polynomial_rings_eq_of_matrix_lem_176]
      congr 1
      simp
    have h2 : B.polynomial_rings_le_of_nat_deg_lem (ConvexMeasureNs2026.matrixDef_770 (s, 1) e) (B.IsPolynomialRingsExistsPred102 (𝔟.b e)) ≤ B.polynomial_rings_le_of_nat_deg_lem (ConvexMeasureNs2026.matrixDef_770 (s - u, 1) e) (B.IsPolynomialRingsExistsPred102 G') := by
      rw [← matrix_linear_eq_of_mvpoly_poly_lem_12, ← B.core_arithmetic_eq_of_matrix_prime_lem_16]
      exact (B.matrix_le_lem_250 _).monotone_l (B.convex_measure_eq_of_matrix_lem_88 F' (𝔟.b e))
    have h3 := B.padic_val_le_lem_6 h_step_hyp_39262 matrix_eq_zero_lem_168
    set h_eq_hyp_5836 := B.polynomial_rings_le_of_nat_deg_lem (ConvexMeasureNs2026.matrixDef_770 (s, 1) e) (B.IsPolynomialRingsExistsPred102 (𝔟.b e)) with h_diff_on_diff_hyp_14
    have h_mem_hyp_1762 : h_eq_hyp_5836 ∈ T.C Unit := B.prop_fld_2064 _ _ (B.prop_fld_224 (𝔟.b e)).1.1
    have t1 : T.rel I N ≤ T.rel I (h_eq_hyp_5836 ⊔ T.tensorPower ((w : ℕ) * (2 * R : ℝ)) I) +
        T.rel (h_eq_hyp_5836 ⊔ T.tensorPower ((w : ℕ) * (2 * R : ℝ)) I) N :=
      CoreArithmeticNs3730.convex_measure_le_lem_2974 _ _ _ _
    have h_step_hyp_45530 : T.tensorPower ((w : ℕ) * (2 * R : ℝ)) I ≤ N := by
      refine le_trans ?_ h_eq_zero_hyp_34
      have e1 : ((w : ℕ) : ℝ) * (2 * R : ℝ) = ((n * w : ℕ) : ℝ) := by
        rw [hn]; push_cast; ring
      rw [h_step_hyp_54166, e1]
      exact (T.submodule_abs_le_lem_32 _ hpure.1.1 T.convex_measure_le_lem_3976).2 h_eq_hyp_1614
    have t2 : T.rel (h_eq_hyp_5836 ⊔ T.tensorPower ((w : ℕ) * (2 * R : ℝ)) I) N ≤ T.rel abelianHeightsDef_156 N := by
      calc _ ≤ T.rel h_eq_hyp_5836 N + T.rel (T.tensorPower ((w : ℕ) * (2 * R : ℝ)) I) N := by
            simpa using MatrixLinearNs938.core_arithmetic_le_lem_1324 _ h_eq_hyp_5836 N _ N
        _ = T.rel h_eq_hyp_5836 N := by rw [T.convex_measure_eq_zero_lem_766 h_step_hyp_45530, add_zero]
        _ ≤ T.rel (abelianHeightsDef_156 ⊔ Y) N := MatrixLinearNs938.convex_measure_le_lem_2076 _ (h2.trans h3) N
        _ ≤ T.rel abelianHeightsDef_156 N + T.rel Y N := by simpa using MatrixLinearNs938.core_arithmetic_le_lem_1324 _ abelianHeightsDef_156 N Y N
        _ = T.rel abelianHeightsDef_156 N := by rw [T.convex_measure_eq_zero_lem_766 h_eq_zero_hyp_34, add_zero]
    have matrix_linear_le_lem_2088 := WittSubspaceNs806.witt_subspace_le_lem_8 (T := T) hpure.1.1 h_mem_hyp_1762 (by positivity : (0 : ℝ) ≤ 2 * R) w
    calc T.rel I N ≤ _ := t1
      _ ≤ _ := add_le_add matrix_linear_le_lem_2088 t2
      _ = _ := rfl
  have h_le_hyp_6704 : 0 ≤ 𝔟.artinGaloisDef_56 := by rw [← hrk]; exact ENNReal.toReal_nonneg
  set wr : ℝ := (w : ℝ) with hwr
  have h_lt_hyp_888 : 0 < wr := by rw [hwr]; exact_mod_cast hw1
  set h_eq_hyp_2464 := ConvexMeasureNs826.matrixLinearDef_900 (h_step_hyp_52500 ⊓ ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun j : Fin n => U j) with h_step_hyp_28068
  have h_step_hyp_38460 : T.rel abelianHeightsDef_156 N ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_self_add core_arithmetic_eq_lem_23628)
  have h_step_hyp_62182 : (T.rel abelianHeightsDef_156 N).toReal ≤ wr * (2 * R * 𝔟.artinGaloisDef_56 - h_eq_hyp_2464) := by
    have e2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top core_arithmetic_eq_lem_23628
    rw [ENNReal.toReal_add h_step_hyp_38460 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at e2
    have hn' : (n : ℝ) = 2 * R := by rw [hn]; push_cast; ring
    rw [h_step_hyp_31016, hn'] at e2
    have h1 := le_max_left (wr * h_eq_hyp_2464) 0
    have h2 : max (wr * (2 * R * 𝔟.artinGaloisDef_56)) 0 = wr * (2 * R * 𝔟.artinGaloisDef_56) := max_eq_left (by positivity)
    rw [h2] at e2
    nlinarith
  have h_abs_hyp_36 : ∀ e : ℕ, ((T.rel I N).toReal - wr * (2 * R * 𝔟.artinGaloisDef_56 - h_eq_hyp_2464)) / wr ≤
      (T.rel I (B.polynomial_rings_le_of_nat_deg_lem (ConvexMeasureNs2026.matrixDef_770 (s, 1) e) (B.IsPolynomialRingsExistsPred102 (𝔟.b e)) ⊔ T.tensorPower (2 * R) I)).toReal := by
    intro e
    have hte : T.rel I (B.polynomial_rings_le_of_nat_deg_lem (ConvexMeasureNs2026.matrixDef_770 (s, 1) e) (B.IsPolynomialRingsExistsPred102 (𝔟.b e)) ⊔ T.tensorPower (2 * R) I) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (MatrixLinearNs938.convex_measure_le_lem_3936 _ _ le_sup_right)
      have h' := WittSubspaceNs806.witt_subspace_eq_lem_1408 (T := T) hpure.1 (bot_le : (⊥ : T.Sub Unit) ≤ I)
        (by positivity : (0 : ℝ) ≤ 2 * R)
      rw [bot_sup_eq, T.convex_measure_eq_zero_lem_766 bot_le, add_zero] at h'
      rw [h']
      exact ENNReal.ofReal_ne_top
    have hm : (w : ENNReal) *
        T.rel I (B.polynomial_rings_le_of_nat_deg_lem (ConvexMeasureNs2026.matrixDef_770 (s, 1) e) (B.IsPolynomialRingsExistsPred102 (𝔟.b e)) ⊔ T.tensorPower (2 * R) I) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hte
    have hk := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hm, h_step_hyp_38460⟩) (key e)
    rw [ENNReal.toReal_add hm h_step_hyp_38460, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hk
    rw [div_le_iff₀ h_lt_hyp_888, mul_comm]
    linarith
  have hτ : ((T.rel I N).toReal - wr * (2 * R * 𝔟.artinGaloisDef_56 - h_eq_hyp_2464)) / wr ≤ B.IsConvexMeasureLePred90 𝔟 s (2 * R) :=
    le_ciInf h_abs_hyp_36
  have hτ' : (T.rel I N).toReal ≤ wr * (2 * R * 𝔟.artinGaloisDef_56 - h_eq_hyp_2464) + wr * B.IsConvexMeasureLePred90 𝔟 s (2 * R) := by
    rw [div_le_iff₀ h_lt_hyp_888] at hτ
    linarith [mul_comm (B.IsConvexMeasureLePred90 𝔟 s (2 * R)) wr]
  have hb : ((R : ℝ) - z.integrable_integral_eq_of_tendsto_lem) * (artinGaloisDef_94 : ℝ) * T.artinGaloisDef_56 I - (T.rel I N).toReal ≤
      T.convexMeasureDef_562 I (B.norm_iff_lem.nu_2 (artinGaloisDef_94 • z)).pt.1 := WittSubspaceNs806.witt_subspace_le_lem_68 B.norm_iff_lem hpure.1 z artinGaloisDef_94 (R : ℝ)
  rw [hqr, hrk] at hb
  have hcon : 𝔟.matrixDef_630 (toF (coreArithmeticDef_198 u)) z R = h_eq_hyp_2464 - R * 𝔟.artinGaloisDef_56 := rfl
  show wr * (𝔟.matrixDef_630 (toF (coreArithmeticDef_198 u)) z R - z.integrable_integral_eq_of_tendsto_lem * 𝔟.artinGaloisDef_56 - B.IsConvexMeasureLePred90 𝔟 s (2 * R)) ≤
    T.convexMeasureDef_562 I (B.norm_iff_lem.nu_2 (artinGaloisDef_94 • z)).pt.1
  rw [hcon]
  calc wr * (h_eq_hyp_2464 - R * 𝔟.artinGaloisDef_56 - z.integrable_integral_eq_of_tendsto_lem * 𝔟.artinGaloisDef_56 - B.IsConvexMeasureLePred90 𝔟 s (2 * R))
      = ((R : ℝ) - z.integrable_integral_eq_of_tendsto_lem) * wr * 𝔟.artinGaloisDef_56 -
          (wr * (2 * R * 𝔟.artinGaloisDef_56 - h_eq_hyp_2464) + wr * B.IsConvexMeasureLePred90 𝔟 s (2 * R)) := by ring
    _ ≤ ((R : ℝ) - z.integrable_integral_eq_of_tendsto_lem) * wr * 𝔟.artinGaloisDef_56 - (T.rel I N).toReal := by linarith
    _ ≤ _ := hb

end TensorLiouvilleNs6
end AnalyticZeroFree.Field
