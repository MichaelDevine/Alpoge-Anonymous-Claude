module
public import Proofs.ConvexMeasure.FieldConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2216CoreArithmeticEq
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart12
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure366Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleDetNeZeroPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1972Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCutIntegrableEq96

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

theorem convex_measure_prop_lem_480 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {z : M.F} {n : ℕ}
    (hlo : z.step (-(n : ℝ)) = ⊤) (hhi : z.step (n : ℝ) = ⊥) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ConvexMeasureNs836 (convexMeasureDef_366 z θ) n := by
  obtain ⟨h0, h1⟩ := hθ
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [convex_measure_eq_lem_932, convex_measure_eq_lem_932, Int.ceil_intCast]
  · rw [convex_measure_eq_lem_932]
    have hc : ((⌈(-(n : ℝ))⌉ : ℤ) : ℝ) = -(n : ℝ) := by
      rw [show (-(n : ℝ)) = (((-(n : ℤ)) : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    have hle : ((⌈(-(n : ℝ))⌉ : ℤ) : ℝ) - θ ≤ -(n : ℝ) := by rw [hc]; linarith
    have := z.anti hle
    rw [hlo] at this
    exact top_unique this
  · rw [convex_measure_eq_lem_932]
    have hc : ((⌈((n : ℝ) + 1)⌉ : ℤ) : ℝ) = (n : ℝ) + 1 := by
      rw [show ((n : ℝ) + 1) = (((n + 1 : ℤ)) : ℝ) by push_cast; ring, Int.ceil_intCast]
    have hle : (n : ℝ) ≤ ((⌈((n : ℝ) + 1)⌉ : ℤ) : ℝ) - θ := by rw [hc]; linarith
    have := z.anti hle
    rw [hhi] at this
    exact bot_unique this

theorem integrable_eq_of_matrix_det_lem {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (𝔟 : MatrixLinearNs1896 M)
    {G : Matrix (Fin 2) (Fin 2) K} (hG : G.det ≠ 0) (z : M.F) :
    IntervalIntegrable (fun θ => 𝔟.convex_measure_le_lem_46 G (convexMeasureDef_366 z θ)) MeasureTheory.volume 0 1 := by
  obtain ⟨v, a, core_arithmetic_eq_lem_15176⟩ : ∃ v : OnePoint K, ∃ a : K, G 0 = a • matrixDef_26 v 0 := by
    by_cases h0 : G 0 0 = 0
    · refine ⟨OnePoint.infty, G 0 1, ?_⟩
      ext j
      fin_cases j <;> simp [matrixDef_26, h0]
    · refine ⟨((-(G 0 1 / G 0 0) : K) : OnePoint K), G 0 0, ?_⟩
      ext j
      fin_cases j <;> simp [matrixDef_26]
      field_simp
  have h_step_hyp_42908 : (matrixDef_26 v).det ≠ 0 := by rw [det_ne_zero_lem_108]; exact one_ne_zero
  have e : (fun θ => 𝔟.convex_measure_le_lem_46 G (convexMeasureDef_366 z θ)) = fun θ => 𝔟.convex_measure_le_lem_46 (matrixDef_26 v) (ConvexMeasureNs948.convexMeasureDef_366 θ z) := by
    funext θ
    exact MatrixLinearNs1896.matrix_linear_eq_of_matrix_det_lem_120 h_step_hyp_42908 𝔟 hG core_arithmetic_eq_lem_15176 _
  rw [e]
  exact ConvexMeasureNs948.integrable_eq_lem_234 𝔟 v z

theorem convex_measure_prop_of_matrix_det_lem_4 {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {g : Matrix (Fin 2) (Fin 2) O}
    (hg : g.det = 1) : (toF (𝔽 := 𝔽) g).det ≠ 0 := by
  have h := (algebraMap O 𝔽).map_det g
  rw [hg, map_one] at h
  rw [show toF (𝔽 := 𝔽) g = (algebraMap O 𝔽).mapMatrix g from rfl, ← h]
  exact one_ne_zero

namespace CoreArithmeticNs2216
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}
  (Z : CoreArithmeticNs2216 B ι R)

theorem matrix_det_le_lem_38 (z : M.F) (θ : ℝ) : Z.primeDef_126 (convexMeasureDef_366 z θ) = convexMeasureDef_366 (Z.primeDef_126 z) θ := by
  apply FilteredRingGrading.ext
  funext a
  rw [convex_measure_eq_lem_2754, convex_measure_eq_lem_932, convex_measure_eq_lem_932, convex_measure_eq_lem_2754]

theorem convex_measure_le_of_matrix_det_lem_8 {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (PrimeZmodPrimeStruct P)} (hgx : g.map ι = matrixDef_26 x) {z : M.F} {n : ℕ} (hlo : z.step (-(n : ℝ)) = ⊤)
    (hhi : z.step (n : ℝ) = ⊥) {q : ℕ} (hq : 2 * n ≤ q) :
    𝔟.convex_measure_le_lem_46 (toF g) z ≤ (Z.coreArithmeticDef_2102 𝔟).convex_measure_le_lem_46 (matrixDef_26 x) (Z.primeDef_126 z) + Z.nat_deg_exists_lem 𝔟 x q := by
  have h_eq_hyp_4166 := convex_measure_prop_of_matrix_det_lem_4 (𝔽 := 𝔽) hg
  have hdx : (matrixDef_26 x).det ≠ 0 := by rw [det_ne_zero_lem_108]; exact one_ne_zero
  have hi1 := integrable_eq_of_matrix_det_lem 𝔟 h_eq_hyp_4166 z
  have norm_le_lem_352 := integrable_eq_of_matrix_det_lem (Z.coreArithmeticDef_2102 𝔟) hdx (Z.primeDef_126 z)
  have matrix_linear_exists_lem_288 : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 𝔟.convex_measure_le_lem_46 (toF g) (convexMeasureDef_366 z θ) ≤
      (Z.coreArithmeticDef_2102 𝔟).convex_measure_le_lem_46 (matrixDef_26 x) (convexMeasureDef_366 (Z.primeDef_126 z) θ) + Z.nat_deg_exists_lem 𝔟 x q := by
    intro θ hθ
    have hz := convex_measure_prop_lem_480 hlo hhi hθ
    have hz' := Z.core_arithmetic_eq_lem_15428 hz
    rw [Z.matrix_det_le_lem_38] at hz'
    have hs := Z.convex_measure_le_of_matrix_det_lem_18 h hg hgx hz hq
    rw [Z.matrix_det_le_lem_38] at hs
    rw [MatrixLinearNs1896.matrix_linear_eq_lem_8522 h_eq_hyp_4166 𝔟 hz, MatrixLinearNs1896.matrix_linear_eq_lem_8522 hdx (Z.coreArithmeticDef_2102 𝔟) hz']
    exact hs
  have hmono := intervalIntegral.integral_mono_on zero_le_one hi1 (norm_le_lem_352.add intervalIntegrable_const) matrix_linear_exists_lem_288
  rw [intervalIntegral.integral_add norm_le_lem_352 intervalIntegrable_const, intervalIntegral.integral_const] at hmono
  rw [MatrixLinearNs1896.integral_eq_lem_246 h_eq_hyp_4166 𝔟 z, MatrixLinearNs1896.integral_eq_lem_246 hdx (Z.coreArithmeticDef_2102 𝔟) (Z.primeDef_126 z)]
  simpa using hmono

theorem convex_measure_le_of_matrix_det_lem_2 (c : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (PrimeZmodPrimeStruct P)} (hgx : g.map ι = matrixDef_26 x) {z : M.F} {n : ℕ} (hlo : z.step (-(n : ℝ)) = ⊤)
    (hhi : z.step (n : ℝ) = ⊥) {q : ℕ} (hq : 2 * (n + 2) ≤ q) :
    c.convex_measure_le_lem_46 (toF g) z ≤ (Z.coreArithmeticDef_1148 c).convex_measure_le_lem_46 (matrixDef_26 x) (Z.primeDef_126 z) + Z.CoreArithmeticNs28 c x q := by
  have h_eq_hyp_4166 := convex_measure_prop_of_matrix_det_lem_4 (𝔽 := 𝔽) hg
  have hdx : (matrixDef_26 x).det ≠ 0 := by rw [det_ne_zero_lem_108]; exact one_ne_zero
  have hq' : 2 * n ≤ q := by omega
  have hF : MeasureTheory.Integrable fun a =>
      (c.step a).convex_measure_le_lem_46 (toF g) z - if a < 0 then z.integrable_integral_eq_of_tendsto_lem else 0 :=
    ConvexMeasureNs168.integrable_supp_integral_eq_lem c (fun 𝔟 => 𝔟.convex_measure_le_lem_46 (toF g) z)
      (by rw [MatrixLinearNs1896.matrix_linear_eq_lem_1028 h_eq_hyp_4166, ConvexMeasureNs2080.convex_measure_eq_zero_lem_618])
      (by rw [MatrixLinearNs1896.matrix_linear_eq_lem_1028 h_eq_hyp_4166, FilteredRingGrading.convex_measure_eq_lem_2104])
  have hG : MeasureTheory.Integrable fun a =>
      ((Z.coreArithmeticDef_1148 c).step a).convex_measure_le_lem_46 (matrixDef_26 x) (Z.primeDef_126 z) - if a < 0 then (Z.primeDef_126 z).integrable_integral_eq_of_tendsto_lem else 0 :=
    ConvexMeasureNs168.integrable_supp_integral_eq_lem (Z.coreArithmeticDef_1148 c) (fun 𝔟 => 𝔟.convex_measure_le_lem_46 (matrixDef_26 x) (Z.primeDef_126 z))
      (by rw [MatrixLinearNs1896.matrix_linear_eq_lem_1028 hdx, ConvexMeasureNs2080.convex_measure_eq_zero_lem_618])
      (by rw [MatrixLinearNs1896.matrix_linear_eq_lem_1028 hdx, FilteredRingGrading.convex_measure_eq_lem_2104])
  have hO := Z.integrable_eq_of_zmod_lem c x q
  have hm : (Z.primeDef_126 z).integrable_integral_eq_of_tendsto_lem = z.integrable_integral_eq_of_tendsto_lem := (Z.convex_measure_eq_lem_1674 z).1
  have matrix_linear_exists_lem_288 : ∀ a, ((c.step a).convex_measure_le_lem_46 (toF g) z - if a < 0 then z.integrable_integral_eq_of_tendsto_lem else 0) ≤
      (((Z.coreArithmeticDef_1148 c).step a).convex_measure_le_lem_46 (matrixDef_26 x) (Z.primeDef_126 z) - if a < 0 then (Z.primeDef_126 z).integrable_integral_eq_of_tendsto_lem else 0) +
        Z.nat_deg_exists_lem (c.step a) x q := by
    intro a
    have hs := Z.convex_measure_le_of_matrix_det_lem_8 (c.deg a) hg hgx hlo hhi hq'
    have hst : (Z.coreArithmeticDef_1148 c).step a = Z.coreArithmeticDef_2102 (c.step a) := rfl
    rw [hst, hm]
    split_ifs <;> linarith
  calc c.convex_measure_le_lem_46 (toF g) z = ∫ a, ((c.step a).convex_measure_le_lem_46 (toF g) z - if a < 0 then z.integrable_integral_eq_of_tendsto_lem else 0) := rfl
    _ ≤ ∫ a, ((((Z.coreArithmeticDef_1148 c).step a).convex_measure_le_lem_46 (matrixDef_26 x) (Z.primeDef_126 z) -
          if a < 0 then (Z.primeDef_126 z).integrable_integral_eq_of_tendsto_lem else 0) + Z.nat_deg_exists_lem (c.step a) x q) :=
        MeasureTheory.integral_mono hF (hG.add hO) matrix_linear_exists_lem_288
    _ = (Z.coreArithmeticDef_1148 c).convex_measure_le_lem_46 (matrixDef_26 x) (Z.primeDef_126 z) + Z.CoreArithmeticNs28 c x q := by
        rw [MeasureTheory.integral_add hG hO]; rfl

end CoreArithmeticNs2216

end AnalyticZeroFree.Field
