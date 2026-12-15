module
public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.CoreArithmetic.FilterPolynomialRingsExists
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.FilterLogExists50
public import Proofs.ConvexMeasure.ConvexMeasureNs430ConvexMeasureLe
public import Proofs.ConvexMeasure.FilterConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1728ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs582InjZmodEq
public import Proofs.ConvexMeasure.ConvexMeasureNs840LogLeInj
public import Proofs.ConvexMeasure.ConvexMeasureNs2070ConvexMeasureLe
public import Proofs.CoreArithmetic.AnalyticZeroFreeArtinGaloisLe
public import Proofs.ConvexMeasure.FilterConvexMeasureLePart3
public import Proofs.ConvexMeasure.FilterMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section


namespace ArtinDedekindLSeries.Filter.CoreArithmeticNs3658

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ : Type} [Fintype Γ]

theorem convex_measure_eq_zero_lem_1042 {X : towerBound → Γ} {B : WittSubspaceNs122} (hB : B.Is X) : IsMvpolyPolyIdealEqZeroPred12 W X = B.top W := by
  unfold IsMvpolyPolyIdealEqZeroPred12 WittSubspaceNs122.top
  rw [show Setoid.ker X = B.polynomialRingsDef_42 from hB]

theorem convex_measure_eq_zero_lem_452 (B : WittSubspaceNs122) (θ : ℝ≥0) : θ • B.top W ⊞₂ θ • B.mvpoly_poly_eq_lem_14 W = 0 := by
  rw [← convex_measure_eq_lem_5054, convex_measure_eq_lem_5090, ConvexMeasureNs878.convex_measure_eq_zero_lem_12, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2]

theorem matrix_linear_prop_lem_2034 {n n' z : W.M.F} (h : CoreArithmeticNs3666.ConvexMeasureNs1122 n n' z) (θ : ℝ≥0) : CoreArithmeticNs3666.ConvexMeasureNs1122 (θ • n) (θ • n') z := by
  unfold CoreArithmeticNs3666.ConvexMeasureNs1122 at *
  rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, ← mul_add, h, mul_zero]

theorem convex_measure_le_lem_792 {n n' z : W.M.F} (h : CoreArithmeticNs3666.ConvexMeasureNs1122 n n' z) (a : ℝ≥0) : ConvexMeasureNs1122 n n' (a • z) := by
  unfold CoreArithmeticNs3666.ConvexMeasureNs1122 at *
  rw [convex_measure_eq_lem_1146, convex_measure_eq_lem_1146, ← mul_add, h, mul_zero]

theorem convex_measure_prop_lem_1020 {m : ℕ} {K K' : ℝ} {Q : Fin (m + 1) → ℕ} (h : ConvexMeasureNs1216 K Q) (hK' : 0 ≤ K') (hK : K' ≤ K) :
    ConvexMeasureNs1216 K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (h i)
  exact mul_le_mul_of_nonneg_left hK (by positivity)

variable [W.IsDense]

theorem convex_measure_eq_lem_3950 {X : towerBound → Γ} {B : WittSubspaceNs122} (hB : B.Is X) {y : W.M.F} (hy : ConvexMeasureConeNs2 X y) (θ : ℝ≥0) :
    (y ⊞₂ θ • B.mvpoly_poly_eq_lem_14 W) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W X = y := by
  have h_mem_hyp_1824 : B.ArtinGaloisNs2186 y := ConvexMeasureConeNs2.on hy (show B.polynomialRingsDef_42 ≤ Setoid.ker X from le_of_eq (show Setoid.ker X = B.polynomialRingsDef_42 from hB).symm)
  have h0 : θ • B.top W ⊞₂ θ • B.mvpoly_poly_eq_lem_14 W = 0 := convex_measure_eq_zero_lem_452 B θ
  have hy' : CoreArithmeticNs3666.ConvexMeasureNs1122 (θ • B.top W) (θ • B.mvpoly_poly_eq_lem_14 W) y := matrix_linear_prop_lem_2034 (ConvexMeasureNs878.convex_measure_eq_zero_lem_62 h_mem_hyp_1824) θ
  have hn : CoreArithmeticNs3666.ConvexMeasureNs1122 (θ • B.top W) (θ • B.mvpoly_poly_eq_lem_14 W) (θ • B.mvpoly_poly_eq_lem_14 W) :=
    convex_measure_le_lem_792 (matrix_linear_prop_lem_2034 (ConvexMeasureNs878.convex_measure_eq_zero_lem_62 (WittSubspaceNs122.matrix_linear_eq_lem_3086 (W := W) B).2) θ) θ
  rw [convex_measure_eq_zero_lem_1042 hB, CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 h0 hy' hn, ← convex_measure_eq_lem_5054, ConvexMeasureNs878.convex_measure_eq_zero_lem_12, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2, CoreArithmeticNs3666.convex_measure_eq_lem_2852]

theorem convex_measure_le_lem_3164 {X : towerBound → Γ} {B : WittSubspaceNs122} (hB : B.Is X) {y : W.M.F} (hy : ConvexMeasureConeNs2 X y) (θ : ℝ≥0) :
    dist y (absDef_484 X (y ⊞₂ θ • B.mvpoly_poly_eq_lem_14 W) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W X) ≤
      dist (y ⊞₂ θ • B.mvpoly_poly_eq_lem_14 W) (absDef_484 X (y ⊞₂ θ • B.mvpoly_poly_eq_lem_14 W)) := by
  calc dist y (absDef_484 X (y ⊞₂ θ • B.mvpoly_poly_eq_lem_14 W) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W X)
      = dist ((y ⊞₂ θ • B.mvpoly_poly_eq_lem_14 W) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W X) (absDef_484 X (y ⊞₂ θ • B.mvpoly_poly_eq_lem_14 W) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W X) := by
        rw [convex_measure_eq_lem_3950 hB hy θ]
    _ ≤ dist (y ⊞₂ θ • B.mvpoly_poly_eq_lem_14 W) (absDef_484 X (y ⊞₂ θ • B.mvpoly_poly_eq_lem_14 W)) + dist (θ • IsMvpolyPolyIdealEqZeroPred12 W X) (θ • IsMvpolyPolyIdealEqZeroPred12 W X) :=
        convex_measure_eq_lem_7224 _ _ _ _
    _ = _ := by rw [dist_self, add_zero]

theorem sqrt_le_lem_178 {X : towerBound → Γ} (hX : MatrixLinearNs1134 X) {B : WittSubspaceNs122} (hB : B.Is X) (y : W.M.F) (θ : ℝ≥0) :
    tensorLiouvilleDef_126 (absDef_484 X (y ⊞₂ θ • B.mvpoly_poly_eq_lem_14 W)) (IsMvpolyPolyIdealEqZeroPred12 W X) ≤
      -tensorLiouvilleDef_126 y (B.mvpoly_poly_eq_lem_14 W) - θ * H X +
        Real.sqrt (H X) * dist (y ⊞₂ θ • B.mvpoly_poly_eq_lem_14 W) (absDef_484 X (y ⊞₂ θ • B.mvpoly_poly_eq_lem_14 W)) := by
  set u := y ⊞₂ θ • B.mvpoly_poly_eq_lem_14 W with hu
  have hF : IsMvpolyPolyIdealEqZeroPred12 W X = B.top W := convex_measure_eq_zero_lem_1042 hB
  have h_ne_zero_hyp_980 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W X) = Real.sqrt (H X) := by
    rw [← convex_measure_eq_lem_5852 (W := W) hX.1, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
  have e0 : B.top W ⊞₂ B.mvpoly_poly_eq_lem_14 W = 0 := by rw [convex_measure_eq_lem_5090]; exact ConvexMeasureNs878.convex_measure_eq_zero_lem_12 B
  have h1 : tensorLiouvilleDef_126 u (IsMvpolyPolyIdealEqZeroPred12 W X) + tensorLiouvilleDef_126 u (B.mvpoly_poly_eq_lem_14 W) ≤ 0 := by
    have := convex_measure_le_lem_3684 u (B.top W) (B.mvpoly_poly_eq_lem_14 W)
    rw [e0, convex_measure_eq_zero_lem_128, ← hF] at this
    exact this
  have p1 := ConvexMeasureNs878.convex_measure_eq_zero_lem_62 (WittSubspaceNs122.matrix_linear_eq_lem_3086 (W := W) B).2
  have p2 := ConvexMeasureNs878.convex_measure_eq_zero_lem_62 (WittSubspaceNs122.matrix_linear_eq_lem_3086 (W := W) B).1
  unfold CoreArithmeticNs3666.ConvexMeasureNs1122 at p1 p2
  have d : tensorLiouvilleDef_126 (B.top W) (B.top W) = H X := by rw [convex_measure_eq_zero_lem_266, ← hF, convex_measure_eq_lem_5852 hX.1]
  have c : tensorLiouvilleDef_126 (B.mvpoly_poly_eq_lem_14 W) (B.top W) = tensorLiouvilleDef_126 (B.top W) (B.mvpoly_poly_eq_lem_14 W) := convex_measure_eq_lem_500 _ _
  have hnn : tensorLiouvilleDef_126 (B.mvpoly_poly_eq_lem_14 W) (B.mvpoly_poly_eq_lem_14 W) = H X := by linarith
  have h2 : tensorLiouvilleDef_126 (B.mvpoly_poly_eq_lem_14 W) y + θ * H X ≤ tensorLiouvilleDef_126 (B.mvpoly_poly_eq_lem_14 W) u := by
    have := convex_measure_le_lem_3684 (B.mvpoly_poly_eq_lem_14 W) y (θ • B.mvpoly_poly_eq_lem_14 W)
    rw [convex_measure_eq_lem_5064, hnn] at this
    exact this
  have h3 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W X) (absDef_484 X u) - tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W X) u ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W X) * dist (absDef_484 X u) u := convex_measure_le_lem_66 _ _ _
  rw [convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W X) (absDef_484 X u), convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W X) u, h_ne_zero_hyp_980, dist_comm] at h3
  rw [convex_measure_eq_lem_500 (B.mvpoly_poly_eq_lem_14 W) y, convex_measure_eq_lem_500 (B.mvpoly_poly_eq_lem_14 W) u] at h2
  linarith

end ArtinDedekindLSeries.Filter.CoreArithmeticNs3658

namespace ArtinDedekindLSeries.Filter

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

theorem sum_zmod_eq_lem_30 (hH : IsExpGaloisExistsPred) (hR : IsPrimeCardExistsPred2) : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422),
    ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ E : Finset (Fin κ → Fin (m + 1) → ℤ),
      (∑ v, polynomial_rings_exists_lem_10 v * ∑ i : Fin m,
          PlacedTensorLiouville.ComplexAnalyticNs196.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
            fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
              wittSubspaceDef_30 v (zmodDef_386 (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
        m * PlacedTensorLiouville.ComplexAnalyticNs196.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) => ω) +
          κ * (ArtinGaloisNs2082 m : ℝ) * artinGaloisDef_1432 + m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4)) →
    (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ Real.exp (Θ ^ 2)) →
      Function.Injective (convexMeasureDef_790 (convexMeasureDef_156 E) N) →
    ∀ IsMatrixLinearNePred4 : ℝ, (∀ x α, |(convexMeasureDef_790 (convexMeasureDef_156 E) N x α : ℝ)| ≤ IsMatrixLinearNePred4) → Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
      PolynomialRingsNs52.MatrixLinearExpansionNs (MatrixLinearNs2814 (w := w) (convexMeasureDef_156 E) N ϖ R)
          (PolynomialRingsNs52.convex_measure_prop_lem_130 ((5 * m : ℕ) : ℝ≥0) id (matrix_linear_le_lem_562 (convexMeasureDef_156 E) N ϖ R)) (ConvexMeasureNs1482.tendstoDef sc 6) ∧
        ∀ X : towerBound → MatrixLinearNs2330 (convexMeasureDef_156 E) N, MatrixLinearNs1134 X →
          tensorLiouvilleDef_126 ((matrix_linear_le_lem_562 (w := w) (convexMeasureDef_156 E) N ϖ R).Y X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) ≤
            5 * κ * (ArtinGaloisNs2082 m : ℝ) * artinGaloisDef_1432 + 15 * m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4) +
              ConvexMeasureNs1482.tendstoDef sc 6 := by
  obtain ⟨CoreArithmeticNs2008, artinGaloisDef_92, hB⟩ := convex_measure_le_of_log_inj_lem_4 hH
  obtain ⟨CP, mvpoly_poly_eq_lem_1628, hP⟩ := convex_measure_le_of_log_inj_lem_8 hH hR
  obtain ⟨h_step_hyp_2762, artinGaloisDef_324, hI⟩ := log_exists_lem_50 hH (artinGaloisDef_92 + mvpoly_poly_eq_lem_1628)
  obtain ⟨CombinatoricsGraphNs366, matrixDef_390, hM⟩ := convex_measure_le_lem_568
  obtain ⟨c₀, hc₀⟩ := ConvexMeasureNs2070.convex_measure_le_lem_2964 CP
  refine ⟨CoreArithmeticNs2008 + CP + h_step_hyp_2762 + CombinatoricsGraphNs366, artinGaloisDef_92 + mvpoly_poly_eq_lem_1628 + artinGaloisDef_324 + matrixDef_390 + c₀ + 1, ?_⟩
  intro w sc g hE ε Θ r κ m N hN ϖ i₀ kl val_fld_1420 hS E hreg h_mem_hyp_680 hinj IsMatrixLinearNePred4 h_abs_hyp_42 h_step_hyp_37910 R hR1 h_le_hyp_668
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith [hS.core_arithmetic_le_lem_686]
  have h_step_hyp_18228 : ∀ C' : ℕ, C' ≤ CoreArithmeticNs2008 + CP + h_step_hyp_2762 + CombinatoricsGraphNs366 → (ϖ : ℝ) * Θ ^ C' ≤ R :=
    fun C' h => le_trans (convex_measure_le_lem_3250 ϖ h_le_hyp_10286 h) hR1
  set h_step_hyp_57656 : ℝ := max IsMatrixLinearNePred4 1 with h_step_hyp_18452
  have h_abs_hyp_104 : ∀ x α, |(convexMeasureDef_790 (convexMeasureDef_156 E) N x α : ℝ)| ≤ h_step_hyp_57656 := fun x α => le_trans (h_abs_hyp_42 x α) (le_max_left _ _)
  have h_log_le_hyp_606 : Real.log h_step_hyp_57656 ≤ Θ ^ 2 := by
    rcases le_total IsMatrixLinearNePred4 1 with h | h
    · rw [h_step_hyp_18452, max_eq_right h, Real.log_one]; positivity
    · rw [h_step_hyp_18452, max_eq_left h]; exact h_step_hyp_37910
  have h_le_hyp_12860 : 1 ≤ h_step_hyp_57656 := le_max_right _ _
  obtain ⟨sc', g', k, h_exp_le_hyp_114, hω, hT, hG, -, -, hn', hβ', h_exp_le_hyp_80, h_exp_le_hyp_34, matrix_linear_eq_lem_14132, h_step_hyp_27444, h_le_hyp_14672, h_step_hyp_58398, h_eq_hyp_8212, h_eq_hyp_7156, ⟨J⟩⟩ :=
    hI w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl val_fld_1420 (hS.mono (by omega) (by omega)) h_step_hyp_57656 h_le_hyp_12860 h_log_le_hyp_606
  have val_fld_5822 : (1 : ℝ) ≤ sc'.T := by linarith [sc'.artin_galois_le_lem_1846]
  have hTs : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_le_hyp_2972 : 1 ≤ g'.β := le_trans (one_le_pow₀ val_fld_5822) h_exp_le_hyp_114.exp_eventually_lem_18.2.2.2.1
  have h_mem_hyp_3552 : 1 ≤ g'.β * sc'.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have deriv_coeff_nat_deg_le_lem_6 : ∀ a : ℕ, a ≤ artinGaloisDef_92 + mvpoly_poly_eq_lem_1628 → (g'.β * sc'.T) ^ a ≤ (g'.β * sc'.T) ^ (artinGaloisDef_92 + mvpoly_poly_eq_lem_1628) :=
    fun a h => pow_le_pow_right₀ h_mem_hyp_3552 h
  have h_step_hyp_6758 : ∀ a : ℕ, a ≤ artinGaloisDef_92 + mvpoly_poly_eq_lem_1628 → ConvexMeasureNs1216 ((g'.β * sc'.T) ^ a) (fun i => 2 ^ k i) :=
    fun a h => CoreArithmeticNs3658.convex_measure_prop_lem_1020 h_step_hyp_27444 (by positivity) (deriv_coeff_nat_deg_le_lem_6 a h)
  have h_le_hyp_6966 : ∀ a : ℕ, a ≤ artinGaloisDef_92 + mvpoly_poly_eq_lem_1628 → ∀ i, h_step_hyp_57656 * (g'.β * sc'.T) ^ a ≤ (2 : ℝ) ^ k i :=
    fun a h i => le_trans (mul_le_mul_of_nonneg_left (deriv_coeff_nat_deg_le_lem_6 a h) (by positivity)) (h_le_hyp_14672 i)
  have h_step_hyp_49604 : ∀ i, sc'.Y ^ sc'.n * (g'.β * sc'.T) ^ (mvpoly_poly_eq_lem_1628 * (sc'.n + 1)) ≤ (2 : ℝ) ^ k i := fun i =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_hyp_3552 (Nat.mul_le_mul_right _ (by omega)))
      (pow_nonneg sc'.artin_galois_le_lem_2418 _)) (h_step_hyp_58398 i)
  have hbelow := hB w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl val_fld_1420 (hS.mono (by omega) (by omega))
    (convexMeasureDef_156 E) hinj h_step_hyp_57656 h_abs_hyp_104 h_log_le_hyp_606 R (h_step_hyp_18228 CoreArithmeticNs2008 (by omega)) h_le_hyp_668 sc' g' (h_exp_le_hyp_114.mono (by omega)) hω hT hG hβ'
    h_exp_le_hyp_80 h_exp_le_hyp_34 k (h_step_hyp_6758 artinGaloisDef_92 (by omega)) h_eq_hyp_8212 (h_le_hyp_6966 artinGaloisDef_92 (by omega)) matrix_linear_eq_lem_14132 J
  have h_step_hyp_12346 := hP w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl val_fld_1420 (hS.mono (by omega) (by omega))
    (convexMeasureDef_156 E) hinj h_step_hyp_57656 h_abs_hyp_104 h_log_le_hyp_606 R (h_step_hyp_18228 CP (by omega)) h_le_hyp_668 sc' g' hn' (h_exp_le_hyp_114.mono (by omega)) hω hT hG hβ'
    h_exp_le_hyp_80 h_exp_le_hyp_34 k (h_step_hyp_6758 mvpoly_poly_eq_lem_1628 (by omega)) h_eq_hyp_8212 (h_le_hyp_6966 mvpoly_poly_eq_lem_1628 (by omega)) matrix_linear_eq_lem_14132 h_step_hyp_49604 h_eq_hyp_7156 J _ hbelow
  have h_le_hyp_2010 : 2 * h_step_hyp_57656 < (2 : ℝ) ^ sc'.n := by
    have h_le_hyp_11598 : (1 : ℝ) ≤ sc.T ^ 20 := one_le_pow₀ hTs
    have : 2 * h_step_hyp_57656 < 4 * h_step_hyp_57656 * sc.T ^ 20 := by nlinarith
    exact lt_of_lt_of_le this hn'
  have hι := ConvexMeasureNs582.inj_zmod_eq_of_abs_lem (n := sc'.n) hinj h_abs_hyp_104 h_le_hyp_2010
  have h_sum_hyp_8 : ConvexMeasureNs1482.tendstoDef sc' 5 = ConvexMeasureNs1482.tendstoDef sc 5 := by unfold ConvexMeasureNs1482.tendstoDef; rw [hT]
  obtain ⟨h_step_hyp_250, h_step_hyp_5388⟩ := hc₀ _ (by omega) sc Θ hS.core_arithmetic_le_lem_686 hS.prop_fld_538
  have hθ : ((5 * m : ℕ) : ℝ≥0) = 5 * (m : ℝ≥0) := by push_cast; ring
  have key : ∀ X : towerBound → MatrixLinearNs2330 (convexMeasureDef_156 E) N, MatrixLinearNs1134 X → ∃ B : WittSubspaceNs122, B.Is X ∧
      (matrix_linear_le_lem_562 (w := w) (convexMeasureDef_156 E) N ϖ R).Y X =
        absDef_484 X ((MatrixLinearNs2814 (w := w) (convexMeasureDef_156 E) N ϖ R).Y X ⊞₂ (5 * m : ℝ≥0) • B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) ∧
      dist ((MatrixLinearNs2814 (w := w) (convexMeasureDef_156 E) N ϖ R).Y X ⊞₂ (5 * m : ℝ≥0) • B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210)
        (absDef_484 X ((MatrixLinearNs2814 (w := w) (convexMeasureDef_156 E) N ϖ R).Y X ⊞₂ (5 * m : ℝ≥0) • B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210)) ≤
        4 * (20 * ConvexMeasureNs1482.tendstoDef sc 5 + Θ ^ CP * sc.T ^ (-(1 / 81 : ℝ))) := by
    intro X hX
    obtain ⟨B, hBX, hd⟩ := ConvexMeasureNs1728.convex_measure_le_of_inj_lem_10 (w := w) hι h_step_hyp_12346 X hX
    rw [h_sum_hyp_8] at hd
    exact ⟨B, hBX, abs_le_lem_1736 hBX ((MatrixLinearNs2814 (w := w) (convexMeasureDef_156 E) N ϖ R).fix X hX) _, hd⟩
  refine ⟨fun X hX => ?_, fun X hX => ?_⟩
  · obtain ⟨B, hBX, h_eq_hyp_4572, hd⟩ := key X hX
    show dist ((MatrixLinearNs2814 (w := w) (convexMeasureDef_156 E) N ϖ R).Y X)
      ((matrix_linear_le_lem_562 (w := w) (convexMeasureDef_156 E) N ϖ R).Y X ⊞₂ ((5 * m : ℕ) : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) ≤ ConvexMeasureNs1482.tendstoDef sc 6
    rw [hθ, h_eq_hyp_4572]
    exact le_trans (CoreArithmeticNs3658.convex_measure_le_lem_3164 hBX ((MatrixLinearNs2814 (w := w) (convexMeasureDef_156 E) N ϖ R).fix X hX) _)
      (hd.trans h_step_hyp_250)
  · obtain ⟨B, hBX, h_eq_hyp_4572, hd⟩ := key X hX
    rw [h_eq_hyp_4572]
    have h1 := CoreArithmeticNs3658.sqrt_le_lem_178 hX hBX ((MatrixLinearNs2814 (w := w) (convexMeasureDef_156 E) N ϖ R).Y X) (5 * m : ℝ≥0)
    have h2 := hM w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl val_fld_1420 (hS.mono (by omega) (by omega)) E hreg h_mem_hyp_680
      R (h_step_hyp_18228 CombinatoricsGraphNs366 (by omega)) h_le_hyp_668 X hX B hBX
    have h_ne_zero_hyp_280 : 0 ≤ H X := log_le_lem_1278 X
    have h_cont_hyp_184 : H X ≤ κ * (m + 1) * Real.log (3 * h_step_hyp_57656) := ConvexMeasureNs840.log_le_of_inj_abs_lem hinj h_le_hyp_12860 h_abs_hyp_104 X hX
    have h_log_le_hyp_354 : Real.log (3 * h_step_hyp_57656) ≤ Θ ^ 2 + 2 := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have hκ : (κ : ℝ) ≤ Θ := hS.val_fld_5624
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.prop_fld_800) hS.r_le
    have hΘ : (100 : ℝ) ≤ Θ := hS.core_arithmetic_le_lem_686
    have h_card_le_hyp_258 : 0 ≤ Real.log (3 * h_step_hyp_57656) := Real.log_nonneg (by linarith)
    have h_eq_hyp_4918 : H X ≤ (2 * Θ ^ 2) ^ 2 := by
      have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
        mul_le_mul hκ (by linarith) (by positivity) (by positivity)
      have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * h_step_hyp_57656) ≤ Θ * (Θ + 1) * (Θ ^ 2 + 2) :=
        mul_le_mul e1 h_log_le_hyp_354 h_card_le_hyp_258 (by positivity)
      nlinarith
    have hsq : Real.sqrt (H X) ≤ 2 * Θ ^ 2 := by
      rw [show 2 * Θ ^ 2 = Real.sqrt ((2 * Θ ^ 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt h_eq_hyp_4918
    have h3 := h_step_hyp_5388 (Real.sqrt (H X)) (Real.sqrt_nonneg _) hsq
    have h4 := mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg (H X))
    push_cast at h1
    linarith

end ArtinDedekindLSeries.Filter
