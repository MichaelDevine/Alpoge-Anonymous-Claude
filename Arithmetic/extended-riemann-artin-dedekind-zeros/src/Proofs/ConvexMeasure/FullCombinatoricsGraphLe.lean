module
public import Proofs.ConvexMeasure.FullMatrixLinearLe
public import Proofs.ConvexMeasure.FullLogLe694
public import Proofs.ConvexMeasure.FullConvexMeasureLog
import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full
namespace ContainsSpecialLinear
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
  [∀ α, NeZero (q α)]

theorem combinatorics_graph_le_lem_2124 {x T a : ℝ} {N : ℕ} (hN : N ≠ 0) (hx : 0 ≤ x) (hT : 1 ≤ T) (h_step_hyp_16180 : x ^ N ≤ T)
    (ha : (N : ℝ)⁻¹ ≤ a) : x ≤ T ^ a :=
  calc x = (x ^ N) ^ ((N : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hx hN).symm
    _ ≤ T ^ ((N : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg hx N) h_step_hyp_16180 (by positivity)
    _ ≤ T ^ a := Real.rpow_le_rpow_of_exponent_le hT ha

theorem core_arithmetic_le_lem_3592 (sc : CoreArithmeticNs3364) : 1 ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]

theorem norm_sum_le_lem_58 (sc : CoreArithmeticNs3364) : sc.T ^ (1 / 200 : ℝ) ≤ sc.T :=
  calc sc.T ^ (1 / 200 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (core_arithmetic_le_lem_3592 sc) (by norm_num)
    _ = sc.T := Real.rpow_one _

theorem convex_measure_le_lem_1962 (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) : 100 ≤ sc.T ^ (1 / 200 : ℝ) := by
  refine combinatorics_graph_le_lem_2124 (N := 200) (by norm_num) (by norm_num) (core_arithmetic_le_lem_3592 sc) ?_ (by norm_num)
  calc (100 : ℝ) ^ 200 = 10 ^ 400 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
    _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    _ ≤ sc.T := hT.1

def matrix_linear_exists_lem_612 (sc : CoreArithmeticNs3364) (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) : CoreArithmeticNs3364 where
  ω := sc.ω
  n := sc.n
  T := sc.T ^ (1 / 200 : ℝ)
  e := sc.e
  τ := sc.τ
  G := sc.G ^ 31
  lo := sc.lo
  Y := sc.Y
  computable_exists_lem_38 := sc.computable_exists_lem_38
  core_arithmetic_le_lem_838 := sc.core_arithmetic_le_lem_838
  log_le_fld_60 := hT.2.1.trans (Real.rpow_le_rpow_of_exponent_le (core_arithmetic_le_lem_3592 sc) (by norm_num))
  artin_galois_le_lem_1846 := convex_measure_le_lem_1962 hT
  polynomial_rings_le_lem_1844 := (norm_sum_le_lem_58 sc).trans (sc.polynomial_rings_le_lem_1844.trans (le_self_pow₀ (by linarith [sc.artin_galois_le_lem_1846, sc.polynomial_rings_le_lem_1844]) (by norm_num)))
  polynomial_rings_lt_lem_40 := sc.polynomial_rings_lt_lem_40
  tot_deg_le_lem_36 := sc.tot_deg_le_lem_36.trans (one_div_le_one_div_of_le (by linarith [convex_measure_le_lem_1962 hT]) (norm_sum_le_lem_58 sc))
  core_arithmetic_lt_lem_244 := sc.core_arithmetic_lt_lem_244
  prop_fld_2020 := sc.prop_fld_2020.trans (pow_le_pow_left₀ (div_nonneg sc.polynomial_rings_lt_lem_40.le (by linarith [sc.artin_galois_le_lem_1846]))
    (div_le_div_of_nonneg_left sc.polynomial_rings_lt_lem_40.le (by linarith [convex_measure_le_lem_1962 hT]) (norm_sum_le_lem_58 sc)) 4)
  prop_fld_1558 := hΛ

theorem convex_measure_le_lem_1274 {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹) (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) :
    (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ := by
  have val_fld_2864 : 0 ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_ne_zero_hyp_1506 : 0 ≤ sc.G := by linarith [sc.artin_galois_le_lem_1846, sc.polynomial_rings_le_lem_1844]
  have val_fld_2938 : 1 ≤ sc.G := by linarith [sc.artin_galois_le_lem_1846, sc.polynomial_rings_le_lem_1844]
  rw [he, div_inv_eq_mul]
  calc (sc.G ^ 31 * sc.T ^ ce) ^ 20 ≤ (sc.G ^ 31 * sc.G ^ ce) ^ 20 :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg h_ne_zero_hyp_1506 _) (pow_nonneg val_fld_2864 _))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ val_fld_2864 sc.polynomial_rings_le_lem_1844 ce) (pow_nonneg h_ne_zero_hyp_1506 _)) 20
    _ = sc.G ^ (620 + 20 * ce) := by ring
    _ ≤ sc.G ^ (10000 + 20 * ce) := pow_le_pow_right₀ val_fld_2938 (by omega)
    _ ≤ sc.ω.Λ := hΛ

theorem convex_measure_prop_of_log_lem_8 (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) {Z : ℝ} (IsConvexMeasureExistsPred82 : 100 ≤ Z)
    (hZT : Z ^ 1000000 ≤ sc.T) (h_le_hyp_15186 : sc.n * Real.log sc.Y ≤ Z) : ConvexMeasureNs1482.IsTendstoEqPred20 (matrix_linear_exists_lem_612 sc hT hΛ) := by
  have val_fld_5822 := core_arithmetic_le_lem_3592 sc
  have val_fld_2864 : 0 ≤ sc.T := by linarith
  refine ⟨?_, ?_, ?_⟩
  · show (10 : ℝ) ^ 5000 ≤ sc.T ^ (1 / 200 : ℝ)
    calc (10 : ℝ) ^ 5000 ≤ Z ^ 5000 := pow_le_pow_left₀ (by norm_num) (by linarith) 5000
      _ ≤ sc.T ^ (1 / 200 : ℝ) := combinatorics_graph_le_lem_2124 (N := 200) (by norm_num) (by positivity) val_fld_5822
          (by rw [← pow_mul]; exact hZT) (by norm_num)
  · show sc.n * Real.log sc.Y ≤ (sc.T ^ (1 / 200 : ℝ)) ^ (1 / 1000 : ℝ)
    rw [← Real.rpow_mul val_fld_2864]
    exact h_le_hyp_15186.trans (combinatorics_graph_le_lem_2124 (N := 1000000) (by norm_num) (by linarith) val_fld_5822 hZT (by norm_num))
  · show sc.e ≤ (sc.T ^ (1 / 200 : ℝ)) ^ (-20 : ℝ)
    rw [← Real.rpow_mul val_fld_2864]
    exact hT.2.2.trans (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num))

theorem convex_measure_le_lem_280 (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) {Z : ℝ} (IsConvexMeasureExistsPred82 : 0 ≤ Z)
    (hZT : Z ^ 1000000 ≤ sc.T) {x : ℝ} (hx : x ≤ Z) : x ≤ (matrix_linear_exists_lem_612 sc hT hΛ).T ^ (1 / 1000 : ℝ) := by
  show x ≤ (sc.T ^ (1 / 200 : ℝ)) ^ (1 / 1000 : ℝ)
  rw [← Real.rpow_mul (by linarith [sc.artin_galois_le_lem_1846])]
  exact hx.trans (combinatorics_graph_le_lem_2124 (N := 1000000) (by norm_num) IsConvexMeasureExistsPred82 (core_arithmetic_le_lem_3592 sc) hZT (by norm_num))

theorem convex_measure_le_lem_1672 (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) {o : ℝ}
    (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ))) : o ≤ (matrix_linear_exists_lem_612 sc hT hΛ).T ^ (-(1 / 2 : ℝ)) := by
  show o ≤ (sc.T ^ (1 / 200 : ℝ)) ^ (-(1 / 2 : ℝ))
  rw [← Real.rpow_mul (by linarith [sc.artin_galois_le_lem_1846])]
  convert ho using 2
  norm_num

theorem convex_measure_le_lem_4116 (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) :
    ConvexMeasureNs1482.tendstoDef (matrix_linear_exists_lem_612 sc hT hΛ) 1 ≤ ConvexMeasureNs1482.tendstoDef sc 6 := by
  unfold ConvexMeasureNs1482.tendstoDef
  show (sc.T ^ (1 / 200 : ℝ)) ^ (-((1 / 3 : ℝ) ^ 1)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 6))
  rw [← Real.rpow_mul (by linarith [sc.artin_galois_le_lem_1846])]
  exact Real.rpow_le_rpow_of_exponent_le (core_arithmetic_le_lem_3592 sc) (by norm_num)

theorem convex_measure_le_lem_1596 (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) :
    sc.G ^ 5 ≤ (matrix_linear_exists_lem_612 sc hT hΛ).G :=
  pow_le_pow_right₀ (by linarith [sc.artin_galois_le_lem_1846, sc.polynomial_rings_le_lem_1844]) (by norm_num)

theorem convex_measure_le_lem_4032 (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (h_cont_hyp_170 : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) {ce : ℕ}
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) :
    ((matrix_linear_exists_lem_612 sc hT h_cont_hyp_170).G * (matrix_linear_exists_lem_612 sc hT h_cont_hyp_170).T) ^ 280 ≤ (matrix_linear_exists_lem_612 sc hT h_cont_hyp_170).ω.Λ := by
  show (sc.G ^ 31 * sc.T ^ (1 / 200 : ℝ)) ^ 280 ≤ sc.ω.Λ
  have h_ne_zero_hyp_1506 : 0 ≤ sc.G := by linarith [sc.artin_galois_le_lem_1846, sc.polynomial_rings_le_lem_1844]
  have val_fld_2938 : 1 ≤ sc.G := by linarith [sc.artin_galois_le_lem_1846, sc.polynomial_rings_le_lem_1844]
  calc (sc.G ^ 31 * sc.T ^ (1 / 200 : ℝ)) ^ 280 ≤ (sc.G ^ 31 * sc.G) ^ 280 :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg h_ne_zero_hyp_1506 _) (Real.rpow_nonneg (by linarith [sc.artin_galois_le_lem_1846]) _))
          (mul_le_mul_of_nonneg_left ((norm_sum_le_lem_58 sc).trans sc.polynomial_rings_le_lem_1844) (pow_nonneg h_ne_zero_hyp_1506 _)) 280
    _ = sc.G ^ 8960 := by ring
    _ ≤ sc.G ^ (10000 + 20 * ce) := pow_le_pow_right₀ val_fld_2938 (by omega)
    _ ≤ sc.ω.Λ := hΛ

theorem ideal_prime_eq_zero_lem (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹)
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) {Z : ℝ} (IsConvexMeasureExistsPred82 : 100 ≤ Z) (hZT : Z ^ 1000000 ≤ sc.T)
    (h_le_hyp_15186 : sc.n * Real.log sc.Y ≤ Z) {τ' : ℝ} (hτ : 0 < τ') (h_mem_hyp_4058 : τ' ≤ sc.τ) (h_cont_hyp_160 : (Fintype.card σ : ℝ) ≤ Z)
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ Z)
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (h_le_hyp_7830 : ∀ α, Real.log (Q α) ≤ Z)
    {ξ : ConvexMeasureNs1988 w (∀ α, ZMod (Q α))} {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))} {δ ε : ℝ} (hle : Le IsZmodZmodEqPred20 ξ y δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ))) (h_step_hyp_28618 : PolynomialRingsNs52.WittSubspaceNs42 ξ (sc.G ^ 5) (sc.G ^ 31) o)
    (hyR : PolynomialRingsNs52.WittSubspaceNs42 y (sc.G ^ 5) (sc.G ^ 31) o)
    {h_eq_hyp_5468 yp : ∀ P : Nat.Primes, (towerBound → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h_mem_hyp_3544 : ∀ P, Eqv (h_eq_hyp_5468 P)) (h_submodule_mem_hyp_62 : ∀ P, Eqv (yp P)) (hξ : IsLinearRecurrenceExistsPred2 sc τ' ξ h_eq_hyp_5468 ε) (hy : IsLinearRecurrenceExistsPred2 sc τ' y yp ε) :
    sc.ω.ConvexMeasureNs2124 (2 * ε + ConvexMeasureNs1482.tendstoDef sc 6) fun P => IsConvexMeasureLePred118 (δ + 4 * ε + 4 * o + ConvexMeasureNs1482.tendstoDef sc 6) (h_eq_hyp_5468 P) (yp P) := by
  have h_cont_hyp_170 := convex_measure_le_lem_1274 he hΛ
  have h_diff_hyp : 0 ≤ Z := by linarith
  have h_sum_hyp_8 := convex_measure_le_lem_4116 hT h_cont_hyp_170
  have hD := convex_measure_eq_lem_6786 (sc := matrix_linear_exists_lem_612 sc hT h_cont_hyp_170) (convex_measure_prop_of_log_lem_8 hT h_cont_hyp_170 IsConvexMeasureExistsPred82 hZT h_le_hyp_15186) hτ h_mem_hyp_4058
    (convex_measure_le_lem_280 hT h_cont_hyp_170 h_diff_hyp hZT h_cont_hyp_160) hq (fun α => convex_measure_le_lem_280 hT h_cont_hyp_170 h_diff_hyp hZT (hlq α)) hQ
    (fun α => convex_measure_le_lem_280 hT h_cont_hyp_170 h_diff_hyp hZT (h_le_hyp_7830 α)) hle (convex_measure_le_lem_1672 hT h_cont_hyp_170 ho)
    (PolynomialRingsNs52.witt_subspace_prop_lem_1006 h_step_hyp_28618 (convex_measure_le_lem_1596 hT h_cont_hyp_170) le_rfl le_rfl)
    (PolynomialRingsNs52.witt_subspace_prop_lem_1006 hyR (convex_measure_le_lem_1596 hT h_cont_hyp_170) le_rfl le_rfl) h_mem_hyp_3544 h_submodule_mem_hyp_62 hξ hy
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω hD (by linarith) fun P _ hP => ?_
  intro E E' hE
  exact (hP E E' hE).trans (by linarith)

theorem convex_measure_prop_of_log_card_lem_66 (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹)
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) {Z : ℝ} (IsConvexMeasureExistsPred82 : 100 ≤ Z) (hZT : Z ^ 1000000 ≤ sc.T)
    (h_le_hyp_15186 : sc.n * Real.log sc.Y ≤ Z) {τ' : ℝ} (hτ : 0 < τ') (h_mem_hyp_4058 : τ' ≤ sc.τ) (h_cont_hyp_160 : (Fintype.card σ : ℝ) ≤ Z)
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ Z)
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (h_le_hyp_7830 : ∀ α, Real.log (Q α) ≤ Z)
    {ξ : ConvexMeasureNs1988 w (∀ α, ZMod (Q α))} {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))} (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ Z)
    {δ ε : ℝ} (hle : Le IsZmodZmodEqPred20 ξ (ConvexMeasureNs1988.convexMeasureDef_800 (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : σ => ConvexMeasureNs1988.coreArithmeticDef_2316 θ) y) δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ))) (h_step_hyp_28618 : PolynomialRingsNs52.WittSubspaceNs42 ξ (sc.G ^ 5) (sc.G ^ 31) o)
    (hyR : PolynomialRingsNs52.WittSubspaceNs42 y (sc.G ^ 5) (sc.G ^ 31) o)
    {h_eq_hyp_5468 yp : ∀ P : Nat.Primes, (towerBound → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h_mem_hyp_3544 : ∀ P, Eqv (h_eq_hyp_5468 P)) (h_submodule_mem_hyp_62 : ∀ P, Eqv (yp P)) (hξ : IsLinearRecurrenceExistsPred2 sc τ' ξ h_eq_hyp_5468 ε) (hy : IsLinearRecurrenceExistsPred2 sc τ' y yp ε) :
    sc.ω.ConvexMeasureNs2124 (2 * ε + ConvexMeasureNs1482.tendstoDef sc 6) fun P => IsConvexMeasureLePred118 (δ + 4 * ε + 4 * o + ConvexMeasureNs1482.tendstoDef sc 6) (h_eq_hyp_5468 P)
      (fun E => core_arithmetic_prop_lem_1546 Finset.univ (fun α => θ • IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' fun o => E o α) ⊞₂ yp P E) := by
  have h_cont_hyp_170 := convex_measure_le_lem_1274 he hΛ
  have h_diff_hyp : 0 ≤ Z := by linarith
  have h_sum_hyp_8 := convex_measure_le_lem_4116 hT h_cont_hyp_170
  have hD := convex_measure_prop_of_log_card_lem_74 (sc := matrix_linear_exists_lem_612 sc hT h_cont_hyp_170) (convex_measure_prop_of_log_lem_8 hT h_cont_hyp_170 IsConvexMeasureExistsPred82 hZT h_le_hyp_15186) hτ h_mem_hyp_4058
    (convex_measure_le_lem_280 hT h_cont_hyp_170 h_diff_hyp hZT h_cont_hyp_160) hq (fun α => convex_measure_le_lem_280 hT h_cont_hyp_170 h_diff_hyp hZT (hlq α)) hQ
    (fun α => convex_measure_le_lem_280 hT h_cont_hyp_170 h_diff_hyp hZT (h_le_hyp_7830 α)) θ (convex_measure_le_lem_280 hT h_cont_hyp_170 h_diff_hyp hZT hθ) hle (convex_measure_le_lem_1672 hT h_cont_hyp_170 ho)
    (PolynomialRingsNs52.witt_subspace_prop_lem_1006 h_step_hyp_28618 (convex_measure_le_lem_1596 hT h_cont_hyp_170) le_rfl le_rfl)
    (PolynomialRingsNs52.witt_subspace_prop_lem_1006 hyR (convex_measure_le_lem_1596 hT h_cont_hyp_170) le_rfl le_rfl) h_mem_hyp_3544 h_submodule_mem_hyp_62 hξ hy
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω hD (by linarith) fun P _ hP => ?_
  intro E E' hE
  exact (hP E E' hE).trans (by linarith)

theorem up (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹)
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) {Z : ℝ} (IsConvexMeasureExistsPred82 : 100 ≤ Z) (hZT : Z ^ 1000000 ≤ sc.T)
    (h_le_hyp_15186 : sc.n * Real.log sc.Y ≤ Z) {τ' : ℝ} (hτ : 0 < τ') (h_mem_hyp_4058 : τ' ≤ sc.τ) (h_cont_hyp_160 : (Fintype.card σ : ℝ) ≤ Z)
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ Z)
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (h_le_hyp_7830 : ∀ α, Real.log (Q α) ≤ Z)
    {ξ : ConvexMeasureNs1988 w (∀ α, ZMod (Q α))} {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))} {δ ε : ℝ} (hε : ε ≤ 1 / 10)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ))) (h_step_hyp_28618 : PolynomialRingsNs52.WittSubspaceNs42 ξ (sc.G ^ 5) (sc.G ^ 31) o)
    (hyR : PolynomialRingsNs52.WittSubspaceNs42 y (sc.G ^ 5) (sc.G ^ 31) o)
    {h_eq_hyp_5468 yp : ∀ P : Nat.Primes, (towerBound → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h_mem_hyp_3544 : ∀ P, Eqv (h_eq_hyp_5468 P)) (h_submodule_mem_hyp_62 : ∀ P, Eqv (yp P)) (hξ : IsLinearRecurrenceExistsPred2 sc τ' ξ h_eq_hyp_5468 ε) (hy : IsLinearRecurrenceExistsPred2 sc τ' y yp ε)
    (hD : sc.ω.ConvexMeasureNs2124 (1 / 4) fun P => IsConvexMeasureLePred118 δ (h_eq_hyp_5468 P) (yp P)) :
    Le IsZmodZmodEqPred20 ξ y (δ + 4 * ε + 4 * o + ConvexMeasureNs1482.tendstoDef sc 6) := by
  have h_cont_hyp_170 := convex_measure_le_lem_1274 he hΛ
  have h_diff_hyp : 0 ≤ Z := by linarith
  have h_sum_hyp_8 := convex_measure_le_lem_4116 hT h_cont_hyp_170
  have hU := convex_measure_prop_of_log_card_lem_8 (sc := matrix_linear_exists_lem_612 sc hT h_cont_hyp_170) (convex_measure_prop_of_log_lem_8 hT h_cont_hyp_170 IsConvexMeasureExistsPred82 hZT h_le_hyp_15186) hτ h_mem_hyp_4058
    (convex_measure_le_lem_280 hT h_cont_hyp_170 h_diff_hyp hZT h_cont_hyp_160) hq (fun α => convex_measure_le_lem_280 hT h_cont_hyp_170 h_diff_hyp hZT (hlq α)) hQ
    (fun α => convex_measure_le_lem_280 hT h_cont_hyp_170 h_diff_hyp hZT (h_le_hyp_7830 α)) hε (convex_measure_le_lem_1672 hT h_cont_hyp_170 ho)
    (PolynomialRingsNs52.witt_subspace_prop_lem_1006 h_step_hyp_28618 (convex_measure_le_lem_1596 hT h_cont_hyp_170) le_rfl le_rfl)
    (PolynomialRingsNs52.witt_subspace_prop_lem_1006 hyR (convex_measure_le_lem_1596 hT h_cont_hyp_170) le_rfl le_rfl) h_mem_hyp_3544 h_submodule_mem_hyp_62 hξ hy hD
  exact PolynomialRingsNs52.polynomial_rings_prop_lem_1776 hU (by linarith)

theorem convex_measure_prop_of_log_card_lem_2 (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹)
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) {Z : ℝ} (IsConvexMeasureExistsPred82 : 100 ≤ Z) (hZT : Z ^ 1000000 ≤ sc.T)
    (h_le_hyp_15186 : sc.n * Real.log sc.Y ≤ Z) {τ' : ℝ} (hτ : 0 < τ') (h_mem_hyp_4058 : τ' ≤ sc.τ) (h_cont_hyp_160 : (Fintype.card σ : ℝ) ≤ Z)
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ Z)
    {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))} {ε o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ)))
    (hyR : PolynomialRingsNs52.WittSubspaceNs42 y (sc.G ^ 5) (sc.G ^ 31) o)
    {yp : ∀ P : Nat.Primes, (towerBound → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} (h_submodule_mem_hyp_62 : ∀ P, Eqv (yp P))
    (hy : IsLinearRecurrenceExistsPred2 sc τ' y yp ε) :
    sc.ω.ConvexMeasureNs2124 (ε + ConvexMeasureNs1482.tendstoDef sc 6) fun P =>
      ∀ E : towerBound → σ → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 E → norm_integral_eq_of_measurable_lem (absDef_564 (yp P E)) ≤ ε + 4 * o + ConvexMeasureNs1482.tendstoDef sc 6 := by
  have h_cont_hyp_170 := convex_measure_le_lem_1274 he hΛ
  have h_diff_hyp : 0 ≤ Z := by linarith
  have h_sum_hyp_8 := convex_measure_le_lem_4116 hT h_cont_hyp_170
  have hN := convex_measure_prop_of_log_prime_lem_6 (sc := matrix_linear_exists_lem_612 sc hT h_cont_hyp_170) (convex_measure_prop_of_log_lem_8 hT h_cont_hyp_170 IsConvexMeasureExistsPred82 hZT h_le_hyp_15186)
    (convex_measure_le_lem_4032 hT h_cont_hyp_170 hΛ) hτ h_mem_hyp_4058
    (convex_measure_le_lem_280 hT h_cont_hyp_170 h_diff_hyp hZT h_cont_hyp_160) hq (fun α => convex_measure_le_lem_280 hT h_cont_hyp_170 h_diff_hyp hZT (hlq α)) (convex_measure_le_lem_1672 hT h_cont_hyp_170 ho)
    (PolynomialRingsNs52.witt_subspace_prop_lem_1006 hyR (convex_measure_le_lem_1596 hT h_cont_hyp_170) le_rfl le_rfl) h_submodule_mem_hyp_62 hy
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω hN (by linarith) fun P _ hP E hE => ?_
  exact (hP E hE).trans (by linarith)

end ContainsSpecialLinear
end ArtinDedekindLSeries.Full
