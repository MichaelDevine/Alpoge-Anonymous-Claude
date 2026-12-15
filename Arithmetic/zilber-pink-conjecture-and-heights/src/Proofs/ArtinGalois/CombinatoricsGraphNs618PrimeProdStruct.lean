module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs718
public import Proofs.ArtinGalois.CombinatoricsGraphNs618GaloisDegStruct
public import Proofs.ArtinGalois.AnalyticZeroFreeFrobeniusConvexMeasureNs2038
public import Proofs.CoreArithmetic.QuantitativeLogExpExists
public import Proofs.CoreArithmetic.CoreArithmeticNs3256ProdExists22
public import Proofs.CoreArithmetic.CoreArithmeticNs2272CoreArithmeticLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisGaloisPart3
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FinrankExistsGalois
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogLe420

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure PrimeProdStruct (w : CombinatoricsGraphNs232 L) (c c' IsSumEqPred54 cH m : ℕ) (q₀ : Nat.Primes) where
  sc : CoreArithmeticNs3364
  sc₁ : CoreArithmeticNs3364
  g : CoreArithmeticNs2422
  Lp : ℕ
  ℓ : ℝ
  T' : ℝ
  Qs : Finset Nat.Primes
  N₀ : ℕ
  e : ℕ → ℕ
  v₁ : ℕ
  sumDef_204 : ℕ → ℕ
  matrix_linear_exists_lem_1364 : ℕ
  n_eq : sc.n = 2 * m
  n₁ : sc₁.n = 1
  ω₁ : sc₁.ω = sc.ω
  T₁ : sc₁.T = sc.T
  e₁ : sc₁.e = sc.e
  τ₁ : sc₁.τ = sc.τ
  G₁ : sc₁.G = sc.G
  lo₁ : sc₁.lo = sc.lo
  Y₁ : sc₁.Y = sc.Y
  prod_mem_fld : N₀ = ∏ Q ∈ Qs, (Q : ℕ)
  prop_fld_952 : ∀ n, sumDef_204 n = w.m0 * N₀ * 2 ^ e n * v₁
  prop_fld_516 : matrix_linear_exists_lem_1364 = sumDef_204 (2 * m)
  prop_fld_956 : ∀ n, 0 < sumDef_204 n
  prop_fld_94 : v₁ = ⌈sc.T ^ IsSumEqPred54⌉₊
  card_le_fld_26 : ∀ n ≤ 2 * m, sc.T ^ IsSumEqPred54 * (q₀ : ℝ) ^ (((n : ℝ) + 1) / (Fintype.card w.D : ℝ)) ≤ 2 ^ e n
  matrix_linear_eq_lem_4676 : ∀ n ≤ 2 * m, e n ≤ e (2 * m)
  prop_fld_426 : ∀ n ≤ 2 * m,
    Real.log (w.m0 * 2 ^ e n * v₁) ≤ ((n : ℝ) + 1) * Real.log q₀ / (Fintype.card w.D : ℝ) + (2 * IsSumEqPred54 + 3) * ℓ
  prop_fld_1218 : c' ≤ m
  prop_fld_1668 : 2 ≤ ℓ
  artin_galois_le_lem_1012 : sc.Y ≤ 4 * sc.lo
  val_fld_244 : w.ArtinGaloisNs1530 c' sc g
  artin_galois_le_lem_1856 : w.artinGaloisDef_1328 ≤ ℓ
  log_sqrt_le_fld : Real.log sc.Y ≤ ℓ
  prop_fld_1780 : ℓ ≤ m
  prop_fld_852 : ℓ ^ c ≤ m
  prop_fld_1322 : g.η ≤ ((m : ℝ) ^ c')⁻¹
  prop_fld_1096 : (m : ℝ) ^ c' ≤ Real.exp (Lp * g.η)
  exp_le_fld_14 : 4 * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) ≤ g.β * Real.exp (g.K * g.η)
  prop_fld_304 : (m : ℝ) ^ c' ≤ sc.T
  prop_fld_550 : sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ matrix_linear_exists_lem_1364
  log_le_fld_26 : Real.log matrix_linear_exists_lem_1364 ≤ m * ℓ ^ 2
  prop_fld_1134 : ∀ n ≤ 2 * m, sc.Y * (g.β * sc.T) ^ c' ≤ sumDef_204 n ∧ Real.exp (ℓ ^ c) ≤ sumDef_204 n
  val_fld_6252 : w.ArtinGaloisNs1530 IsSumEqPred54 sc g
  prop_fld_2004 : sc.T⁻¹ ≤ g.η
  prop_fld_272 : (q₀ : ℕ) ∈ primeAbsDef_8 L
  prop_fld_2394 : (q₀ : ℝ) ≤ sc.T
  core_arithmetic_ne_lem_180 : g.K ≤ 2 * Lp
  exp_le_fld_16 : Real.exp (Lp * g.η) ≤ q₀ * (1 - 1 / sc.T)
  exp_le_fld_10 : q₀ * (1 - 6 / (m : ℝ)) ≤ Real.exp (Lp * g.η) ∧ Real.exp (Lp * g.η) ≤ q₀ * (1 - 4 / (m : ℝ))
  prop_fld_710 : ∀ Q ∈ Qs, CoreArithmeticNs3170 L Q
  prop_fld_258 : ∀ Q ∈ Qs, ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 < Q ∧ (Q : ℝ) ≤ 4 * ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2
  card_le_fld_2 : (4 * ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2) ^ Fintype.card w.D ≤ sc.T
  prop_fld_2150 : sc.Y ^ (2 * m) * (g.β * sc.T) ^ (IsSumEqPred54 * (2 * m + 2)) ≤ N₀
  card_le_fld : (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ sc.T
  witt_subspace_le_lem_648 : (m : ℝ) ^ (c' * IsSumEqPred54) ≤ g.β
  sum_prop_of_mvpoly_poly_lem_4 : 2 * (m : ℝ) ^ c' * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) * Real.log matrix_linear_exists_lem_1364 +
      (m : ℝ) ^ c' * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) * ℓ ^ c +
      (m : ℝ) ^ c' * m * (m * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) * ℓ ^ c ≤ sc.G
  depth_le : c * (m * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) ≤ g.β * sc.T
  exp_le_fld_2 : 2 * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) ≤ g.β * sc.T
  prop_fld_362 : sc.T ≤ T'
  prop_fld_1946 : T'⁻¹ ≤ sc.e
  val_fld_5444 : w.ArtinGaloisNs2642 cH sc g T'
  prop_fld_1576 : (g.β * T') ^ cH ≤ sc.G
  prop_fld_310 : sc.τ ≤ (T' ^ cH)⁻¹
  prop_fld_836 : g.β⁻¹ ≤ sc.τ
  prop_fld_1104 : sc.Y ^ (2 * m) * (g.β * T') ^ cH ≤ matrix_linear_exists_lem_1364
  prop_fld_828 : ∀ n ≤ 2 * m, sc.Y * (g.β * T') ^ cH ≤ sumDef_204 n
  log_le_fld_62 : Real.log q₀ ≤ Lp * g.η + 7 / m
  prop_fld_276 : g.η ≤ (m : ℝ)⁻¹
  log_abs_le_lem_82 : Real.log sc.T ≤ ℓ
  log_le_fld_24 : Real.log (g.β * sc.T) ≤ ℓ
  exp_le_fld_6 : 2 ≤ Real.exp (Lp * g.η)
  prop_fld_218 : 32 * c * m ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2

set_option maxHeartbeats 800000 in
theorem log_prime_exists_of_galois_lem (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hW : IsGaloisGaloisExistsPred L)
    (c c' IsSumEqPred54 cH : ℕ) (hc : 1 ≤ c) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ B : ℕ, ∃ D : ℝ, ∀ᶠ m : ℕ in Filter.atTop, ∀ q₀ : Nat.Primes,
      (q₀ : ℕ) ∈ primeAbsDef_8 L → (m : ℝ) ^ (2 * A - 1) ≤ q₀ → (q₀ : ℝ) ≤ (m : ℝ) ^ (2 * B) →
      ∃ (w : CombinatoricsGraphNs232 L) (P : PrimeProdStruct w c c' IsSumEqPred54 cH m q₀), P.ℓ ≤ D * Real.log m := by
  obtain ⟨matrixLinearDef_724, h_finrank_le_hyp_120⟩ : ∃ n : ℕ, n = Module.finrank ℚ L := ⟨_, rfl⟩
  have core_arithmetic_eq_lem_3242 : 1 ≤ matrixLinearDef_724 := h_finrank_le_hyp_120 ▸ Module.finrank_pos; obtain ⟨MatrixLinearNs2224, h_step_hyp_12108⟩ : ∃ n : ℕ, n = c' + IsSumEqPred54 + 1 := ⟨_, rfl⟩
  obtain ⟨h_le_hyp_7594, h_le_hyp_1734⟩ : ∃ n : ℕ, n = 4 * (MatrixLinearNs2224 + 1) + MatrixLinearNs2224 * cH + c' * IsSumEqPred54 + c' + IsSumEqPred54 := ⟨_, rfl⟩
  obtain ⟨W, h_nat_deg_eq_hyp⟩ : ∃ n : ℕ, n = (h_le_hyp_7594 + MatrixLinearNs2224) * (c' + IsSumEqPred54 + cH) := ⟨_, rfl⟩
  obtain ⟨CoreArithmeticNs1276, hBg⟩ : ∃ n : ℕ, n = W + h_le_hyp_7594 + c + c' + 5 := ⟨_, rfl⟩
  obtain ⟨h_step_hyp_61940, h_eq_hyp_1896⟩ : ∃ n : ℕ, n = MatrixLinearNs2224 * cH + MatrixLinearNs2224 := ⟨_, rfl⟩
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_eq_lem_13028⟩ : ∃ n : ℕ, n = h_step_hyp_61940 * (matrixLinearDef_724 + 1) := ⟨_, rfl⟩
  obtain ⟨matrix_linear_mem_lem_616, hz3⟩ : ∃ n : ℕ, n = h_step_hyp_61940 * (3 * matrixLinearDef_724) := ⟨_, rfl⟩
  obtain ⟨polynomialRingsDef_754, h_step_hyp_11988⟩ : ∃ n : ℕ, n = h_step_hyp_61940 * (4 * matrixLinearDef_724 + 1) := ⟨_, rfl⟩
  have h_le_hyp_12720 : matrix_linear_mem_lem_1776 ≤ polynomialRingsDef_754 := by rw [matrix_linear_eq_lem_13028, h_step_hyp_11988]; exact Nat.mul_le_mul_left _ (by omega)
  have h_le_hyp_13912 : matrix_linear_mem_lem_616 ≤ polynomialRingsDef_754 := by rw [hz3, h_step_hyp_11988]; exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨h_step_hyp_54494, h_step_hyp_1590⟩ : ∃ n : ℕ, n = (CoreArithmeticNs1276 + MatrixLinearNs2224) * 20 + polynomialRingsDef_754 + 1 := ⟨_, rfl⟩
  have val_fld_3716 : (h_le_hyp_7594 + 1) * c' ≤ W := by rw [h_nat_deg_eq_hyp]; exact Nat.mul_le_mul (by omega) (by omega)
  have val_fld_2744 : (h_le_hyp_7594 + 1) * IsSumEqPred54 ≤ W := by rw [h_nat_deg_eq_hyp]; exact Nat.mul_le_mul (by omega) (by omega)
  have h_le_hyp_12332 : (h_le_hyp_7594 + MatrixLinearNs2224) * cH ≤ W := by rw [h_nat_deg_eq_hyp]; exact Nat.mul_le_mul (by omega) (by omega)
  have hA1 : 1 ≤ MatrixLinearNs2224 := by omega
  obtain ⟨h_step_hyp_44098, C, val_fld_5594, h_step_hyp_14172⟩ :=
    finrank_exists_of_galois_lem L (A := (h_step_hyp_54494 : ℝ)) (by exact_mod_cast (by omega : 0 < h_step_hyp_54494))
  obtain ⟨w, h_step_hyp_59352⟩ := hW C; obtain ⟨coreArithmeticDef_2398, hBt⟩ : ∃ n : ℕ, n = ⌈h_step_hyp_44098⌉₊ := ⟨_, rfl⟩
  obtain ⟨Z₀, h_le_hyp_14048⟩ := prime_prod_le_of_log_lem L
  refine ⟨c + c' + 3, by omega, fun B => ?_⟩
  obtain ⟨matrixLinearDef_164, h_step_hyp_6868⟩ : ∃ n : ℕ, n = (4 * B + 5) * matrixLinearDef_724 + 2 * B + c + c' + 8 := ⟨_, rfl⟩
  obtain ⟨p1, hp1⟩ : ∃ n : ℕ, n = matrixLinearDef_164 * (h_le_hyp_7594 + 1) := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ n : ℕ, n = matrixLinearDef_164 * (coreArithmeticDef_2398 + 1 + W) := ⟨_, rfl⟩
  obtain ⟨CoreArithmeticNs3878, h_exists_hyp_264⟩ : ∃ n : ℕ, n = p1 + p2 + matrixLinearDef_164 + 4 * B + 2 * IsSumEqPred54 + 20 := ⟨_, rfl⟩
  refine ⟨CoreArithmeticNs3878, ?_⟩
  have h_tendsto_hyp_112 : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ matrixLinearDef_164) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by omega : matrixLinearDef_164 ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h_tendsto_hyp_112.eventually (h_step_hyp_14172 w h_step_hyp_59352), log_le_lem_420 (CoreArithmeticNs3878 : ℝ) c,
    Filter.eventually_ge_atTop (200 + 8 * c + c' + matrixLinearDef_724 + ⌈w.artinGaloisDef_1328 ^ 10⌉₊ + ⌈C⌉₊ + ⌈Z₀⌉₊ + 8 * w.m0 +
      ⌈Real.exp w.artinGaloisDef_1328⌉₊)] with m hxm hlc hmN
  intro q₀ hsplit h_step_hyp_1458 h_step_hyp_22926
  have h_le_hyp_8682 : (200 : ℝ) ≤ m := by exact_mod_cast (by omega : 200 ≤ m)
  have h_step_hyp_54232 : 8 * (c : ℝ) ≤ m := by exact_mod_cast (by omega : 8 * c ≤ m)
  have h_step_hyp_11884 : c' ≤ m := by omega
  have hdm : (matrixLinearDef_724 : ℝ) ≤ m := by exact_mod_cast (by omega : matrixLinearDef_724 ≤ m)
  have h_log_hyp_46 : w.artinGaloisDef_1328 ^ 10 ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈w.artinGaloisDef_1328 ^ 10⌉₊ ≤ m))
  have prop_fld_2190 : C ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈C⌉₊ ≤ m))
  have h_le_hyp_7900 : Z₀ ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Z₀⌉₊ ≤ m))
  have h_exp_le_hyp_104 : Real.exp w.artinGaloisDef_1328 ≤ m :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp w.artinGaloisDef_1328⌉₊ ≤ m))
  have h_step_hyp_44366 : 8 * (w.m0 : ℝ) ≤ m := by exact_mod_cast (by omega : 8 * w.m0 ≤ m)
  have hu1 : (1 : ℝ) ≤ m := by linarith only [h_le_hyp_8682]
  have hu0 : (0 : ℝ) < m := by linarith only [h_le_hyp_8682]
  have h_step_hyp_37632 : ∀ n : ℕ, (1 : ℝ) ≤ (m : ℝ) ^ n := fun n => one_le_pow₀ hu1
  have h_lt_hyp_156 : ∀ n : ℕ, (0 : ℝ) < (m : ℝ) ^ n := fun n => pow_pos hu0 n
  have h_step_hyp_20508 : ∀ i j : ℕ, i ≤ j → (m : ℝ) ^ i ≤ (m : ℝ) ^ j := fun i j h => pow_le_pow_right₀ hu1 h
  have h_log_hyp_118 : 1 ≤ Real.log m := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_d9, h_le_hyp_8682])
  have h_lt_hyp_562 : (4 : ℝ) ≤ m := by linarith only [h_le_hyp_8682]
  have h_step_hyp_38698 : 4 * (m : ℝ) * m ≤ (m : ℝ) ^ 4 := CoreArithmeticNs2272.core_arithmetic_le_lem_1938 h_lt_hyp_562
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (m : ℝ) ^ matrixLinearDef_164 := ⟨_, rfl⟩
  rw [← hT] at hxm
  have val_fld_5822 : 1 ≤ T := by rw [hT]; exact h_step_hyp_37632 matrixLinearDef_164
  have val_fld_2864 : 0 < T := by linarith only [val_fld_5822]
  have h_le_hyp_6890 : ∀ i j : ℕ, i ≤ j → T ^ i ≤ T ^ j := fun i j h => pow_le_pow_right₀ val_fld_5822 h
  have h_lt_hyp_1728 : ∀ n : ℕ, 0 < T ^ n := fun n => pow_pos val_fld_2864 n
  have h_step_hyp_62546 : ∀ n : ℕ, 1 ≤ T ^ n := fun n => one_le_pow₀ val_fld_5822
  have h_step_hyp_4510 : ∀ n : ℕ, n ≤ matrixLinearDef_164 → (m : ℝ) ^ n ≤ T := fun n h => by rw [hT]; exact h_step_hyp_20508 n matrixLinearDef_164 h
  have h_le_hyp_15316 : (m : ℝ) ≤ T := by have := h_step_hyp_4510 1 (by omega); rwa [pow_one] at this
  have h_le_hyp_12614 : 200 ≤ T := by linarith only [h_le_hyp_8682, h_le_hyp_15316]
  have h_le_hyp_7550 : ∀ n : ℕ, 1 ≤ n → T ≤ T ^ n := fun n h => by have := h_le_hyp_6890 1 n h; rwa [pow_one] at this
  have h_le_hyp_1394 : (m : ℝ) ^ 3 ≤ T := h_step_hyp_4510 3 (by omega); have h_step_hyp_55332 : (m : ℝ) ^ 4 ≤ T := h_step_hyp_4510 4 (by omega)
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q₀ := by exact_mod_cast q₀.2.pos
  have h_le_hyp_2338 : (1 : ℝ) ≤ q₀ := by exact_mod_cast q₀.2.one_lt.le
  have h_step_hyp_43328 : (q₀ : ℝ) ≤ T := h_step_hyp_22926.trans (h_step_hyp_4510 _ (by omega))
  have h_le_hyp_11352 : (m : ℝ) ^ (c + c' + 4) ≤ ((q₀ : ℕ) : ℝ) := (h_step_hyp_20508 _ _ (by omega)).trans h_step_hyp_1458
  have h_log_le_hyp_608 : 0 ≤ Real.log q₀ := Real.log_nonneg h_le_hyp_2338
  have h_log_le_hyp_174 : Real.log q₀ ≤ ((2 * B : ℕ) : ℝ) * Real.log m := by
    have := Real.log_le_log polynomial_rings_eq_lem_1442 h_step_hyp_22926; rwa [Real.log_pow] at this
  have h_step_hyp_29340 : 50 * (m : ℝ) ^ (c' + 1) ≤ T := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith : (50 : ℝ) ≤ m) (h_lt_hyp_156 (c' + 1)).le
    have h2 : (m : ℝ) * (m : ℝ) ^ (c' + 1) = (m : ℝ) ^ (c' + 2) := by ring
    have h3 := h_step_hyp_4510 (c' + 2) (by omega)
    linarith only [h1, h2, h3]
  obtain ⟨η, Lp, K, h_lt_hyp_1032, h_le_hyp_1548, h_le_hyp_13782, h_mem_hyp_272, h_step_hyp_44966, h_le_hyp_9434, h_step_hyp_21354, h_step_hyp_868, h_step_hyp_23198, h_step_hyp_40964, h_exp_le_hyp_154, hKL, htop, h_exp_le_hyp_98,
    h_log_abs_le_hyp_24⟩ := log_exp_exists_lem_2 c c' h_le_hyp_8682 h_step_hyp_29340 h_le_hyp_11352
  have h_step_hyp_4904 : 0 < Real.exp (Lp * η) := Real.exp_pos _
  have h_zmod_eq_hyp_14 : Real.exp (Lp * η) ≤ q₀ :=
    h_step_hyp_868.trans (mul_le_of_le_one_right polynomial_rings_eq_lem_1442.le (by have h := one_div_pos.2 val_fld_2864; linarith only [h]))
  have h_le_hyp_7238 : Real.exp (Lp * η) ≤ T := h_zmod_eq_hyp_14.trans h_step_hyp_43328
  have val_fld_1674 : Real.exp (Lp * η) ≤ 2 * (m : ℝ) ^ (2 * B) := by linarith only [h_zmod_eq_hyp_14, h_step_hyp_22926, h_lt_hyp_156 (2 * B)]
  obtain ⟨h_exp_hyp_118, h_abs_le_hyp_20⟩ := CoreArithmeticNs2272.core_arithmetic_le_of_log_lem_28 (E := Real.exp (K * η)) (K := (K : ℝ)) h_le_hyp_8682 polynomial_rings_eq_lem_1442 h_step_hyp_22926
    (h_step_hyp_4510 _ (by omega)) (h_step_hyp_4510 _ (by omega)) h_exp_le_hyp_98 h_log_abs_le_hyp_24
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = (CoreArithmeticNs3878 : ℝ) * Real.log m := ⟨_, rfl⟩
  have h_step_hyp_32960 : ∀ N : ℕ, N ≤ CoreArithmeticNs3878 → (N : ℝ) * Real.log m ≤ ℓ := fun N h => by
    rw [hℓ]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith only [h_log_hyp_118])
  have h_step_hyp_55998 : ∀ N : ℕ, N ≤ CoreArithmeticNs3878 → (N : ℝ) ≤ ℓ := fun N h =>
    (le_mul_of_one_le_right (Nat.cast_nonneg N) h_log_hyp_118).trans (h_step_hyp_32960 N h)
  have h_le_hyp_12394 : 2 ≤ ℓ := by have := h_step_hyp_55998 2 (by omega); push_cast at this; linarith only [this]
  have h_le_hyp_13276 : 1 ≤ ℓ := by linarith only [h_le_hyp_12394]
  have h_step_hyp_7750 : 0 ≤ ℓ := by linarith only [h_le_hyp_13276]
  have h_cont_hyp_6 : ℓ ^ c ≤ m := by rw [hℓ]; exact hlc
  have h_le_hyp_6858 : ℓ ≤ ℓ ^ c := le_self_pow₀ h_le_hyp_13276 (by omega); have h_ne_zero_hyp_256 : ℓ ≤ m := h_le_hyp_6858.trans h_cont_hyp_6
  have h_mem_hyp_102 : (2 * IsSumEqPred54 + 11 : ℝ) ≤ ℓ := by
    have := h_step_hyp_55998 (2 * IsSumEqPred54 + 11) (by omega); push_cast at this; linarith only [this]
  have h_log_le_hyp_1120 : Real.log m ≤ ℓ := by have := h_step_hyp_32960 1 (by omega); rwa [Nat.cast_one, one_mul] at this
  have h_log_le_hyp_156 : Real.log q₀ ≤ ℓ := h_log_le_hyp_174.trans (h_step_hyp_32960 _ (by omega))
  have h_step_hyp_8594 : ∀ j : ℕ, matrixLinearDef_164 * j ≤ CoreArithmeticNs3878 → Real.log (T ^ j) ≤ ℓ := fun j hj => by
    rw [hT, ← pow_mul, Real.log_pow]; exact h_step_hyp_32960 _ hj
  have h_log_height_hyp_12 : Real.log T ≤ ℓ := by have := h_step_hyp_8594 1 (by omega); rwa [pow_one] at this
  have h_log_hyp_580 : Real.log (T ^ h_le_hyp_7594 * T) ≤ ℓ := by rw [← pow_succ]; exact h_step_hyp_8594 _ (by omega)
  have h_le_hyp_13428 : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := CoreArithmeticNs2272.core_arithmetic_le_lem_5380 h_step_hyp_7750 h_ne_zero_hyp_256
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, ζ = (T ^ h_step_hyp_61940)⁻¹ := ⟨_, rfl⟩
  have hζ1 : ζ ≤ 1 := by rw [hζ]; exact inv_le_one_of_one_le₀ (h_step_hyp_62546 h_step_hyp_61940)
  have h_step_hyp_60752 : T ^ (-((h_step_hyp_54494 : ℝ) / (3 * (Module.finrank ℚ L : ℝ)))) ≤ ζ := by
    rw [hζ, ← h_finrank_le_hyp_120]; exact CoreArithmeticNs2272.core_arithmetic_le_lem_4966 val_fld_5822 core_arithmetic_eq_lem_3242 (by omega)
  obtain ⟨w', ω, IsMatrixLinearExistsPred544, h_step_hyp_29768, h_step_hyp_35434, h_step_hyp_39858, h_eq_hyp_9586, h_step_hyp_26046, h_step_hyp_31104, h_eq_hyp_4898, hΛ⟩ := hxm ζ h_step_hyp_60752 hζ1
  rw [Real.rpow_natCast] at h_eq_hyp_9586
  rw [← h_finrank_le_hyp_120] at hΛ
  have hYW : T ^ W ≤ (IsMatrixLinearExistsPred544 : ℝ) := (h_le_hyp_6890 W h_step_hyp_54494 (by omega)).trans h_eq_hyp_9586; have h_le_hyp_8164 : 1 ≤ T ^ W := h_step_hyp_62546 W
  have h_le_hyp_1498 : (1 : ℝ) ≤ IsMatrixLinearExistsPred544 := h_le_hyp_8164.trans hYW
  obtain ⟨h_step_hyp_53844, h_step_hyp_34480, h_step_hyp_63340⟩ := CoreArithmeticNs2272.core_arithmetic_le_lem_3436 (W := W) (coreArithmeticDef_2398 := coreArithmeticDef_2398) (by linarith only [h_le_hyp_12614]) h_le_hyp_1498 h_step_hyp_26046
    (by rw [hBt]; exact Nat.le_ceil h_step_hyp_44098)
  have h_le_hyp_2530 : (1 : ℝ) ≤ 2 * IsMatrixLinearExistsPred544 := by linarith only [h_le_hyp_1498]
  have h_log_hyp_192 : Real.log (2 * (IsMatrixLinearExistsPred544 : ℝ) * T ^ W) ≤ ℓ :=
    (Real.log_le_log h_step_hyp_53844 h_step_hyp_34480).trans (h_step_hyp_8594 _ (by omega))
  have h_log_hyp_74 : Real.log (2 * (IsMatrixLinearExistsPred544 : ℝ)) ≤ ℓ :=
    (Real.log_le_log (by linarith only [h_le_hyp_2530]) h_step_hyp_63340).trans h_log_hyp_192
  have h_step_hyp_11766 : T ^ ((CoreArithmeticNs1276 + MatrixLinearNs2224) * 20) ≤ ω.Λ := by
    rw [hζ, inv_pow, ← pow_mul, ← matrix_linear_eq_lem_13028] at hΛ
    exact CoreArithmeticNs2272.artin_galois_le_lem_1582 val_fld_5822 val_fld_5594 (prop_fld_2190.trans h_le_hyp_15316) (by omega) h_eq_hyp_9586 hΛ
  have h_step_hyp_63368 : ((2 * m : ℕ) : ℝ) * Real.log (2 * (IsMatrixLinearExistsPred544 : ℝ)) ≤ T := by
    push_cast; exact CoreArithmeticNs2272.core_arithmetic_le_lem_5418 (by linarith only [h_le_hyp_8682]) (h_log_hyp_74.trans h_ne_zero_hyp_256) h_le_hyp_1394
  have h_le_hyp_9338 : T ^ W ≤ T ^ CoreArithmeticNs1276 := h_le_hyp_6890 _ _ (by omega)
  have h_le_hyp_6904 : T ^ W ≤ ω.Λ := (h_le_hyp_6890 _ _ (by omega)).trans h_step_hyp_11766
  have h_lt_hyp_1864 : w'.artinGaloisDef_1328 ^ 10 ≤ T := by rw [h_step_hyp_35434]; exact h_log_hyp_46.trans h_le_hyp_15316
  rw [hζ] at h_step_hyp_31104
  obtain ⟨sc, sc₁, g, h_step_hyp_59734, h_step_hyp_39998, h_eq_hyp_9500, h_le_hyp_1006, h_step_hyp_35210, h_eq_hyp_3642, h_step_hyp_21584, h_step_hyp_35080, h_ne_zero_hyp_1156, h_mem_hyp_3100, h_ideal_le_hyp_20, h_step_hyp_19634, h_deriv_norm_le_hyp, h_le_hyp_9454,
    h_step_hyp_28314, h_step_hyp_47854, h_lt_hyp_672, h_mem_hyp_2110, h_step_hyp_21130, h_mem_hyp_874, h_card_lt_hyp⟩ := ArtinGaloisNs2272.artin_galois_prop_of_galois_log_lem_2 (h_le_hyp_7594 := h_le_hyp_7594) (CoreArithmeticNs1276 := CoreArithmeticNs1276) (W := W) (h_step_hyp_61940 := h_step_hyp_61940) w' ω h_le_hyp_12614 hA1
    (by omega) (by omega) (by omega) (by omega : 1 ≤ m) h_eq_hyp_4898 h_step_hyp_63368
    (by linarith only [h_log_hyp_74, h_ne_zero_hyp_256, h_le_hyp_15316]) h_step_hyp_11766 h_lt_hyp_1032 h_le_hyp_1548 h_abs_le_hyp_20 h_exp_hyp_118 hYW h_le_hyp_6904 h_step_hyp_31104 h_lt_hyp_1864
  have hP1 : (T ^ h_le_hyp_7594 * T) ^ c' ≤ T ^ W := by rw [← pow_succ, ← pow_mul]; exact h_le_hyp_6890 _ _ val_fld_3716
  have hP2 : (T ^ h_le_hyp_7594 * T) ^ IsSumEqPred54 ≤ T ^ W := by rw [← pow_succ, ← pow_mul]; exact h_le_hyp_6890 _ _ val_fld_2744
  have h_eq_hyp_1636 : (T ^ h_le_hyp_7594 * T ^ MatrixLinearNs2224) ^ cH ≤ T ^ W := by rw [← pow_add, ← pow_mul]; exact h_le_hyp_6890 _ _ h_le_hyp_12332
  have h_mem_hyp_672 : T ≤ T ^ MatrixLinearNs2224 := h_le_hyp_7550 MatrixLinearNs2224 hA1
  have h_le_hyp_4040 : (T ^ MatrixLinearNs2224) ^ cH ≤ T ^ h_le_hyp_7594 := by rw [← pow_mul]; exact h_le_hyp_6890 _ _ (by omega)
  have h_step_hyp_56604 : w'.ArtinGaloisNs2642 cH sc g (T ^ MatrixLinearNs2224) :=
    h_mem_hyp_874 cH (T ^ MatrixLinearNs2224) h_mem_hyp_672 h_le_hyp_4040 h_eq_hyp_1636
      (by rw [← pow_mul]; exact inv_anti₀ (h_lt_hyp_1728 _) (h_le_hyp_6890 _ _ (by omega)))
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : ℝ, Z = ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨h_le_hyp_13776, h_step_hyp_24012⟩ := CoreArithmeticNs2272.core_arithmetic_le_lem_4394 h_lt_hyp_562 h_le_hyp_2338 h_step_hyp_22926
  rw [← IsConvexMeasureExistsPred82] at h_le_hyp_13776 h_step_hyp_24012
  have h_mem_hyp_2948 : (m : ℝ) ≤ Z := by
    have := h_step_hyp_20508 1 4 (by omega); rw [pow_one] at this; exact this.trans h_le_hyp_13776
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (2 * (IsMatrixLinearExistsPred544 : ℝ) * T ^ W) ^ (2 * m + 2) := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by rw [hX]; exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le h_le_hyp_2530 h_le_hyp_8164)
  have h_log_le_hyp_386 : Real.log X ≤ (2 * m + 2) * ℓ := by
    rw [hX, Real.log_pow]; push_cast
    exact mul_le_mul_of_nonneg_left h_log_hyp_192 (by positivity)
  have h_log_le_hyp_1110 : Real.log X ≤ Z := CoreArithmeticNs2272.core_arithmetic_le_lem_2034 h_lt_hyp_562 h_ne_zero_hyp_256 h_log_le_hyp_386 h_le_hyp_13776
  obtain ⟨Qs, hQs, h_step_hyp_39138, hNX⟩ := h_le_hyp_14048 Z X (h_le_hyp_7900.trans h_mem_hyp_2948) hX1 h_log_le_hyp_1110
  obtain ⟨N₀, hN₀⟩ : ∃ n : ℕ, n = ∏ Q ∈ Qs, (Q : ℕ) := ⟨_, rfl⟩
  rw [← hN₀] at h_step_hyp_39138 hNX
  have h_lt_hyp_1582 : 0 < N₀ := by rw [hN₀]; exact Finset.prod_pos fun Q _ => Q.2.pos
  have h_lt_hyp_1458 : (0 : ℝ) < N₀ := by exact_mod_cast h_lt_hyp_1582
  obtain ⟨h_step_hyp_14992, h_step_hyp_32918, h_step_hyp_28268, matrix_linear_eq_lem_5150⟩ :=
    CoreArithmeticNs2272.exp_le_lem_584 (N := (N₀ : ℝ)) val_fld_5822 h_le_hyp_1498 (by rw [← hX]; exact h_step_hyp_39138)
  have h_exp_hyp_80 : Real.exp (ℓ ^ c) ≤ N₀ := matrix_linear_eq_lem_5150 _ h_cont_hyp_6
  have hcard : (Fintype.card w'.D : ℝ) = matrixLinearDef_724 := by exact_mod_cast w'.finrank_card_le_lem_2.trans h_finrank_le_hyp_120.symm
  have h_card_hyp_100 : (1 : ℝ) ≤ Fintype.card w'.D := by rw [hcard]; exact_mod_cast core_arithmetic_eq_lem_3242
  have h_le_hyp_15300 : (1 : ℝ) ≤ w'.m0 := by exact_mod_cast w'.val_fld_6436.val_fld_5288
  have h_le_hyp_8742 : Real.log (8 * (w'.m0 : ℝ)) ≤ ℓ :=
    (Real.log_le_log (by linarith only [h_le_hyp_15300]) (by rw [h_step_hyp_39858]; exact h_step_hyp_44366)).trans h_log_le_hyp_1120
  obtain ⟨e, v₁, sumDef_204, hv₁, h_mem_hyp_18, h_step_hyp_18240, h_step_hyp_13926, h_step_hyp_37118, h_log_hyp_442, h_step_hyp_23290, h_step_hyp_33624⟩ :=
    CoreArithmeticNs2272.log_mono_exists_lem (a := IsSumEqPred54) h_card_hyp_100 val_fld_5822 h_le_hyp_2338 w'.val_fld_6436.val_fld_5288 h_lt_hyp_1582 h_le_hyp_8742 h_log_height_hyp_12
  obtain ⟨matrix_linear_exists_lem_1364, h_step_hyp_45578⟩ : ∃ n : ℕ, n = sumDef_204 (2 * m) := ⟨_, rfl⟩
  have h_le_hyp_4804 : (N₀ : ℝ) ≤ matrix_linear_exists_lem_1364 := by rw [h_step_hyp_45578]; exact h_step_hyp_23290 _
  have h_le_hyp_14900 : (1 : ℝ) ≤ matrix_linear_exists_lem_1364 := (by exact_mod_cast h_lt_hyp_1582 : (1 : ℝ) ≤ N₀).trans h_le_hyp_4804
  have h_log_le_hyp_1086 : Real.log matrix_linear_exists_lem_1364 ≤ m * ℓ ^ 2 := by
    have abs_sum_le_lem_246 : (0 : ℝ) < v₁ := by rw [hv₁]; exact_mod_cast Nat.ceil_pos.2 (h_lt_hyp_1728 IsSumEqPred54)
    have h_lt_hyp_114 : (0 : ℝ) < (w'.m0 : ℝ) * 2 ^ e (2 * m) * v₁ :=
      mul_pos (mul_pos (by linarith only [h_le_hyp_15300]) (by positivity)) abs_sum_le_lem_246
    have h3 := h_log_hyp_442 (2 * m)
    push_cast at h3
    rw [h_step_hyp_45578, h_step_hyp_33624]
    exact CoreArithmeticNs2272.log_le_lem_1502 h_lt_hyp_1458 h_lt_hyp_114 (by linarith only [h_le_hyp_13776, h_lt_hyp_156 4]) hX1 h_card_hyp_100 hNX h_step_hyp_24012
      (by rw [Real.log_pow]; exact h_step_hyp_32960 _ (by omega)) h_log_le_hyp_386 h_log_le_hyp_608 h_log_le_hyp_156 hu1 h3 h_mem_hyp_102
  have h_log_le_hyp_1102 : 0 ≤ Real.log matrix_linear_exists_lem_1364 := Real.log_nonneg h_le_hyp_14900
  have h_log_le_hyp_1182 : Real.log matrix_linear_exists_lem_1364 ≤ T := (h_log_le_hyp_1086.trans h_le_hyp_13428).trans h_le_hyp_1394
  have h_step_hyp_59736 : (Fintype.card w'.D : ℝ) * (m * ℓ ^ 2) ≤ T := by
    rw [hcard]
    have h1 := mul_le_mul hdm h_le_hyp_13428 (by positivity) hu0.le
    have h2 : (m : ℝ) * (m : ℝ) ^ 3 = (m : ℝ) ^ 4 := by ring
    linarith only [h1, h2, h_step_hyp_55332]
  have h_card_le_hyp_64 : (4 * ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2) ^ Fintype.card w'.D ≤ T := by
    rw [← IsConvexMeasureExistsPred82, w'.finrank_card_le_lem_2, ← h_finrank_le_hyp_120]
    calc (4 * Z) ^ matrixLinearDef_724 ≤ ((m : ℝ) ^ (4 * B + 5)) ^ matrixLinearDef_724 :=
          pow_le_pow_left₀ (by linarith only [h_le_hyp_13776, h_lt_hyp_156 4]) h_step_hyp_24012 matrixLinearDef_724
      _ = (m : ℝ) ^ ((4 * B + 5) * matrixLinearDef_724) := by rw [← pow_mul]
      _ ≤ T := h_step_hyp_4510 _ (by omega)
  have h_step_hyp_46764 : 32 * (c : ℝ) * m ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 := by
    rw [← IsConvexMeasureExistsPred82]
    have := mul_le_mul_of_nonneg_right h_step_hyp_54232 hu0.le
    linarith only [this, h_step_hyp_38698, h_le_hyp_13776]
  have h_le_hyp_11870 : w.artinGaloisDef_1328 ≤ ℓ := by
    calc w.artinGaloisDef_1328 = Real.log (Real.exp w.artinGaloisDef_1328) := (Real.log_exp _).symm
      _ ≤ Real.log m := Real.log_le_log (Real.exp_pos _) h_exp_le_hyp_104
      _ ≤ ℓ := h_log_le_hyp_1120
  have h_le_hyp_4640 : ∀ j : ℕ, 0 ≤ (T ^ h_le_hyp_7594 * T) ^ j := fun j => (pow_pos (mul_pos (h_lt_hyp_1728 h_le_hyp_7594) val_fld_2864) j).le
  have h_le_hyp_11774 : 0 ≤ (T ^ h_le_hyp_7594 * T ^ MatrixLinearNs2224) ^ cH := (pow_pos (mul_pos (h_lt_hyp_1728 h_le_hyp_7594) (h_lt_hyp_1728 MatrixLinearNs2224)) cH).le
  refine ⟨w', {
      sc := sc, sc₁ := sc₁, g := g, Lp := Lp, ℓ := ℓ, T' := T ^ MatrixLinearNs2224, Qs := Qs, N₀ := N₀, e := e,
      v₁ := v₁, sumDef_204 := sumDef_204, matrix_linear_exists_lem_1364 := matrix_linear_exists_lem_1364,
      n_eq := h_step_hyp_39998, n₁ := h_mem_hyp_3100, ω₁ := h_ne_zero_hyp_1156.trans h_step_hyp_59734.symm, T₁ := h_ideal_le_hyp_20.trans h_eq_hyp_9500.symm,
      e₁ := h_step_hyp_19634.trans h_le_hyp_1006.symm, τ₁ := h_deriv_norm_le_hyp.trans h_step_hyp_35210.symm, G₁ := h_le_hyp_9454.trans h_eq_hyp_3642.symm,
      lo₁ := h_step_hyp_28314.trans h_step_hyp_21584.symm, Y₁ := h_step_hyp_47854.trans h_step_hyp_35080.symm,
      prod_mem_fld := hN₀, prop_fld_952 := h_mem_hyp_18, prop_fld_516 := h_step_hyp_45578, prop_fld_956 := h_step_hyp_18240, prop_fld_94 := by rw [h_eq_hyp_9500]; exact hv₁,
      card_le_fld_26 := fun n _ => by rw [h_eq_hyp_9500]; exact h_step_hyp_13926 n, matrix_linear_eq_lem_4676 := fun n hn => h_step_hyp_37118 hn,
      prop_fld_426 := fun n _ => h_log_hyp_442 n, prop_fld_1218 := h_step_hyp_11884, prop_fld_1668 := h_le_hyp_12394,
      artin_galois_le_lem_1012 := by rw [h_step_hyp_35080, h_step_hyp_21584]; linarith only [h_le_hyp_1498], val_fld_244 := h_card_lt_hyp c' (by omega) hP1,
      artin_galois_le_lem_1856 := by rw [h_step_hyp_35434]; exact h_le_hyp_11870, log_sqrt_le_fld := by rw [h_step_hyp_35080]; exact h_log_hyp_74, prop_fld_1780 := h_ne_zero_hyp_256, prop_fld_852 := h_cont_hyp_6,
      prop_fld_1322 := by rw [h_mem_hyp_2110]; exact h_le_hyp_13782, prop_fld_1096 := by rw [h_mem_hyp_2110]; exact h_step_hyp_40964,
      exp_le_fld_14 := by
        rw [h_lt_hyp_672, h_mem_hyp_2110, h_step_hyp_21130]
        calc 4 * ((m : ℝ) ^ 2 * (T ^ h_le_hyp_7594 * Real.exp (Lp * η) * (m : ℝ) ^ c)) =
              T ^ h_le_hyp_7594 * (4 * (m : ℝ) ^ (c + 2) * Real.exp (Lp * η)) := by ring
          _ ≤ T ^ h_le_hyp_7594 * Real.exp (K * η) := mul_le_mul_of_nonneg_left htop (h_lt_hyp_1728 h_le_hyp_7594).le,
      prop_fld_304 := by rw [h_eq_hyp_9500]; exact h_step_hyp_4510 c' (by omega),
      prop_fld_550 := by rw [h_step_hyp_35080, h_lt_hyp_672, h_eq_hyp_9500]; exact (h_step_hyp_32918 _ (h_le_hyp_4640 c') hP1).trans h_le_hyp_4804, log_le_fld_26 := h_log_le_hyp_1086,
      prop_fld_1134 := fun n _ => by
        rw [h_step_hyp_35080, h_lt_hyp_672, h_eq_hyp_9500]
        exact ⟨(h_step_hyp_28268 _ (h_le_hyp_4640 c') hP1).trans (h_step_hyp_23290 n), h_exp_hyp_80.trans (h_step_hyp_23290 n)⟩,
      val_fld_6252 := h_card_lt_hyp IsSumEqPred54 (by omega) hP2, prop_fld_2004 := by rw [h_eq_hyp_9500, h_mem_hyp_2110]; exact h_step_hyp_44966, prop_fld_272 := hsplit,
      prop_fld_2394 := by rw [h_eq_hyp_9500]; exact h_step_hyp_43328, core_arithmetic_ne_lem_180 := by rw [h_step_hyp_21130]; exact hKL, exp_le_fld_16 := by rw [h_mem_hyp_2110, h_eq_hyp_9500]; exact h_step_hyp_868,
      exp_le_fld_10 := by rw [h_mem_hyp_2110]; exact ⟨h_le_hyp_9434, h_step_hyp_21354⟩, prop_fld_710 := fun Q hQ => (hQs Q hQ).1,
      prop_fld_258 := fun Q hQ => by rw [← IsConvexMeasureExistsPred82]; exact ⟨(hQs Q hQ).2.1, (hQs Q hQ).2.2⟩,
      card_le_fld_2 := by rw [h_eq_hyp_9500]; exact h_card_le_hyp_64,
      prop_fld_2150 := by
        rw [h_step_hyp_35080, h_lt_hyp_672, h_eq_hyp_9500, pow_mul (T ^ h_le_hyp_7594 * T) IsSumEqPred54]
        exact h_step_hyp_14992 _ (pow_nonneg (h_le_hyp_4640 IsSumEqPred54) _) (pow_le_pow_left₀ (h_le_hyp_4640 IsSumEqPred54) hP2 _),
      card_le_fld := by rw [h_eq_hyp_9500]; exact h_step_hyp_59736,
      witt_subspace_le_lem_648 := by
        rw [h_lt_hyp_672]; exact (pow_le_pow_left₀ hu0.le h_le_hyp_15316 _).trans (h_le_hyp_6890 _ _ (by omega)),
      sum_prop_of_mvpoly_poly_lem_4 := by
        rw [h_lt_hyp_672, h_mem_hyp_2110, h_eq_hyp_3642]
        exact (core_arithmetic_le_lem_5702 hu0.le h_le_hyp_15316 (by linarith only [h_le_hyp_12614]) h_step_hyp_4904.le h_le_hyp_7238 h_log_le_hyp_1102 h_log_le_hyp_1182 h_step_hyp_7750
          (h_cont_hyp_6.trans h_le_hyp_15316)).trans (h_le_hyp_6890 _ CoreArithmeticNs1276 (by omega)),
      depth_le := by
        rw [h_lt_hyp_672, h_mem_hyp_2110, h_eq_hyp_9500]
        exact core_arithmetic_le_lem_1678 (a := 2 * B) (by have h := (Nat.cast_nonneg c : (0 : ℝ) ≤ c); linarith only [h_step_hyp_54232, h]) hu0 (h_lt_hyp_1728 h_le_hyp_7594).le h_step_hyp_4904.le val_fld_1674 (h_step_hyp_4510 _ (by omega)),
      exp_le_fld_2 := by
        rw [h_lt_hyp_672, h_mem_hyp_2110, h_eq_hyp_9500]
        exact CoreArithmeticNs2272.abelian_heights_le_lem_48 h_lt_hyp_562 (h_lt_hyp_1728 h_le_hyp_7594).le h_step_hyp_4904.le val_fld_1674 (h_step_hyp_4510 _ (by omega)),
      prop_fld_362 := by rw [h_eq_hyp_9500]; exact h_mem_hyp_672, prop_fld_1946 := by rw [h_le_hyp_1006], val_fld_5444 := h_step_hyp_56604,
      prop_fld_1576 := by rw [h_lt_hyp_672, h_eq_hyp_3642]; exact h_eq_hyp_1636.trans h_le_hyp_9338,
      prop_fld_310 := by rw [h_step_hyp_35210]; exact inv_anti₀ (pow_pos (h_lt_hyp_1728 MatrixLinearNs2224) cH) h_le_hyp_4040, prop_fld_836 := by rw [h_lt_hyp_672, h_step_hyp_35210],
      prop_fld_1104 := by rw [h_step_hyp_35080, h_lt_hyp_672]; exact (h_step_hyp_32918 _ h_le_hyp_11774 h_eq_hyp_1636).trans h_le_hyp_4804,
      prop_fld_828 := fun n _ => by rw [h_step_hyp_35080, h_lt_hyp_672]; exact (h_step_hyp_28268 _ h_le_hyp_11774 h_eq_hyp_1636).trans (h_step_hyp_23290 n),
      log_le_fld_62 := by rw [h_mem_hyp_2110]; exact h_step_hyp_23198, prop_fld_276 := by rw [h_mem_hyp_2110]; exact h_mem_hyp_272,
      log_abs_le_lem_82 := by rw [h_eq_hyp_9500]; exact h_log_height_hyp_12, log_le_fld_24 := by rw [h_lt_hyp_672, h_eq_hyp_9500]; exact h_log_hyp_580,
      exp_le_fld_6 := by rw [h_mem_hyp_2110]; exact h_exp_le_hyp_154,
      prop_fld_218 := h_step_hyp_46764 }, hℓ.le⟩

end AnalyticZeroFree.Field.Quantitative
