module
public import Proofs.ConvexMeasure.TensorLiouvilleNs168ConvexMeasureStruct100
public import Proofs.ConvexMeasure.TensorLiouvilleNs168AbsLe1936
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure362
public import Proofs.ConvexMeasure.ConvexMeasureNs1532LogExpSqrt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.TensorLiouvilleNs168.ConvexMeasureNs900
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.ConvexMeasureNs1532

structure ConvexMeasureStruct64 (c₂ : ℝ) (c : ℕ) (Θ : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ]
    (f : Λ → ℤ → ℕ) (e e' : ℕ → ℕ) (G : ℕ) (E ρ o ε lo U δ zc : ℝ) : Prop where
  core_arithmetic_le_lem_686 : 10 ^ 9 ≤ Θ
  combinatorics_graph_le_lem_680 : m ≤ sc.n
  coreArithmeticDef_804 : ConvexMeasureNs1968 η f
  val_le_lem_24 : ∀ ℓ k, f ℓ k ≤ m
  tot_deg_le_lem_36 : ∀ s ≤ m, e s ≤ e' s
  supp_coeff_eq_zero_of_mvpoly_poly_lem : e' 0 = e 0
  prop_fld_2206 : Θ ^ c₂ ≤ 2 ^ G
  abelian_heights_eq_lem_3072 : ∀ s < m, e s + G + 1 ≤ e (s + 1)
  floor : (m + 1) * Real.log 5 + c * Real.log sc.T ≤ ((e 0 : ℝ) - 1) * Real.log 2
  prop_fld_2266 : ∀ s ≤ m, (m : ℝ) ^ 2 * e' s ≤ Θ
  tot_deg_le_fld : ρ ≤ Θ
  prop_fld_590 : 0 ≤ E
  submodule_le_lem_128 : E ≤ Θ
  card_le_lem_534 : ε ≤ Θ ^ (-c₂)
  prop_fld_1642 : 0 ≤ o
  core_arithmetic_le_lem_2186 : o ≤ sc.T ^ (-(1 / 2 : ℝ)) / 2
  core_arithmetic_eq_lem_19336 : ∀ s ≤ m, Real.log (2 ^ e' s) ≤ sc.T ^ (1 / 2000 : ℝ)
  log_le_fld_48 : ∀ s ≤ m, zc + c * Real.log sc.T + Real.log 2 ≤ Real.log (2 ^ e s)
  convex_measure_le_lem_1784 : 2 * sc.n * Real.log sc.Y + c * Real.log sc.T ≤ lo
  lo_le : lo ≤ 3 * Θ
  core_arithmetic_le_lem_1444 : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)
  prop_fld_1998 : 0 ≤ δ
  combinatorics_graph_le_lem_2790 : 2 * sc.T ^ (1 / 2000 : ℝ) + Θ ^ 3 ≤ U
  prop_fld_996 : 0 ≤ zc
  core_arithmetic_le_lem_2532 : zc ≤ lo
  abelian_heights_eq_lem_2442 : ConvexMeasureNs848 w sc h η m 0 (logDef_38 η) lo (U + 30 * Real.log sc.T) zc
  env : ConvexMeasureNs1330 c Θ sc h η (Fintype.card Λ * (m + 1))
  prop_fld_500 : (Fintype.card Λ * (m + 1) : ℝ) * (4 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ)

def convexMeasureDef_216 (Θ : ℝ) : ℝ≥0 := (Θ ^ (-(10 : ℝ))).toNNReal
def mvpoly_poly_eq_zero_of_prime_val_lem (artinGaloisDef_1328 : ℕ) (Θ : ℝ) : ℕ := ⌈(Θ ^ 4) ^ artinGaloisDef_1328 * Θ ^ 20⌉₊
def convexMeasureDef_182 (h Θ : ℝ) : ℝ := 2 * h * Θ ^ 10
def artin_galois_prop_lem_36 (artinGaloisDef_1328 : ℕ) (h Θ : ℝ) : ℝ≥0 := (convexMeasureDef_182 h Θ / mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ).toNNReal
def convexMeasureDef_768 (k : ℕ) : Fin k → ℤ := fun v => (v : ℤ) + 1
def convexMeasureDef_456 (sc : CoreArithmeticNs3364) (G k : ℕ) : ℝ := min (2 ^ G / (2 * k)) sc.T
def logSqrtDef_4 (J : ℝ) : ℝ := Real.sqrt (10 * Real.log J / J)

structure ConvexMeasureStruct88 (artinGaloisDef_1328 matrixDef_284 cS : ℕ) (c₁ Θ : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ]
    [DecidableEq Λ] (f : Λ → ℤ → ℕ) (e e' : ℕ → ℕ) (G : ℕ) (E ρ o ε lo U zc : ℝ) (L : List ℕ) : Prop where
  val_fld_604 : ConvexMeasureStruct100 artinGaloisDef_1328 (Θ ^ 4) w sc h η m f (convexMeasureDef_216 Θ) (convexMeasureDef_768 (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ)) (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) (convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ))
    (logSqrtDef_4 (convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ))) (convexMeasureDef_182 h Θ) (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ) lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3)
    (sc.T ^ 2) (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) (o + sc.T⁻¹ / 4)
    (Θ ^ (-c₁) / 4)
  val_fld_942 : ConvexMeasureStruct18 matrixDef_284 w sc h η m f lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3) (sc.T ^ 2)
    (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4)
  hG : 2 * (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ : ℝ) * convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) ≤ 2 ^ G
  core_arithmetic_le_lem_2256 : 0 ≤ h
  val_fld_6058 : 0 < η
  supp_coeff_eq_zero_of_mvpoly_poly_lem : 1 ≤ e 0
  exp_eventually_lem_18 : ∀ α ≤ m, ((e 0 : ℝ) - 1) + 1 ≤ e α ∧ (e' α : ℝ) + 2 ≤ Θ + 2
  card_le_lem_296 : 1 / 2 + 2 * L.sum * (convexMeasureDef_216 Θ : ℝ) ≤ 1
  val_fld_2174 : ((1 - 2 * L.sum * convexMeasureDef_216 Θ : ℝ≥0) : ℝ) = 1 - 2 * L.sum * (convexMeasureDef_216 Θ : ℝ)
  log_fld_8 : logCardSumDef_2 h η m f e E + h * Real.log 2 * (∑ s ∈ Finset.range (m + 1), wittSubspaceDef_860 η m f s * ((e' s : ℝ) - e s) +
      wittSubspaceDef_860 η m f m) + L.sum * IsLogSqrtExistsPred2 artinGaloisDef_1328 sc h η (Fintype.card (Λ × Fin (m + 1))) (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) (Θ ^ 4) (convexMeasureDef_182 h Θ)
      (Θ ^ (-c₁) / 4) (logSqrtDef_4 (convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ))) (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤ (h * sc.T) ^ 3 / 10 ^ 10
  sqrt_fld_2 : ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) + L.sum * (2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
      Real.log (sc.T ^ 2)) + L.length * (sc.T ^ 2)⁻¹ ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4
  val_fld_6178 : o + L.sum * (100 * (sc.T ^ 2)⁻¹ + 30 / (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ : ℝ)) + L.length * (2 * (sc.T ^ 2)⁻¹) ≤
    o + sc.T⁻¹ / 4
  val_fld_6702 : ε + L.sum * ((Θ ^ 4) ^ artinGaloisDef_1328 * (Real.sqrt (logSqrtDef_4 (convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) +
    L.length * o₁ sc ≤ Θ ^ (-c₁) / 4
  val_fld_2210 : (Θ + 2) * Real.log 2 + (Real.log (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) + (70 + artinGaloisDef_1328) * Real.log sc.T + 20 * Θ ^ 4) +
    (lo + (matrixDef_284 + 30) * Real.log sc.T) + (L.sum * (Real.log (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) ≤ U
  convex_measure_eq_zero_lem_348 : 0 ≤ logCardSumDef_2 h η m f e E
  core_arithmetic_le_lem_3048 : 0 ≤ IsLogSqrtExistsPred2 artinGaloisDef_1328 sc h η (Fintype.card (Λ × Fin (m + 1))) (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) (Θ ^ 4) (convexMeasureDef_182 h Θ) (Θ ^ (-c₁) / 4)
      (logSqrtDef_4 (convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ))) (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) ∧
    0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) ∧
    0 ≤ 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) * Real.log (sc.T ^ 2) ∧ 0 ≤ (sc.T ^ 2)⁻¹ ∧
    0 ≤ 100 * (sc.T ^ 2)⁻¹ + 30 / (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ : ℝ) ∧ 0 ≤ 2 * (sc.T ^ 2)⁻¹ ∧
    0 ≤ (Θ ^ 4) ^ artinGaloisDef_1328 * (Real.sqrt (logSqrtDef_4 (convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc ∧ 0 ≤ o₁ sc ∧
    0 ≤ Real.log (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) + 50 * Real.log sc.T ∧ 0 ≤ 10 * Real.log sc.T ∧
    0 ≤ Real.log (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) + (70 + artinGaloisDef_1328) * Real.log sc.T + 20 * Θ ^ 4 ∧ 0 ≤ lo + (matrixDef_284 + 30) * Real.log sc.T
  prop_fld_674 : ∀ α, (convexMeasureDef_310 m f α).ConvexMeasureSitesNs2 m 0 (logDef_38 η)
  prop_fld_150 : ∀ α, (convexMeasureDef_692 (1 - 2 * L.sum * convexMeasureDef_216 Θ : ℝ≥0) (convexMeasureDef_310 m f) α).ConvexMeasureSitesNs2 m 0 (logDef_38 η)
  log_le_fld_34 : ∀ s ≤ m, zc ≤ Real.log (2 ^ e' s)
  matrixLinearDef_906 : ∀ s ≤ m, Real.log (2 ^ e' s) ≤ (Θ + 2) * Real.log 2 + 1
  val_fld_1148 : ∀ s ≤ m, Real.log (2 ^ e' s) + 30 * Real.log sc.T ≤
    U - (L.sum * (Real.log (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T))
  val_fld_6628 : lo + (cS + 30) * Real.log sc.T ≤
    U - (L.sum * (Real.log (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T))
  convex_measure_le_lem_3100 : logCardSumDef_2 h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), wittSubspaceDef_860 η m f s * ((e' s : ℝ) - e s) +
      L.sum * IsLogSqrtExistsPred2 artinGaloisDef_1328 sc h η (Fintype.card (Λ × Fin (m + 1))) (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) (Θ ^ 4) (convexMeasureDef_182 h Θ) (Θ ^ (-c₁) / 4)
        (logSqrtDef_4 (convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ))) (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤ (h * sc.T) ^ 3 / 10 ^ 10
  prop_fld_612 : ∀ κ : ℝ≥0, (κ : ℝ) * (1 - 2 * L.sum * convexMeasureDef_216 Θ) = 1 →
    (κ : ℝ) ≤ sc.T ^ 2 ∧ 1 ≤ (κ : ℝ) ∧ sc.e ≤ (sc.T ^ cS)⁻¹ ∧
    (κ * (logCardSumDef_2 h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), wittSubspaceDef_860 η m f s * ((e' s : ℝ) - e s) +
      L.sum * IsLogSqrtExistsPred2 artinGaloisDef_1328 sc h η (Fintype.card (Λ × Fin (m + 1))) (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) (Θ ^ 4) (convexMeasureDef_182 h Θ) (Θ ^ (-c₁) / 4)
        (logSqrtDef_4 (convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ))) (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3))) + (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) ≤
      logCardSumDef_2 h η m f e' (E + 1 / Θ)) ∧
    (κ * (ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) + L.sum * (2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
      Real.log (sc.T ^ 2)) + L.length * (sc.T ^ 2)⁻¹) + (sc.T ^ 2)⁻¹ ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)) ∧
    (κ * (o + L.sum * (100 * (sc.T ^ 2)⁻¹ + 30 / (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ : ℝ)) + L.length * (2 * (sc.T ^ 2)⁻¹)) +
      (sc.T ^ 2)⁻¹ ≤ 2 * o + sc.T⁻¹) ∧
    (κ * (ε + L.sum * ((Θ ^ 4) ^ artinGaloisDef_1328 * (Real.sqrt (logSqrtDef_4 (convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) +
      L.length * o₁ sc) + o₁ sc ≤ Θ ^ (-c₁)) ∧
    (U - Θ ^ 3 ≤ U - (L.sum * (Real.log (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) -
      10 * Real.log sc.T) ∧
    ∀ δ : ℝ, 0 ≤ δ → κ * (δ + L.sum * (100 * (o + sc.T⁻¹ / 4) + 5 * o₁ sc + 100 / (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ : ℝ) +
      Θ ^ 4 * Real.sqrt η) + L.length * o₁ sc) + o₁ sc ≤ 2 * δ + Θ ^ 6 * (o + o₁ sc + Real.sqrt η)

end ArtinDedekindLSeries.TensorLiouvilleNs168.ConvexMeasureNs900
