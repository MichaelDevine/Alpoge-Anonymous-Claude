module
public import Proofs.ConvexMeasure.TensorLiouvilleNs168ConvexMeasureStruct100
public import Proofs.ConvexMeasure.TensorLiouvilleNs168AbsLe1936
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure362
public import Proofs.ConvexMeasure.ConvexMeasureNs1532LogExpSqrt
public import Proofs.ConvexMeasure.ConvexMeasureNs900LogExpLe
public import Proofs.ConvexMeasure.ConvexMeasureNs900ConvexMeasureSum
public import Proofs.ConvexMeasure.ConvexMeasureNs1410ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs2142LogExists20

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.TensorLiouvilleNs168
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

theorem sum_exists_lem_304 (artinGaloisDef_1328 matrixDef_284 cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * artinGaloisDef_1328 + 20 : ℝ) ≤ c₁) : ∃ (c₂ : ℝ) (c : ℕ), ∀ {Θ : ℝ} {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ},
    1 ≤ m → ConvexMeasureStruct64 c₂ c Θ w sc h η m f e e' G E ρ o ε lo U δ zc → (∀ S ∈ L, 1 ≤ S ∧ S ≤ m) →
    L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s) →
    ConvexMeasureStruct88 artinGaloisDef_1328 matrixDef_284 cS c₁ Θ w sc h η m f e e' G E ρ o ε lo U zc L := by
  refine ⟨(ConvexMeasureNs900.core_arithmetic_eq_lem_24524 artinGaloisDef_1328 matrixDef_284 cS c₁ : ℝ), ConvexMeasureNs900.core_arithmetic_eq_lem_24524 artinGaloisDef_1328 matrixDef_284 cS c₁, ?_⟩
  intro Θ w sc h η m Λ _ _ _ f e e' G E ρ o ε lo U δ zc L hm H hL hN
  have H' : ConvexMeasureNs900.ConvexMeasureStruct64 (ConvexMeasureNs900.core_arithmetic_eq_lem_24524 artinGaloisDef_1328 matrixDef_284 cS c₁ : ℝ) (ConvexMeasureNs900.core_arithmetic_eq_lem_24524 artinGaloisDef_1328 matrixDef_284 cS c₁) Θ w sc h η m f e e' G
      E ρ o ε lo U δ zc :=
    ⟨ConvexMeasureStruct64.core_arithmetic_le_lem_686 H, ConvexMeasureStruct64.combinatorics_graph_le_lem_680 H, ConvexMeasureStruct64.coreArithmeticDef_804 H, ConvexMeasureStruct64.val_le_lem_24 H, ConvexMeasureStruct64.tot_deg_le_lem_36 H,
      ConvexMeasureStruct64.supp_coeff_eq_zero_of_mvpoly_poly_lem H, ConvexMeasureStruct64.prop_fld_2206 H, ConvexMeasureStruct64.abelian_heights_eq_lem_3072 H, ConvexMeasureStruct64.floor H, ConvexMeasureStruct64.prop_fld_2266 H,
      ConvexMeasureStruct64.tot_deg_le_fld H, ConvexMeasureStruct64.prop_fld_590 H, ConvexMeasureStruct64.submodule_le_lem_128 H, ConvexMeasureStruct64.card_le_lem_534 H, ConvexMeasureStruct64.prop_fld_1642 H,
      ConvexMeasureStruct64.core_arithmetic_le_lem_2186 H, ConvexMeasureStruct64.core_arithmetic_eq_lem_19336 H, ConvexMeasureStruct64.log_le_fld_48 H, ConvexMeasureStruct64.convex_measure_le_lem_1784 H, ConvexMeasureStruct64.lo_le H,
      ConvexMeasureStruct64.core_arithmetic_le_lem_1444 H, ConvexMeasureStruct64.prop_fld_1998 H, ConvexMeasureStruct64.combinatorics_graph_le_lem_2790 H, ConvexMeasureStruct64.prop_fld_996 H, ConvexMeasureStruct64.core_arithmetic_le_lem_2532 H,
      ConvexMeasureStruct64.abelian_heights_eq_lem_2442 H, ConvexMeasureStruct64.env H, ConvexMeasureStruct64.prop_fld_500 H⟩
  have hc : 10 ^ 6 * (artinGaloisDef_1328 + matrixDef_284 + cS + ⌈c₁⌉₊ + 1) ≤ ConvexMeasureNs900.core_arithmetic_eq_lem_24524 artinGaloisDef_1328 matrixDef_284 cS c₁ := le_rfl
  have hc' : 10 ^ 6 * (artinGaloisDef_1328 + 1) ≤ ConvexMeasureNs900.core_arithmetic_eq_lem_24524 artinGaloisDef_1328 matrixDef_284 cS c₁ :=
    le_trans (Nat.mul_le_mul_left (10 ^ 6) (by omega)) hc
  have F := ConvexMeasureNs900.card_prop_of_sum_lem artinGaloisDef_1328 _ hc' hm H' hL hN
  obtain ⟨hG, hD, hR, hO, hE, hU, hD0, hK, hD1, h_mem_hyp_3974, h_log_le_hyp_304⟩ :=
    ConvexMeasureNs900.convex_measure_prop_of_sum_lem_2 artinGaloisDef_1328 matrixDef_284 cS c₁ hc₁ _ hc hm H' hL hN F
  obtain ⟨h_step_hyp_61474, h_step_hyp_3392⟩ := ConvexMeasureNs900.convex_measure_prop_of_sum_lem_34 artinGaloisDef_1328 matrixDef_284 cS c₁ hc₁ _ hc hm H' hL hN F
  have nat_deg_eq_of_mvpoly_poly_lem_12 := ConvexMeasureNs900.convex_measure_prop_of_sum_lem_32 artinGaloisDef_1328 matrixDef_284 cS c₁ hc₁ _ hc hm H' hL hN F
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)).trans F.artin_galois_le_lem_1846
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_le_hyp_6736 : (8 : ℝ) ≤ Θ := le_trans (by norm_num) F.core_arithmetic_le_lem_686
  have h_le_hyp_6660 : (0 : ℝ) < Θ := by linarith
  have h_log_eq_hyp_6 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hθ : (convexMeasureDef_216 Θ : ℝ) = (Θ ^ 10)⁻¹ := by
    unfold convexMeasureDef_216
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg h_le_hyp_6660.le _), Real.rpow_neg h_le_hyp_6660.le,
      show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h_le_hyp_3220 : 8 * Θ ≤ Θ ^ 10 := by
    have h_eq_hyp_32 : 8 ≤ Θ ^ 9 := h_le_hyp_6736.trans (le_self_pow₀ (by linarith) (by norm_num))
    calc 8 * Θ ≤ Θ ^ 9 * Θ := mul_le_mul_of_nonneg_right h_eq_hyp_32 h_le_hyp_6660.le
      _ = Θ ^ 10 := by ring
  have h_step_hyp_53582 : 2 * (L.sum : ℝ) * (convexMeasureDef_216 Θ : ℝ) ≤ 1 / 2 := by
    rw [hθ, ← div_eq_mul_inv, div_le_iff₀ (pow_pos h_le_hyp_6660 10)]
    linarith [F.exp_le_lem_612]
  have hcoe : ((2 * (L.sum : ℝ≥0) * convexMeasureDef_216 Θ : ℝ≥0) : ℝ) = 2 * (L.sum : ℝ) * (convexMeasureDef_216 Θ : ℝ) := by
    simp only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
  have hle : 2 * (L.sum : ℝ≥0) * convexMeasureDef_216 Θ ≤ 1 := by
    rw [← NNReal.coe_le_coe, hcoe, NNReal.coe_one]
    linarith
  have matrix_linear_le_lem_796 : convexMeasureDef_692 (1 : ℝ≥0) (convexMeasureDef_310 m f) = convexMeasureDef_310 m f := by
    funext β j k
    simp [convexMeasureDef_692]
  refine
    { val_fld_604 := h_step_hyp_61474
      val_fld_942 := h_step_hyp_3392
      hG := hG
      core_arithmetic_le_lem_2256 := ?_
      val_fld_6058 := F.val_fld_6058
      supp_coeff_eq_zero_of_mvpoly_poly_lem := F.prop_fld_1962
      exp_eventually_lem_18 := ?_
      card_le_lem_296 := by linarith
      val_fld_2174 := by rw [NNReal.coe_sub hle, hcoe, NNReal.coe_one]
      log_fld_8 := hD
      sqrt_fld_2 := hR
      val_fld_6178 := hO
      val_fld_6702 := hE
      val_fld_2210 := hU
      convex_measure_eq_zero_lem_348 := hD0
      core_arithmetic_le_lem_3048 := hK
      prop_fld_674 := fun α => by
        simpa [matrix_linear_le_lem_796] using ConvexMeasureNs2142.convex_measure_prop_lem_58 F.val_fld_6058 (A := 1) le_rfl H.coreArithmeticDef_804 H.val_le_lem_24 α
      prop_fld_150 := fun α => ConvexMeasureNs2142.convex_measure_prop_lem_58 F.val_fld_6058 tsub_le_self H.coreArithmeticDef_804 H.val_le_lem_24 α
      log_le_fld_34 := ?_
      matrixLinearDef_906 := ?_
      val_fld_1148 := h_mem_hyp_3974
      val_fld_6628 := h_log_le_hyp_304
      convex_measure_le_lem_3100 := hD1
      prop_fld_612 := nat_deg_eq_of_mvpoly_poly_lem_12 }
  · have h0 := F.T_pow 0 (Nat.zero_le _)
    rw [pow_zero] at h0
    linarith
  · intro α hα
    have h1 : (e 0 : ℝ) ≤ e α := by exact_mod_cast (F.matrix_linear_eq_lem_4676 α hα).1
    have h2 := F.prop_fld_2266 α hα
    constructor
    · linarith
    · linarith
  · intro s hs
    have h1 := H.log_le_fld_48 s hs
    have h2 : Real.log (2 ^ e s) ≤ Real.log (2 ^ e' s) :=
      Real.log_le_log (by positivity) (pow_le_pow_right₀ (by norm_num) (F.matrix_linear_eq_lem_4676 s hs).2)
    have h3 : 0 ≤ (ConvexMeasureNs900.core_arithmetic_eq_lem_24524 artinGaloisDef_1328 matrixDef_284 cS c₁ : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) h_log_height_hyp_12
    linarith
  · intro s hs
    rw [Real.log_pow]
    have h1 := mul_le_mul_of_nonneg_right (F.prop_fld_2266 s hs) h_log_eq_hyp_6.le
    linarith

end ArtinDedekindLSeries.TensorLiouvilleNs168
