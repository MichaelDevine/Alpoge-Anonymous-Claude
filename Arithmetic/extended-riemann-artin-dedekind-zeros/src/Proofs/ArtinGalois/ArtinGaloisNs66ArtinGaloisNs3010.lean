module
public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisStruct10
public import Proofs.ArtinGalois.QuantitativeArtinGalois1586
public import Proofs.CoreArithmetic.FieldCoreArithmeticNs3528

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ArtinDedekindLSeries.ArtinGaloisNs66
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure ArtinGaloisNs3010 (g : CoreArithmeticNs2422) (n R : ℕ) (convexMeasureDef_462 : ℕ → (L ≃ₐ[ℚ] L)) (ϑ : ℝ) where
  S : ℕ → (L ≃ₐ[ℚ] L) → WittSubspaceNs8 g
  l : ℕ → ℕ
  Lw : ℕ → ℕ
  det_deriv_iff_lem : ∀ r τ' i, (S r τ').φ i = 1
  val_le_lem_24 : ∀ r τ' i, (S r τ').f i ≤ n
  core_arithmetic_eq_zero_lem_604 : ∀ τ' i, (S 0 τ').f i = 0
  contNormDef : ∀ r < R, Real.exp ((Lw r : ℝ) * g.η) ≤ ϑ
  core_arithmetic_eq_lem_6556 : ∀ r < R, ∀ i, (S (r + 1) (convexMeasureDef_462 r)).f i =
    (S r (convexMeasureDef_462 r)).f i + if l r ≤ i ∧ i < l r + Lw r then 1 else 0
  prop_fld_2104 : ∀ r < R, ∀ τ', τ' ≠ convexMeasureDef_462 r → (S (r + 1) τ').f = (S r τ').f

def ArtinGaloisNs3010.convex_measure_ne_zero_lem_166 {g : CoreArithmeticNs2422} {n R : ℕ} {convexMeasureDef_462 : ℕ → (L ≃ₐ[ℚ] L)} {ϑ : ℝ} (C : ArtinGaloisNs3010 g n R convexMeasureDef_462 ϑ) (r : ℕ) : ConvexMeasureNs884 L :=
  fun τ' => (C.S r τ').convex_measure_eq_lem_2594

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {matrixDef_284 : ℕ} {B : ℝ}

def artinGaloisDef_1188 (ℛ : ArtinGaloisNs36 w sc matrixDef_284 B) (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328) (a : ℕ → ConvexMeasureNs884 L) : w.W.M.F :=
  core_arithmetic_prop_lem_1546 (Finset.range G.n) fun k => ℛ.matrix_linear_exists_lem_470 (a (G.n - k)) (G.CoreArithmeticNs3984 k) (G.X k)

def artinGaloisDef_1390 (ℛ : ArtinGaloisNs36 w sc matrixDef_284 B) (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328) (a : ℕ → ConvexMeasureNs884 L) : w.W.M.F :=
  core_arithmetic_prop_lem_1546 (Finset.range G.n) fun k => ℛ.matrix_linear_exists_lem_470 (a (G.n - k)) (G.M k) fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.M k) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 k o)

structure ArtinGaloisStruct632 (w : CombinatoricsGraphNs232 L) (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328) (c : ℕ) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (p₀ : CoreArithmeticNs226 L)
    (convexMeasureDef_462 : ℕ → (L ≃ₐ[ℚ] L)) : Prop where
  exp_eventually_lem_18 : w.ArtinGaloisNs1530 c sc g
  prop_fld_8 : p₀.1.P = G.q₀
  prop_fld_1742 : ∀ k < G.n, p₀.1.ι (convexMeasureDef_462 (G.n - 1 - k) • G.π k) = 0
  prop_fld_2394 : ((G.q₀ : ℕ) : ℝ) ≤ sc.T
  card_le : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) ≤ sc.T
  card_le_fld_26 : sc.T ^ c ≤ (G.u : ℝ)
  card_le_fld_20 : 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) / G.u ≤ sc.τ
  artin_galois_ne_lem_14 : ∀ P ∈ sc.ω.S,
    4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.PolynomialRingsNs134 : ℝ) ≤ sc.τ / 8
  prop_fld_1504 : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (G.PolynomialRingsNs134 : ℝ)
  size_le : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.PolynomialRingsNs134 : ℕ) : ℝ) ≤ sc.T

end ArtinDedekindLSeries.ArtinGaloisNs66
