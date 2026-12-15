module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesFieldArtinGalois898
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisNs408
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisStruct10
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBlockWittSubspaceLt
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

structure ArtinGaloisNs692 (β₀ A a : ℝ) (c : ℕ) (B : ℝ) where
  x : ℝ
  η : ℝ
  K : ℕ
  w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L
  sc : CoreArithmeticNs3364
  h : ℝ
  q : ℕ
  val_fld_724 : NeZero q
  N : ℕ
  I : ℕ
  core_arithmetic_eq_lem_17920 : Fin N → Fin I
  start : Fin N → ℕ
  num : Fin N → ℕ
  ψ : Fin N → (L ≃ₐ[ℚ] L) → ℕ → ℕ
  D : ℝ
  J : ∀ ν : Fin N, w.PolynomialRingsNs1196 sc ((fun _ => q) ν) fun τ' =>
    AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsArtinGaloisLePred98 K (start ν) (ψ ν τ'))) h η
  prop_fld_2004 : x ^ (-a) ≤ η
  prop_fld_1322 : η ≤ 1 / 50
  matrix_linear_eq_lem_10742 : (K : ℝ) * η = Real.log x
  prime_val_lt_lem_2 : GaloisStruct6 w c B x sc h
  log_le_fld_28 : x ^ 2 ≤ Real.log q
  log_eventually_lem_2 : Real.log q ≤ 2 * x ^ 2
  exp_le_lem_612 : (N : ℝ) ≤ x ^ a
  matrix_linear_mem_lem_1192 : (I : ℝ) ≤ x ^ a
  card_le_fld_10 : ∀ b, ((Finset.univ.filter fun ν => core_arithmetic_eq_lem_17920 ν = b).card : ℝ) ≤ x
  prop_fld_628 : ∀ ν τ j, ψ ν τ j ≤ num ν
  num_le : ∀ ν, (num ν : ℝ) ≤ x
  ψ_zero : ∀ ν τ (j : ℕ), β₀ < ((j : ℝ) + 1) * η → ψ ν τ j = 0
  abelian_heights_le_lem_1134 : ∀ ν, (start ν : ℝ) * η + β₀ ≤ Real.log x
  IsMatrixLePred24 : ∀ ν ν', ν ≠ ν' → core_arithmetic_eq_lem_17920 ν = core_arithmetic_eq_lem_17920 ν' → ∀ τ, (∃ j, ψ ν τ j ≠ 0) → (∃ j, ψ ν' τ j ≠ 0) →
    (start ν : ℝ) * η + β₀ < start ν' * η ∨ (start ν' : ℝ) * η + β₀ < start ν * η
  prop_fld_2356 : @ArtinGaloisNs408 L _ _ _ w (Fin N) _ _ sc (fun _ => q) (fun _ => val_fld_724) _ J (x ^ a) D (x ^ (-A))


def IsExpLePred (c₁ c : ℕ) : Prop :=
  ∀ (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) (β : L ≃ₐ[ℚ] L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), w.ArtinGaloisNs2642 c sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], ConvexMeasureNs1910 sc.n a → g.CoreArithmeticNs2604 a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.ArtinGaloisNs814 sc.ω β q sc.n a (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

def IsExpLePred32 (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) (c₁ c : ℕ) : Prop :=
  ∀ (β : L ≃ₐ[ℚ] L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), w.ArtinGaloisNs2642 c sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], ConvexMeasureNs1910 sc.n a → g.CoreArithmeticNs2604 a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.ArtinGaloisNs814 sc.ω β q sc.n a (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

theorem artin_galois_exists_lem_506 (hH : AnalyticZeroFree.Field.Quantitative.IsExpGaloisExistsPred L) (c₁ : ℕ) : ∃ c, IsExpLePred L c₁ c := hH c₁

variable {L}

structure ArtinGaloisNs538 (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (B : ℝ) (matrixDef_284 : ℕ) (ℛ : ArtinGaloisNs36 w sc matrixDef_284 B) (Z : ℝ)
    (cp : ArtinGaloisStruct10 w.toExt) (p : CoreArithmeticNs226 L) (S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p) where
  core_arithmetic_le_lem_6742 : 5 ≤ (p.1.P : ℕ)
  pow_le : ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ Z
  MatrixLinearNs718 : L ≃ₐ[ℚ] L
  frob : ∀ a : 𝓞 L, p.1.ι (MatrixLinearNs718 • a) = p.1.ι a ^ (p.1.P : ℕ)
  g : CoreArithmeticNs2422
  exp_eventually_lem_18 : w.ArtinGaloisNs1530 matrixDef_284 sc g
  prop_fld_2382 : g.β * sc.T ≤ B
  core_arithmetic_ne_lem_180 : (g.K : ℝ) ≤ Z
  exp_le_of_log_lem_10 : Real.exp (g.K * g.η) ≤ Z
  N₁ : ℕ
  m₁ : ℕ
  CoreArithmeticNs2718 : ℕ
  prop_fld_1156 : 2 ≤ N₁
  prop_fld_324 : 1 ≤ m₁
  prop_fld_2270 : m₁ ≤ CoreArithmeticNs2718
  prop_fld_1272 : (N₁ : ℝ) * g.η ≤ 1 / 50
  IsConvexMeasureLePred64 : (N₁ : ℝ) * m₁ * g.η = Real.log (p.1.P : ℕ)
  matrix_linear_eq_lem_10742 : g.K = N₁ * CoreArithmeticNs2718
  υ : ℕ
  prop_fld_1228 : sc.lo ^ 2 ≤ ((p.1.P : ℕ) : ℝ) ^ υ
  prop_fld_170 : ((p.1.P : ℕ) : ℝ) ^ υ ≤ (p.1.P : ℕ) * sc.lo ^ 2
  γ : ℝ
  val_fld_704 : 0 < γ
  indep : Indep S (artinGaloisDef_328 ℛ g) (g.β * Z).toNNReal sc.T γ

def ArtinGaloisNs538.logSqrtDef_12 {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {B : ℝ} {matrixDef_284 : ℕ} {ℛ : ArtinGaloisNs36 w sc matrixDef_284 B} {Z : ℝ}
    (prop_fld_1142 : 100 ≤ Z) (artin_galois_le_lem_1856 : w.artinGaloisDef_1328 ^ 10 ≤ Z) (prop_fld_2272 : Z ≤ sc.n) (log_sqrt_le_fld_2 : Real.log sc.lo ≤ Real.sqrt Z)
    (log_sqrt_le_fld : Real.log sc.Y ≤ Real.sqrt Z) {cp : ArtinGaloisStruct10 w.toExt} {p : CoreArithmeticNs226 L} {S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p}
    (E : ArtinGaloisNs538 w sc B matrixDef_284 ℛ Z cp p S) : SchemesCurvesNs564 L where
  w := w
  sc := sc
  B := B
  matrixDef_284 := matrixDef_284
  ℛ := ℛ
  Z := Z
  prop_fld_1142 := prop_fld_1142
  artin_galois_le_lem_1856 := artin_galois_le_lem_1856
  prop_fld_2272 := prop_fld_2272
  log_sqrt_le_fld_2 := log_sqrt_le_fld_2
  log_sqrt_le_fld := log_sqrt_le_fld
  p := p
  core_arithmetic_le_lem_6742 := E.core_arithmetic_le_lem_6742
  pow_le := E.pow_le
  MatrixLinearNs718 := E.MatrixLinearNs718
  frob := E.frob
  g := E.g
  exp_eventually_lem_18 := E.exp_eventually_lem_18
  prop_fld_2382 := E.prop_fld_2382
  core_arithmetic_ne_lem_180 := E.core_arithmetic_ne_lem_180
  exp_le_of_log_lem_10 := E.exp_le_of_log_lem_10
  N₁ := E.N₁
  m₁ := E.m₁
  CoreArithmeticNs2718 := E.CoreArithmeticNs2718
  prop_fld_1156 := E.prop_fld_1156
  prop_fld_324 := E.prop_fld_324
  prop_fld_2270 := E.prop_fld_2270
  prop_fld_1272 := E.prop_fld_1272
  IsConvexMeasureLePred64 := E.IsConvexMeasureLePred64
  matrix_linear_eq_lem_10742 := E.matrix_linear_eq_lem_10742
  υ := E.υ
  prop_fld_1228 := E.prop_fld_1228
  prop_fld_170 := E.prop_fld_170
  cp := cp
  S := S
  γ := E.γ
  val_fld_704 := E.val_fld_704
  indep := E.indep


structure ArtinGaloisNs1672 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant : ℕ) where
  I_pos : 1 ≤ ArtinGaloisNs846.I
  ideal_prime_card_le_lem_2 : 12 ≤ A
  prop_fld_306 : 0 ≤ a
  val_fld_1568 : 0 < β₀
  prop_fld_6 : β₀ ≤ 1 / 10
  prop_fld_1034 : Q ≤ K₀
  discr_le_of_finrank_norm_lem : |NumberField.discr L| ≤ K₀
  discr_dvd_fld_2 : ¬ (Q : ℤ) ∣ NumberField.discr L
  artin_galois_ne_lem_14 : IsExpLePred32 L ArtinGaloisNs846.w 20 cH
  prop_fld_356 : 1 ≤ cH
  prop_fld_2240 : cH ≤ c
  prop_fld_2082 : (ArtinGaloisNs846.x ^ (a + 12)) ^ (cH + 1) ≤ ArtinGaloisNs846.sc.T
  prime_fld : Q.Prime
  prop_fld_470 : 5 ≤ Q
  M₀ : ℕ
  val_fld_2190 : 0 < M₀
  prop_fld_1756 : ArtinGaloisNs846.η * ArtinGaloisNs846.x ^ (-7 : ℝ) ≤ ArtinGaloisNs846.η / M₀
  prop_fld_44 : ArtinGaloisNs846.η / M₀ ≤ ArtinGaloisNs846.η * ArtinGaloisNs846.x ^ (-6 : ℝ)
  q₀ : ℕ
  prime_fld_4 : q₀.Prime
  prop_fld_272 : idealDiscrPrimeDef L 1 q₀ = 1
  prop_fld_724 : ArtinGaloisNs846.x ^ ((a + 12) * cH + 10 * (a + 8)) ≤ q₀
  prop_fld_2394 : (q₀ : ℝ) ≤ 2 * ArtinGaloisNs846.x ^ ((a + 12) * cH + 10 * (a + 8))
  Z : ℝ
  card_le_fld_14 : (q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * ArtinGaloisNs846.x ^ (4 * (a + 30)) ≤ Z
  schemes_curves_le_lem_160 : Z ≤ ArtinGaloisNs846.x ^ (40 * Fintype.card (L ≃ₐ[ℚ] L) * ((a + 12) * cH + 11 * (a + 31)))
  prop_fld_1142 : 100 ≤ Z
  sc' : CoreArithmeticNs3364
  B' : ℝ
  matrixDef_284 : ℕ
  ℛ : ArtinGaloisNs36 ArtinGaloisNs846.w sc' matrixDef_284 B'
  prop_fld_284 : sc'.T = Z ^ convexMeasureDef_830
  n'_eq : sc'.n = ⌈Z⌉₊
  prop_fld_1090 : sc'.ω = ArtinGaloisNs846.sc.ω
  prop_fld_1988 : sc'.lo = ArtinGaloisNs846.sc.lo
  Y'_eq : sc'.Y = ArtinGaloisNs846.sc.Y
  artin_galois_le_lem_1856 : ArtinGaloisNs846.w.artinGaloisDef_1328 ^ 10 ≤ Z
  prop_fld_2272 : Z ≤ sc'.n
  log_sqrt_le_fld_2 : Real.log sc'.lo ≤ Real.sqrt Z
  log_sqrt_le_fld : Real.log sc'.Y ≤ Real.sqrt Z
  val_fld_690 : K₀ < q₀
  prop_fld_1728 : Z ^ (10 * (convexMeasureDef_830 + primitiveElementConstant) + 100) ≤ ArtinGaloisNs846.h
  convex_measure_le_lem_4204 : sc'.T ^ 20 ≤ ArtinGaloisNs846.sc.T
  prop_fld_838 : 4 ≤ matrixDef_284
  e'_eq : sc'.e = (sc'.T ^ matrixDef_284)⁻¹
  tot_deg_le_lem_36 : ArtinGaloisNs846.sc.e ≤ sc'.e / sc'.T ^ 2
  val_fld_2746 : CoreArithmeticNs2422
  val_fld_4000 : ℕ
  prop_fld_1456 : val_fld_2746.η = ArtinGaloisNs846.η / M₀
  exp_eq_fld : val_fld_2746.β = ArtinGaloisNs846.h * Real.exp (-(val_fld_4000 * (ArtinGaloisNs846.η / M₀)))
  exp_le_fld_4 : ArtinGaloisNs846.h * ArtinGaloisNs846.x / (Real.exp 1 * (q₀ : ℝ) ^ 2) ≤ val_fld_2746.β
  prop_fld_868 : val_fld_2746.β ≤ ArtinGaloisNs846.h * ArtinGaloisNs846.x / (q₀ : ℝ) ^ 2
  val_fld_5282 : ArtinGaloisNs846.w.ArtinGaloisNs1530 matrixDef_284 sc' val_fld_2746
  prop_fld_378 : val_fld_2746.β * sc'.T ≤ B'
  prop_fld_160 : val_fld_2746.K = val_fld_4000 + M₀ * ArtinGaloisNs846.K
  cp : ArtinGaloisStruct10 ArtinGaloisNs846.w.toExt
  prop_fld_288 : ∀ p : CoreArithmeticNs226 L, ConvexMeasureIncNs ArtinGaloisNs846.w.toConvexMeasureReductionNs cp p
  supp : Finset (CoreArithmeticNs226 L)
  mem_supp : ∀ p : CoreArithmeticNs226 L, p ∈ supp ↔ (K₀ < (p.1.P : ℕ) ∧ (p.1.P : ℕ) ≤ q₀ ^ 2) ∨ (p.1.P : ℕ) = Q
  β : ℝ
  β_eq : β = ArtinGaloisNs846.h * ArtinGaloisNs846.x / (q₀ : ℝ) ^ 3
  γ : ℝ
  pl : ∀ p ∈ supp, ArtinGaloisNs538 ArtinGaloisNs846.w sc' B' matrixDef_284 ℛ Z cp p (prop_fld_288 p)
  prop_fld_414 : ∀ p hp, (pl p hp).g.β = β
  prop_fld_406 : ∀ p hp, (pl p hp).γ = γ
  prop_fld_2336 : ∀ p hp, (pl p hp).N₁ = ⌈ArtinGaloisNs846.x ^ (2 * (a + 30))⌉₊
  log_eq_fld : ∀ p hp, (pl p hp).m₁ = ⌈Real.log (p.1.P : ℕ) * ArtinGaloisNs846.x ^ (a + 30)⌉₊
  exp_le_fld : ∀ p hp, ArtinGaloisNs846.h * ArtinGaloisNs846.x ≤ β * Real.exp ((((pl p hp).CoreArithmeticNs2718 : ℝ) - (pl p hp).m₁) * (pl p hp).N₁ * (pl p hp).g.η)
  exp_lt_fld : ∀ p hp, β * Real.exp ((((pl p hp).CoreArithmeticNs2718 : ℝ) - 1 - (pl p hp).m₁) * (pl p hp).N₁ * (pl p hp).g.η) <
    ArtinGaloisNs846.h * ArtinGaloisNs846.x
  prop_fld_1178 : ∀ p hp, (ArtinGaloisNs538.logSqrtDef_12 prop_fld_1142 artin_galois_le_lem_1856 prop_fld_2272 log_sqrt_le_fld_2 log_sqrt_le_fld (pl p hp)).ConvexMeasureSitesNs2 h_le_hyp_6298
  combinatorics_graph_le_lem_242 : matrixLinearDef_20 prop_fld_288 supp ≤ Real.exp (Z ^ primitiveElementConstant)
  r' : ℕ
  prop_fld_1184 : (Q : ℝ) ^ r' * (q₀ : ℝ) ^ ArtinGaloisNs846.sc.n * ArtinGaloisNs846.sc.lo ^ 3 ≤ ArtinGaloisNs846.q
  val_fld_1696 : ArtinGaloisNs846.q < (Q : ℝ) ^ (r' + 1) * (q₀ : ℝ) ^ ArtinGaloisNs846.sc.n * ArtinGaloisNs846.sc.lo ^ 3

namespace ArtinGaloisNs1672

variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B} {K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant : ℕ}
  (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant)

def core_arithmetic_eq_lem_236 (p : CoreArithmeticNs226 L) (hp : p ∈ R.supp) : SchemesCurvesNs564 L :=
  ArtinGaloisNs538.logSqrtDef_12 R.prop_fld_1142 R.artin_galois_le_lem_1856 R.prop_fld_2272 R.log_sqrt_le_fld_2 R.log_sqrt_le_fld (R.pl p hp)

def coreArithmeticDef_826 : ℝ := ArtinGaloisNs846.η / R.M₀

end ArtinGaloisNs1672

end ArtinDedekindLSeries
