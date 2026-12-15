module
public import Proofs.CoreArithmetic.WittSubspaceNs746ContMatrixAbs
public import Proofs.WittSubspace.MatrixLinearNs768MvpolyPolyInf

@[expose] public section

noncomputable section
namespace Corollaries.WittSubspaceNs746
open Finset NumberField IsDedekindDomain Height Module MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768

def IsWittSubspacePropPred8 (G : ℕ → ℕ) : Prop := ∀ (g k : ℕ) (f : MvPolynomial (Fin 2) ℤ), 3 * k + 2 ≤ g → Bounded2 g f →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ g → ∀ (s a : K) (t : Fin k → K), aeval ![s, a] f = 0 →
    aeval ![s, a] (pderiv 1 f) ≠ 0 → s ≠ 0 → a ≠ 0 → (∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) →
      (Exceptional (G g) fun o : Option (Fin k) => o.elim s t) ∨
        InfPlaceFinPlaceLogHeightStruct4 s a t (abelian_heights_le_lem_32 s a t / (g + 1) + Real.log |(discr K : ℝ)| + G g)

def CoreArithmeticNs2422 (G : ℕ → ℕ) : Prop := ∀ (e k : ℕ) (K : Type) [Field K] [CharZero K] (U : Finset K), k + 1 ≤ e → G e ≤ #U →
  (∃ s ∈ U, ∃ t : Fin k → K, (∀ j, t j ∈ U) ∧ ¬ Exceptional e fun o : Option (Fin k) => o.elim s t) ∧
  ∀ a : K, (∃ t : Fin k → K, (∀ j, t j ∈ U) ∧ ¬ Exceptional e fun o : Option (Fin k) => o.elim a t) ∨
    ∃ f : MvPolynomial (Fin 2) ℤ, Bounded2 (G e) f ∧ ∀ s : K, aeval ![s, a] f = 0 ∧ aeval ![s, a] (pderiv 1 f) ≠ 0

def IsMvpolyPolyCardExistsPred26 (G : ℕ → ℕ) : Prop := ∀ (e : ℕ) (σ : Type) [Fintype σ], Fintype.card σ ≤ e →
  ∃ T : Finset (MvPolynomial σ ℤ), #T ≤ G e ∧ ∀ f, Bounded2 e f → f ∈ T

def IsLogLePred30 : Prop := ∀ (K : Type) [Field K] [NumberField K],
  (∀ x : K, x ≠ 0 → ∃ Q : Finset (HeightOneSpectrum (𝓞 K)), (∀ p, p ∈ Q ↔ p.valuation K x ≠ 1) ∧
    ∑ p ∈ Q, logNorm p ≤ 2 * logHeight₁ x) ∧
  ∀ (IsPolynomialRingsExistsPred102 : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K))), ∀ u ∈ (primeSpectrumDef_34 IsPolynomialRingsExistsPred102 Q).Γ,
    logHeight₁ u ≤ (primeSpectrumDef_34 IsPolynomialRingsExistsPred102 Q).size u

def PrimeSpectrumIdealNormIdealStruct16 : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 → ∀ u : K,
  (∀ v : InfinitePlace K, v u = 1) → (∀ q : ℚ, u ≠ q) → Real.log |(discr K : ℝ)| ≤ 2 * logHeight₁ u + 2

def IsFinrankLePred4 (G : ℕ → ℕ) : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 → ∀ (H : ℕ) (U : Finset K),
  (∀ u ∈ U, (∀ v : InfinitePlace K, v u = 1) ∧ logHeight₁ u ≤ H) → #U ≤ G H

def PrimeSpectrumLogHeightSumStruct : Prop := ∀ (K : Type) [Field K] [NumberField K] (IsPolynomialRingsExistsPred102 : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K)))
  (S : Finset (primeSpectrumDef_34 IsPolynomialRingsExistsPred102 Q).P) (σ s : K) (k : ℕ) (u : Fin k → K) (E : ℝ), σ ≠ 0 → s ≠ 0 →
  (∀ j, u j ∈ (primeSpectrumDef_34 IsPolynomialRingsExistsPred102 Q).Γ) → InfPlaceFinPlaceLogHeightStruct4 s (σ * IsPolynomialRingsExistsPred102 σ) (fun j => u j / σ) E →
    ∑ j, (primeSpectrumDef_34 IsPolynomialRingsExistsPred102 Q).core_arithmetic_eq_lem_23790 S σ (u j) ≤
      E + ∑ p ∈ S, (primeSpectrumDef_34 IsPolynomialRingsExistsPred102 Q).w p + 2 * (logHeight₁ σ + logHeight₁ (IsPolynomialRingsExistsPred102 σ) + logHeight₁ s)

def LogHeightFinrankSumStruct6 : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 → ∀ (IsPolynomialRingsExistsPred102 : K →+* K) (q : ℕ) (V : ℝ)
  (ι : Type) (τ : Finset ι) (z : ι → K) (σ : K), 1 ≤ q → 1 ≤ V → #τ ≤ q → σ = ∑ i ∈ τ, z i →
  (∀ i ∈ τ, z i * IsPolynomialRingsExistsPred102 (z i) = 1 ∧ logHeight₁ (z i) ≤ 2 * V) → logHeight₁ σ ≤ 4 * q * V ∧
    logHeight₁ (IsPolynomialRingsExistsPred102 σ) ≤ 4 * q * V ∧ logHeight₁ (σ * IsPolynomialRingsExistsPred102 σ) ≤ 8 * q * V ∧ ∀ u : K, logHeight₁ u ≤ 2 * V →
      logHeight₁ (u / σ) ≤ 8 * q * V ∧ logHeight₁ (u / σ - 1) ≤ 8 * q * V ∧ logHeight₁ (u * IsPolynomialRingsExistsPred102 σ - 1) ≤ 8 * q * V

def PrimeSpectrumFinrankStruct6 (G : ℕ → ℕ) : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 →
  ∀ (IsPolynomialRingsExistsPred102 : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K))) (q : ℕ), (primeSpectrumDef_34 IsPolynomialRingsExistsPred102 Q).FewOptimal q (G q)

def IsAbelianHeightsExistsPred266 (S : Finset (ℤ × ℤ)) : Prop := ∃ A B C D E F : ℚ, B ^ 2 < 4 * A * C ∧
  ∀ ξ ∈ S, A * ξ.1 ^ 2 + B * ξ.1 * ξ.2 + C * ξ.2 ^ 2 + D * ξ.1 + E * ξ.2 + F = 0

def IsAbelianHeightsEqPred508 : Prop := ∀ S, IsLinIndepNormExistsPred S → IsAbelianHeightsExistsPred266 S

def WittSubspaceNs378 : Prop := ∀ S, IsAbelianHeightsExistsPred266 S → ∃ (K : Type) (_ : Field K) (_ : NumberField K), finrank ℚ K = 2 ∧
  ∃ (IsPolynomialRingsExistsPred102 : K →+* K) (φ : ℤ × ℤ →+ K) (c : K), Function.Injective φ ∧
    ∀ ξ ∈ S, (φ ξ - c) * IsPolynomialRingsExistsPred102 (φ ξ - c) = 1 ∧ ∀ v : InfinitePlace K, v (φ ξ - c) = 1

def HeightTransfer : Prop := ∀ (K : Type) [AddCommGroup K] (φ : ℤ × ℤ →+ K) (c : K) (S : Finset (ℤ × ℤ)) (A : Finset K)
  (l : ℕ) (L : ℝ), Function.Injective φ → (∀ ξ ∈ S, φ ξ - c ∈ A ∧ -(φ ξ - c) ∈ A) → ConvexMeasureNs48 (2 * l) A L →
  ∀ b : ℤ × ℤ → ℝ, (∀ ξ, 0 ≤ b ξ) → derivIntegralDef l S b ≤ L * (∑ ξ ∈ S, b ξ ^ 2) ^ l

def IsNormSumLePred4 : Prop := ∀ (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ), matrixMatrixDef_18 2 (sumDef_584 S a) = ∑ ξ ∈ S, ‖a ξ‖ ^ 2 ∧
  ∀ l : ℕ, matrixMatrixDef_18 (2 * l) (sumDef_584 S a) ≤ derivIntegralDef l S fun ξ => ‖a ξ‖

def IsContEqZeroPred : Prop := ∀ (f : ℝ → ℝ → ℂ) (S : Finset (ℤ × ℤ)), Continuous (Function.uncurry f) →
  (∀ x y, f (x + 1) y = f x y ∧ f x (y + 1) = f x y) → (∀ ξ ∉ S, artinGaloisDef_268 f ξ = 0) →
    f = sumDef_584 S (artinGaloisDef_268 f)

def IsLinIndepDerivIntegralEqZeroPred : Prop := ∀ ω₁ ω₂ : ℂ, LinearIndependent ℝ ![ω₁, ω₂] → ∀ F : ℂ → ℂ, ContDiff ℝ 1 F →
  (∀ z, F (z + ω₁) = F z ∧ F (z + ω₂) = F z) → ∀ v : ℂ,
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, fderiv ℝ F (x * ω₁ + y * ω₂) v = 0

open Laplacian in
def IsLinIndepExistsPred : Prop := ∀ ω₁ ω₂ : ℂ, LinearIndependent ℝ ![ω₁, ω₂] → ∀ (F : ℂ → ℂ) (e : ℂ), ContDiff ℝ 2 F →
  (∀ z, F (z + ω₁) = F z ∧ F (z + ω₂) = F z) → (∀ z, (Δ F) z = e * F z) →
    ∃ S, IsLinIndepNormExistsPred S ∧ ∀ ξ ∉ S, artinGaloisDef_268 (fun x y => F (x * ω₁ + y * ω₂)) ξ = 0

def IsArtinGaloisEqPred1472 : Prop := CombinatoricsGraphNs518 → ∀ G, IsMvpolyPolyInfPlaceLePred G G → IsWittSubspacePropPred8 G
def IsAbelianHeightsEqPred124 : Prop := IsPolynomialRingsLePred138 → ∀ G, CoreArithmeticNs3170 G → IsMvpolyPolyCardExistsPred26 G^[5]
def IsWittSubspaceEqPred526 : Prop := IsPolynomialRingsLePred138 → CombinatoricsGraphNs518 → ∀ G, CoreArithmeticNs3170 G → IsMvpolyPolyCardExistsPred26 G^[5] → CoreArithmeticNs2422 G^[9]
def IsAbelianHeightsEqPred578 : Prop := IsPolynomialRingsLePred138 → ∀ G, CoreArithmeticNs3170 G → IsFinrankLePred4 G^[9]
def IsAbelianHeightsEqPred504 : Prop := IsLogLePred30 → PrimeSpectrumLogHeightSumStruct
def IsAbelianHeightsEqPred72 : Prop := IsPolynomialRingsLePred138 → CombinatoricsGraphNs518 → IsLogLePred30 → PrimeSpectrumIdealNormIdealStruct16 → PrimeSpectrumLogHeightSumStruct → LogHeightFinrankSumStruct6 →
  ∀ G, CoreArithmeticNs3170 G → IsWittSubspacePropPred8 G → CoreArithmeticNs2422 G^[9] → IsFinrankLePred4 G^[9] → PrimeSpectrumFinrankStruct6 G^[50]
def IsAbelianHeightsEqPred600 : Prop := IsPolynomialRingsLePred138 → IsLogLePred30 → IsAbelianHeightsEqPred508 → WittSubspaceNs378 → HeightTransfer → CoreArithmeticNs3040 →
  ∀ G, CoreArithmeticNs3170 G → PrimeSpectrumFinrankStruct6 G^[50] → IsSumLePred90 G^[90]
def IsAbelianHeightsLtPred40 : Prop := IsNormSumLePred4 → ∀ K K' : ℕ → ℕ, (∀ l, K l < K' l) → IsSumLePred90 K → IsNormSumLePred6 K'
def IsAbelianHeightsEqPred678 : Prop := IsLinIndepDerivIntegralEqZeroPred → IsLinIndepExistsPred
def IsAbelianHeightsEqPred1084 : Prop := IsNormSumLePred4 → IsContEqZeroPred → IsLinIndepExistsPred → ∀ K, IsNormSumLePred6 K → IsLinIndepLePred K

structure WittSubspaceNs1034 : Prop where
  val_fld_4122 : IsContMatrixAbsExistsPred2
  val_fld_1374 : CoreArithmeticStruct490
  square : MatrixLinearLinearNs
  val_fld_6576 : IsCoreArithmeticEqPred2980
  logDef_16 : SumStruct116
  val_fld_46 : IsCoreArithmeticEqPred2270
  cover : CombinatoricsGraphNs30
  abs_ne_zero_lem_284 : IsLinearRecurrenceExistsPred16
  val_exists_of_sum_lem_8 : ArtinGaloisNs512
  val_fld_3630 : IsCoreArithmeticEqPred1390
  val_fld_6242 : AbsSumStruct4
  val_fld_1174 : IsCoreArithmeticEqPred1350
  witt_subspace_eq_lem_192 : WittSubspaceNs1152
  val_fld_2820 : IsCoreArithmeticEqPred1956
  val_fld_758 : IsCoreArithmeticEqPred2456
  val_fld_5908 : IsCoreArithmeticEqPred1278
  val_fld_2762 : IsCoreArithmeticEqPred176
  val_fld_1314 : IsCoreArithmeticEqPred2768
  matrix_linear_le_lem_2140 : CoreArithmeticNs2644
  val_fld_964 : IsArtinGaloisEqPred714
  artin_galois_eq_lem_4488 : IsArtinGaloisEqPred370
  card_le_lem_194 : IsArtinGaloisEqPred1472
  val_fld_5242 : IsAbelianHeightsEqPred124
  val_fld_5860 : IsWittSubspaceEqPred526
  finrank_lt_lem_104 : IsLogLePred30
  val_fld_6658 : PrimeSpectrumIdealNormIdealStruct16
  val_fld_5814 : IsAbelianHeightsEqPred578
  val_fld_4632 : IsAbelianHeightsEqPred504
  val_fld_5126 : LogHeightFinrankSumStruct6
  val_fld_6000 : IsAbelianHeightsEqPred72
  val_fld_1282 : IsAbelianHeightsEqPred508
  embed : WittSubspaceNs378
  transfer : HeightTransfer
  val_fld_5830 : IsAbelianHeightsEqPred600
  val_fld_1802 : IsNormSumLePred4
  val_fld_498 : IsAbelianHeightsLtPred40
  val_fld_2264 : IsContEqZeroPred
  val_fld_5692 : IsLinIndepDerivIntegralEqZeroPred
  val_fld_5974 : IsAbelianHeightsEqPred678
  val_fld_5982 : IsAbelianHeightsEqPred1084

theorem WittSubspaceNs1034.abelian_heights_le_lem (s : WittSubspaceNs1034) : CoreArithmeticNs3040 :=
  have d := s.val_fld_6576 s.square
  s.artin_galois_eq_lem_4488 s.val_fld_1374 (s.val_fld_964 s.val_fld_4122 d (s.val_fld_46 s.logDef_16) s.cover s.abs_ne_zero_lem_284 s.matrix_linear_le_lem_2140
    (s.val_fld_1314 (s.val_fld_2762 s.val_fld_4122 d (s.val_fld_5908 (s.witt_subspace_eq_lem_192 s.val_fld_6242 (s.val_fld_1174 s.val_exists_of_sum_lem_8))
      (s.val_fld_2820 s.val_fld_4122) (s.val_fld_758 s.val_fld_4122 d (s.val_fld_3630 s.val_exists_of_sum_lem_8))))))

theorem WittSubspaceNs1034.core_arithmetic_eq_lem_2052 (s : WittSubspaceNs1034) (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsPolynomialRingsLePred138) (sizes : CombinatoricsGraphNs518) {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G)
    (frames : IsMvpolyPolyInfPlaceLePred G G) :
    IsSumLePred90 (jump G) ∧ IsNormSumLePred6 (jump G) ∧ IsLinIndepLePred (jump G) := by
  have derivIntegralDef := s.val_fld_5830 witt_subspace_eq_of_mvpoly_poly_lem_350 s.finrank_lt_lem_104 s.val_fld_1282 s.embed s.transfer s.abelian_heights_le_lem G h
    (s.val_fld_6000 witt_subspace_eq_of_mvpoly_poly_lem_350 sizes s.finrank_lt_lem_104 s.val_fld_6658 (s.val_fld_4632 s.finrank_lt_lem_104) s.val_fld_5126 G h
      (s.card_le_lem_194 sizes G frames) (s.val_fld_5860 witt_subspace_eq_of_mvpoly_poly_lem_350 sizes G h (s.val_fld_5242 witt_subspace_eq_of_mvpoly_poly_lem_350 G h))
      (s.val_fld_5814 witt_subspace_eq_of_mvpoly_poly_lem_350 G h))
  obtain ⟨lt, -, -, mono, -, -, -, -, le, -⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350 G h
  have hlt : ∀ l, G^[90] l < jump G l := fun l =>
    calc G^[90] l < G^[91] l := by rw [Function.iterate_succ_apply' G 90]; exact lt _
      _ ≤ G^[99 ^ 1] l := mono _ _ _ _ (by norm_num) le_rfl
      _ ≤ jump G l := le 1 (by norm_num) l
  have moment := s.val_fld_498 s.val_fld_1802 _ _ hlt derivIntegralDef
  refine ⟨fun l S hS b hb => (derivIntegralDef l S hS b hb).trans ?_, moment,
    s.val_fld_5982 s.val_fld_1802 s.val_fld_2264 (s.val_fld_5974 s.val_fld_5692) _ moment⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hlt l).le) (by positivity)

end Corollaries.WittSubspaceNs746
