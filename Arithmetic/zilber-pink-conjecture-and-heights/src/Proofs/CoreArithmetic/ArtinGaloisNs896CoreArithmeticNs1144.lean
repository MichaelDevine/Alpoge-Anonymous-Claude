import Proofs.ArtinGalois.CoreArithmeticNs3352ArtinGaloisExists
import Proofs.CoreArithmetic.MatrixLinearNs2236CoreArithmetic1788
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLePart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs896
open Matrix NumberField Module
open L (MatrixLinearNs2814)
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs CoreArithmeticNs24)
open E (AlgClosureLoc10 MatrixLinearNs2246 core_arithmetic_eq_lem_218 IsMatrixLinearExistsPred124 PolynomialRingsMapsNs)
open PolynomialRingsNs606 hiding CoreArithmeticNs226 GeneralPosition ConvexMeasureNs1308
open CoreArithmeticNs2568 (Val MatrixLinearNs2280 CoreArithmeticNs226 CoreArithmeticNs3798 PolynomialRingsNs8 MatrixLinearNs932)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166 ArtinGaloisNs72)
open PureShimura.Top (IsMvpolyPolyMvpolyExistsPred18 ArtinGaloisNs1640)
def CoreArithmeticNs1144 (mm : ℕ) {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (y : IsPolynomialRingsEqPred490 D.n ℝ) (U : MatrixLinearNs1520 D.n) (t : IsPolynomialRingsEqPred490 D.n ℤ) {p : ℕ} (v : ArtinGaloisNs2550 p) (E : ℕ) (x : IsPolynomialRingsEqPred490 D.n ℝ) (w : ℕ → matrixLinearDef_768 D.n)
    (𝔱 : MatrixLinearNs1520 D.n) (δ₀ : CoreArithmeticNs1920 D.n ℚ) : Prop := 3 < p ∧ ∃ r₀ γ c e δ, C.SchemesCurvesNs244 v.σ y y γ ∧ CoreArithmeticNs1450.PolynomialRingsNs1332 C v r₀ y γ c E e x w 𝔱 δ₀ δ ∧
  PureShimuraBounds.CoreArithmeticNs3352.IsArtinGaloisLePred100 mm p E (coreArithmeticDef_62 D U ⊔ prod_eq_of_matrix_sum_lem D U t) t y x γ w 𝔱
def IsPrimeCoprimeExistsPred8 (mm : ℕ) : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ 𝔱 x B a f d, D.ConvexMeasureNs1540 𝔱 x → MatrixLinearNs862 D 𝔱 B a f d → 0 < mm → ∃ d', 0 < d' ∧ d' ≤ (B + 2) ^ c ∧
  ∀ (l : ℕ) [Fact l.Prime] (N : ℕ), ¬ l ∣ d' → 0 < N → N.Coprime l → ∃ (s : CoreArithmeticNs1920 D.n ℚ) (q : ℕ) (A : CoreArithmeticNs1920 D.n ℤ), D.Hom D s ∧
    (∀ b ∈ 𝔱, s *ᵥ b = b) ∧ q.Coprime (l * N) ∧ CoreArithmeticNs3878 q s ∧ (q : ℚ) • (s - 1) = (N : ℚ) • matrixMatrixDef_106 A ∧
      s ∈ Algebra.adjoin ℚ {ad D.L ℚ (submoduleDef_248 a)} ∧ PolynomialRingsNs756 0 ⊤ (sumDef_80 l 𝔱) (core_arithmetic_eq_lem_218 (s ^ mm))
variable (S : WittSubspaceNs1120)
namespace ArtinGaloisNs678.N
def IsArtinGaloisPropPred68 {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (y : IsPolynomialRingsEqPred490 D.n ℝ) (U : MatrixLinearNs1520 D.n) (t : IsPolynomialRingsEqPred490 D.n ℤ) {p : ℕ} (v : ArtinGaloisNs2550 p) (E : ℕ) (x : IsPolynomialRingsEqPred490 D.n ℝ) (w : ℕ → matrixLinearDef_768 D.n)
    (𝔱 : MatrixLinearNs1520 D.n) (δ₀ : CoreArithmeticNs1920 D.n ℚ) : Prop := 3 < p ∧ ∃ r₀ γ c e δ, C.SchemesCurvesNs244 v.σ y y γ ∧ CoreArithmeticNs1450.PolynomialRingsNs1332 C v r₀ y γ c E e x w 𝔱 δ₀ δ ∧
  PureShimuraBounds.MatrixLinearNs2236.IsCoreArithmeticLePred320 p (coreArithmeticDef_62 D U ⊔ prod_eq_of_matrix_sum_lem D U t) t y x w 𝔱
def ArtinGaloisNs950 {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {k y} (R : ArtinGaloisNs2828 C k y) (U : MatrixLinearNs1520 D.n) (t : IsPolynomialRingsEqPred490 D.n ℤ) (e : CoreArithmeticNs1920 D.n ℂ) (K : AlgClosureLoc10) (N : ℕ) (s : IsPolynomialRingsEqPred380 k) : Prop :=
  0 < N ∧ ∀ p (v : ArtinGaloisNs2550 p) (σ : IsPolynomialRingsEqPred380 k) E x w 𝔱 δ₀, v.σ = σ → ¬ p ∣ N → R.ArtinGaloisNs2926 N σ s → IsArtinGaloisPropPred68 C y U t v E x w 𝔱 δ₀ → SchemesCurvesStruct258 D.L e (measurableDef_2 e 𝔱) K
def ArtinDedekindLSeries : Prop := MatrixLinearStruct36 S fun _ D _ k _ R U t _ => ∀ e (K : AlgClosureLoc10) (G₀ : Subgroup (IsPolynomialRingsEqPred380 k)), CoreArithmeticNs638 D U e → FiniteDimensional ℚ K → G₀.index ≠ 0 →
  ∃ N, ∃ s ∈ G₀, ArtinGaloisNs950 R U t e K N s
def IsArtinGaloisEqPred2160 : Prop := PolynomialRingsMapsNs → IsPrimeMemPred6 S → IsLinearRecurrenceLePred2 → ArtinDedekindLSeries S
end ArtinGaloisNs678.N
def IsCoreArithmeticExistsPred38 (mm : ℕ) : Prop := ∀ D U₀, ArtinGaloisNs1640 D U₀ → ArtinGaloisNs72 D → ∃ c N₀ : ℕ, 0 < N₀ ∧ ∀ y ∈ matrixLinearDef_666 U₀, ∀ k η U t (B : ℕ), (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η →
  CoreArithmeticNs4008 D y U t B → let X : ℝ := finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : AlgClosureLoc10), 0 < r ∧ Real.log r ≤ X ^ c ∧ FiniteDimensional ℚ k₁ ∧ finrank ℚ ↥(k ⊔ k₁) ≤ c * finrank ℚ k ∧ ArtinGaloisNs1938 r (IsPolynomialRingsEqPred380 k₁) ∧
    ∀ k' (R : ArtinGaloisNs2828 (S.C D) k' y) p (v : ArtinGaloisNs2550 p) (σ : IsPolynomialRingsEqPred380 k') d, k₁ ≤ k' → ArtinGaloisNs1064.LinearRecurrenceNatNs8 v → v.σ = σ → ¬ p ∣ r → R.ArtinGaloisNs2926 N₀ σ 1 → R.MatrixLinearNs2216 σ p d →
      ∃ E x w 𝔱 δ₀, CoreArithmeticNs1144 mm (S.C D) y U t v E x w 𝔱 δ₀ ∧ (E : ℝ) ≤ (X + p) ^ c
def MeasurableIntegralStruct2 (mm : ℕ) : Prop := MatrixLinearStruct36 S fun c D C k y R U t B => ∀ p (v : ArtinGaloisNs2550 p) (σ : IsPolynomialRingsEqPred380 k) E x w 𝔱 δ₀, v.σ = σ → CoreArithmeticNs1144 mm C y U t v E x w 𝔱 δ₀ →
  ∃ (d : ℕ) (𝓑 : Finset ℕ), 0 < d ∧ d ≤ (B + E + 2) ^ c ∧ 2 ^ 𝓑.card ≤ E ∧ ∀ (l : ℕ) [Fact l.Prime] W, ¬ l ∣ d * p → l ∉ 𝓑 →
    PolynomialRingsNs402 p w W → PolynomialRingsNs756 c (sumDef_80 l (coreArithmeticDef_62 D U)) ((sumDef_80 l 𝔱).map W.mulVecLin) (R.ϱ l σ)
def IsDiscrFinrankLogExistsPred38 (mm : ℕ) : Prop := ∀ f : ℕ, MatrixLinearStruct36 S fun c D C k y R U t B => ∀ e (K : AlgClosureLoc10) [NumberField K] p (v : ArtinGaloisNs2550 p) (σ : IsPolynomialRingsEqPred380 k) (E : ℕ) x w 𝔱 δ₀, CoreArithmeticNs638 D U e →
  finrank ℚ K ≤ f → v.σ = σ → CoreArithmeticNs1144 mm C y U t v E x w 𝔱 δ₀ → SchemesCurvesStruct258 D.L e (measurableDef_2 e 𝔱) K →
  ∃ N, ArtinGaloisNs678.N.ArtinGaloisNs950 R U t e K N σ ∧ (N : ℝ) ≤ (B + Real.log (p + E) + Real.log |(discr K : ℝ)| + 2) ^ c
def IsPrimeExistsPred134 (mm : ℕ) : Prop := ∀ D' : PolynomialRingsNs280, MatrixLinearStruct36 S fun c D C k y R U t _ => ∀ y' (R' : ArtinGaloisNs2828 (S.C D') k y') U' β e e' ψ (K : AlgClosureLoc10) p (v : ArtinGaloisNs2550 p) (σ : IsPolynomialRingsEqPred380 k)
  (E d m : ℕ) x w 𝔱 δ₀, MatrixLinearNs2246 D' U' y' → CoreArithmeticNs6 ψ U U' β e e' → v.σ = σ → CoreArithmeticNs1144 mm C y U t v E x w 𝔱 δ₀ → SchemesCurvesStruct258 D.L e (measurableDef_2 e 𝔱) K → R'.MatrixLinearNs2216 σ p d →
  0 < m → (∀ (l : ℕ) [Fact l.Prime] (j : ℕ), ∀ a ∈ U, R'.ϱ l σ ^ (m * j) *ᵥ matrix_linear_eq_lem_11738 (β *ᵥ a) = injDef_100 β *ᵥ R.ϱ l σ ^ (m * j) *ᵥ matrix_linear_eq_lem_11738 a) →
  ∀ M, ConvexMeasureSitesNs p M → ∃ x' val_fld_846 δ, minpoly ℚ δ = minpoly ℚ δ₀ ∧ WittSubspaceNs24 D y U t ((E + d) ^ c) x' val_fld_846 δ ∧ MatrixLinearNs1280 ψ p ((E + d) ^ c) δ ∧ IsMvpolyPolyEqZeroPred22 D K e val_fld_846 ∧
    CoreArithmeticNs24 C v ((E + d) ^ c) M x' y ∧ CoreArithmeticNs24 C v ((E + d) ^ c) M y x'
theorem CoreArithmeticNs1144.core_arithmetic_eq_lem_15082 {mm D C y U t p v E x w 𝔱 δ₀} (h : @CoreArithmeticNs1144 mm D C y U t p v E x w 𝔱 δ₀) : ArtinGaloisNs678.N.IsArtinGaloisPropPred68 C y U t v E x w 𝔱 δ₀ :=
  let ⟨core_arithmetic_ne_zero_lem_70, r₀, γ, c, e, δ, a, k, s⟩ := h; ⟨core_arithmetic_ne_zero_lem_70, r₀, γ, c, e, δ, a, k, s.2⟩
end PureShimura.ArtinGaloisNs896
namespace PureShimuraBounds.ArtinGaloisNs2270
open PureShimura ArtinGaloisNs896
open PureShimura.Top (ArtinGaloisNs1640)
open CoreArithmeticNs3740 (ArtinGaloisNs72)
variable (S : WittSubspaceNs1120) (D D' : PolynomialRingsNs280) (U₀ : MatrixLinearNs1520 D.n) (m f R : ℕ)
def coreArithmeticDef_116 := norm_le_of_abs_lem_20 fun h : IsCoreArithmeticExistsPred38 S m ∧ ArtinGaloisNs1640 D U₀ ∧ ArtinGaloisNs72 D => h.1 D U₀ h.2.1 h.2.2
def coreArithmeticDef_2144 := IsMvpolyPolyCardExistsPred10 fun h : IsPrimeCoprimeExistsPred8 m => h D
def coreArithmeticDef_162 := IsMvpolyPolyCardExistsPred10 fun h : MeasurableIntegralStruct2 S m => h D
def coreArithmeticDef_114 := IsMvpolyPolyCardExistsPred10 fun h : IsDiscrFinrankLogExistsPred38 S m => h f D
def coreArithmeticDef_1948 := IsMvpolyPolyCardExistsPred10 fun h : IsPrimeExistsPred134 S m => h D' D
structure PrimeStruct102 : Prop where
  IsCoreArithmeticExistsPred526 : ArtinGaloisNs1640 D U₀
  sz : MatrixLinearNs466 D R
  finrankDef_12 : (S.C D).r 3 ≤ R ∧ PolynomialRingsNs410 R ((S.C D).ζ 3)
  matrix_linear_ne_zero_lem_412 : ∃ c ≤ R, ∃ n ≤ R, coreArithmeticDef_176 S D c n
  abs_exists_lem_148 : ∃ r₀ ≤ R, ∃ _ : Fact r₀.Prime, 2 < r₀ ∧ (∀ y ∈ D.X, y ∈ matrixLinearDef_666 U₀ → CoreArithmeticNs1450.CoreArithmeticNs3798 D r₀ y) ∧ CoreArithmeticNs3352.CoreArithmeticNs96 S D R r₀
def IsCoreArithmeticExistsPred234 : Prop := ∀ D U₀ R, IsSumExistsPred4 R → PrimeStruct102 S D U₀ R → ∃ c ≤ A 300 R, ArtinGaloisStruct516 S D U₀ c
def IsCoreArithmeticExistsPred208 : Prop := ∀ D D' U₀ h_step_hyp_51246 f R, IsSumExistsPred4 R → PrimeStruct102 S D U₀ R → IsCoreArithmeticExistsPred148 D R → PrimeStruct102 S D' h_step_hyp_51246 R → f ≤ R → ∃ c ≤ A 300 R, coreArithmeticDef_370 S D D' U₀ h_step_hyp_51246 f c
def IsCoreArithmeticEqPred1218 : Prop := F.CanonicalHeights → F.MatrixLinearNs992 → F.PolynomialRingsNs1912 → F.PolynomialRingsNs2336 → PureShimura.IsArtinGaloisExistsPred504 → PureShimura.IsAbsExistsPred70 → MatrixLinearNs806.IsMatrixLinearExistsPred296 → ArtinGaloisNs1064.IsValIffPred16 → MatrixLinearNs2372.ComplexAnalyticNs108.IsDiscrPrimeValExistsPred → MatrixLinearNs2236.IsCoreArithmeticExistsPred96 →
  ∀ S, PolynomialRingsNs606.Ext S → PolynomialRingsNs606.IsPrimeMemPred6 S → PolynomialRingsNs606.IsLinearRecurrenceLePred2 → IsCoreArithmeticExistsPred234 S ∧ IsCoreArithmeticExistsPred208 S
end PureShimuraBounds.ArtinGaloisNs2270
