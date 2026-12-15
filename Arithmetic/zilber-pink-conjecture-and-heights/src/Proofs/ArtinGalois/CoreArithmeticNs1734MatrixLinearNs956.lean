import Proofs.ArtinGalois.CoreArithmeticNs1734ComplexAnalyticNs18
import Proofs.MatrixLinear.CoreArithmeticNs1734MatrixLinearNs100

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix PolynomialRingsNs280 NumberField
open PolynomialRingsNs1684 (ArtinGaloisNs2550 ConvexMeasureSitesNs Eqv matrixMatrixDef_106 CoreArithmeticNs3878 val_iff_lem_160)
open CoreArithmeticNs1450 (PolynomialRingsNs1332 CoreArithmeticNs3798 MatrixLinearNs2330)

variable {D : PolynomialRingsNs280} {p : ℕ} [Fact p.Prime]
def MatrixLinearNs956 {n : ℕ} (L : MatrixMatrixSumStruct n) {F : Type} [Field F] [CharZero F] (g : CoreArithmeticNs1920 n F) : Prop :=
  g.map (algebraMap F (AlgebraicClosure F)) ∈ Submonoid.closure
    {u | ∃ x, IsNilpotent (ad L (AlgebraicClosure F) x) ∧ u = IsNilpotent.exp (ad L (AlgebraicClosure F) x)}
def IsCoprimeMemPred4 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e c => (∀ g ∈ e.IsAbsExistsPred234, ∀ q, MatrixLinearNs956 D.L (g.map (· q))) ∧
  ∀ g ∈ MatrixLinearNs806 D p, Lie.MatrixLinearNs34 D.L g ∧ g ^ c ∈ e.IsAbsExistsPred234
def IsFinrankNatDegExistsPred4 : Prop := ∀ (D : PolynomialRingsNs280) 𝔱 x, LinearRecurrenceNs158 D 𝔱 x → (∀ δ, LinearRecurrenceNs20 D 𝔱 δ → (∀ m : ℕ, 0 < m → ∀ a, δ ^ m *ᵥ a = a → a ∈ 𝔱) →
  ∀ (F : Type) [Field F] [CharZero F] (g : CoreArithmeticNs1920 D.n F), MatrixLinearNs956 D.L g → g * δ.map Rat.cast = δ.map Rat.cast * g →
    ∀ a ∈ 𝔱, (g *ᵥ fun i => (a i : F)) = fun i => (a i : F)) ∧
  ∃ t, submoduleDef_248 t ∈ 𝔱 ∧ D.n ≤ (minpoly ℚ (ad D.L ℚ (submoduleDef_248 t))).natDegree - 1 + Module.finrank ℚ 𝔱
def combinatoricsGraphDef_604 (a : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) (𝔱 : MatrixLinearNs1520 D.n) (g : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) : Prop := ∀ x ∈ 𝔱, (a * g) *ᵥ a⁻¹ *ᵥ coreArithmeticDef_2748 p x = coreArithmeticDef_2748 p x
def coreArithmeticDef_830 {C : D.LinearRecurrenceNs6} (e : ConvexMeasureNs1330 D C p) (γ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) (θ : CoreArithmeticNs1920 D.n ℚ) (a : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) (𝔱 : MatrixLinearNs1520 D.n) : Prop :=
  a ∈ matrix_linear_exists_lem_1216 D p 3 ∧ (∃ x, LinearRecurrenceNs158 D 𝔱 x) ∧ ∀ g ∈ e.IsAbsExistsPred234, (g * γ = γ * g ∧ g * matrix_linear_prop_lem_860 p θ = matrix_linear_prop_lem_860 p θ * g ↔ combinatoricsGraphDef_604 a 𝔱 g) ∧
    ∀ g' ∈ e.IsAbsExistsPred234, combinatoricsGraphDef_604 a 𝔱 g → combinatoricsGraphDef_604 a 𝔱 g' → g * g' = g' * g
def submoduleDef_112 (p : ℕ) (U : MatrixLinearNs1520 D.n) : Submodule (PolynomialRingsNs402 p) (IsPolynomialRingsEqPred490 D.n (PolynomialRingsNs402 p)) := Submodule.span (PolynomialRingsNs402 p) (coreArithmeticDef_2748 p '' (U : Set (IsPolynomialRingsEqPred490 D.n ℚ)))
def core_arithmetic_le_lem_1384 : Prop := IsPrimePrimeExistsPred fun {D C p _} e _ => ∀ (r₀ : ℕ) U t y u γ θ N a 𝔱 x δ (f : ℕ), r₀.Prime → 2 < r₀ → r₀ ≠ p → GeneralPosition D U t y →
  C.SchemesCurvesNs244 e.v.σ y y u → MatrixLinearNs2860 u γ → MatrixLinearNs774 r₀ (u r₀) 1 → MatrixLinearNs2330 r₀ u t → CoreArithmeticNs1748 D t θ N → a ∈ matrix_linear_exists_lem_1216 D p 3 → LinearRecurrenceNs158 D 𝔱 x → combinatoricsGraphDef_604 a 𝔱 γ → 0 < f →
  LinearRecurrenceNs20 D 𝔱 δ → matrix_linear_prop_lem_860 p δ * a = a * γ ^ f → (∃ (m : ℕ) (θ' : CoreArithmeticNs1920 D.n ℚ), 0 < m ∧ LinearRecurrenceNs20 D 𝔱 θ' ∧ matrix_linear_prop_lem_860 p θ' * a = a * matrix_linear_prop_lem_860 p θ ^ m) →
  coreArithmeticDef_830 e γ θ a 𝔱 ∧ (∀ z ∈ 𝔱, a⁻¹ *ᵥ coreArithmeticDef_2748 p z ∈ submoduleDef_112 p U) ∧ ∀ g ∈ e.IsAbsExistsPred234, combinatoricsGraphDef_604 a 𝔱 g → g *ᵥ coreArithmeticDef_2748 p (submoduleDef_248 t) = coreArithmeticDef_2748 p (submoduleDef_248 t) ∧
    ∀ z ∈ U, g *ᵥ coreArithmeticDef_2748 p z ∈ submoduleDef_112 p U
def IsLogCoprimeExistsPred2 : Prop := IsDedekindZetaDiffOnDiffExistsPred → IsPrimePrimeExistsPred fun {D _ p _} e c => ∀ (P : ArtinGaloisNs1088 e) b γ θ N a 𝔱 δ₀ (N₀ j : ℕ), ComplexAnalyticNs18 P b γ → Nat.Coprime N p →
  CoreArithmeticNs3762.ArtinGaloisNs3002 D D N θ → CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 θ P.y = P.y → matrix_linear_prop_lem_860 p θ * γ = γ * matrix_linear_prop_lem_860 p θ → coreArithmeticDef_830 e γ θ a 𝔱 → LinearRecurrenceNs20 D 𝔱 δ₀ → (∀ z, δ₀ *ᵥ z = z → z ∈ 𝔱) →
  0 < N₀ → IsIntegral ℤ ((N₀ : ℚ) • δ₀) → CoreArithmeticNs3878 (N₀ ^ j) δ₀ → ∃ η j' q, ∃ N' : ℕ, MatrixLinearNs2128 P γ η j' ∧ combinatoricsGraphDef_604 a 𝔱 η ∧ CoreArithmeticNs2324 N' η ∧
    (N' : ℝ) ≤ (N * p + Real.log N₀) ^ c ∧ ArtinGaloisNs1004 D q η ∧
    ((η - 1).map (· q)).rank ≤ (minpoly ℚ_[q.1.1] (η.map (· q))).natDegree - 1
def IsMvpolyPolyExistsPred150 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e c => ∀ Λ ϱ, ∀ j ∈ MatrixLinearNs1452.G e.H ⊤ e.W.toSubring, ∀ (E : ArtinGaloisNs1316 e) (δ : CoreArithmeticNs1920 D.n ℚ) x (N : ℕ),
  e.WittSubspaceNs24 Λ ϱ → e.LinearRecurrenceNs20 ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) → E.rank = e.s.N → e.C j * E = E * CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ →
  x ∈ D.X → CoreArithmeticNs3762.ArtinGaloisNs3002 D D N δ → CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 δ x = x → ∃ h_step_hyp_29182, ∃ B : ℕ, e.WittSubspaceNs24 Λ h_step_hyp_29182 ∧ (∀ g, e.LinearRecurrenceNs20 ϱ g → e.LinearRecurrenceNs20 h_step_hyp_29182 g) ∧
    p ^ B ≤ (N * p) ^ c ∧ ∀ i i', e.v.ν (h_step_hyp_29182 i i') ≤ p ^ B
def IsPolynomialRingsEventuallyPred20 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e c => ∀ (P : ArtinGaloisNs1088 e) b γ (S : Submonoid (CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p))) (N : ℕ), ComplexAnalyticNs18 P b γ →
  (∀ η ∈ S, η ∈ e.IsAbsExistsPred234 ∧ PolynomialRingsNs6 P (P.core_arithmetic_eq_lem_134 η) ∧ η * γ = γ * η ∧ CoreArithmeticNs2324 N η) → (S : Set (CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p))).encard ≤ p ^ c
def IsCoprimeEqZeroPred2 : Prop := IsPrimePrimeExistsPred fun {D C p _} e c => ∀ (P : ArtinGaloisNs1088 e) b γ u t θ N (w : ℕ → matrixLinearDef_768 D.n) w' 𝔱 U x, ComplexAnalyticNs18 P b γ →
  C.SchemesCurvesNs244 e.v.σ P.y P.y u → MatrixLinearNs2860 u γ → Nat.Coprime N p → CoreArithmeticNs1748 D t θ N → ad D.L ℝ P.y *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) = 0 →
  MatrixLinearNs2860 (fun M => (w M).1) w' → coreArithmeticDef_830 e γ θ w'⁻¹ 𝔱 → x ∈ D.submoduleAbsDef U P.y → (∀ z ∈ 𝔱, w' *ᵥ coreArithmeticDef_2748 p z ∈ submoduleDef_112 p U) →
  (∀ M, ConvexMeasureSitesNs p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, matrixMatrixDef_106 (w M).1 *ᵥ a ∈ U) → PolynomialRingsNs1684.Sub p ((N * p) ^ c) U t P.y x u w 𝔱
def IsLinearRecurrenceLePred8 : Prop := ∀ r₀ c₁ : ℕ, 0 < r₀ → 0 < c₁ → IsPrimePrimeExistsPred fun {_ C p _} e c => ∀ (P : ArtinGaloisNs1088 e) b γ u E f x w 𝔱 δ₀ δ, ComplexAnalyticNs18 P b γ →
  C.SchemesCurvesNs244 e.v.σ P.y P.y u → MatrixLinearNs2860 u γ → PolynomialRingsNs1332 C e.v r₀ P.y u c₁ E f x w 𝔱 δ₀ δ → PolynomialRingsNs1684.IsMvpolyPolyExistsPred54 p (p ^ c) u w δ
def MvpolyPolyStruct118 : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ 𝔱 x δ₀ δ (N N' : ℕ), LinearRecurrenceNs158 D 𝔱 x → LinearRecurrenceNs20 D 𝔱 δ₀ → LinearRecurrenceNs20 D 𝔱 δ → CoreArithmeticNs3878 N δ₀ →
  D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱 → (minpoly ℚ δ₀).Separable ∧ (∀ a, δ₀ *ᵥ a = a ↔ a ∈ 𝔱) ∧
    (0 < N' → IsIntegral ℤ ((N' : ℚ) • δ) → ∃ d ≤ (N + 2) ^ c, CoreArithmeticNs3878 (d * N') δ)

def IsConvexMeasureEqPred220 (S : WittSubspaceNs1120) : Prop := IsDedekindZetaDiffOnDiffExistsPred → ∀ D, Top.IsMvpolyPolyMvpolyExistsPred18 D → Lie.ConvexMeasureNs18 D.L → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ c c' : ℕ, 0 < c ∧
  ∀ y k η U (t : IsPolynomialRingsEqPred490 D.n ℤ) (B : ℕ), CoreArithmeticNs3798 D r₀ y → (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η → GeneralPosition D U t y → D.SchemesCurvesNs30 U B →
  (∀ i, |t i| ≤ B) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧ (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr k₁ → q ∣ r) ∧
    ∀ p (v : ArtinGaloisNs2550 p) γ, ArtinGaloisNs1064.LinearRecurrenceNatNs8 v → ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).SchemesCurvesNs244 v.σ y y γ → MatrixLinearNs774 r₀ (γ r₀) 1 → MatrixLinearNs2330 r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, PolynomialRingsNs1332 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ val_iff_lem_160 c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧
        PolynomialRingsNs1684.Sub p E U t y x γ w 𝔱
def Core (S : WittSubspaceNs1120) : Prop := IsPrimeExistsPred6 S ∧ MeasurableAbsStruct S ∧ IsPolyDiffExistsPred ∧ IsArtinGaloisExistsPred140 ∧ IsMatrixLinearExistsPred648 ∧ IsArtinGaloisExistsPred504 ∧ IsCoprimeMemPred4 ∧ IsConvexMeasureEqPred2 ∧ MvpolyPolyAnalyticStruct4 ∧ IsArtinGaloisEqPred1918 ∧ CoreArithmeticNs1448 ∧ IsFinrankNcardAbsLePred8 ∧ IsMonoExistsPred8 ∧ IsPolynomialRingsExistsPred454 ∧ IsAbsExistsPred252 ∧
  IsFinrankNatDegExistsPred4 ∧ MvpolyPolyStruct118 ∧ IsContNormAbsExistsPred ∧ IsCoreArithmeticExistsPred52 ∧ IsMatrixLinearEqPred1402
def IsArtinGaloisEqPred538 : Prop := ∀ S, Core S → IsConvexMeasureEventuallyPred14 → IsLinearRecurrenceLePred8 → ArtinGaloisNs1064.IsPrimeExistsPred8 S
def IsMatrixLinearEqPred482 : Prop := ∀ S, Core S → IsArtinGaloisEqPred1066 S → MatrixLinearNs796 S → IsSubmoduleExistsPred108 → core_arithmetic_le_lem_1384 → IsLogCoprimeExistsPred2 → IsMvpolyPolyExistsPred150 → IsCoprimeEqZeroPred2 → IsConvexMeasureEqPred220 S

end PureShimura.CoreArithmeticNs1734
