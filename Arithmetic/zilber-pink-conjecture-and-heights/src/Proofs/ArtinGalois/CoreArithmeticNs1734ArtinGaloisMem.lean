import Proofs.ArtinGalois.CoreArithmeticNs1734MatrixLinearNs956
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.ArtinGalois.CoreArithmeticNs3352ArtinGaloisExists
import Proofs.CoreArithmetic.ArtinGaloisNs1064PrimeExistsPred112
import Proofs.CoreArithmetic.CoreArithmeticNs1734PrimeExistsPred202
import Proofs.ArtinGalois.CoreArithmeticNs1734ArtinGaloisExists
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix PolynomialRingsNs280 NumberField
open PolynomialRingsNs1684 (ArtinGaloisNs2550 ConvexMeasureSitesNs Eqv matrixMatrixDef_106 CoreArithmeticNs3878 val_iff_lem_160)
open CoreArithmeticNs1450 (PolynomialRingsNs1332 CoreArithmeticNs3798 MatrixLinearNs2330)
variable {D : PolynomialRingsNs280} {p : ℕ} [Fact p.Prime]
def IsArtinGaloisMemPred10 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 10)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D _ p _} e c => (∀ g ∈ e.IsAbsExistsPred234, ∀ q, MatrixLinearNs956 D.L (g.map (· q))) ∧
  ∀ g ∈ MatrixLinearNs806 D p, Lie.MatrixLinearNs34 D.L g ∧ g ^ c ∈ e.IsAbsExistsPred234
def IsPrimeExistsPred216 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 11)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D C p _} e _ => ∀ (r₀ : ℕ) U t y u γ θ N a 𝔱 x δ (f : ℕ), r₀.Prime → 2 < r₀ → r₀ ≠ p → GeneralPosition D U t y →
  C.SchemesCurvesNs244 e.v.σ y y u → MatrixLinearNs2860 u γ → MatrixLinearNs774 r₀ (u r₀) 1 → MatrixLinearNs2330 r₀ u t → CoreArithmeticNs1748 D t θ N → a ∈ matrix_linear_exists_lem_1216 D p 3 → LinearRecurrenceNs158 D 𝔱 x → combinatoricsGraphDef_604 a 𝔱 γ → 0 < f →
  LinearRecurrenceNs20 D 𝔱 δ → matrix_linear_prop_lem_860 p δ * a = a * γ ^ f → (∃ (m : ℕ) (θ' : CoreArithmeticNs1920 D.n ℚ), 0 < m ∧ LinearRecurrenceNs20 D 𝔱 θ' ∧ matrix_linear_prop_lem_860 p θ' * a = a * matrix_linear_prop_lem_860 p θ ^ m) →
  coreArithmeticDef_830 e γ θ a 𝔱 ∧ (∀ z ∈ 𝔱, a⁻¹ *ᵥ coreArithmeticDef_2748 p z ∈ submoduleDef_112 p U) ∧ ∀ g ∈ e.IsAbsExistsPred234, combinatoricsGraphDef_604 a 𝔱 g → g *ᵥ coreArithmeticDef_2748 p (submoduleDef_248 t) = coreArithmeticDef_2748 p (submoduleDef_248 t) ∧
    ∀ z ∈ U, g *ᵥ coreArithmeticDef_2748 p z ∈ submoduleDef_112 p U
def IsLogCoprimeExistsPred4 : Prop := IsDedekindZetaDiffOnDiffExistsPred → CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 15)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D _ p _} e c => ∀ (P : ArtinGaloisNs1088 e) b γ θ N a 𝔱 δ₀ (N₀ j : ℕ), ComplexAnalyticNs18 P b γ → Nat.Coprime N p →
  CoreArithmeticNs3762.ArtinGaloisNs3002 D D N θ → CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 θ P.y = P.y → matrix_linear_prop_lem_860 p θ * γ = γ * matrix_linear_prop_lem_860 p θ → coreArithmeticDef_830 e γ θ a 𝔱 → LinearRecurrenceNs20 D 𝔱 δ₀ → (∀ z, δ₀ *ᵥ z = z → z ∈ 𝔱) →
  0 < N₀ → IsIntegral ℤ ((N₀ : ℚ) • δ₀) → CoreArithmeticNs3878 (N₀ ^ j) δ₀ → ∃ η j' q, ∃ N' : ℕ, MatrixLinearNs2128 P γ η j' ∧ combinatoricsGraphDef_604 a 𝔱 η ∧ CoreArithmeticNs2324 N' η ∧
    (N' : ℝ) ≤ (N * p + Real.log N₀) ^ c ∧ ArtinGaloisNs1004 D q η ∧
    ((η - 1).map (· q)).rank ≤ (minpoly ℚ_[q.1.1] (η.map (· q))).natDegree - 1
def IsArtinGaloisExistsPred72 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 2)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D _ p _} e c => ∀ Λ ϱ, ∀ j ∈ MatrixLinearNs1452.G e.H ⊤ e.W.toSubring, ∀ (E : ArtinGaloisNs1316 e) (δ : CoreArithmeticNs1920 D.n ℚ) x (N : ℕ),
  e.WittSubspaceNs24 Λ ϱ → e.LinearRecurrenceNs20 ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) → E.rank = e.s.N → e.C j * E = E * CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ →
  x ∈ D.X → CoreArithmeticNs3762.ArtinGaloisNs3002 D D N δ → CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 δ x = x → ∃ h_step_hyp_29182, ∃ B : ℕ, e.WittSubspaceNs24 Λ h_step_hyp_29182 ∧ (∀ g, e.LinearRecurrenceNs20 ϱ g → e.LinearRecurrenceNs20 h_step_hyp_29182 g) ∧
    p ^ B ≤ (N * p) ^ c ∧ ∀ i i', e.v.ν (h_step_hyp_29182 i i') ≤ p ^ B
def IsNcardLePred6 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 15)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D _ p _} e c => ∀ (P : ArtinGaloisNs1088 e) b γ (S : Submonoid (CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p))) (N : ℕ), ComplexAnalyticNs18 P b γ →
  (∀ η ∈ S, η ∈ e.IsAbsExistsPred234 ∧ PolynomialRingsNs6 P (P.core_arithmetic_eq_lem_134 η) ∧ η * γ = γ * η ∧ CoreArithmeticNs2324 N η) → (S : Set (CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p))).encard ≤ p ^ c
def IsCoprimeEqZeroPred4 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 16)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D C p _} e c => ∀ (P : ArtinGaloisNs1088 e) b γ u t θ N (w : ℕ → matrixLinearDef_768 D.n) w' 𝔱 U x, ComplexAnalyticNs18 P b γ →
  C.SchemesCurvesNs244 e.v.σ P.y P.y u → MatrixLinearNs2860 u γ → Nat.Coprime N p → CoreArithmeticNs1748 D t θ N → ad D.L ℝ P.y *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) = 0 →
  MatrixLinearNs2860 (fun M => (w M).1) w' → coreArithmeticDef_830 e γ θ w'⁻¹ 𝔱 → x ∈ D.submoduleAbsDef U P.y → (∀ z ∈ 𝔱, w' *ᵥ coreArithmeticDef_2748 p z ∈ submoduleDef_112 p U) →
  (∀ M, ConvexMeasureSitesNs p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, matrixMatrixDef_106 (w M).1 *ᵥ a ∈ U) → PureShimuraBounds.CoreArithmeticNs3352.IsArtinGaloisLePred100 (PureShimuraBounds.CoreArithmeticNs3352.complexAnalyticDef_6 D.n) p ((N * p) ^ c) U t P.y x u w 𝔱
def IsArtinGaloisLtPred20 : Prop := ∀ r₀ c₁ : ℕ, 0 < r₀ → 0 < c₁ → CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 16)) (Sₜ := (PureShimuraBounds.Y.CoreArithmeticNs3798 r₀).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 c₁)) fun {_ C p _} e c => ∀ (P : ArtinGaloisNs1088 e) b γ u E f x w 𝔱 δ₀ δ, ComplexAnalyticNs18 P b γ →
  C.SchemesCurvesNs244 e.v.σ P.y P.y u → MatrixLinearNs2860 u γ → PolynomialRingsNs1332 C e.v r₀ P.y u c₁ E f x w 𝔱 δ₀ δ → PureShimuraBounds.CoreArithmeticNs3352.IsArtinGaloisExistsPred146 p (p ^ c) δ
def IsFinrankSeparableNatDegIffPred : Prop := ∀ D : PolynomialRingsNs280, PureShimuraBounds.Y.WittSubspaceNs304 (PureShimuraBounds.Y.CoreArithmeticNs3798 D) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (c : ℕ) => ∀ 𝔱 x δ₀ δ (N N' : ℕ), LinearRecurrenceNs158 D 𝔱 x → LinearRecurrenceNs20 D 𝔱 δ₀ → LinearRecurrenceNs20 D 𝔱 δ → CoreArithmeticNs3878 N δ₀ →
  D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱 → (minpoly ℚ δ₀).Separable ∧ (∀ a, δ₀ *ᵥ a = a ↔ a ∈ 𝔱) ∧
    (0 < N' → IsIntegral ℤ ((N' : ℚ) • δ) → ∃ d ≤ (N + 2) ^ c, CoreArithmeticNs3878 (d * N') δ)
def IsPrimeAbsLePred4 (S : WittSubspaceNs1120) : Prop := IsDedekindZetaDiffOnDiffExistsPred → ∀ D, Top.IsMvpolyPolyMvpolyExistsPred18 D → Lie.ConvexMeasureNs18 D.L → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3352.PolynomialRingsNs2010 S D).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 r₀))) (PureShimuraBounds.Y.convex_measure_le_lem_54 37) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (c : ℕ) => PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3352.PolynomialRingsNs2010 S D).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 r₀))) (PureShimuraBounds.Y.convex_measure_le_lem_54 37) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (c' : ℕ) => 0 < c ∧
  ∀ y k η U (t : IsPolynomialRingsEqPred490 D.n ℤ) (B : ℕ), CoreArithmeticNs3798 D r₀ y → (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η → GeneralPosition D U t y → D.SchemesCurvesNs30 U B →
  (∀ i, |t i| ≤ B) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧ (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr k₁ → q ∣ r) ∧
    ∀ p (v : ArtinGaloisNs2550 p) γ, ArtinGaloisNs1064.LinearRecurrenceNatNs8 v → ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).SchemesCurvesNs244 v.σ y y γ → MatrixLinearNs774 r₀ (γ r₀) 1 → MatrixLinearNs2330 r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, PolynomialRingsNs1332 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ val_iff_lem_160 c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧
        PureShimuraBounds.CoreArithmeticNs3352.IsArtinGaloisLePred100 (PureShimuraBounds.CoreArithmeticNs3352.complexAnalyticDef_6 D.n) p E U t y x γ w 𝔱
def IsArtinGaloisEqPred1160 (S : WittSubspaceNs1120) : Prop := IsPrimeExistsPred202 S ∧ IsCoreArithmeticExistsPred528 S ∧ IsPrimeExistsPred80 ∧ IsCoreArithmeticExistsPred68 ∧ IsPrimeCoprimeAbsExistsPred2 ∧ IsCoreArithmeticExistsPred260 ∧ IsArtinGaloisMemPred10 ∧ IsArtinGaloisExistsPred382 ∧ IsArtinGaloisIffPred130 ∧ IsArtinGaloisEqPred1220 ∧ IsPrimeCoprimeExistsPred ∧ IsArtinGaloisExistsPred492 ∧ IsArtinGaloisExistsPred440 ∧ IsFinrankCoprimeExistsPred ∧ IsAbsExistsPred148 ∧
  IsFinrankNatDegExistsPred4 ∧ IsFinrankSeparableNatDegIffPred ∧ IsCoprimeExistsPred40 ∧ IsCoreArithmeticExistsPred36 ∧ IsMatrixLinearEqPred1402
def IsArtinGaloisEqPred1840 : Prop := ∀ S, IsArtinGaloisEqPred1160 S → IsArtinGaloisExistsPred222 → IsArtinGaloisLtPred20 → ArtinGaloisNs1064.IsPrimeExistsPred112 S
def IsArtinGaloisEqPred1776 : Prop := ∀ S, IsArtinGaloisEqPred1160 S → IsDiscrFinrankLogExistsPred4 S → IsPrimeLtPred2 S → IsSubmoduleExistsPred56 → IsPrimeExistsPred216 → IsLogCoprimeExistsPred4 → IsArtinGaloisExistsPred72 → IsCoprimeEqZeroPred4 → IsPrimeAbsLePred4 S
end PureShimura.CoreArithmeticNs1734
