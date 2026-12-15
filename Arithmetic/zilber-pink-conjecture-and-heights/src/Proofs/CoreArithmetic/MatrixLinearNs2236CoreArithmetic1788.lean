import Proofs.CoreArithmetic.ArtinGaloisNs2270MvpolyPolyCard
import Proofs.ComplexAnalytic.PolynomialRingsNs736ComplexAnalyticExists
import Proofs.MatrixLinear.MatrixLinearNs1292LinearRecurrenceNs94
import Proofs.MatrixLinear.PolynomialRingsNs606CombinatoricsGraphNs978
import Proofs.MatrixLinear.PolynomialRingsNs1072NormExistsFinrank
import Proofs.MatrixLinear.MatrixLinearNs1756NormLePred22
import Proofs.PolynomialRings.PolynomialRingsNs1568MvpolyPolyIdeal

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs2236
open PureShimura ArtinGaloisNs2270 Matrix
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878)
def coreArithmeticDef_1788 {X : Prop} {α β : Type} {γ : β → Type} {P : α → ∀ b, γ b → Prop} (_ : X → ∃ a b c, P a b c) := P
variable (S : WittSubspaceNs1120) (D : PolynomialRingsNs280) (n b : ℕ)

def IsCoreArithmeticExistsPred96 : Prop := ∀ n R, ContainsSpecialLinear R → n ≤ R → ∃ c ≤ A 9 R, coreArithmeticDef_2108 n c
def IsCoreArithmeticEqPred1166 : Prop := ∀ n, IsMvpolyPolyCardExistsPred10 (fun h : PolynomialRingsNs606.IsSubmoduleAbsExistsPred32 => h n) (n.factorial * (n + 1) ^ (n + 1)).factorial
def IsCoreArithmeticEqPred1726 : Prop := ∀ D : PolynomialRingsNs280, IsMvpolyPolyCardExistsPred10 (fun h => PolynomialRingsNs606.MatrixLinearNs1756.mvpoly_poly_tot_deg_ne_zero_lem_20 h D) (2 * D.n ^ 2)
def IsPrimeMemPred : Prop := ∀ (D : PolynomialRingsNs280) (r₀ : ℕ) [Fact r₀.Prime], ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ y, CoreArithmeticNs1450.CoreArithmeticNs3798 D r₀ y → CoreArithmeticNs1450.CoreArithmeticNs3798 D r₀ (arithmeticAction γ y)
def IsAbsExistsPred154 : Prop := ∃ t : IsPolynomialRingsEqPred490 D.n ℤ, (∀ i, |t i| ≤ b) ∧ IsMvpolyPolyCardExistsPred10 (fun h : MatrixLinearNs806.IsNormExistsPred54 => h D) t
def IsCardExistsPred38 : Prop := ∃ (c : ℝ) (PP : Finset (matrixLinearDef_768 D.n)), norm_le_of_abs_lem_20 (fun h : PureShimura.IsArtinGaloisExistsPred504 => h D) c PP ∧ PP.card ≤ b ∧ ∀ P ∈ PP,
  IsMvpolyPolyCardExistsPred10 (fun h : PureShimura.IsAbsExistsPred70 ∧ 0 < c => h.1 D P c h.2) b ∧ ∀ P' ∈ PP, IsMvpolyPolyCardExistsPred10 (fun h : MatrixLinearNs806.IsAbsExistsPred92 ∧ 0 < c => h.1 D P P' c h.2) b
def IsAbsLePred116 : Prop := ∀ U y N v, D.ArtinGaloisNs1668 U y → D.MatrixLinearNs80 U N v → ∀ i j, |(v i j : ℝ)| ≤ N * PolynomialRingsNs736.mvpoly_poly_coeff_ne_zero_lem b y
def IsCoreArithmeticExistsPred92 (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) : Prop := ∃ Φ T, norm_le_of_abs_lem_20 (fun h : norm_le_of_abs_lem_20 (fun _ : True => PolynomialRingsNs606.PolynomialRingsNs1072.polynomial_rings_exists_lem_350 c) Φ T => h) (b : ℝ)⁻¹ b
variable (F : ℕ → ℕ)
def coreArithmeticDef_1406 := PolynomialRingsNs736.ComplexAnalyticNs36 F fun D _ b => IsAbsExistsPred154 D b
def coreArithmeticDef_964 := PolynomialRingsNs736.ComplexAnalyticNs36 F fun D _ => IsCardExistsPred38 D
def IsSubmoduleExistsPred48 := PolynomialRingsNs736.ComplexAnalyticNs36 F fun D _ => IsAbsLePred116 D
def coreArithmeticDef_2806 := PolynomialRingsNs736.ComplexAnalyticNs36 F fun D R b => ∀ c : ComplexAnalyticNs6.ComplexAnalyticNs30 D, PolynomialRingsNs736.CoreArithmeticNs812 D R c → IsCoreArithmeticExistsPred92 D b c
def IsCardSumExistsPred10 : Prop := ∀ D R, ArtinGaloisNs818 D R → ∃ (ι : Type) (_ : Fintype ι) (E : ι → PolynomialRingsNs280) (α : ∀ j, PolynomialRingsNs606.MatrixLinearNs898 D (E j)) (β : ∀ j, PolynomialRingsNs606.MatrixLinearNs898 (E j) D),
  Fintype.card ι ≤ F R ∧ (∀ j, D.Hom (E j) (α j) ∧ MatrixLinearNs1292.ArtinGaloisNs72 (F R) (E j) ∧ MatrixLinearNs1734 (F R) (α j) ∧ MatrixLinearNs1734 (F R) (β j) ∧ ∃ U₀, MatrixLinearNs1292.ArtinGaloisNs1640 (F R) (E j) U₀ ∧
    ∀ a, α j *ᵥ a ∈ U₀) ∧ ∀ U y, PureShimura.E.MatrixLinearNs2246 D U y → Minimal (fun V => D.CoreArithmeticNs236 V y ∧ V ≠ ⊥) U → ∀ a ∈ U, ∑ j, β j *ᵥ α j *ᵥ a = a

def finrankDef_22 := PolynomialRingsNs736.ComplexAnalyticNs36 F fun D _ b => ∃ y k, (S.C D).ArtinGaloisNs846 k y ∧ (S.C D).PolynomialRingsNs56 k y b ∧ Module.finrank ℚ k ≤ b
def coreArithmeticDef_1404 := PolynomialRingsNs736.ComplexAnalyticNs36 F fun D _ b => ∃ c ≤ b, IsMvpolyPolyCardExistsPred10 (fun h : PolynomialRingsNs606.IsCompactNcardNormExistsPred S => h D) c
def IsCoreArithmeticExistsPred276 {r : ℕ} (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) : Prop := ∀ w Δ, W.CoreArithmeticNs40 D 3 w z Δ → W.PolynomialRingsNs988 D 3 w ((S.C D).θ 3) z →
  ∃ (ρ : ℂ) (d : ℕ), ∃ k ≤ b, ρ ≠ 0 ∧ 0 < d ∧ 0 < k ∧ W.CoreArithmeticNs6 D.X b d k w (fun x => ρ • z x) ((S.C D).θ 3)
def IsCoreArithmeticExistsPred450 : Prop := ∃ c ≤ b, ∃ r z, coreArithmeticDef_1788 (fun h : CoreArithmeticNs3740.IsLogCardExistsPred10 S ∧ CoreArithmeticNs3740.ArtinGaloisNs72 D => h.1 D h.2 n) c r z ∧ IsCoreArithmeticExistsPred276 S D b (z D 3)
def IsCoreArithmeticExistsPred478 : Prop := ∃ c ≤ b, ∃ r z, coreArithmeticDef_1788 (fun h : PolynomialRingsNs1568.IsLogCardExistsPred10 S ∧ CoreArithmeticNs3740.ArtinGaloisNs72 D => h.1 D h.2 n) c r z ∧ IsCoreArithmeticExistsPred276 S D b (z D 3)

variable {D}
def MatrixLinearNs2450 (c p E : ℕ) (t : IsPolynomialRingsEqPred490 D.n ℤ) (γ : ℕ → CoreArithmeticNs1920 D.n ℤ) (w : ℕ → matrixLinearDef_768 D.n) (𝔱 : MatrixLinearNs1520 D.n) : Prop := c < p ∧
  ∀ (N : ℕ) (g : CoreArithmeticNs1920 D.n ℚ), PolynomialRingsNs1684.ConvexMeasureSitesNs p N → c.factorial ∣ N → D.Hom D g → g *ᵥ submoduleDef_248 t = submoduleDef_248 t → CoreArithmeticNs3878 N g → (∃ A, matrixMatrixDef_106 (γ (N ^ 2)) * g = g * matrixMatrixDef_106 A) →
    Set.encard {Λ : Set (CoreArithmeticNs1920 D.n ℚ) | ∃ (s : CoreArithmeticNs1920 D.n ℚ) (d : ℕ), D.Hom D s ∧ (∀ a ∈ 𝔱, s *ᵥ a = a) ∧ d.Coprime N ∧ CoreArithmeticNs3878 d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : CoreArithmeticNs1920 D.n ℤ), d'.Coprime N ∧ (d' : ℚ) • B = s * matrixMatrixDef_106 (w (N ^ 2))⁻¹.1 * g * matrixMatrixDef_106 A}} ≤ E
def IsCoreArithmeticLePred320 (p : ℕ) (U : MatrixLinearNs1520 D.n) (t : IsPolynomialRingsEqPred490 D.n ℤ) (y x : IsPolynomialRingsEqPred490 D.n ℝ) (w : ℕ → matrixLinearDef_768 D.n) (𝔱 : MatrixLinearNs1520 D.n) : Prop :=
  x ∈ D.submoduleAbsDef U y ∧ 𝔱 ≤ U ∧ (∀ M, PolynomialRingsNs1684.ConvexMeasureSitesNs p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, matrixMatrixDef_106 (w M).1 *ᵥ a ∈ U) ∧ True
def Sub (c p E : ℕ) (U : MatrixLinearNs1520 D.n) (t : IsPolynomialRingsEqPred490 D.n ℤ) (y x : IsPolynomialRingsEqPred490 D.n ℝ) (γ : ℕ → CoreArithmeticNs1920 D.n ℤ) (w : ℕ → matrixLinearDef_768 D.n) (𝔱 : MatrixLinearNs1520 D.n) : Prop :=
  MatrixLinearNs2450 c p E t γ w 𝔱 ∧ IsCoreArithmeticLePred320 p U t y x w 𝔱
end PureShimuraBounds.MatrixLinearNs2236
