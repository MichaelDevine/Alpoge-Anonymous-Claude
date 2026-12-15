import Proofs.MatrixLinear.MCoprimeMemPred8
import Proofs.SchemesCurves.CMatrixLinearNs2678

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M
open PureShimura PureShimura.ArtinGaloisNs1350 PureShimura.MatrixLinearNs832
open CoreArithmeticNs3762 (CoreArithmeticNs226 WittSubspaceNs8 MatrixDetStruct4 CoreArithmeticNs912)
open PolynomialRingsNs1196 (PolynomialRingsChainNs4 IsCoreArithmeticEqPred2142 CoreArithmeticStruct156)
variable (F : ℕ → ℕ) (S : WittSubspaceNs1120)
def IsCoreArithmeticExistsPred270 : Prop := ∀ (D : PolynomialRingsNs280) R, ArtinGaloisNs818 D R → ∃ (s : WittSubspaceNs8) (l : ℕ) (H : PureShimura.PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l), ∃ ν 𝒬 E₀, PureShimuraBounds.C.MvpolyPolyStruct294 (F R) s H ν 𝒬 ∧ MatrixLinearNs2048.ArtinGaloisNs1484 D s E₀
def IsMatrixLinearExistsPred296 : Prop := PolynomialRingsNs1444 S fun _ _ _ _ o m R => PureShimuraBounds.C.CoreArithmeticNs3798 (F R) o m
def coreArithmeticDef_2528 : Prop := submoduleDef_258 S fun D 𝔱 _ o m x R => ∀ ε, PolynomialRingsChainNs4 (S.C D) o m ε → ∃ (s : WittSubspaceNs8) (l : ℕ) (H : PureShimura.PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) (μ : Fin l → ℤ)
  (N₀ : ℕ) (K : CoreArithmeticNs2402) (W : PolynomialRingsNs526.ArtinGaloisNs530 D (S.C D) s K), IsCoreArithmeticEqPred2142 s H μ ∧ (ConvexMeasurePermNs s.L (F R) ∧ N₀ ≤ F R ∧ K ≤ CardStruct150 (F R) ∧ PureShimuraBounds.C.IsSchemesCurvesExistsPred50 (F R) W) ∧ R.factorial ∣ N₀ ∧
    CardStruct150 R ≤ K ∧ W.SchemesCurvesNs726 H N₀ ∧ W.IsPrimeMemPred8 N₀ ∧ W.PolynomialRingsNs1332 o m ε.symm ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → ∀ (v : CoreArithmeticNs226 p) r m₀ δ,
      CoreArithmeticStruct156 (S.C D) 𝔱 o m x v K r m₀ δ → W.PolynomialRingsNs172 N₀ v
def IsMvpolyPolyMemPred : Prop := submoduleDef_258 S fun D 𝔱 _ o m x R => ∀ ε, PolynomialRingsChainNs4 (S.C D) o m ε → ∃ (s : WittSubspaceNs8) (l : ℕ) (H : PureShimura.PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) (μ : Fin l → ℤ)
  (N₀ : ℕ) (K : CoreArithmeticNs2402) (𝒢 : Set (MatrixDetStruct4 (S.C D) s K N₀)), IsCoreArithmeticEqPred2142 s H μ ∧ (ConvexMeasurePermNs s.L (F R) ∧ N₀ ≤ F R ∧ K ≤ CardStruct150 (F R) ∧ ∀ g ∈ 𝒢, PureShimuraBounds.C.CoreArithmeticNs1386 (F R) g) ∧
    0 < N₀ ∧ R.factorial ∣ N₀ ∧ CardStruct150 R ≤ K ∧ CoreArithmeticNs912 (S.C D) s 𝒢 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ (v : CoreArithmeticNs226 p) r m₀ δ,
      CoreArithmeticStruct156 (S.C D) 𝔱 o m x v K r m₀ δ → ∃ 𝒜, CoreArithmeticNs3762.ConvexMeasureNs1988 v (S.C D) s H 𝒜 𝒢 r (3 * m₀) (o.pr x) 𝔱 o m ε.symm

end PureShimuraBounds.M
