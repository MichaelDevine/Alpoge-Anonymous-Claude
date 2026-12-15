import Proofs.PolynomialRings.CoreArithmeticNs3352PolynomialRingsNs1066
import Proofs.CoreArithmetic.PolynomialRingsNs78CoreArithmeticNs2530
import Proofs.ArtinGalois.CoreArithmeticNs3352ArtinGaloisExists
import Proofs.CoreArithmetic.HMatrixLinearNs130
import Proofs.ZetaLSeries.ZetaLSeriesNs26DedekindZetaDiff

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3352
open Matrix PureShimura PureShimura.CoreArithmeticNs1734 PureShimuraBounds.ArtinGaloisNs2270 NumberField
open PureShimura.PolynomialRingsNs1684 (ArtinGaloisNs2550)
variable (S : WittSubspaceNs1120) (D : PolynomialRingsNs280) (R : ℕ)
def coreArithmeticDef_186 := IsMvpolyPolyCardExistsPred10 fun h : PolynomialRingsNs606.IsCardExistsPred134 S ∧ CoreArithmeticNs3740.ArtinGaloisNs72 D => h.1 D h.2
def coreArithmeticDef_1044 := IsMvpolyPolyCardExistsPred10 fun h : PolynomialRingsNs606.artinGaloisDef_446 ∧ CoreArithmeticNs3740.ArtinGaloisNs72 D => h.1 D h.2
def coreArithmeticDef_2828 (k : ℕ) := IsMvpolyPolyCardExistsPred10 fun h : H.MatrixLinearNs2598 ∧ ∀ i, D.ArtinGaloisNs1316 3 k fun y => (S.C D).θ 3 y i => h.1 D _ k h.2
def IsPrimeExistsPred148 : Prop := ∃ (g : CoreArithmeticNs3436 D (S.C D)) (ζ : ℂ), PolynomialRingsNs1066 R g ∧ PolynomialRingsNs410 R ζ ∧
  ∀ (p : ℕ) [Fact p.Prime] (v : ArtinGaloisNs2550 p), R < p → ArtinGaloisNs1064.LinearRecurrenceNatNs8 v → v.σ ζ = ζ → ∃ e : ConvexMeasureNs1330 D (S.C D) p, e.v = v ∧ e.toCoreArithmeticNs3436 = g
structure ArtinGaloisNs846 : Prop where
  abs : IsSumExistsPred4 R
  env : IsPrimeExistsPred148 S D R
  hasDerivDef_8 : PolynomialRingsNs410 R ((S.C D).ζ 3)
  artin_galois_eq_lem_2130 : CoreArithmeticNs3740.ArtinGaloisNs72 D → (∃ c ≤ R, coreArithmeticDef_186 S D c) ∧ (∃ c ≤ R, coreArithmeticDef_1044 D c) ∧ (∃ c ≤ R, PolynomialRingsNs78.IsLogExistsPred48 S D c) ∧
    ∀ k, (∀ i, D.ArtinGaloisNs1316 3 k fun y => (S.C D).θ 3 y i) → ∃ ζ, PolynomialRingsNs410 R ζ ∧ coreArithmeticDef_2828 S D k ζ
def AbsStruct26 : Prop := ZetaLSeriesNs26.CoreArithmeticNs2660 → ∀ S D R (r₀ : ℕ) [Fact r₀.Prime], Top.IsMvpolyPolyMvpolyExistsPred18 D → ArtinGaloisNs846 S D R → 2 < r₀ → r₀ ≤ R → CoreArithmeticNs96 S D (ack 8 R) r₀

def IsCoreArithmeticExistsPred492 : Prop := ∀ (s : PolynomialRingsNs1658) R, ContainsSpecialLinear R → ConvexMeasurePermNs s.s.L R → ∀ a, ∃ c ≤ A 9 R, IsMvpolyPolyCardExistsPred10 (fun h : CoreArithmeticNs1968.IsInjCoeffExistsPred2 => h s a) c
def IsCoreArithmeticExistsPred102 : Prop := ∀ (s : PolynomialRingsNs1658) R, ContainsSpecialLinear R → ConvexMeasurePermNs s.s.L R → ∃ c ≤ A 9 R, ∃ r ≤ A 9 R, norm_le_of_abs_lem_20 (fun h : CoreArithmeticNs1968.IsArtinGaloisExistsPred68 => h s) c r
def IsCoreArithmeticExistsPred308 : Prop := ∀ d J R, ContainsSpecialLinear R → d ≤ R → J ≤ R → ∃ c ≤ A 9 R, IsMvpolyPolyCardExistsPred10 (fun h : CoreArithmeticNs1968.IsMatrixLinearExistsPred574 => h d J) c
def IsCoreArithmeticExistsPred400 : Prop := ∀ n R, ContainsSpecialLinear R → n ≤ R → ∃ c ≤ A 9 R, IsMvpolyPolyCardExistsPred10 (fun h : CoreArithmeticNs1968.IsDiscrFinrankLogExistsPred18 => h n) c
def IsCoreArithmeticExistsPred524 : Prop := ∀ n l (H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l) (σ : MatrixLinearNs1452.Std H) R, ContainsSpecialLinear R → ConvexMeasurePermNs H.L R → ∃ N ≤ A 9 R, IsMvpolyPolyCardExistsPred10 (fun h : CoreArithmeticNs3962 => h n l H σ) N
def IsMvpolyPolyFinrankLePred4 : Prop := ∀ S D R (a : Top.IsMvpolyPolyMvpolyExistsPred18 D) (b : Lie.ConvexMeasureNs18 D.L), ArtinGaloisNs846 S D R → ∃ c ≤ A 30 R, IsMvpolyPolyCardExistsPred10 (fun h : MatrixLinearNs796 S => h D a b) c

end PureShimuraBounds.CoreArithmeticNs3352
