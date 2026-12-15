import Proofs.MatrixLinear.MCardStruct150

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M
open PureShimura PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs PureShimura.MatrixLinearNs832
variable (F : ℕ → ℕ)
def IsFinrankLogAbsExistsPred : Prop := MatrixLinearStruct70 fun T m R => ∀ (ξ x : T.X) (g h : T.R), GeneralPosition ξ → h ∈ T.polynomial_rings_exists_lem m.Γ → T.ev x h ≠ 0 →
  ArtinGaloisNs2632 ℂ R (polynomial_rings_eq_lem_4492 m ξ) (T.ev ξ g / T.ev ξ h) → ArtinGaloisNs2632 ℂ (F R) (polynomial_rings_eq_lem_4492 m x) (T.ev x g / T.ev x h)
def IsSumIffPred26 : Prop := MatrixLinearStruct70 fun T m R => ∀ x I τ f b, CombinatoricsGraphNs270 m R x → T.ev x (m.z (I 0) * m.J I) ≠ 0 → sumDef_210 m x I τ → PolynomialRingsNs90 m R f →
  PolynomialRingsNs410 (F R) (MvPowerSeries.coeff (.single b 1) (τ f))
def CoreArithmeticNs2850 : Prop := ∀ (T : CombinatoricsGraphNs618) (m : T.MatrixLinearNs1644) R (E : Finset T.R), (∀ f ∈ E, PolynomialRingsNs90 m R f) →
  ∃ A, MatrixLinearNs832.ConvexMeasureSitesNs m A ∧ (∀ f ∈ E, f ∈ T.polynomial_rings_exists_lem A) ∧ A.relIndex m.Γ ∣ R.factorial ^ E.card

end PureShimuraBounds.M
