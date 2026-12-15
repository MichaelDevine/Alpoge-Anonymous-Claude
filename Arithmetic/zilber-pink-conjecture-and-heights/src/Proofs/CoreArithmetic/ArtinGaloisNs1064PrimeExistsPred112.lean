import Proofs.ArtinGalois.ArtinGaloisNs1064LinearRecurrenceNat
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.ArtinGalois.CoreArithmeticNs3352ArtinGaloisExists
import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticNs2060
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1064
open Matrix Complex PolynomialRingsNs280 NumberField
open PolynomialRingsNs1684 (ArtinGaloisNs2550 IsMvpolyPolyExistsPred54 val_iff_lem_160 ArtinGaloisNs1828)
open CoreArithmeticNs1450 (CoreArithmeticNs3170 PolynomialRingsNs1332 CoreArithmeticNs3798 MatrixLinearNs2330)
def IsPrimeExistsPred112 (S : WittSubspaceNs1120) : Prop := ∀ D, Top.IsMvpolyPolyMvpolyExistsPred18 D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3352.PolynomialRingsNs2010 S D).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 r₀))) (PureShimuraBounds.Y.convex_measure_le_lem_54 37) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (c : ℕ) => PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3352.PolynomialRingsNs2010 S D).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 r₀))) (PureShimuraBounds.Y.convex_measure_le_lem_54 37) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (c' : ℕ) => PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3352.PolynomialRingsNs2010 S D).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 r₀))) (PureShimuraBounds.Y.convex_measure_le_lem_54 37) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (ζ : ℂ) => 0 < c ∧
  IsAlgebraic ℚ ζ ∧ ∀ p (v : ArtinGaloisNs2550 p) y γ, LinearRecurrenceNatNs8 v → CoreArithmeticNs3798 D r₀ y → MatrixLinearNs774 r₀ (γ r₀) 1 → c' < p → v.σ ζ = ζ → CoreArithmeticNs3170 (S.C D) v y →
    (S.C D).SchemesCurvesNs244 v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, PolynomialRingsNs1332 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ val_iff_lem_160 c p ∧ PureShimuraBounds.CoreArithmeticNs3352.IsArtinGaloisExistsPred146 p (p ^ c') δ
variable {n l : ℕ} (H : ArtinGaloisNs1828 n l) (Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l) {R : Type} [CommRing R] (A : Subring R) (ϖ : Rˣ)
def IsAbsExistsPred200 : Prop := MatrixLinearNs1452.CoreArithmeticNs2060 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 1)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ, MatrixLinearNs1452.IsIdealExistsPred O ϖ → MatrixLinearNs1452.ConvexMeasureSitesNs2 c O.toSubring →
  ∀ μ ν b, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → ConvexMeasureNs1968 H Λ O.toSubring ϖ μ b →
    ConvexMeasureNs1968 H Λ O.toSubring ϖ μ (H.tensorPower (-ν) ϖ * b * H.tensorPower ν ϖ) → ∃ μ' k₀ k k',
      (∃ w ∈ MatrixLinearNs1452.G H Λ O.toSubring, ∀ u, w * H.tensorPower μ u = H.tensorPower μ' u * w) ∧ IsAbsIffPred30 H Λ O.toSubring ϖ ν k₀ ∧
      IsAbsIffPred30 H Λ O.toSubring ϖ (ν + μ') k ∧ IsAbsIffPred30 H Λ O.toSubring ϖ ν k' ∧ b = k₀ * k * H.tensorPower μ' ϖ * k'
def IsPolyNatDegExistsPred2 : Prop := MatrixLinearNs1452.CoreArithmeticNs2060 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 1)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ), ϖ.1 ∈ O →
  MatrixLinearNs1452.ConvexMeasureSitesNs2 c O.toSubring → ∀ ν k, IsAbsIffPred30 H Λ O.toSubring ϖ ν k → ∃ B : CoreArithmeticNs1920 _ (Polynomial F),
    (∀ i j, (B i j).natDegree ≤ c) ∧ B.map (Polynomial.eval 0) = k ∧ B.map (Polynomial.eval 1) ∈ MatrixLinearNs1452.T H O.toSubring ∧
    IsAbsIffPred30 H Λ (Polynomial.mapRingHom O.subtype).range (Units.map (Polynomial.C : F →+* Polynomial F).toMonoidHom ϖ) ν B
end PureShimura.ArtinGaloisNs1064
