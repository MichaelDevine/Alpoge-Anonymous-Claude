import Proofs.PolynomialRings.MixedShimuraBoundsMatrixLinear486
import Proofs.PolynomialRings.KArtinGaloisNs2186

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds
open PureShimura MixedShimura MvPolynomial
open PureShimuraBounds (ContainsSpecialLinear A PolynomialRingsNs712 ArtinGaloisStruct594 IsCombinatoricsGraphLePred60 artinGaloisDef PolynomialRingsNs410)
open ArtinGaloisNs298 (ArtinGaloisNs1916)
open MatrixLinearNs2372 (ConvexMeasureNs1122)

def CoreArithmeticInjNs2 {S S' : TensorLiouvilleNs24} (R : S.MatrixLinearNs100 S') (ρ : ℂ) (b : ℕ) : Prop := ∀ p p' u u' x x', R.R p p' → ConvexMeasureNs1122 (S.θ p) u → ConvexMeasureNs1122 (S'.θ p') u' →
  (∀ f : MvPolynomial (Unit ⊕ S.κ ⊕ S'.κ) ℤ, MatrixLinearNs2372.CurveReduction.MatrixLinearNs1270 f b (2 ^ b) → aeval (Sum.elim (fun _ => ρ) (Sum.elim u u')) f = 0 →
    aeval (Sum.elim (fun _ => ρ) (Sum.elim x x')) f = 0) → (∀ i, u i ≠ 0 → x i ≠ 0) → (∀ i, u' i ≠ 0 → x' i ≠ 0) →
    ∃ T T', R.R T T' ∧ ConvexMeasureNs1122 (S.θ T) x ∧ ConvexMeasureNs1122 (S'.θ T') x'
def IsCardExistsPred26 : Prop := ∀ b, ContainsSpecialLinear b → ∃ ρ : ℂ, ArtinGaloisNs1916 (fun _ : Unit => ρ) (A 20 b) (A 20 b) ∧ (∀ σ : ℂ ≃+* ℂ, σ ρ = ρ → ∀ x, PolynomialRingsNs410 b x → σ x = x) ∧
  ∀ (S S' : TensorLiouvilleNs24) (R : S.MatrixLinearNs100 S'), Fintype.card S.κ ≤ b → Fintype.card S'.κ ≤ b → PolynomialRingsNs748 R b → CoreArithmeticInjNs2 R ρ (A 20 b)
def IsPolynomialRingsEqPred898 : Prop := PureShimuraBounds.K.CardStruct106 → PureShimuraBounds.K.IsPolyDiscrFinrankExistsPred2 → IsCardExistsPred26
structure MvpolyPolyStruct20 (F : ℕ → ℕ) (S : WittSubspaceNs1120) : Prop where
  matrixLinearDef_1292 : ArtinGaloisStruct594 F
  core_arithmetic_le_lem_4224 : ∀ D, PureShimuraBounds.ArtinGaloisNs452 (S.C D)
  nm : PureShimuraBounds.ExplicitInequalities F S
  red : PureShimuraBounds.IsArtinGaloisExistsPred504 F
  artinGaloisDef_132 : PureShimuraBounds.IsArtinGaloisExistsPred512 F
  norm_le_lem_740 : PureShimura.IsPolynomialRingsEqPred S
  matrix_linear_exists_of_lin_indep_matrix_lem : IsPolynomialRingsExistsPred346 F
def CoreArithmeticNs3820 (X Y : (ℕ → ℕ) → WittSubspaceNs1120 → Prop) : Prop := ∀ F S, MvpolyPolyStruct20 F S → X F S → Y (IsCombinatoricsGraphLePred60 F) S
def IsPolynomialRingsEqPred1028 : Prop := CoreArithmeticNs3820 IsNcardAbsExistsPred44 IsWittSubspaceExistsPred30
def matrix_linear_eq_lem_7916 : Prop := CoreArithmeticNs3820 IsNcardAbsExistsPred44 IsArtinGaloisExistsPred248
def IsPolynomialRingsEqPred1276 : Prop := CoreArithmeticNs3820 (fun F S => IsNcardAbsExistsPred44 F S ∧ IsArtinGaloisExistsPred248 F S) IsPolynomialRingsExistsPred490
def IsPolynomialRingsEqPred156 : Prop := CoreArithmeticNs3820 IsPolynomialRingsExistsPred490 fun F S => IsPolynomialRingsEqPred850 F S ∧ IsIdealPrimeExistsPred32 F S
def IsArtinGaloisEqPred2168 : Prop := ∀ F S, MvpolyPolyStruct20 F S → IsWittSubspaceExistsPred94 F S → IsAbelianHeightsEqPred618 F S → IsFinrankLePred74 (artinGaloisDef (IsCombinatoricsGraphLePred60 F)) S
def IsPolynomialRingsEqPred438 : Prop := CoreArithmeticNs3820 (fun F S => IsPolynomialRingsEqPred850 F S ∧ IsWittSubspaceExistsPred30 F S ∧ IsWittSubspaceExistsPred94 F S ∧ IsAbelianHeightsEqPred618 F S ∧ IsFinrankLePred74 F S) fun F S => IsMvpolyPolyExistsPred232 F S ∧ IsAbelianHeightsLePred10 F S
def IsPolynomialRingsEqPred1570 : Prop := CoreArithmeticNs3820 (fun F S => IsPolynomialRingsExistsPred490 F S ∧ IsPolynomialRingsEqPred850 F S ∧ IsIdealPrimeExistsPred32 F S ∧ IsMvpolyPolyExistsPred232 F S) IsPolynomialRingsEqPred1100
def IsPolynomialRingsEqPred1078 : Prop := ArtinGaloisNs26 → IsWittSubspaceEqPred1366 → ArtinGaloisNs298.CardNcardAbsStruct2 → ∀ F S, MvpolyPolyStruct20 F S → IsIdealPrimeExistsPred32 F S → IsWittSubspaceExistsPred30 F S → IsArtinGaloisExistsPred248 F S → IsAbelianHeightsLePred10 F S → IsPolynomialRingsEqPred1100 F S → IsWittSubspaceEqPred242 (artinGaloisDef (artinGaloisDef (IsCombinatoricsGraphLePred60 F))) S
end MixedShimuraBounds
