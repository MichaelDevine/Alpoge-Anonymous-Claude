import Proofs.ArtinGalois.TensorLiouvilleNs180CoreArithmeticNs82
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734PrimeExistsPred202
import Proofs.LinearRecurrence.TensorLiouvilleNs180DetPrimeSeparable
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.TensorLiouvilleNs180
open Matrix Polynomial PolynomialRingsNs280
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 Eqv ConvexMeasureSitesNs val_iff_lem_160)
open CoreArithmeticNs1450 (CoreArithmeticNs3170 CoreArithmeticNs3798)
open ArtinGaloisNs1064 (LinearRecurrenceNatNs8)
open Top (CoreArithmeticNs2402)
open CoreArithmeticNs1734 (LinearRecurrenceNs158 LinearRecurrenceNs20)
variable (D : PolynomialRingsNs280)
variable {D}
section
variable {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] (e : CoreArithmeticNs1734.ConvexMeasureNs1330 D C p)
end
def IsMatrixDetExistsPred40 : Prop := CoreArithmeticNs1734.CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 1)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun e _ => ∀ M, ∀ a ∈ e.𝒜 M, ∀ (x : a.R →+* e.w.V) (f : Fin e.s.m → a.R),
  IsUnit (x (Matrix.of fun i j => a.d i (f j)).det) → (∀ j, x (f j) ∈ e.ι.range) → ∃ ξ : a.R →+* e.W, e.ι.comp ξ = x
def IsCoprimeExistsPred40 (S : WittSubspaceNs1120) : Prop := ∀ D, Top.IsMvpolyPolyMvpolyExistsPred18 D → PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3352.PolynomialRingsNs2010 S D).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 D)) (PureShimuraBounds.Y.convex_measure_le_lem_54 2) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (k : CoreArithmeticNs2402) => FiniteDimensional ℚ k ∧ ∀ 𝔱 x δ₀, LinearRecurrenceNs158 D 𝔱 x → CoreArithmeticNs82 D 𝔱 δ₀ → ∃ N, 0 < N ∧
  ∀ q (w : ArtinGaloisNs2550 q) u, ¬ q ∣ N → One w (k ⊔ IntermediateField.adjoin ℚ (IsMvpolyPolyCoeffNeZeroPred δ₀)) → (S.C D).SchemesCurvesNs244 w.σ x x u → ∃ ψ, LinearRecurrenceNs20 D 𝔱 ψ ∧
    (∀ M, 0 < M → M.Coprime q → Eqv q M ψ (matrixMatrixDef_106 (u M))) ∧ ∀ (z : IsPolynomialRingsEqPred490 D.n ℂ) (k : ℤ) (a : ℂ), z ≠ 0 →
      ad D.L ℂ (Complex.I • mvpoly_poly_eq_lem_10 x) *ᵥ z = (k : ℂ) • z → CoreArithmeticNs3762.coeff_deg_sum_mem_lem ψ *ᵥ z = a • z → w.ν a = w.ν q ^ k
def IsArtinGaloisEqPred804 : Prop := IsMatrixLinearEqPred1402 → IsPolyCoeffNatDegNeZeroPred8 → IsDetSeparableNormNeZeroPred2 → IsAbelianHeightsLtPred4 → IsArtinGaloisEqPred1782 → ∀ S, CoreArithmeticNs1734.IsPrimeExistsPred202 S → IsCoprimeExistsPred40 S
def IsArtinGaloisEqPred886 : Prop := MatrixLinearNs806.MatrixLinearNs14 → MatrixLinearNs806.PolynomialRingsNs736 → IsMatrixLinearEqPred1402 → IsPolyCoeffNatDegNeZeroPred8 → IsDetSeparableNormNeZeroPred2 → IsMvpolyPolyMatrixEventuallyPred → IsAbelianHeightsLtPred4 → IsSeparableNormAbsExistsPred → ∀ S, IsCoprimeExistsPred40 S → CoreArithmeticNs1734.IsCoreArithmeticExistsPred528 S
def IsPrimeEqPred50 : Prop := IsDetSeparableNormNeZeroPred2 → IsDetPrimeSeparableExistsPred → IsPrimeLtPred → CoreArithmeticNs1734.IsPrimeExistsPred80
variable (C : D.LinearRecurrenceNs6) (l : ℕ) [Fact l.Prime]
end PureShimura.TensorLiouvilleNs180
