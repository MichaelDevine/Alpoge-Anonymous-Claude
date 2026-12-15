import Proofs.MatrixLinear.SchemesCurvesNs592TensorLiouvilleLt
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.SchemesCurvesNs592CoreArithmeticLtPart2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.SchemesCurvesNs592
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open Lie (MatrixLinearNs34)
open MatrixLinearNs1452 (G PolynomialRingsNs1658 MatrixLinearNs2206)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : CoreArithmeticNs1920 n A}
variable {φ : A →+* A} {u : CoreArithmeticNs1920 n A}
theorem core_arithmetic_lt_lem_262 (h : MatrixLinearNs1452.IsCoreArithmeticIffPred38) (h' : MatrixLinearNs1452.IsIdealIffPred4) (σ : MatrixLinearNs1452.Std H) : PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.Y.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 l).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 H))) (PureShimuraBounds.Y.convex_measure_le_lem_54 3) PureShimuraBounds.Y.CoreArithmeticNs3798 fun c => 0 < c ∧ CoreArithmeticNs1482 H c ∧ SchemesCurvesNs922 H c := by
  obtain ⟨c, c0, κ⟩ := core_arithmetic_lt_lem_484 h σ
  obtain ⟨c', -, a⟩ := h' n l H σ
  refine ⟨c + c', by omega, κ.mono (by omega), fun Λ p F _ _ hp z u g hg => ?_⟩
  have := ideal_eq_lem_128 F; have := bij_iff_lem_4 F
  obtain ⟨h, b, e⟩ := a Λ F (core_arithmetic_eq_lem_3584 hp z) p 1 hp.two_le (IsAnalyticLtPred (polynomial_rings_le_lem_838 (by omega) u)) (fun x => (sub_self (x ^ p)).symm ▸ zero_mem _)
    (linear_recurrence_eq_lem_854 (Λ := ⊤)).1 (fun i j o => by rw [not_not.1 fun d => o (one_apply_ne d)]) g hg
  exact ⟨h, b, (mul_one _).symm.trans (e.trans (one_mul _))⟩
end PureShimura.ArtinGaloisNs1838.SchemesCurvesNs592
