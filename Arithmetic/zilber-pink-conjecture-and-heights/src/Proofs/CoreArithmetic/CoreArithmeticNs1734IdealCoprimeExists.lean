import Proofs.CoreArithmetic.CoreArithmeticNs1734IdealCoprimeExistsPart2
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs2020
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix
def IsIdealCoprimeExistsPred8 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 14)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D _ p _} e _ => ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ (P P' : ArtinGaloisNs1088 e) b x h k x' h' k' Y,
  P.a ∈ matrix_linear_exists_lem_1216 D p 3 → IsSubmoduleLtPred2 a P x h k → ArtinGaloisNs2082 P P' → MatrixLinearNs718 P' h' b → IsIdealEqPred28 a (Ideal.span {(p : e.W)}) x x' Y → IsArtinGaloisNeZeroPred6 e.H ⊤ k' →
  CoreArithmeticNs3732 e.H e.μ k' → h' * (k' * Y).map e.W.subtype = h * k.map e.W.subtype →
  ∃ Q, Eq P' Q ∧ Q.a ∈ matrix_linear_exists_lem_1216 D p 3 ∧ IsNormLePred52 (3 * M ^ 2) P.a Q.a ∧ IsSubmoduleLtPred2 a Q x' h' k'
end PureShimura.CoreArithmeticNs1734
