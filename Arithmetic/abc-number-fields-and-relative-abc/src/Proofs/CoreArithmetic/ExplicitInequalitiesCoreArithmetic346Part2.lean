import Proofs.PolynomialRings.PolynomialRingsNs70CutOutInPart2
import Proofs.PolynomialRings.FieldSized2Part2
import Proofs.WittSubspace.PolynomialRingsNs106SystemPart3
import Proofs.CoreArithmetic.AllDegreesFormFinrankLogStruct6
import Proofs.WittSubspace.ExplicitInequalitiesMvpolyPolyPred164Part2

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
open Arithmetic2.V Arithmetic2.AllDegreesForm NumberField

namespace CoreArithmeticNs2410

theorem core_arithmetic_prop_lem_346 {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ]
    {n s k Q Q₁ : ℕ}
    {J : ℝ} (h : IsWittSubspaceNeZeroPred20 F ι κ n s k Q J) (hQ : Q ≤ Q₁) : IsWittSubspaceNeZeroPred20 F ι κ n s k Q₁ J := by
  intro z ρ u g τ γ M h1 h2 h3 h4 h5
  refine h z ρ u g τ γ M h1 (fun i => ⟨⟨(h2 i).1.1, fun a => ?_⟩, (h2 i).2⟩) h3 h4 h5
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (WittSubspaceNs70.log_height_ne_zero_lem_4 _)).trans ((h2 i).1.2 a)

end CoreArithmeticNs2410

end Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
