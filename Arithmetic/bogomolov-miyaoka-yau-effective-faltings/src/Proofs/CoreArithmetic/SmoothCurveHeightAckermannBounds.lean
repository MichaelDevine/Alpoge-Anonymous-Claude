import Proofs.ArtinGalois.MatrixLinearNs110IdealNormIdeal
import Proofs.CoreArithmetic.MilnorWoodCoreArithmeticEqPart5
import Proofs.CoreArithmetic.WittSubspaceWeightsNs4CoreArithmetic2590
import Proofs.CoreArithmetic.PolynomialRingsNs50CoreArithmetic2590
import Proofs.CoreArithmetic.MilnorWoodCoreArithmeticEqPart2
import Proofs.CoreArithmetic.MilnorWoodCoreArithmeticEqPart9
import Proofs.CoreArithmetic.MatrixLinearDefsNsCoreArithmetic2590
import Proofs.SchemesCurves.SmoothCurveDisjointAbsPrime
import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticEqPart6

namespace Arithmetic2.SmoothCurve
open MilnorWood

def HeightAckermannBounds : Prop := ∀ s : ℕ,
  (∀ n ≤ s, LineHeightWith n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 16 (s + 5))) ∧ ∀ g, 0 < g →
    (g ≤ s → FinrankStruct28 g s (1 / (s + 1)) (ack 19 (s + 5)) ∧
      HeightWith g s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 19 (s + 5) + 4 * s)) ∧ ∀ n, g + n ≤ s →
    FinrankStruct24 g n s (1 / (s + 1)) (ack 19 (s + 5)) ∧ FinrankInjStruct g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s)

def CanonicalAckermannBounds : Prop := ∀ s g n : ℕ, 0 < g → g + n ≤ s →
  CanonicalHeightWith g n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 19 (s + 5) + 4 * s)

def DivisorAckermannBounds : Prop := ∀ s n : ℕ,
  (2 ≤ n → n ≤ s → IsFinrankLtPred 0 n s (1 / (s + 1)) (ack 16 (s + 5) + 4 * s)) ∧
    ∀ g, 0 < g → g + n ≤ s → IsFinrankLtPred g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s)

theorem core_arithmetic_prop_lem_2848 (line : CoreArithmeticNs120) (point : Genus.IsPolynomialRingsLePred186) (pair : IsWittSubspaceEqPred134) :
    HeightAckermannBounds := fun s =>
  ⟨fun n le => schemes_curves_prop_lem_1002 core_arithmetic_eq_lem_2052 core_arithmetic_eq_lem_13530 MatrixLinearNs110.artin_galois_eq_lem_5076 (by positivity) (line s n le).2.1,
    fun g pos => ⟨fun le => ⟨schemes_curves_eq_lem_1318 core_arithmetic_eq_lem_2052 core_arithmetic_eq_lem_13530 pos (point s g pos le),
        schemes_curves_eq_lem_834 core_arithmetic_eq_lem_2052 core_arithmetic_eq_lem_13530 pos ((ArtinGaloisNs490.witt_subspace_iff_lem_38 _ _ _ _).1
          (WittSubspaceWeightsNs4.core_arithmetic_prop_lem_2590.top Genus.PolynomialRingsNs50.card_le_lem_4 g s _ _ pos (point s g pos le)))⟩,
      fun n le => ⟨schemes_curves_eq_lem_1232 core_arithmetic_eq_lem_2052 core_arithmetic_eq_lem_13530 pos (pair s g n pos le).2,
        schemes_curves_eq_lem_2038 core_arithmetic_eq_lem_2052 core_arithmetic_eq_lem_13530 pos (CoreArithmeticNs2162.MatrixLinearDefsNs.core_arithmetic_prop_lem_22.1 g n s _ _ pos (pair s g n pos le).1)⟩⟩⟩

theorem core_arithmetic_eq_lem_17632 : HeightAckermannBounds := core_arithmetic_prop_lem_2848 MilnorWood.core_arithmetic_eq_lem_58 core_arithmetic_eq_lem_13926 core_arithmetic_eq_lem_5928

theorem core_arithmetic_eq_lem_7750 : CanonicalAckermannBounds := fun s g n pos le =>
  ((core_arithmetic_eq_lem_16574.val_fld_6582 _ _ _ 0 _).2 n).2 (((core_arithmetic_eq_lem_17632 s).2 g pos).2 n le).2

theorem core_arithmetic_eq_lem_5808 : DivisorAckermannBounds := fun s n =>
  ⟨fun two le => (core_arithmetic_eq_lem_22954 n two).1 s _ _ ((core_arithmetic_eq_lem_17632 s).1 n le),
    fun g pos le => core_arithmetic_eq_lem_4318 g n s _ _ pos (((core_arithmetic_eq_lem_17632 s).2 g pos).2 n le).1⟩

end Arithmetic2.SmoothCurve
