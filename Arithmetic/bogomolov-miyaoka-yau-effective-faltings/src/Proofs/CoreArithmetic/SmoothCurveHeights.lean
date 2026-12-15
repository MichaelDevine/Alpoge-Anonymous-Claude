import Proofs.CoreArithmetic.MilnorWoodCoreArithmeticEqPart4
import Proofs.CoreArithmetic.ArtinGaloisNs490CoreArithmeticEqPart3
import Proofs.CoreArithmetic.MilnorWoodCoreArithmeticEqPart11
import Proofs.CoreArithmetic.MilnorWoodCoreArithmeticEqPart12
import Proofs.CoreArithmetic.MilnorWoodCoreArithmetic1922
import Proofs.WittSubspace.MilnorWoodDerivAbsEq
import Proofs.WittSubspace.MilnorWoodWittSubspaceEq
import Proofs.CoreArithmetic.MilnorWoodCoreArithmeticEqPart10
import Proofs.CoreArithmetic.SmoothCurvePolynomialRingsStruct232
import Proofs.SchemesCurves.SmoothCurveDisjointAbsPrime

namespace Arithmetic2.SmoothCurve
open MilnorWood

def Heights : Prop := ∀ s : ℕ,
  (∀ n ≤ s, LineHeightWith n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (nestedBound 24 s)) ∧ ∀ g, 0 < g →
    (g ≤ s → FinrankStruct28 g s (1 / (s + 1)) (nestedBound 22 s) ∧
      HeightWith g s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (nestedBound 22 s + 4 * s)) ∧ ∀ n, g + n ≤ s →
    FinrankStruct24 g n s (1 / (s + 1)) (nestedBound 23 s) ∧ FinrankInjStruct g n s (1 / (s + 1)) (nestedBound 23 s + 4 * s)

def AbelianHeightsNs508 : Prop := ∀ s g : ℕ, 0 < g →
  (g ≤ s → CanonicalHeightWith g 0 s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (nestedBound 22 s + 4 * s)) ∧
    ∀ n, g + n ≤ s → CanonicalHeightWith g n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (nestedBound 23 s + 4 * s)

def IsCoreArithmeticLePred146 : Prop := ∀ c < (1 : ℝ), ∀ c' B,
  (∀ n : ℕ, 0 < n → ¬ CanonicalHeightWith (2 * n + 1 - n.gcd 4) 0 1 c c' B) ∧
    ∀ g r : ℕ, 2 ≤ g → 2 ≤ r → ¬ CanonicalHeightWith g 0 r c' c B

theorem core_arithmetic_eq_lem_696 : coreArithmeticDef_2412 = nestedBound 24 := by
  rw [coreArithmeticDef_2412, nestedBound]

theorem witt_subspace_lt_lem_190 (T : CoreArithmeticNs3310) (U : CoreArithmeticStruct306) : Heights := fun s =>
  ⟨fun n le => schemes_curves_prop_lem_1002 T U MatrixLinearNs110.artin_galois_eq_lem_5076 (by positivity)
      (core_arithmetic_eq_lem_696 ▸ (core_arithmetic_eq_lem_12918.2 s n le).2.1),
    fun g pos => ⟨fun le => ⟨schemes_curves_eq_lem_1318 T U pos (core_arithmetic_eq_lem_2894.2 s g pos le),
        schemes_curves_eq_lem_834 T U pos ((ArtinGaloisNs490.witt_subspace_iff_lem_38 _ _ _ _).1 (linearRecurrenceDef_120 s g pos le))⟩,
      fun n le => ⟨schemes_curves_eq_lem_1232 T U pos (core_arithmetic_eq_lem_19662.2 s g n pos le).2,
        schemes_curves_eq_lem_2038 T U pos (core_arithmetic_prop_lem_1922 s g n pos le)⟩⟩⟩

theorem core_arithmetic_eq_lem_17534 (T : CoreArithmeticNs3310) (U : CoreArithmeticStruct306) : IsSeparableExistsPred14 ∧ MatrixLinearNs1664 :=
  ⟨schemes_curves_eq_lem_114 T U MatrixLinearNs110.artin_galois_eq_lem_5076 MilnorWood.core_arithmetic_eq_lem_20108.1 MilnorWood.core_arithmetic_eq_lem_20108.2.1,
    core_arithmetic_prop_lem_1570 T Field.ArtinGaloisNs386.abs_le_of_sum_lem ArtinGaloisNs490.core_arithmetic_eq_lem_20088⟩

theorem submodule_eq_lem_106 (T : CoreArithmeticNs3310) (U : CoreArithmeticStruct306) (V : CoreArithmeticStruct288) : AbelianHeightsNs508 ∧ IsCoreArithmeticLePred146 :=
  ⟨fun s g pos => ⟨fun le => (V.val_fld_6582 _ _ _ _ _).1.2 (((witt_subspace_lt_lem_190 T U s).2 g pos).1 le).2,
      fun n le => ((V.val_fld_6582 _ _ _ 0 _).2 n).2 (((witt_subspace_lt_lem_190 T U s).2 g pos).2 n le).2⟩,
    fun c hc c' B => ⟨fun n pos h => (core_arithmetic_eq_lem_17534 T U).2.1 n pos c hc c' B ((V.val_fld_6582 _ _ _ _ _).1.1 h),
      fun g r hg hr h => (core_arithmetic_eq_lem_17534 T U).2.2 g r hg hr c hc c' B ((V.val_fld_6582 _ _ _ _ _).1.1 h)⟩⟩

theorem core_arithmetic_eq_lem_21232 (T : CoreArithmeticNs3310) (U : CoreArithmeticStruct306) : ArtinGaloisNs2320 ∧ AbelianHeightsStruct6 :=
  ⟨witt_subspace_eq_lem_566 T Field.ArtinGaloisNs386.abs_le_of_sum_lem core_arithmetic_eq_lem_4054 MilnorWood.core_arithmetic_eq_lem_17024,
    schemes_curves_eq_lem_1382 T U Field.ArtinGaloisNs386.abs_le_of_sum_lem core_arithmetic_eq_lem_16816 MilnorWood.core_arithmetic_eq_lem_17024⟩

end Arithmetic2.SmoothCurve
