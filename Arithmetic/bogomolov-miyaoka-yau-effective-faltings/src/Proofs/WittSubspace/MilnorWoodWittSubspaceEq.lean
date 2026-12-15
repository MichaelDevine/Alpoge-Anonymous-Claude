import Proofs.CoreArithmetic.PolynomialRingsNs482CoreArithmetic2590
import Proofs.AbelianHeights.PolynomialRingsNs482AbelianHeights154
import Proofs.AbelianHeights.MilnorWoodMvpolyPolyLog
import Proofs.CoreArithmetic.MilnorWoodCoreArithmeticEqPart3

open NumberField Module
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood
open V.EffectiveForm

theorem witt_subspace_eq_lem_1754 : IsComputableLePred6 := by
  have good : CoreArithmeticNs3170 (nestedBound 22) := by
    rw [core_arithmetic_eq_lem_15736 21, core_arithmetic_eq_lem_15736 20]
    exact Cone.computable_eq_lem_412.jump.jump
  rw [IsComputableLePred6, core_arithmetic_eq_lem_15736 22]
  exact ⟨linear_recurrence_eq_lem_118 _ core_arithmetic_eq_lem_2894.1, fun _ _ three le =>
    PolynomialRingsNs482.abelian_heights_prop_lem_516 PolynomialRingsNs482.core_arithmetic_prop_lem_22.2.2.1 good core_arithmetic_eq_lem_2894.2 three le⟩

theorem exp_le_lem_210 : IsWittSubspaceExistsPred214 := PolynomialRingsNs482.abelian_heights_prop_lem_242 witt_subspace_eq_lem_1754.2

theorem exp_prop_lem (s δ : ℕ) (three : 3 ≤ δ) (le : δ ≤ s) :
    IsMvpolyPolyLogHeightNeZeroPred12 δ (1 / (s + 1)) (Real.exp (nestedBound 23 s)) :=
  exp_prop_lem_8 three (by omega) (by positivity) (witt_subspace_eq_lem_1754.2 s δ three le)

theorem core_arithmetic_eq_lem_4054 : IsCoreArithmeticIffPred34 := PolynomialRingsNs482.core_arithmetic_prop_lem_22.2.2.2.2

theorem fin_place_discr_not_of_finrank_lem (s g : ℕ) (pos : 0 < g) (le : g ≤ s) (F : Type) [Field F] [NumberField F] (hF : finrank ℚ F ≤ s)
    (A : Subalgebra F F⸨X⸩) (hA : IsPointedCurve g A) : HeightLe g A ((1 + 1 / (s + 1)) *
      (primeSum {w : FinitePlace F | ¬ GoodReduction g A w.1} + Real.log |(discr F : ℝ)|) + nestedBound 22 s) := by
  have fin := core_arithmetic_eq_lem_4054 F g A pos hA
  have h := core_arithmetic_eq_lem_2894.2 s g pos le F hF A fin.toFinset hA fun w hw =>
    not_not.1 fun schemes_curves_prop_lem_1272 => hw (fin.mem_toFinset.2 schemes_curves_prop_lem_1272)
  rwa [fin.coe_toFinset] at h

end Arithmetic2.MilnorWood
