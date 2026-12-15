import Proofs.CoreArithmetic.WittSubspaceNs702CoreArithmeticNs1026
import Proofs.MatrixLinear.WittSubspaceNs702SubmoduleSuppAbs

open scoped NNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace CoreArithmeticNs1026
open MatrixLinearNs370

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {U : Set ℝ}
  {lam : ℝ≥0}

omit [NeZero p] in
theorem core_arithmetic_prop_lem_918 (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) :
    ConvexMeasureConeNs14 (S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m))) ∧
      ConvexMeasureConeNs26 {IsCoreArithmeticIffPred60 p m ι l} (S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m))) := by
  have e : coreArithmeticDef_62 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m) = MatrixLinearNs1650.mvpolyPolyDef_42 (convexMeasureDef_40 l) (m + 1) := by simp [coreArithmeticDef_62, MatrixLinearNs1650.mvpolyPolyDef_42]
  have convex_measure_eq_lem_1910 := S.convex_measure_le_lem_3974 ok.pf (le_refl (m + 1))
  rw [e, S.matrix_linear_eq_lem_7706 (submodule_eq_lem_286 _ _), S.matrix_linear_eq_lem_13140 ok.pf matrix_linear_eq_lem_12532 le_rfl]
  exact ⟨convex_measure_eq_lem_1910.coreArithmeticDef_824 _ matrix_linear_eq_lem_8334,
    (convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem (matrix_linear_eq_lem_8334 (ι := ι) (l := l))).convex_measure_prop_lem_1182 (prime_eq_zero_lem_4 (Finset.mem_singleton_self _))⟩

theorem core_arithmetic_prop_lem_80 (hU : IsOpen U) (hI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (m : ℕ) (ι : ℕ ↪ ℕ)
    (l : ℕ) : ConvexMeasureConeNs14 (S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p m) l)) ∧
      ConvexMeasureConeNs26 {IsCoreArithmeticIffPred60 p m ι l} (S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p m) l)) :=
  ⟨(S.matrix_linear_exists_lem_852 ok (.inr (submodule_eq_lem_464 1 l))).1, (matrix_linear_eq_lem_934 p W D S U lam m ι l hU hI ok).2⟩

omit [NeZero p] in
theorem core_arithmetic_prop_of_disjoint_lem_6 {I I' : Finset CombinatoricsGraphNs16} (hd : Disjoint I I') (N : ConvexMeasureCellNs8 W.M) (hu : ConvexMeasureConeNs26 I N.up)
    (hd' : ConvexMeasureConeNs26 I N.deriv_norm_integral_le_lem_2) {z : W.M.F} (hz : ConvexMeasureConeNs14 z) (on : ConvexMeasureConeNs26 I' z) : FilteredRingGrading.WittSubspacePointsNs4 N.up N.deriv_norm_integral_le_lem_2 z := by
  rw [N.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330, convex_measure_eq_zero_of_disjoint_lem_2 hd.symm hz on hu, convex_measure_eq_zero_of_disjoint_lem_2 hd.symm hz on hd', add_zero]

end CoreArithmeticNs1026

open MatrixLinearNs370 CoreArithmeticNs1026 in
theorem disjoint_eq_lem_56 : CoreArithmeticNs1026 := by
  intro p _ _ W _ D S U lam m hU hI ok o _ ι N N' hu hd hu' hd'
  have ne : Disjoint ({IsCoreArithmeticIffPred60 p m ι 1} : Finset CombinatoricsGraphNs16) {IsCoreArithmeticIffPred60 p o ι 0} := by
    refine Finset.disjoint_singleton.2 fun e => ?_
    have := ι.injective (congrArg Prod.snd e)
    exact one_ne_zero this
  have bu := core_arithmetic_prop_lem_918 S ok m ι 1
  have IsMvpolyPolyCardExistsPred10 := core_arithmetic_prop_lem_80 S hU hI ok m ι 1
  have h_eq_hyp_2376 := core_arithmetic_prop_lem_918 S ok o ι 0
  have norm_sum_le_of_compact_lem_2 := core_arithmetic_prop_lem_80 S hU hI ok o ι 0
  rw [← hu, ← hd] at *
  rw [← hu', ← hd'] at *
  refine ⟨fun b => ?_, fun i j => ?_⟩
  · cases b
    exacts [N'.matrix_linear_eq_lem_3368, N.matrix_linear_eq_lem_3368]
  · cases i <;> cases j <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨N'.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3640, N'.matrix_linear_eq_lem_3368.convex_measure_eq_lem_1652⟩
    · exact ⟨core_arithmetic_prop_of_disjoint_lem_6 ne.symm N' h_eq_hyp_2376.2 norm_sum_le_of_compact_lem_2.2 bu.1 bu.2, core_arithmetic_prop_of_disjoint_lem_6 ne.symm N' h_eq_hyp_2376.2 norm_sum_le_of_compact_lem_2.2 IsMvpolyPolyCardExistsPred10.1 IsMvpolyPolyCardExistsPred10.2⟩
    · exact ⟨core_arithmetic_prop_of_disjoint_lem_6 ne N bu.2 IsMvpolyPolyCardExistsPred10.2 h_eq_hyp_2376.1 h_eq_hyp_2376.2, core_arithmetic_prop_of_disjoint_lem_6 ne N bu.2 IsMvpolyPolyCardExistsPred10.2 norm_sum_le_of_compact_lem_2.1 norm_sum_le_of_compact_lem_2.2⟩
    · exact ⟨N.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3640, N.matrix_linear_eq_lem_3368.convex_measure_eq_lem_1652⟩

end Arithmetic2.AllDegreesForm.WittSubspaceNs702
