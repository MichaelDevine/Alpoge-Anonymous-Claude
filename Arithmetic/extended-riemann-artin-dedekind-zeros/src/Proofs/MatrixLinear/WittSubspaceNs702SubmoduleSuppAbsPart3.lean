module

public import Proofs.CoreArithmetic.WittSubspaceNs702MatrixLinearNs892Part2
public import Proofs.MatrixLinear.MatrixLinearNs2396SuppEq50Part2
public import Proofs.MatrixLinear.MatrixLinearNs2354SubmoduleSuppEqPart2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.ConvexMeasure.MatrixLinearNs370SuppNePart2
public import Proofs.MatrixLinear.MatrixLinearNs1650AbsPart2
public import Proofs.MatrixLinear.MatrixLinearNs370Inj114Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370FlatConvexMeasureFlatPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.MatrixLinear.MatrixLinearNs1650ConvexMeasureSitesPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
public import Proofs.CoreArithmetic.CoreArithmeticConeNsConeCoreArithmeticEqPart2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
open ArtinDedekindLSeries.WittSubspaceNs408 PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace MatrixLinearNs892
open MatrixLinearNs370 MatrixLinearNs2396 MatrixLinearNs2036

variable {p m : ℕ}

theorem submodule_supp_abs_le_lem (l : ℕ) : (hyp (1 : MatrixLinearNs806 p m) l ⊓ low p m (l + 1) : CoreArithmeticNs3798 p m) = low p m l := by
  ext v
  simp only [Submodule.mem_inf, MatrixLinearNs2354.supp_iff_lem_42, low, Finsupp.mem_supported', Set.mem_Iio, not_lt]
  constructor
  · rintro ⟨h₁, h₂⟩ x hx
    rcases hx.eq_or_lt with rfl | hx
    · exact h₁
    · exact h₂ x hx
  · intro h
    exact ⟨h l le_rfl, fun x hx => h x (Nat.le_of_succ_le hx)⟩

theorem submodule_zmod_mem_lem {l k : ℕ} (hk : l + 1 ≤ k) : (convexMeasureDef_40 k : IsSubmoduleIffPred42 p m) ∈ hyp (1 : MatrixLinearNs806 p m) l := by
  rw [MatrixLinearNs2354.supp_iff_lem_42]
  simp [Finsupp.single_apply]
  omega

end MatrixLinearNs892

open MatrixLinearNs370 MatrixLinearNs2396 MatrixLinearNs2036 MatrixLinearNs892 in
theorem matrix_linear_eq_lem_934 : MatrixLinearNs892 := by
  intro p _ _ W _ D S U lam m ι l _ _ ok
  set E := polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)
  set I₀ := IsZmodLePred12 (p ^ (m + 1)) ι l
  set B := core_arithmetic_prop_lem_1546 (Finset.range l) fun k => S.co (artinGaloisDef_1432 U) lam (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 k : IsSubmoduleIffPred42 p m))
  have h_eq_hyp_6318 := matrix_linear_mem_of_submodule_matrix_lem_6 S ok.pf (matrix_linear_eq_lem_8334 (ι := ι) (m := m) l) lam
  have h_step_hyp_49036 : DependsOn E ({IsCoreArithmeticIffPred60 p m ι l} : Finset CombinatoricsGraphNs16) := prime_eq_zero_lem_4 (Finset.mem_singleton_self _)
  have core_arithmetic_le_lem_3520 := matrix_linear_prop_lem_334 (fun k => matrix_linear_mem_of_submodule_matrix_lem_6 S ok.pf (matrix_linear_eq_lem_8334 (ι := ι) (m := m) k) lam) l
  have h_step_hyp_7534 := matrix_linear_le_lem_2022 (ι := ι) S ok.pf (le_refl (low p m l))
  have union : IsZmodLePred12 (p ^ (m + 1)) ι (l + 1) = {IsCoreArithmeticIffPred60 p m ι l} ∪ I₀ := by
    rw [disjoint_eq_lem_4, Finset.union_comm]
    simp [injDef_114]
    rfl
  have lin_indep_submodule_disjoint_exists_lem : Disjoint ({IsCoreArithmeticIffPred60 p m ι l} : Finset CombinatoricsGraphNs16) I₀ := by
    simpa [injDef_114] using (disjoint_eq_lem_64 (ι := ι) (p ^ (m + 1)) l).symm
  have h_subset_hyp_208 : I₀ ⊆ IsZmodLePred12 (p ^ (m + 1)) ι (l + 1) := union ▸ Finset.subset_union_right
  have h_step_hyp_46630 := (h_step_hyp_7534.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _)).mono h_subset_hyp_208
  have h_eq_hyp_6416 := (core_arithmetic_le_lem_3520.2.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _)).mono h_subset_hyp_208
  have h_eq_hyp_6782 := (matrix_linear_prop_lem_1140 (Nat.lt_succ_self l) h_eq_hyp_6318.2).convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _)
  have h_abs_eq_hyp_8 := (convex_measure_eq_lem_6708 (W := W) ⟨_, convex_measure_eq_lem_6710 I₀⟩).convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 I₀) |>.mono h_subset_hyp_208
  have swap := (convex_measure_eq_lem_7626 (matrix_linear_eq_lem_2822 (ι := ι) (m := m) l) combinatorics_graph_eq_lem_170 h_eq_hyp_6318.1 (by rw [convex_measure_eq_lem_2438]; exact h_eq_hyp_6318.1)
    ((closed_abs_eq_lem_2 _).1.zero) h_eq_hyp_6318.2 h_step_hyp_7534 core_arithmetic_le_lem_3520.2).2.2
  rw [convex_measure_eq_lem_2438, convex_measure_eq_lem_2438] at swap
  have range : (Finset.range (l + 1)).erase l = Finset.range l := by
    rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
  have eq : S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p m) l) =
      S.co (artinGaloisDef_1432 U) lam (m + 1) E ⊞₂ lam • convexMeasureDef_424 W {IsCoreArithmeticIffPred60 p m ι l} := by
    rw [S.matrix_linear_eq_lem_10188 ok (d := l + 1) fun k hk => submodule_zmod_mem_lem hk, submodule_supp_abs_le_lem, WittSubspaceNs1120.matrixLinearDef_632,
      S.matrix_linear_eq_lem_12442 ok (Nat.lt_succ_self l), range,
      matrix_linear_eq_lem_648 h_step_hyp_46630 ((closed_disjoint_abs_exists_lem _).1.box _ h_eq_hyp_6782 _ h_eq_hyp_6416), swap, matrix_linear_eq_lem_13828 S ok.pf ok.le l,
      ← matrix_linear_eq_lem_648 h_eq_hyp_6782 ((closed_disjoint_abs_exists_lem _).1.smul lam _ h_abs_eq_hyp_8), ← convex_measure_eq_lem_5054, convex_measure_eq_of_disjoint_lem_68 lin_indep_submodule_disjoint_exists_lem, ← union]
  refine ⟨eq, ?_⟩
  rw [eq]
  exact (closed_disjoint_abs_exists_lem _).1.box _ (h_eq_hyp_6318.2.convex_measure_prop_lem_1182 h_step_hyp_49036) _ ((closed_disjoint_abs_exists_lem _).1.smul lam _ (CoreArithmeticConeNs.matrix_linear_eq_lem_10510 _))

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
