module

public import Proofs.WittSubspace.CoreArithmeticNs12WittSubspaceStruct130Part2
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure470Part2

@[expose] public section

noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40)

variable {p m : ℕ}

private lemma submodule_eq_zero_lem_46 {k l : ℕ} (artin_galois_exists_lem_838 : k ≠ l) : (convexMeasureDef_40 k : IsSubmoduleIffPred42 p m) ∈ hyp (1 : MatrixLinearNs806 p m) l :=
  Submodule.subset_span ⟨k, Set.mem_compl_singleton_iff.2 artin_galois_exists_lem_838, rfl⟩

private lemma matrix_linear_eq_zero_lem_1158 {l : ℕ} {x : IsSubmoduleIffPred42 p m} (hx : x ∈ hyp (1 : MatrixLinearNs806 p m) l) : x l = 0 := by
  have hle : hyp (1 : MatrixLinearNs806 p m) l ≤ LinearMap.ker (Finsupp.lapply l) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    have artin_galois_exists_lem_838 : k ≠ l := Set.mem_compl_singleton_iff.1 hk
    simp [PlacedTensorLiouville.MatrixLinearNs370.matrix_linear_exists_lem, convexMeasureDef_40, artin_galois_exists_lem_838]
  simpa using hle hx

private lemma matrix_linear_eq_of_zmod_lem_104 {s : MatrixLinearNs806 p m} {i : ℕ} (hs : IsCoreArithmeticEqPred504 s i) (k : ℕ) (c : ZMod (p ^ (m + 1))) :
    s.1 (Finsupp.single k c) = Finsupp.single (Equiv.swap 0 i k) c := by
  have hk : (Finsupp.single k c : IsSubmoduleIffPred42 p m) = c • convexMeasureDef_40 k := by simp [convexMeasureDef_40]
  rw [hk, map_smul, hs k]
  simp [convexMeasureDef_40]

private lemma matrix_linear_eq_lem_5312 {s : MatrixLinearNs806 p m} {i : ℕ} (hs : IsCoreArithmeticEqPred504 s i) {x : IsSubmoduleIffPred42 p m} (h0 : x 0 = 0)
    (hi : x i = 0) : s.1 x = x := by
  conv_lhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single x]
  refine Finset.sum_congr rfl fun k hk => ?_
  have core_arithmetic_exists_lem_758 : k ≠ 0 := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) h0
  have hki : k ≠ i := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) hi
  rw [matrix_linear_eq_of_zmod_lem_104 hs, Equiv.swap_apply_of_ne_of_ne core_arithmetic_exists_lem_758 hki]

private lemma matrix_linear_eq_lem_7764 {g s : MatrixLinearNs806 p m} {i : ℕ} (hs : IsCoreArithmeticEqPred504 s i) (hg0 : g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0)
    (hgi : g.1 (convexMeasureDef_40 i) = convexMeasureDef_40 i) (infPlaceFinPlaceDiscrDef : matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0) (hhi : matrix_linear_eq_lem_120 g (hyp 1 i) = hyp 1 i) (k : ℕ) :
    s.1 (g.1 (convexMeasureDef_40 k)) = g.1 (s.1 (convexMeasureDef_40 k)) := by
  by_cases core_arithmetic_exists_lem_758 : k = 0
  · subst core_arithmetic_exists_lem_758
    rw [hg0, hs 0, Equiv.swap_apply_left, hgi]
  by_cases hki : k = i
  · subst hki
    rw [hgi, hs k, Equiv.swap_apply_right, hg0]
  have h_step_hyp_62996 : g.1 (convexMeasureDef_40 k) ∈ hyp (1 : MatrixLinearNs806 p m) 0 := by
    rw [← infPlaceFinPlaceDiscrDef]; exact Submodule.mem_map_of_mem (submodule_eq_zero_lem_46 core_arithmetic_exists_lem_758)
  have h_step_hyp_21864 : g.1 (convexMeasureDef_40 k) ∈ hyp (1 : MatrixLinearNs806 p m) i := by
    rw [← hhi]; exact Submodule.mem_map_of_mem (submodule_eq_zero_lem_46 hki)
  rw [matrix_linear_eq_lem_5312 hs (matrix_linear_eq_zero_lem_1158 h_step_hyp_62996) (matrix_linear_eq_zero_lem_1158 h_step_hyp_21864), hs k,
    Equiv.swap_apply_of_ne_of_ne core_arithmetic_exists_lem_758 hki]

theorem matrix_linear_eq_lem_6846 : IsPrimeEqPred4 := by
  intro p _ m g s i hs hg0 hgi infPlaceFinPlaceDiscrDef hhi
  refine Subtype.ext (LinearEquiv.toLinearMap_injective (Finsupp.lhom_ext fun k c => ?_))
  have hk : (Finsupp.single k c : IsSubmoduleIffPred42 p m) = c • convexMeasureDef_40 k := by simp [convexMeasureDef_40]
  simp only [Subgroup.coe_mul, LinearEquiv.coe_toLinearMap, LinearEquiv.mul_apply, hk, map_smul]
  rw [matrix_linear_eq_lem_7764 hs hg0 hgi infPlaceFinPlaceDiscrDef hhi k]

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
