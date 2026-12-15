module

public import Proofs.CoreArithmetic.CoreArithmeticNs12MatrixLinearNs2168Part2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure470Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSubPart2
public import Proofs.MatrixLinear.MatrixLinearNs1650LowPart2
public import Proofs.ConvexMeasure.MatrixLinearNs1650LatticeMatrixLinearExpansionPart2

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40)

namespace MatrixLinearNs2168

variable {p : ℕ} {m : ℕ} {s : MatrixLinearNs806 p m} {i : ℕ}

theorem matrix_linear_eq_lem_12050 (hs : IsCoreArithmeticEqPred504 s i) (l : ℕ) : MatrixLinearNs370.matrix_linear_exists_lem s l = MatrixLinearNs370.matrix_linear_exists_lem 1 (Equiv.swap 0 i l) := by
  simp only [MatrixLinearNs370.matrix_linear_exists_lem, hs l]
  rfl

theorem matrix_linear_eq_lem_1972 (hs : IsCoreArithmeticEqPred504 s i) : s.1 (convexMeasureDef_40 0) = convexMeasureDef_40 i := by
  rw [hs 0, Equiv.swap_apply_left]

theorem matrix_linear_eq_lem_13916 (hs : IsCoreArithmeticEqPred504 s i) : hyp s 0 = hyp 1 i := by
  unfold hyp
  congr 1
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, (matrix_linear_eq_lem_12050 hs l).symm⟩
    rw [Set.mem_singleton_iff] at h ⊢
    exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_left 0 i).symm)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, ?_⟩
    · rw [Set.mem_singleton_iff] at h ⊢
      exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_right 0 i).symm)
    · rw [matrix_linear_eq_lem_12050 hs, Equiv.swap_apply_self]

theorem matrix_linear_eq_of_prime_lem_58 [Fact p.Prime] (hs : IsCoreArithmeticEqPred504 s i) {N : CoreArithmeticNs3798 p m} (h : MatrixLinearNs2552 1 0 N) : MatrixLinearNs2552 1 i (matrix_linear_eq_lem_120 s N) := by
  have IsSumEqZeroPred6 := h.matrix_linear_eq_lem_120 s
  rw [mul_one] at IsSumEqZeroPred6
  unfold MatrixLinearNs2552 at IsSumEqZeroPred6 ⊢
  rw [matrix_linear_eq_lem_13916 hs, matrix_linear_eq_lem_12050 hs, Equiv.swap_apply_left] at IsSumEqZeroPred6
  exact IsSumEqZeroPred6

variable [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} {X : MatrixLinearNs850 m Ω κ}

theorem matrix_linear_eq_lem_2908 (g : MatrixLinearNs806 p m) {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {Φ : Ω.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170} (h : ConvexMeasureNs826.ConvexMeasureNs748 Φ) (x : Ω.F) :
    artin_galois_eq_lem_1890 h (X.a g • x) = artin_galois_eq_lem_1890 ((X.act.convex_measure_eq_lem_6806 g).comp h) x :=
  FilteredRingGrading.ext (funext fun _ => rfl)

theorem abs_prop_lem_18 (hs : IsCoreArithmeticEqPred504 s i) {y : Ω.F} (hy : X.Over {N | MatrixLinearNs2552 1 0 N} y) :
    X.Over {N | MatrixLinearNs2552 1 i N} (X.a s • y) := fun M Φ h n hn => by
  rw [matrix_linear_eq_lem_2908]
  refine hy M _ _ n fun N hN => ?_
  rw [← matrix_linear_eq_lem_2908, X.matrix_linear_eq_lem_3236 s (MatrixLinearNs2552.abs_eq_lem_368 hN)]
  exact hn _ (matrix_linear_eq_of_prime_lem_58 hs hN)

end MatrixLinearNs2168

open MatrixLinearNs2168 in
theorem matrix_linear_eq_lem_5068 : MatrixLinearNs2168 := by
  intro p _ m Ω κ X Λ s i v j hs abs_sum_le_lem_246 h_eq_hyp_7176 core_arithmetic_eq_lem_15176 hj
  have fix : X.a s • Λ.line v j = Λ.line v j := Λ.swap s i v j abs_sum_le_lem_246 h_eq_hyp_7176 core_arithmetic_eq_lem_15176 hj hs
  refine ⟨fix ▸ abs_prop_lem_18 hs (Λ.abs_eq_zero_fld v j abs_sum_le_lem_246 core_arithmetic_eq_lem_15176 hj), ?_⟩
  have law := congrArg (X.a s • ·) (Λ.matrix_linear_exists_of_matrix_lem_30 v j abs_sum_le_lem_246 core_arithmetic_eq_lem_15176 hj)
  simp only [ConvexMeasureLatticeNs.convex_measure_eq_lem_5054] at law
  rwa [fix, X.matrix_linear_eq_lem_3236 s (.inl (submodule_eq_lem_286 (convexMeasureDef_40 0) (m + 1 - j))),
    X.matrix_linear_eq_lem_3236 s (.inl (Submodule.fg_span_singleton (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m))), matrix_linear_eq_lem_4340, submodule_eq_lem_10, Set.image_singleton,
    matrix_linear_eq_lem_1972 hs] at law

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
