module

public import Proofs.WittSubspace.CoreArithmeticNs12WittSubspaceStruct130Part2
public import Proofs.MatrixLinear.MatrixLinearNs2354SubmoduleSuppEqPart2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.MatrixLinear.MatrixLinearNs1650LowPart2

@[expose] public section

open Filter
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40)

namespace MatrixLinearNs276

variable {p m : ℕ}

theorem prime_ne_zero_lem_2 {s : MatrixLinearNs806 p m} {i a : ℕ} (hs : IsCoreArithmeticEqPred504 s i) (ha0 : a ≠ 0) (hai : a ≠ i) : s.1 (convexMeasureDef_40 a) = convexMeasureDef_40 a := by
  rw [hs, Equiv.swap_apply_of_ne_of_ne ha0 hai]

variable [Fact p.Prime]

theorem matrix_linear_eq_lem_6308 {s : MatrixLinearNs806 p m} {i a : ℕ} (hs : IsCoreArithmeticEqPred504 s i) (ha0 : a ≠ 0) (hai : a ≠ i) :
    matrix_linear_eq_lem_120 s (hyp 1 a) = hyp 1 a := by
  have hsa : Equiv.swap 0 i a = a := Equiv.swap_apply_of_ne_of_ne ha0 hai
  have ne : ∀ l, l ≠ a → Equiv.swap 0 i l ≠ a := fun l hl h =>
    hl ((Equiv.swap 0 i).injective (h.trans hsa.symm))
  rw [matrix_linear_iff_lem_60, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨Equiv.swap 0 i l, ne l hl, (hs l).symm⟩
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, ne l hl, ?_⟩
    change s.1 (convexMeasureDef_40 _) = convexMeasureDef_40 l
    rw [hs, Equiv.swap_apply_self]

variable {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ}

theorem matrix_linear_eq_lem_8176 (X : MatrixLinearNs850 m Ω κ) {s : MatrixLinearNs806 p m} {i a : ℕ} (hs : IsCoreArithmeticEqPred504 s i) (ha0 : a ≠ 0) (hai : a ≠ i) :
    X.coreArithmeticDef_2050 s (X.matrixLinearDef_216 a) = X.matrixLinearDef_216 a := by
  refine ConvexMeasureCellNs8.ext ?_ ?_
  · change X.act.convexMeasureDef_370 s (X.matrixLinearDef_216 a).up = (X.matrixLinearDef_216 a).up
    rw [X.matrix_linear_eq_lem_11110, X.zmod_eq_lem_226 s _ (.inl (Submodule.fg_span_singleton _)), coreArithmeticDef_62, submodule_eq_lem_10, Set.image_singleton,
      prime_ne_zero_lem_2 hs ha0 hai]
  · change X.act.convexMeasureDef_370 s (X.matrixLinearDef_216 a).deriv_norm_integral_le_lem_2 = (X.matrixLinearDef_216 a).deriv_norm_integral_le_lem_2
    rw [X.matrix_linear_mem_lem_578, X.zmod_eq_lem_226 s _ (.inr (MatrixLinearNs2354.matrix_linear_eq_lem_1352 a)), matrix_linear_eq_lem_6308 hs ha0 hai]

end MatrixLinearNs276

open MatrixLinearNs276 in
theorem matrix_linear_eq_lem_7086 : MatrixLinearNs276 := by
  intro h_ne_zero_hyp_354 p _ m Ω κ X s i a t y y' hs ha0 hai hy hT
  have comm : ∀ D, X.a s • convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (wittSubspaceDef_788 D t)) • y =
      convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (wittSubspaceDef_788 D t)) • y := fun D => by
    rw [smul_smul, X.matrix_linear_eq_lem_6324, matrix_linear_eq_lem_8176 X hs ha0 hai, mul_smul, hy]
  have hT' : IsPrimeEventuallyPred8 p (fun D => convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (wittSubspaceDef_788 D t)) • y) (X.a s • y') := by
    obtain ⟨c, hc⟩ := hT
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have h := hD.smul (X.a s)
    rwa [comm D] at h
  exact ((h_ne_zero_hyp_354 p Ω _).2.1 _ _ hT hT').symm

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
