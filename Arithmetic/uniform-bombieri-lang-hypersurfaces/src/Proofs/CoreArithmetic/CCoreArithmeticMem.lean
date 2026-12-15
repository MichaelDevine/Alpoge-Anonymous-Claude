import Proofs.PolynomialRings.CSubmoduleAbs18
import Proofs.MatrixLinear.CoreArithmeticNs2768FinrankExistsCard
import Proofs.MatrixLinear.CTensorPower
set_option autoImplicit false

namespace UniformPoints2.CoreArithmeticNs1610.C
open UniformBounds

theorem core_arithmetic_mem_lem_832 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_iff_lem_404 : UniformBounds.IsMatrixLinearExistsPred654) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) (matrix_linear_iff_lem_1256 : UniformPoints2.C.IsAbsIffPred34) : UniformPoints2.C.IsPolynomialRingsExistsPred36 := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E f _ F w polynomial_rings_lt_lem_158
  have matrixLinearDef_666 : ∀ O : ValuationSubring M, MatrixLinearRingNs4 k O → (∀ a, algebraMap K M a ∈ O) ∨ IsDiscreteValuationRing (O.comap (algebraMap K M)) := fun O d =>
    have _ := d.1
    UniformBounds.CoreArithmeticNs2768.IsCombinatoricsGraphLtPred14 (algebraMap K M) O
  refine ⟨fun g h O d n ϖ p => ?_, fun ι κ _ b g m m0 matrix_linear_eq_lem_4104 _ hg O d j o => ?_⟩
  · have e : w ⌈/⌉ w = 1 := le_antisymm ((ceilDiv_le_iff_le_mul polynomial_rings_lt_lem_158).2 (mul_one w).ge) (Nat.pos_of_ne_zero fun t => polynomial_rings_lt_lem_158.not_ge ((ceilDiv_le_iff_le_mul polynomial_rings_lt_lem_158).1 t.le))
    show ArtinGaloisNs1958 E O w (_ * ϖ ^ (w - w ⌈/⌉ w)) 1
    rw [e]
    exact ((sum_eq_lem_20 f F matrixLinearDef_1116 val_iff_lem_404 val_abs_ne_zero_lem_4 val_exists_lem_172 d (matrixLinearDef_666 O d) polynomial_rings_lt_lem_158 polynomial_rings_lt_lem_158 (h _)).1 ϖ p).2 n
  · obtain ⟨a, c⟩ := sum_eq_lem_20 f F matrixLinearDef_1116 val_iff_lem_404 val_abs_ne_zero_lem_4 val_exists_lem_172 d (matrixLinearDef_666 O d) m0 (μ := UniformPoints2.C.coreArithmeticDef_2492 D w b (O.comap (algebraMap K M))) (lt_max_of_lt_left one_pos)
      ((((matrix_linear_iff_lem_1256 k K f.fg σ z D f).1 _ m).1 _).1 (hg j) _)
    refine ⟨fun ϖ p => ?_, c ι b w polynomial_rings_lt_lem_158 matrix_linear_eq_lem_4104 (fun r abelianHeightsDef_526 h => max_le abelianHeightsDef_526 (Nat.sInf_le ⟨abelianHeightsDef_526, h⟩)) o⟩
    show ArtinGaloisNs1958 E O m (_ * ϖ ^ (m - m ⌈/⌉ 0)) 1
    rw [ceilDiv_zero]
    exact (a ϖ p).1
end UniformPoints2.CoreArithmeticNs1610.C
