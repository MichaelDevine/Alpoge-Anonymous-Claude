import Proofs.CoreArithmetic.FixedDegreeCoreArithmetic2110

namespace Arithmetic2.FixedDegree

namespace CoreArithmeticNs3242

theorem core_arithmetic_le_lem_5598 (d n : ℕ) {L L' : ℕ} (h : L ≤ L') :
    absDef_480 d n L ≤ absDef_480 d n L' := by
  unfold absDef_480 wittSubspaceDef_362
  gcongr

end CoreArithmeticNs3242

theorem abs_eq_lem_1468 : CoreArithmeticNs3242 := by
  intro d n s
  induction s with
  | zero => intro L; simp [IsAbsPropPred50]
  | succ s ih =>
    intro L
    have hL : L + coreArithmeticDef_2110 d + s * coreArithmeticDef_2110 d = L + (s + 1) * coreArithmeticDef_2110 d := by ring
    refine max_le ?_ ?_
    · exact Nat.pow_le_pow_right (by norm_num)
        (CoreArithmeticNs3242.core_arithmetic_le_lem_5598 d n (by omega))
    · simpa [hL] using ih (L + coreArithmeticDef_2110 d)

end Arithmetic2.FixedDegree
