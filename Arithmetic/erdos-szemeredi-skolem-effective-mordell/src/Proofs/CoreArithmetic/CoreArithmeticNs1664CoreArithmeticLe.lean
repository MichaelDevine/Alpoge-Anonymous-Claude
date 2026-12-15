import Proofs.CoreArithmetic.CoreArithmeticNs2256AbsLe1840
import Proofs.CoreArithmetic.CoreArithmeticNs3868CoreArithmetic1300

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs1664

open Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2256 Arithmetic2.AbelianHeights.CoreArithmeticNs3868

theorem core_arithmetic_le_lem_2040 {r : ℕ} (hr : 6 ≤ r) (g n : ℕ) :
    coreArithmeticDef_248 g n ≤ coreArithmeticDef_2796 r (g + n) :=
  (core_arithmetic_le_lem_6366 g n).trans (ack_mono_left _ hr)

theorem core_arithmetic_le_lem_978 {r : ℕ} (hr : 16 ≤ r) (g n M d : ℕ) :
    coreArithmeticDef_300 g n M d ≤ coreArithmeticDef_2796 r (g + n + M + d) :=
  (core_arithmetic_le_lem_4932 g n M d).trans (ack_mono_left _ hr)

end Arithmetic2.AbelianHeights.CoreArithmeticNs1664
