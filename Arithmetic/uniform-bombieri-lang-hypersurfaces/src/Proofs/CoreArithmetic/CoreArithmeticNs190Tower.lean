import Mathlib

namespace Arithmetic2.E.CoreArithmeticNs190

def tower : ℕ → ℕ → ℕ
  | 0, n => n
  | m + 1, n => 2 ^ tower m n

end Arithmetic2.E.CoreArithmeticNs190
