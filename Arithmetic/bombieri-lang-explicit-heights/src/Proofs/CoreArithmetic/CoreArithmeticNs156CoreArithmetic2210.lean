import Proofs.PolynomialRings.Arithmetic2PolynomialRings1122

namespace Arithmetic2.E.CoreArithmeticNs156

def coreArithmeticDef_2210 (b l : ℕ) : ℕ := 4 ^ ((l + b + 1) / 2) - 1
def mvpolyPolyDef_420 (N : ℕ) : ℕ := (N + 1) * N
def coreArithmeticDef_220 (S N : ℕ) : ℕ := mvpolyPolyDef_420^[S] N
def coreArithmeticDef_2754 : ℕ := 6
def mvpoly_poly_coeff_le_lem_92 : ℕ := 22
def coreArithmeticDef_2748 : ℕ := coreArithmeticDef_2754 + 1 + 2 * mvpoly_poly_coeff_le_lem_92
def coreArithmeticDef_32 : ℕ := coreArithmeticDef_2748 + 3
def coreArithmeticDef_260 (l : ℕ) : ℕ := coreArithmeticDef_2210 coreArithmeticDef_2754 l
def coreArithmeticDef_2392 (l : ℕ) : ℕ := coreArithmeticDef_220 (2 * coreArithmeticDef_260 l) (2 * (8 * (coreArithmeticDef_260 l + 1) ^ 2 * (l + (coreArithmeticDef_2748 + 2))))

theorem core_arithmetic_eq_lem_9880 : coreArithmeticDef_32 = 54 := rfl

end Arithmetic2.E.CoreArithmeticNs156
