import Proofs.PolynomialRings.Arithmetic2MvpolyPolyCard

namespace Arithmetic2.E.CoreArithmeticNs156

def coreArithmeticDef_2210 (b l : ℕ) : ℕ := 4 ^ ((l + b + 1) / 2) - 1
def coreArithmeticDef_2754 : ℕ := 6
def mvpoly_poly_coeff_le_lem_92 : ℕ := 22
def coreArithmeticDef_2748 : ℕ := coreArithmeticDef_2754 + 1 + 2 * mvpoly_poly_coeff_le_lem_92
def coreArithmeticDef_32 : ℕ := coreArithmeticDef_2748 + 3
def coreArithmeticDef_260 (l : ℕ) : ℕ := coreArithmeticDef_2210 coreArithmeticDef_2754 l

end Arithmetic2.E.CoreArithmeticNs156
