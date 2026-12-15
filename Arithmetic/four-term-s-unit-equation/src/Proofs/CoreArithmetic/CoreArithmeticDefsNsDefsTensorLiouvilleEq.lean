import Proofs.SchemesCurves.ArtinGaloisNs780FinPlaceDet

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780.CoreArithmeticDefsNs
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.ArtinGaloisNs780

variable {K F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

section defs
variable (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F)
def tensor_liouville_eq_lem (i : Fin 4) : F := δ (a i) / a i
def matrixDef_2 (i : Fin 4) : F := D (a i) / a i
def matrix_linear_exists_lem_284 (i j k l : Fin 4) : F :=
  (tensor_liouville_eq_lem δ a i - tensor_liouville_eq_lem δ a j) * (matrixDef_2 D a k - matrixDef_2 D a l) - (tensor_liouville_eq_lem δ a k - tensor_liouville_eq_lem δ a l) * (matrixDef_2 D a i - matrixDef_2 D a j)
def polynomial_rings_eq_lem (i : Fin 4) : F := a 0 * a 1 * a 2 * a 3 *
  (4 * ![matrix_linear_exists_lem_284 D δ a 2 3 1 3, matrix_linear_exists_lem_284 D δ a 2 3 0 3, matrix_linear_exists_lem_284 D δ a 0 1 1 3, matrix_linear_exists_lem_284 D δ a 0 2 1 2] i)
def complexAnalyticDef_2 : F := 4 * (a 0 ^ 8 * tensor_liouville_eq_lem δ a 0 + a 3 ^ 8 * tensor_liouville_eq_lem δ a 3 - a 1 ^ 8 * tensor_liouville_eq_lem δ a 1 - a 2 ^ 8 * tensor_liouville_eq_lem δ a 2)
end defs

end Arithmetic2.ArtinGaloisNs780.CoreArithmeticDefsNs
