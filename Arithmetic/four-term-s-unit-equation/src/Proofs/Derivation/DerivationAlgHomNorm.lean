import Proofs.Scheme.SchemeValuationDerivation

noncomputable section
namespace aux_sym_5167.AuxNs1900.AuxNs2214
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.AuxNs1900

variable {K F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

section defs
variable (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F)
def aux_sym_2 (i : Fin 4) : F := δ (a i) / a i
def aux_decl_102 (i : Fin 4) : F := D (a i) / a i
def aux_sym_2134 (i j k l : Fin 4) : F :=
  (aux_sym_2 δ a i - aux_sym_2 δ a j) * (aux_decl_102 D a k - aux_decl_102 D a l) - (aux_sym_2 δ a k - aux_sym_2 δ a l) * (aux_decl_102 D a i - aux_decl_102 D a j)
def aux_sym_3 (i : Fin 4) : F := a 0 * a 1 * a 2 * a 3 *
  (4 * ![aux_sym_2134 D δ a 2 3 1 3, aux_sym_2134 D δ a 2 3 0 3, aux_sym_2134 D δ a 0 1 1 3, aux_sym_2134 D δ a 0 2 1 2] i)
def aux_sym_260 : F := 4 * (a 0 ^ 8 * aux_sym_2 δ a 0 + a 3 ^ 8 * aux_sym_2 δ a 3 - a 1 ^ 8 * aux_sym_2 δ a 1 - a 2 ^ 8 * aux_sym_2 δ a 2)
end defs

end aux_sym_5167.AuxNs1900.AuxNs2214
