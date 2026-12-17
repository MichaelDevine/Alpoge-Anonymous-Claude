import Proofs.Polynomial.PolyMatrixFinrankEqZero
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.General.AuxLemmas1540
import Proofs.Polynomial.PolyMatrixDet93
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs3411
open Matrix NormedSpace AuxStruct26 aux_sym_6671.L aux_sym_6671.aux_sym_2962.AuxNs4467 Module
open W (aux_sym_816 aux_sym_1372 auxDef_2239 auxDef_194 aux_sym_11009 Pair aux_sym_8415 aux_sym_2678)
open aux_sym_10278 (aux_sym_8639 AuxStruct249)
open aux_sym_10278.A
open AuxNs502 (aux_sym_6806 aux_iff_lem_1028 finrank_eq_lem_48 aux_decl_292 aux_sym_8248 norm_exp_mem_of_subalgebra_lem aeval_mem_of_poly_subalgebra_lem)
section
variable {m m₀ : ℕ} {𝔅 : Subalgebra ℚ (aux_sym_5046 m₀ ℚ)} (κ : 𝔅 →ₐ[ℚ] aux_sym_5046 m ℚ) (a P : aux_sym_5046 m ℝ) {x : aux_sym_5046 m₀ ℝ} {y : aux_sym_5046 m ℝ}
variable {κ a P}
end
variable {D : AuxStruct54} {m : ℕ} {ρ : Fin D.n → aux_sym_5046 m ℚ} {ψ a : aux_sym_5046 m ℚ} {z : aux_sym_5046 m ℝ} {t : Fin 2 → aux_sym_5046 D.n ℚ} {e : Fin 2 → aux_sym_5046 m ℚ} {y : aux_sym_3583 D.n ℝ}
theorem aux_lem_29991 (pos : auxDef_2938) : AuxNs2695 := aux_lem_29235 pos
end aux_sym_6671.aux_sym_6529.AuxNs3411
