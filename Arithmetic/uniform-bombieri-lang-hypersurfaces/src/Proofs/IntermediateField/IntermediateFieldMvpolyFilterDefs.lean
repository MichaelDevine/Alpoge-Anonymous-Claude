import Proofs.IntermediateField.IntermediateFieldMvpolyPrimeEq
import Proofs.IntermediateField.IntermediateFieldValuationMvpolyNeZero3
import Proofs.IntermediateField.IntermediateFieldMvpolySubmoduleNeZero
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs4
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583
open MvPolynomial IntermediateField Filter AuxNs ENNReal
noncomputable section

namespace AuxNs3324
variable {S : aux_sym_10109 aux_sym_7787} {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (T : AuxNs3324 S Ω)
end AuxNs3324

structure AuxStruct14 (S : aux_sym_10109 aux_sym_7787) (x : S.ι → aux_sym_7787) (σ : AuxStruct286) (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] extends AuxNs3324 S Ω where
  n : σ.I → ℕ
  cmp : σ.aux_sym_5586 S.d n
  e : σ.aux_sym_3628 Ω
  mem : ∀ u i, w u i ∈ e.O
  val : ∀ u i, e.val (w u i) = σ.aux_sym_1032 S x (fun j => n j - u) i
  faithful : ∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → aeval (σ.aux_sym_1032 S x n) P = 0 → aeval (w 0) P = 0
  small : ∀ z ∈ Z, σ.aux_sym_270 (e.val z)

end
end aux_sym_10583
