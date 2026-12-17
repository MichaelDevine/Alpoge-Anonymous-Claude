import Proofs.General.AuxModule88
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly120
import Proofs.MvPolynomial.MvpolyPolyEval2
import Proofs.IntermediateField.IntermediateFieldPolyFinrank3
import Proofs.General.AuxModule83
import Proofs.Galois.GaloisIntermediateFieldValuationEq
import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq6
import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq8
import Proofs.NumberField.NumberFieldPlaceValuation
import Proofs.MvPolynomial.MvpolyPolyEval3
set_option autoImplicit false
open Polynomial Filter IntermediateField AuxNs
open scoped ENNReal
noncomputable section
namespace AuxNs5292

def aux_decl_69 (a : aux_sym_4014) : ℝ := aux_sym_10583.aux_decl_372 ![1, a]

def AuxNs4222 : Prop := ∀ (E L : Type) [Field E] [Algebra aux_sym_4014 E] [AuxNs699 aux_sym_4014 E] [Field L] [Algebra aux_sym_4014 L] [AuxNs699 aux_sym_4014 L]
  (φ : E →ₐ[aux_sym_4014] L) (w : aux_sym_9762 aux_sym_4014 L),
  (∀ s : Set L, φ.fieldRange ⊔ adjoin aux_sym_4014 s = ⊤ → (∀ a ∈ s, ∀ n : ℤ, ∃ b, w.aux_sym_10637 (a - φ b) n) → aux_sym_204 φ w = 1) ∧
  (aux_sym_204 φ w = 1 → ∀ (a : L) (n : ℤ), ∃ b, w.aux_sym_10637 (a - φ b) n) ∧
  ∀ (F : aux_sym_4014[X]) (x x' : L), 1 ≤ F.natDegree → aeval x F = aeval x' F → adjoin aux_sym_4014 {x, x'} = ⊤ → w.aux_sym_61 x < 0 → w.aux_sym_61 x = -1

end AuxNs5292
