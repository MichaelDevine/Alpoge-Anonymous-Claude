import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation92

set_option autoImplicit false
namespace aux_sym_4729.AuxNs5718
open aux_sym_6671 aux_sym_6671.aux_sym_5162 aux_sym_4729.Y
def finrankSubringComplexDef [aux_sym_703] : Prop := ∀ {D : AuxStruct54} {C : D.AuxNs171} (s : aux_sym_4504.AuxStruct242) {K N} (g : AuxNs6498.DerivationMatrixDetStruct C s.s K N) [FiniteDimensional ℚ K] {ζ : ℂ}, IsAlgebraic ℚ ζ →
  let S := (aux_sym_10453 C).aux_decl_400 ((aux_sym_10453 s).aux_decl_400 ((aux_sym_10453 g).aux_decl_400 (aux_sym_10453 ζ)))
  aux_sym_2678 S (aux_sym_326 1) aux_sym_10453 fun n : ℕ => aux_sym_2678 S (aux_sym_326 1) aux_sym_10453 fun c : ℕ => ∃ r : Fin n → g.R,
    (∀ S : Subring g.R, (∀ i, r i ∈ S) → ∀ a, a ∈ S) ∧ ∀ x y E k η, g.aux_sym_7508 x y E → C.AuxStruct101 k y →
      C.AuxNs211 k y η → ∃ k' : H.AuxStruct297, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧
        ∀ i : Option _, i.elim ζ (x ∘ r) ∈ k' ∧ aux_sym_7169 (c * (η + 1)) (i.elim ζ (x ∘ r))
end aux_sym_4729.AuxNs5718
