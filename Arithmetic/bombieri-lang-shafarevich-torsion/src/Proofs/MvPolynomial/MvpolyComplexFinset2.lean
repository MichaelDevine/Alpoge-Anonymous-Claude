import Proofs.Finset.ExpFinsetCardEq2
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly19

set_option autoImplicit false
namespace aux_sym_3620.Q
open MvPolynomial aux_sym_9078 aux_sym_9078.aux_sym_3096

def mvpolyComplexFinsetDef_13 : Prop := ∀ (κ ι : Type) [Fintype κ] (S : κ → ℂ) (j : ι → κ) (R : ℕ), aux_sym_6058 R → Fintype.card κ ≤ R →
  AlgebraicIndependent ℚ (S ∘ j) →
  (∀ i, ∃ P : MvPolynomial (Option ι) ℤ, P ≠ 0 ∧ aux_sym_4958 P R (2 ^ R) ∧ aeval (fun o => S (o.elim i j)) P = 0) →
  ∃ 𝓔 : Finset (MvPolynomial κ ℤ), (∀ f ∈ 𝓔, aux_sym_4958 f (E 5 R) (2 ^ E 5 R) ∧ aeval S f = 0) ∧
    ∀ x : κ → ℂ, (∀ f ∈ 𝓔, aeval x f = 0) → ∀ f : MvPolynomial κ ℤ, aeval S f = 0 → aeval x f = 0
def aux_decl_514 : Prop := aux_sym_6091.mvpolyFinsetOptionDef_7 → mvpolyComplexFinsetDef_13 → auxDef_9641

end aux_sym_3620.Q
