import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15

namespace AuxNs288.AuxNs3937

open NumberField NumberField.InfinitePlace Complex

noncomputable section

open scoped Classical in
def numberFieldComplexDerivDef_2 {K : Type} [Field K] [NumberField K] (c : aux_sym_851 K) (M : Type) [Field M]
    [NumberField M] : Prop :=
  ∃ f E g : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ E ∧ Differentiable ℂ g ∧
    (∀ s : ℂ, 1 < s.re → f s = (if c.aux_sym_72 then s - 1 else 1) * c.complexCoeffDef s) ∧
    (∀ s : ℂ, 0 < s.re → E s ≠ 0) ∧
    ∀ s : ℂ, 1 < s.re → f s * g s = E s * ((s - 1) * dedekindZeta M s)

end

end AuxNs288.AuxNs3937
