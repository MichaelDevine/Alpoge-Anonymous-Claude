module

public import Proofs.NumberField.NumberFieldPlaceIdeal15

@[expose] public section

namespace aux_sym_10207

open NumberField

namespace aux_sym_851

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
def auxDef_2049 (c : aux_sym_851 K) : Prop :=
  ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    (∀ s : ℂ, 1 < s.re → f s = (if c.aux_sym_72 then s - 1 else 1) * c.complexCoeffDef s) ∧
    ∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2

def IsNthRootOnCoprimeIdeals (c : aux_sym_851 K) (n : ℕ) : Prop :=
  ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I ^ n = 1

end aux_sym_851

def numberFieldDef_175 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (c : aux_sym_851 K), c.auxDef_2049

namespace AuxNs3766.AuxNs465

def IsFiniteEulerFactorProduct (E : ℂ → ℂ) : Prop :=
  ∃ (n : ℕ) (a : Fin n → ℂ) (b : Fin n → ℕ) (e : Fin n → ℤ), (∀ i, ‖a i‖ ≤ 1 ∧ 2 ≤ b i) ∧
    ∀ s : ℂ, E s = ∏ i, (1 - a i * (b i : ℂ) ^ (-s)) ^ e i

end AuxNs3766.AuxNs465

end aux_sym_10207
