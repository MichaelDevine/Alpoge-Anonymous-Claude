import Proofs.NumberField.NumberFieldPlaceLaurent2

open NumberField Module
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962

def AuxNs5070 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ), 0 < g →
  ∃ (A : Subalgebra F F⸨X⸩) (χ : Fin 2 → A →ₐ[F] F) (I : Ideal A), IsPointedCurve2 g A ∧ aux_sym_383 A F = A ∧
    Function.Injective χ ∧ (I ≠ ⊥ ∧ I.IsRadical ∧ finrank F (A ⧸ I) = 2) ∧ ∀ m : ℕ, 0 < m → ∃ η θ : F⸨X⸩,
      (IsPluriform2 m A η ∧ IsPolarForm2 m χ η ∧ η.coeff 0 ≠ 0 ∧ ∀ σ, HasUnitMass2 m A η σ) ∧
      (IsPluriform2 m A θ ∧ IsPolarForm2 m χ θ ∧ θ.coeff 0 ≠ 0 ∧ ∀ v, auxDef_13581 m A θ v) ∧
      {v : FinitePlace F | v (θ.coeff 0) ≠ 1}.Finite

end aux_sym_5167.aux_sym_7962
