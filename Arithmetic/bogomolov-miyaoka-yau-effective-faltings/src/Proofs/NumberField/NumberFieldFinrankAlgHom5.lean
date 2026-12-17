module
public import Proofs.NumberField.NumberFieldAlgHom4

@[expose] public section

namespace aux_sym_4157

open NumberField Height Module

def numberFieldFinrankAlgHomDef_18 : Prop :=
  ∀ (P : Pair) (m : ℕ) (f : Fin (P.n + 1) → P.K), 0 < P.n → (∀ i, P.prodDef_20 m 0 (f i)) →
    AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) →
    ∃ (U : P.AuxNs5284 f) (c : ℝ), ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
      finrank ℚ F = d → ∀ φ : U.A →ₐ[ℚ] F,
        logHeight (fun i => φ ⟨P.x i, U.aux_sym_6316 i⟩) / d ≤
          c * P.logSumDef_13 (fun i => φ ⟨P.x i, U.aux_sym_6316 i⟩) + C * (1 + Real.log |(discr F : ℝ)|)

end aux_sym_4157
