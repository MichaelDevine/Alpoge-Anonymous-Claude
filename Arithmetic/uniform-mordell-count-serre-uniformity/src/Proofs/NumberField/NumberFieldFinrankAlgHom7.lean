module
public import Proofs.NumberField.NumberFieldAlgHom4

@[expose] public section

namespace aux_sym_4157

open NumberField Module

def numberFieldFinrankAlgHomDef_19 : Prop :=
  ∀ (P : Pair) (m : ℕ) (f : Fin (P.n + 1) → P.K), 0 < P.n → (∀ i, P.prodDef_20 m 0 (f i)) →
    AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) →
    ∃ U : P.AuxNs5284 f, ∀ (d : ℕ) (Δ B : ℝ), ∃ k : ℕ, ∀ (F : Type) [Field F] [NumberField F],
      finrank ℚ F = d → |(discr F : ℝ)| ≤ Δ →
      {φ : U.A →ₐ[ℚ] F | P.logSumDef_13 (fun i => φ ⟨P.x i, U.aux_sym_6316 i⟩) ≤ B}.Finite ∧
      {φ : U.A →ₐ[ℚ] F | P.logSumDef_13 (fun i => φ ⟨P.x i, U.aux_sym_6316 i⟩) ≤ B}.ncard ≤ k

end aux_sym_4157
