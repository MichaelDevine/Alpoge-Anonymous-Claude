module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation22

@[expose] public section

namespace aux_sym_4157

open NumberField

def numberFieldAlgHomDef_2 : Prop :=
  ∀ (P : Pair) (m : ℕ) (f : Fin (P.n + 1) → P.K), 0 < P.n → (∀ i, P.prodDef_20 m 0 (f i)) →
    AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) →
    ∃ U : P.AuxNs5284 f, ∀ (F : Type) [Field F] [NumberField F] (B : ℝ),
      {φ : U.A →ₐ[ℚ] F | P.logSumDef_13 (fun i => φ ⟨P.x i, U.aux_sym_6316 i⟩) ≤ B}.Finite

end aux_sym_4157
