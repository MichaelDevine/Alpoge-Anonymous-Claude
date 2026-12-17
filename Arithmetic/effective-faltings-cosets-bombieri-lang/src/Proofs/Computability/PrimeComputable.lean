import Proofs.Computability.ComputableListSum

namespace aux_sym_5167.E.AuxNs3967
open aux_sym_4249

def auxDef_1956 : Prop := ∀ (T : aux_sym_5167.AuxNs4834) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ),
  T.AuxNs406 → 0 < J → aux_sym_5167.E.LogStruct3 T Q J q y e → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
    0 ≤ aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J ∧ aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J ≤ 1

def primeDef_60 : Prop := ∀ (q : ℕ) (J : ℝ), q.Prime → 0 ≤ J → (q : ℝ) ≤ 2 * J ^ 10 → 0 < J

def computableDef_31 : Prop := ∀ D P : ℕ → ℕ, Computable D → Computable P → Computable (aux_sym_5167.E.aux_decl_915 D P)

end aux_sym_5167.E.AuxNs3967
