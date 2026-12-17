import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyDefs8
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex aux_sym_9078
open aux_sym_9078.aux_sym_6091 (AuxStruct24)

def complexSumDef_35 : Prop := ∃ e : ℕ, ∀ g r M (c₀ : aux_sym_6119 g M), 64 ∣ M → 0 < M → ∀ T ∈ aux_sym_10858 g r, ∀ (O : ValuationSubring ℂ)
  (B : O.ValueGroup), aux_sym_2832.co M T (none, c₀) ≠ 0 → O.valuation 2 = 1 → 1 ≤ B → (∀ c, F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) T c ∈ O) →
  (∃ U, finsetDef_90 U ∧ ∀ c ∈ U, 1 ≤ B * O.valuation (F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) T c)) → ∀ (L n : ℕ) (a : AuxStruct24 (g + r)), 0 < L →
  ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * n → O.valuation (aux_sym_2578 L c₀ T a) ≤ B ^ (e * (n ^ 2 + 1))
end aux_sym_2832.aux_sym_7288
