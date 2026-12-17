import Proofs.Matrix.MatrixFinrankSubmoduleDefs4

set_option autoImplicit false
namespace aux_sym_6671.aux_sym_4958
open aux_sym_6671.aux_sym_3199
def auxDef_7272 : Prop := ∀ (r q : ℕ) (a : ℂ) (O : ValuationSubring ℂ), IsAlgebraic ℚ a → a ≠ 0 → AuxNs4222 r a → q.Prime → ¬ q ∣ r →
  O.valuation (q : ℂ) < 1 → ∃ t : ℤ, O.valuation a = O.valuation (q : ℂ) ^ t
def auxDef_11765 : Prop := ∀ (S : aux_sym_10109) (D : AuxStruct54) (g : ℕ) U ρ σ y u (τ : aux_sym_9078.aux_sym_3628 g) v, Real D U ρ y τ → (S.C D).AuxNs1714 σ y y u →
  aux_sym_9078.AuxNs1714 σ τ τ v → aux_sym_9078.AuxNs1940 3 (v 3) 1 → AuxNs449 U ρ u v
end aux_sym_6671.aux_sym_4958
