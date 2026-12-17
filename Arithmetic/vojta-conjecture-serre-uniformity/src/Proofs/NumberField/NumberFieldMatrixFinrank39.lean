module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField19

@[expose] public section

open AuxNs3019 aux_sym_4157 Matrix Real Module

namespace AuxNs3512

def numberFieldFinrankRingHomDef_37 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) (P : aux_sym_2504) (φ : matrixZmodDef_42 p)
  (j : K), 37 ≤ p → ι j = aux_sym_10519 P.τ → AuxNs3011 ι P.τ φ → auxDef_1821 p P.τ → finrank ℚ K ≤ p →
  (∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) ↔ AuxNs5938 σ P.τ φ ∧ σ P.c₄ = P.c₄ ∧ σ P.c₆ = P.c₆) →
  finrankLogDef_3 K ≤ 10 ^ 50 * (finrank ℚ K / aux_sym_8905 φ + exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) / p ^ (1 / 80 : ℝ)) *
    (ht j + log p ^ 3 + aux_sym_5331 p j) + 10 * log p ^ 2 * (1 + aux_sym_5331 p j)

end AuxNs3512
