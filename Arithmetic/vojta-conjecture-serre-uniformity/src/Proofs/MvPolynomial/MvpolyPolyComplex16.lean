module
public import Proofs.General.AuxLemmas688

@[expose] public section

open Polynomial

namespace aux_sym_5167.aux_sym_10678.AuxNs3439

def auxDef_2181 : Prop := ∀ (b ρ s n : ℕ), n ≤ b → ρ ≤ b → s ≤ b →
  100 * n * ((ρ + 1) * auxDef_4242 b ^ s) * (2000 * auxDef_4242 b * s ^ 3) ^ s < 2 ^ (8 * (b + 2) ^ 2)

def mvpolyCoeffSumDef_15 : Prop := ∀ (σ : Type) (P Q : MvPolynomial σ ℤ),
  ∑ a ∈ (P * Q).support, ((P * Q).coeff a).natAbs ≤
    (∑ a ∈ P.support, (P.coeff a).natAbs) * ∑ a ∈ Q.support, (Q.coeff a).natAbs

def polyComplexNormDef : Prop := ∀ (f : ℂ[X]), f.Monic → ∀ z : ℂ, f.eval z = 0 →
  ‖z‖ ≤ 1 + ∑ i ∈ Finset.range f.natDegree, ‖f.coeff i‖

end aux_sym_5167.aux_sym_10678.AuxNs3439
