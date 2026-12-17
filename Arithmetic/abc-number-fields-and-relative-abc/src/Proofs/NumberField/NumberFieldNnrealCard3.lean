import Proofs.NumberField.NumberFieldNnrealDefs
import Proofs.WittVector.WittNumberFieldMatrix5

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 NumberField
open aux_sym_5167.E (AuxNs1460 aux_sym_25 aux_sym_6058 aux_sym_5687 aux_sym_5477)

variable {A : AuxStruct6} {n : ℕ}
structure Over (S₀ : AuxNs1460 A.d₀ n) (S : AuxNs218 A n) : Prop where
  mem : ∀ P ∈ S.W, P.1 ∈ S₀.W
  card : S₀.W.card - 3 * numberFieldFinrankLogDef_102 A.F ≤ S.card
  eq : S.c₀ = 2000 ∧ S.pmin = S₀.pmin ∧ S.aux_sym_8911 = S₀.aux_sym_8911 ∧ S.lam = S₀.lam ∧ S.κ = S₀.κ' ∧ S.aux_sym_4644 = S₀.aux_sym_4644 ∧
      S.aux_sym_9049 = S₀.aux_sym_9049 ∧ S.η = S₀.η
  zeta : S.ζ = S₀.ζ'

def auxDef_13802 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (S₀ : AuxNs1460 A.d₀ n)
    (ξ : ∀ P : Nat.Primes, matrixZmodNnrealDef_2 (p := P) (A.A₀.res P) n),
  AuxNs263 A 2000 → 0 ≤ S₀.κ' → (∀ P ∈ S₀.W, AuxNs4129 (S₀.ζ' P) (ξ P) S₀.κ' S₀.lam) → ∃ S : AuxNs218 A n,
      Over S₀ S

end aux_sym_5167.aux_sym_10058.AuxNs4887
