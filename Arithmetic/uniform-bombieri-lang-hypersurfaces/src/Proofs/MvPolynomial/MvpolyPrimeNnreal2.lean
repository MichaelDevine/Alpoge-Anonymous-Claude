import Proofs.MvPolynomial.MvpolySubmodulePrime6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

def aux_sym_2246 : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], aux_sym_5025 d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : AuxStruct4 K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ submoduleDef_45 p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ aux_sym_5025 d n M) →
        Q ∈ submoduleComapDef dep K (wittDef_21 p K fun l => eval ω (Ξ l)) (aux_sym_5845 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ submoduleComapDef dep K (wittDef_21 p K fun l => eval z (Ξ l)) (aux_sym_5845 T) θ'

def auxDef_1825 : Prop := (∀ l l' M M', l ≤ l' → M ≤ M' → auxDef_10321 l M ≤ auxDef_10321 l' M') ∧
  ∀ l M, auxDef_10321 l M ≤ (8 * M + 8) ^ (3 ^ l)

end aux_sym_5167.aux_sym_10514
