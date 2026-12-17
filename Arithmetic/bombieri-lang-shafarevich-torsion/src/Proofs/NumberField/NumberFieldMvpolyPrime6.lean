import Proofs.WittVector.WittNumberFieldMvpoly

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_10514
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

def mvpolyPrimeFinsetDef (B : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], B d n M < p →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (Ξ : ι → MvPolynomial (Fin d) (AuxNs265 p)) (e₀ : ℕ)
      (T : Finset ι) (N θ θ' : ℝ) (Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ submoduleDef_45 p dep (aux_sym_1256.aux_sym_7932 p) 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
        Q ∈ submoduleComapDef dep (aux_sym_1256.aux_sym_7932 p)
          (aux_sym_3628.aux_decl_111 (fun l => n - dep l) fun l => eval (fun i => ((ω i : ℤ) : AuxNs265 p)) (Ξ l)) (aux_sym_5845 T) (θ' + θ)) →
      ∀ z : Fin d → AuxNs265 p,
        Q ∈ submoduleComapDef dep (aux_sym_1256.aux_sym_7932 p) (aux_sym_3628.aux_decl_111 (fun l => n - dep l) fun l => eval z (Ξ l)) (aux_sym_5845 T) θ'

abbrev AuxNs4345 : Prop := mvpolyPrimeFinsetDef aux_sym_5025

end aux_sym_5167.aux_sym_10058.AuxStruct12
