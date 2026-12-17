import Proofs.MvPolynomial.MvpolySubmodulePrime6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

def primeFinsetDef_6 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (y y' : ι → ℤ)
    (T T' : Finset ι) (θ : ℝ), (∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) → T ⊆ T' →
  submoduleComapDef dep (aux_sym_1256.aux_sym_7932 p) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) y) (aux_sym_5845 T) θ ≤
    submoduleComapDef dep (aux_sym_1256.aux_sym_7932 p) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) y') (aux_sym_5845 T') θ

end aux_sym_5167.aux_sym_10514
