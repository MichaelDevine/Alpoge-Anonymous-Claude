import Proofs.MvPolynomial.MvpolyAlgHomPrime8
import Proofs.MvPolynomial.MvpolySubmodulePrime21
import Proofs.MvPolynomial.MvpolyNnreal3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def submodulePrimeIInfDef_2 (p : ℕ) [Fact p.Prime] (n k : ℕ) (r : aux_sym_3628 p κ (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n))
    (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n) (j : ℕ) :
        Submodule (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n) :=
  submoduleDef_45 p _ _ 1 k ⊓ submoduleDef_45 p _ _ τ (γ j) ⊓
    ⨅ f, (Submodule.span _ {U j f} ⊔ aux_sym_8787 p _ n k r ⊔ null p _ n k r τ γ U j) * submoduleDef_45 p _ _ 1 k
end

end aux_sym_5167.aux_sym_10514
