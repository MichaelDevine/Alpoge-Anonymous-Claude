import Proofs.Scheme.SchemeIntermediateFieldMvpoly5

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs6332
open MvPolynomial Metric

def mvpolyComplexDef_11 : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop) (P Q : MvPolynomial σ ℂ), aux_sym_6058 R → aux_sym_7604 R S →
  ¬ {z | ∃ b, S b ∧ eval b Q ≠ 0 ∧ z * eval b Q = eval b P}.Countable →
  ∃ c : ℂ → σ → ℂ, DifferentiableOn ℂ c (ball 0 1) ∧ (∀ t ∈ ball (0 : ℂ) 1, S (c t)) ∧ eval (c 0) Q ≠ 0 ∧
    deriv (fun t => eval (c t) P / eval (c t) Q) 0 ≠ 0
def auxDef_14226 : Prop := mvpolyComplexEvalDef_25 → auxDef_10271

end aux_sym_4729.AuxNs6332
