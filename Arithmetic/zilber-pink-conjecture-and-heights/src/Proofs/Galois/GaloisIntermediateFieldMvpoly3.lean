import Proofs.MvPolynomial.MvpolyComplexLogDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7188.H
open MvPolynomial W V K
open MvpolyPolyNs67 (aux_sym_924)

def AuxNs5672 (e c : ℕ) : Prop := ∀ (r Q Q₁ w ν : ℕ) (B : ℝ) (t x : Fin e → ℂ) δ (b : Fin r → ℂ) (F : Subfield ℂ) (E : IntermediateField F ℂ)
  (q : Fin e → MvPolynomial (Fin e) aux_sym_924) (g : ℂ), Dual t δ → F = aux_decl_203 t ⊔ .closure (.range b) → (∀ i, aux_sym_9152 Q t (b i)) → FiniteDimensional F E →
  IsGalois F E → Module.finrank F E ∣ ν → (∀ j, x j ∈ E ∧ aux_sym_9152 Q₁ t (x j) ∧ aux_sym_3994 x (q j) ≠ 0 ∧ (q j).totalDegree ≤ Q ∧
    ∀ i, j < i → (q j).degreeOf i = 0) → aux_sym_5128 q x B w g →
    (∀ O, aux_sym_10278.AuxNs789 t O → ((ν * Q.factorial ^ (r + 1)) ^ (e * w) : ℕ) * (g * (Matrix.of fun i j => δ i (x j)).det ^ w) ∈ O) ∧
      AuxNs6603 t 2 (Real.exp B * (Q + Q₁ + 2) ^ (c * w)) (g * (Matrix.of fun i j => δ i (x j)).det ^ w)

end aux_sym_6671.aux_sym_7188.H
