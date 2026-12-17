import Proofs.Matrix.MatrixFinsetCard14
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixPrime2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix AuxStruct54
def auxDef_10141 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 13)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {D _ p _} e _ => ∀ Λ (Q : aux_sym_3628 e) (Δ : AuxNs444 Λ Q) Z (ρ : ℝ), AuxNs1402 e.H e.μ Λ Z → (∀ i, e.v.ν (Z i) ≤ ρ) →
  (p : ℝ)⁻¹ ≤ ρ → ρ ^ (p - 1) < (p : ℝ)⁻¹ → ∃ U ev g, U.a ∈ aux_sym_8795 D p 3 ∧ aux_sym_7106 Q U ∧ Δ.aux_sym_7508 ρ U ev g ∧
    AuxNs6441 e.H e.μ (g⁻¹ * (e.C Δ.h * ex e.H Z))
def auxDef_8612 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 1)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {D C p _} e _ => ∀ (f : ℕ) y y' u, C.AuxNs1714 (e.v.σ ^ f) y y' u → ∃ u' ∈ aux_sym_8795 D p 3, AuxNs6770 u u'
def finsetCardDef_24 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 13)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {D _ p _} e _ => ∀ n₀ M N : ℕ, ∃ B, ∀ γ θ (ι : Type) (s : Finset ι) (P : ι → aux_sym_3628 e)
  (a : ι → aux_sym_5046 D.n (aux_sym_1633 p)), aux_sym_7836.AuxNs34 p M → B < s.card → θ ∈ aux_sym_2902 D p → (∀ i ∈ s, aux_sym_1963 (P i) γ ∧ aux_sym_22 (P i) ((P i).aux_decl_212 θ) ∧ a i ∈ aux_sym_2902 D p ∧
    (∀ k, AuxNs3969 n₀ ((a i)⁻¹ * γ ^ k * a i)) ∧ AuxNs3969 N ((a i)⁻¹ * θ * a i)) → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ κ ∈ aux_sym_8795 D p M,
      let η := a i * κ * (a j)⁻¹
      η ∈ e.aux_sym_6952 ∧ η * γ = γ * η ∧ η * θ = θ * η ∧ aux_sym_22 ((P i).aux_decl_212 η) (P j)
end aux_sym_6671.aux_sym_4504
