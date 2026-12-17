import Proofs.Galois.GaloisMvpolyPoly2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278
open MvPolynomial
open W hiding AuxNs789 derivationSubfieldComplexDef complexDef_494 complexExpDef_21
open aux_sym_9078.F (aux_sym_4014)

section
variable {e : ℕ} (t : Fin e → ℂ)
def AuxNs789 (O : ValuationSubring ℂ) : Prop := ∀ p : MvPolynomial (Fin e) ℂ, (∀ μ, p.coeff μ ∈ aux_sym_4014) → ∀ ρ : ℂ,
  (ρ * eval t p ∈ O ↔ ∀ μ, ρ * p.coeff μ ∈ O)
def derivationSubfieldComplexDef (δ : Fin e → Derivation ℚ ℂ ℂ) (ν : ℕ) (E : Subfield ℂ) : Prop :=
  ∀ O, AuxNs789 t O → ∀ f ∈ E, ∀ j, ν * (δ j f / f) ∈ O
end
def complexExpDef_21 : Prop := ∀ e, ∃ c : ℝ, ∀ (t : Fin e → ℂ) (k : ℕ) (B : ℝ) (a : ℂ), AlgebraicIndependent ℚ t →
  Int (Set.univ : Set Unit) aux_sym_4014 k (fun _ => a) (fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)) → (∀ O, AuxNs789 t O → a ∈ O) →
  AuxNs6603 t 2 (Real.exp B) a → AuxNs188 (Set.univ : Set Unit) (B + c * k) k (fun _ => a) fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)
def complexDef_494 : Prop := ∀ e (t : Fin e → ℂ) δ, Dual t δ → derivationSubfieldComplexDef t δ 1 (aux_decl_203 t) ∧ ∀ (E : IntermediateField (aux_decl_203 t) ℂ) (ν μ : ℕ)
  (E' : IntermediateField E ℂ), FiniteDimensional (aux_decl_203 t) E → FiniteDimensional E E' → derivationSubfieldComplexDef t δ ν E.toSubfield →
    (IsGalois E E' ∧ Module.finrank E E' ∣ μ ∨ (Module.finrank E E').factorial ∣ μ) → derivationSubfieldComplexDef t δ (ν * μ) E'.toSubfield

end aux_sym_6671.aux_sym_10278
