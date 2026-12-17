module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation44

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial

def aux_decl_970 {F τ : Type} [Field F] [NumberField F] (p : MvPolynomial τ F) : ℝ :=
  ∑ α ∈ p.support, logHeight₁ (p.coeff α)

def CosetsUniformInternal (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (r : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) F), AuxNs70 ρ → ∀ (ω : AuxNs3590 ρ) (G : ω.AuxNs4382), ω.aux_decl_392 →
    ω.aux_sym_223 → ∀ σ : ι' → MvPolynomial (Fin (r + 1)) F, AuxNs70 σ →
    Fintype.card ι + Fintype.card ι' + r + ω.M + ω.g ≤ g → (∀ i, (ρ i).totalDegree ≤ g) →
    (∀ i, (σ i).totalDegree ≤ g) →
    ∀ (E : Type) [Field E] [Algebra F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.AuxStruct13 E),
      P.AuxNs346 (fun l => algebraMap F E (z l)) → P.aux_sym_7508 σ →
      (∃ H : AddSubgroup (G.AuxStruct13 E), Infinite H ∧ ∀ b ∈ H, (P + b).aux_sym_7508 σ) ∨
        logHeight z ≤ A g * (ω.aux_sym_2182 z + ∑ i, aux_decl_970 (ρ i) + ∑ i, aux_decl_970 (σ i) +
          ∑ a, ∑ b, ∑ l, aux_decl_970 (ω.c a b l)) + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end AuxNs3019.AuxNs3294
