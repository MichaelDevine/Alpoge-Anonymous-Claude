module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly76

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial

def intermediateFieldNumberFieldMvpolyDef_15 (A : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ → ∀ (ω : AuxNs3590 ρ) (G : ω.AuxNs4382), ω.aux_decl_392 →
    ω.aux_sym_223 → (∀ b, ω.Λ b = ∅) → AuxNs4373 g θ ρ ω → G.mvpolyOptionAevalDef_20 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.intermediateFieldMvpolyAevalDef o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, AuxNs70 σ → (∀ i, AuxNs302 g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (P : G.AuxStruct13 E) (n : ℕ) (z : Fin (r + 1) → F), P.aux_sym_7508 σ → n ≠ 0 →
      (n • P).AuxNs346 (fun l => algebraMap F E (z l)) →
      ∃ (H : AddSubgroup (G.AuxStruct13 E)) (Q : G.AuxStruct13 E) (F' : IntermediateField F E) (_ : NumberField F')
        (y : Fin (r + 1) → F'), G.mvpolyFinsetDef_13 (A (g + finrank ℚ F)) H ∧ Q.AuxNs346 (fun l => (y l : E)) ∧ P - Q ∈ H ∧
        (∀ b ∈ H, (Q + b).aux_sym_7508 σ) ∧ finrank F F' ≤ A (g + finrank ℚ F) ∧
        logHeight y ≤ A (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end AuxNs3019.AuxNs3294
