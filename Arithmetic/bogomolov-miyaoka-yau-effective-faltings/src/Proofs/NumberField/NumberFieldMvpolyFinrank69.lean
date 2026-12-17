module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation44

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial

def numberFieldMvpolyFinrankDef_121 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ → ∀ (ω : AuxNs3590 ρ) (G : ω.AuxNs4382), ω.aux_decl_392 →
    ω.aux_sym_223 → AuxNs4373 g θ ρ ω →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (σ : ι' → MvPolynomial (Fin (r + 1)) F), AuxNs70 σ →
      Fintype.card ι' ≤ g → (∀ i, (σ i).totalDegree ≤ g) → ∀ (z : Fin (r + 1) → F) (P : G.AuxStruct13 E),
      P.AuxNs346 (fun l => algebraMap F E (z l)) → P.aux_sym_7508 σ →
      (∃ H : AddSubgroup (G.AuxStruct13 E), Infinite H ∧ ∀ b ∈ H, (P + b).aux_sym_7508 σ) ∨
        logHeight z ≤ A g * (ω.aux_sym_2182 z + ∑ i, ∑ α ∈ (σ i).support, logHeight₁ ((σ i).coeff α)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def numberFieldMvpolyFinrankDef_8 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ → ∀ (ω : AuxNs3590 ρ) (G : ω.AuxNs4382), ω.aux_decl_392 →
    ω.aux_sym_223 → AuxNs4373 g θ ρ ω →
    (∀ j l, ∃ q, aux_sym_5167.V.aux_sym_7037.aux_sym_388 g q ∧
      aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = G.law j l) →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, AuxNs70 σ → (∀ i, AuxNs302 g θ (σ i)) →
    ∀ (F F' E : Type) [Field F] [NumberField F] [Algebra k F] [Field F'] [NumberField F'] [Field E] [Algebra k E]
      [Algebra F F'] [Algebra F E] [Algebra F' E] [IsScalarTower k F E] [IsScalarTower F F' E] [IsAlgClosure F E]
      (z : Fin (r + 1) → F) (y : Fin (r + 1) → F') (P Q : G.AuxStruct13 E),
      P.AuxNs346 (fun l => algebraMap F E (z l)) → Q.AuxNs346 (fun l => algebraMap F' E (y l)) → (P - Q).aux_sym_7508 σ →
      (∃ H : AddSubgroup (G.AuxStruct13 E), Infinite H ∧ ∀ b ∈ H, (P - Q + b).aux_sym_7508 σ) ∨
        logHeight z ≤ A g * (ω.aux_sym_2182 z + logHeight y / finrank F F') +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def aux_sym_8316 (g : ℕ) : ℕ := (g + 2) ^ (4 * g + 16)

end AuxNs3019.AuxNs3294
