module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly62

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037

def numberFieldMvpolyAlgHomDef_14 (A : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ → ∀ (ω : AuxNs3590 ρ) (G : ω.AuxNs4382), ω.aux_decl_392 →
    ω.aux_sym_223 → AuxNs4373 g θ ρ ω → G.mvpolyOptionAevalDef_20 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.intermediateFieldMvpolyAevalDef o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, AuxNs70 σ → (∀ i, AuxNs302 g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (N : ℕ),
      ∃ s : Finset (G.AuxStruct13 E × AddSubgroup (G.AuxStruct13 E)), s.card ≤ A (g + N + (discr F).natAbs) ∧
        (∀ c ∈ s, ∀ b ∈ c.2, (c.1 + b).aux_sym_7508 σ) ∧ ∀ (z : Fin (r + 1) → F) (P : G.AuxStruct13 E),
          P.AuxNs346 (fun l => algebraMap F E (z l)) → P.aux_sym_7508 σ → ω.aux_sym_2182 z ≤ N → ∃ c ∈ s, P - c.1 ∈ c.2

def numberFieldMvpolyAlgHomDef_16 (A : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ → ∀ (ω : AuxNs3590 ρ) (G : ω.AuxNs4382), ω.aux_decl_392 →
    ω.aux_sym_223 → (∀ b, ω.Λ b = ∅) → AuxNs4373 g θ ρ ω → G.mvpolyOptionAevalDef_20 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.intermediateFieldMvpolyAevalDef o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, AuxNs70 σ → (∀ i, AuxNs302 g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E],
      ∃ s : Finset (G.AuxStruct13 E × AddSubgroup (G.AuxStruct13 E)), s.card ≤ A (g + (discr F).natAbs) ∧
        (∀ c ∈ s, ∀ b ∈ c.2, (c.1 + b).aux_sym_7508 σ) ∧ ∀ (P : G.AuxStruct13 E) (n : ℕ) (z : Fin (r + 1) → F), P.aux_sym_7508 σ → n ≠ 0 →
          (n • P).AuxNs346 (fun l => algebraMap F E (z l)) → ∃ c ∈ s, P - c.1 ∈ c.2

def auxDef_6648 : Prop := ∀ G G', AuxNs156 1 G G' → CosetListWithInternal G (auxDef_4561 G) → numberFieldMvpolyAlgHomDef_14 G'

def auxDef_7590 : Prop := ∀ G G', AuxNs156 1 G G' → intermediateFieldNumberFieldMvpolyDef_15 G → numberFieldMvpolyAlgHomDef_16 G'

end AuxNs3019.AuxNs3294
