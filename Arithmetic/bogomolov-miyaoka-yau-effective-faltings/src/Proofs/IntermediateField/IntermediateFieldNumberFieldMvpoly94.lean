module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs8
public import Proofs.NumberField.NumberFieldPlaceMvpoly45
public import Proofs.NumberField.NumberFieldPlaceMvpoly28
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs4

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial

def aux_sym_9076 {k : Type} [CommRing k] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) : MvPolynomial (Fin (r + 1)) k :=
  aeval (fun o : Option (Fin (r + 1)) => o.elim (C θ) X) q

def AuxNs4373 (g : ℕ) {k : Type} [Field k] [NumberField k] (θ : k) {r : ℕ} {ι : Type} [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k) (ω : AuxNs2798 ρ) : Prop :=
  IntermediateField.adjoin ℚ {θ} = ⊤ ∧
  (∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ aux_sym_5167.V.aux_sym_7037.aux_sym_388 g μ ∧ aeval (fun _ => θ) μ = 0) ∧
  Fintype.card ι ≤ g ∧ r + 1 ≤ g ∧ ω.M ≤ g ∧ ω.g ≤ g ∧
  (∀ i, ∃ q, aux_sym_5167.V.aux_sym_7037.aux_sym_388 g q ∧ aux_sym_9076 θ q = ρ i) ∧
  ∀ a b l, ∃ q, aux_sym_5167.V.aux_sym_7037.aux_sym_388 g q ∧ aux_sym_9076 θ q = ω.c a b l

def numberFieldMvpolyFinrankDef_35 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k) (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) →
    ∀ ω : AuxNs2798 ρ, AuxNs4373 g θ ρ ω →
    ∀ (q : MvPolynomial (Option (Fin (r + 1))) ℤ) (e : ℕ), aux_sym_5167.V.aux_sym_7037.aux_sym_388 g q → 0 < e →
    e ≤ g → (aux_sym_9076 θ q).IsHomogeneous e →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F),
      (∀ i, aeval z (ρ i) = 0) → aeval z (aux_sym_9076 θ q) ≠ 0 →
      logHeight z ≤ A g * sumDef_48 z (aeval z (aux_sym_9076 θ q)) e +
        B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def numberFieldMvpolyFinrankDef_12 (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k) (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) →
    ∀ ω : AuxNs2798 ρ, ω.aux_sym_223 → AuxNs4373 g θ ρ ω →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F), z ≠ 0 →
      (∀ i, aeval z (ρ i) = 0) → ¬ ω.AuxNs5216 (fun l => algebraMap F (AlgebraicClosure F) (z l)) →
      logHeight z ≤ B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def auxDef_9913 : Prop :=
  ∀ G G' : ℕ → ℕ, aux_sym_5167.V.aux_sym_7037.AuxNs156 4 G G' → aux_sym_5167.V.aux_sym_7037.AuxNs5983 G aux_sym_5167.V.aux_sym_7037.AuxNs32.AuxNs263 →
    aux_sym_5167.V.aux_sym_7037.Field.AuxNs5184 → aux_sym_5167.V.aux_sym_7037.Field.AuxNs6622 → aux_sym_5167.V.aux_sym_7037.Field.auxDef_1953 →
    aux_sym_5167.V.aux_sym_7037.AuxNs5983 G aux_sym_5167.V.aux_sym_7037.Field.aevalDef_24 →
    aux_sym_5167.V.aux_sym_7037.AuxNs5983 G aux_sym_5167.V.aux_sym_7037.Field.finsetDef_420 →
    aux_sym_5167.V.aux_sym_7037.numberFieldSumDef_15 G (aux_sym_5167.V.aux_sym_7037.auxDef_4561 G) →
    numberFieldMvpolyFinrankDef_35 G' (aux_sym_5167.V.aux_sym_7037.auxDef_4561 G')

def auxDef_3312 : Prop :=
  ∀ G G' : ℕ → ℕ, aux_sym_5167.V.aux_sym_7037.AuxNs156 4 G G' → aux_sym_5167.V.aux_sym_7037.AuxNs5983 G aux_sym_5167.V.aux_sym_7037.AuxNs32.AuxNs263 →
    aux_sym_5167.V.aux_sym_7037.Field.AuxNs6622 → aux_sym_5167.V.aux_sym_7037.numberFieldSumDef_15 G (aux_sym_5167.V.aux_sym_7037.auxDef_4561 G) →
    numberFieldMvpolyFinrankDef_12 (aux_sym_5167.V.aux_sym_7037.auxDef_4561 G')

end AuxNs3019.AuxNs4389
