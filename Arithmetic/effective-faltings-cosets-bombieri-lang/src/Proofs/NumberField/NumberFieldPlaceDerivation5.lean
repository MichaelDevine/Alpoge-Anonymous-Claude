module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly76

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial AuxNs4389

def AuxNs3590.auxDef_983 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : AuxNs3590 ρ) {K : Type} [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) : Prop :=
  ∀ D : Derivation k K K, (∀ a, ω.aux_sym_42 a o ξ D ∈ (algebraMap k K).range) →
    ∀ b l, D (ξ l / ξ b) ∈ Algebra.adjoin k (Set.range fun j => ξ j / ξ b)

def numberFieldMvpolyFinrankDef_7 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ → ∀ (ω : AuxNs3590 ρ) (G : ω.AuxNs4382), ω.aux_decl_392 →
    ω.aux_sym_223 → AuxNs4373 g θ ρ ω →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.intermediateFieldMvpolyAevalDef o ξ →
    ω.auxDef_983 o ξ → ∀ (s : MvPolynomial (Fin (r + 1)) k) (e : ℕ), s.IsHomogeneous e → AuxNs302 g θ s →
    ω.AuxNs143 ξ s → ω.derivationMvpolyAlgHomDef_4 o ξ (fun _ : Unit => s) →
    ∃ (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ), AuxNs302 (A g) θ q ∧ q.IsHomogeneous m ∧ aeval ξ q ≠ 0 ∧
      ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
        [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.AuxStruct13 E),
        P.AuxNs346 (fun l => algebraMap F E (z l)) →
        (∃ H : AddSubgroup (G.AuxStruct13 E), Infinite H ∧ ∀ b ∈ H, (P + b).aux_sym_7508 fun _ : Unit => q) ∨
          (e - 1 / (g + 1) : ℝ) * logHeight z ≤ sumDef_48 z (aeval z s) e + A g * ω.aux_sym_2182 z +
            B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def numberFieldMvpolyFinrankDef_31 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ → ∀ (ω : AuxNs3590 ρ) (G : ω.AuxNs4382), ω.aux_decl_392 →
    ω.aux_sym_223 → AuxNs4373 g θ ρ ω →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.intermediateFieldMvpolyAevalDef o ξ →
    ω.auxDef_983 o ξ → ∀ (ι' : Type) [Fintype ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k) (e : ℕ),
    (∀ i, (σ i).IsHomogeneous e) → Fintype.card ι' ≤ g → (∀ i, AuxNs302 g θ (σ i)) → ω.intermediateFieldMvpolyAevalDef_6 K σ → ω.derivationMvpolyAlgHomDef_4 o ξ σ →
    ∃ (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ), AuxNs302 (A g) θ q ∧ q.IsHomogeneous m ∧ aeval ξ q ≠ 0 ∧
      ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
        [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.AuxStruct13 E),
        P.AuxNs346 (fun l => algebraMap F E (z l)) →
        (∃ H : AddSubgroup (G.AuxStruct13 E), Infinite H ∧ ∀ b ∈ H, (P + b).aux_sym_7508 fun _ : Unit => q) ∨
          (e - 1 / (g + 1) : ℝ) * logHeight z ≤ logHeight (fun i => aeval z (σ i)) + A g * ω.aux_sym_2182 z +
            B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def sumDef_4 {F n ι' : Type} [Field F] [NumberField F] (e : ℕ) (x : n → F) (t : ι' → F) (V : Finset (FinitePlace F)) :
    ℝ :=
  ∑ v : InfinitePlace F, v.mult * Real.log ((⨆ l, v (x l)) ^ e / ⨆ i, v (t i)) +
    ∑ w ∈ V, Real.log ((⨆ l, w (x l)) ^ e / ⨆ i, w (t i))

def numberFieldFinrankLogDef_83 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ → ∀ (ω : AuxNs3590 ρ) (G : ω.AuxNs4382), ω.aux_decl_392 →
    ω.aux_sym_223 → (∀ b, ω.Λ b = ∅) → AuxNs4373 g θ ρ ω → G.mvpolyOptionAevalDef_20 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.intermediateFieldMvpolyAevalDef o ξ →
    ∀ (ι' : Type) [Fintype ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k) (e : ℕ), (∀ i, (σ i).IsHomogeneous e) →
    Fintype.card ι' ≤ g → (∀ i, AuxNs302 g θ (σ i)) →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F), z ≠ 0 → (∀ i, aeval z (ρ i) = 0) →
      (∃ i, aeval z (σ i) ≠ 0) → ∀ V : Finset (FinitePlace F),
      sumDef_4 e z (fun i => aeval z (σ i)) V ≤ (1 / (g + 1) : ℝ) * logHeight z +
        A g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def numberFieldMvpolyDef_10 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    AuxNs70 ρ → ∀ (ω : AuxNs3590 ρ) (_ : ω.AuxNs4382), ω.aux_decl_392 → ω.aux_sym_223 →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.intermediateFieldMvpolyAevalDef o ξ →
      (∀ b, ω.Λ b = ∅) → ω.auxDef_983 o ξ

end AuxNs3019.AuxNs3294
