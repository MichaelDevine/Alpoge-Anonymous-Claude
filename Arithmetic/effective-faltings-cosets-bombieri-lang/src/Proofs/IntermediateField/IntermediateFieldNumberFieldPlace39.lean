import Proofs.NumberField.NumberFieldMvpolyAlgHom19
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly76

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial

def AuxNs3590.AuxNs4382.mvpolyDef_23 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : AuxNs3590 ρ} (G : ω.AuxNs4382) (N : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (O : ValuationSubring L), (N : L)⁻¹ ∈ O →
    ∀ (n : ℕ) (P : G.AuxStruct13 L) x y, n ≠ 0 → P.AuxNs346 x → (n • P).AuxNs346 y →
      (∃ o, ω.Λ o = ∅ ∧ y o ≠ 0 ∧ ∀ l, y l / y o ∈ O) → ∃ o, ω.Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, x l / x o ∈ O

def numberFieldMvpolyDef_5 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (ω : AuxNs3590 ρ)
    (G : ω.AuxNs4382), G.auxDef_120 → ∃ N₀, N₀ ≠ 0 ∧ ∀ N, N ≠ 0 → N₀ ∣ N → G.mvpolyDef_23 N

def intermediateFieldNumberFieldPlaceDef_3 (A : ℕ → ℕ) : Prop :=
  ∀ (g N : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ → ∀ (ω : AuxNs3590 ρ) (G : ω.AuxNs4382), ω.aux_decl_392 →
    ω.aux_sym_223 → N ≠ 0 → N.primeFactors.card ≤ g → G.mvpolyDef_23 N → AuxNs4373 g θ ρ ω → G.mvpolyOptionAevalDef_20 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.intermediateFieldMvpolyAevalDef o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, AuxNs70 σ → (∀ i, AuxNs302 g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (P : G.AuxStruct13 E) (n : ℕ) (z : Fin (r + 1) → F), P.aux_sym_7508 σ → n ≠ 0 →
      (n • P).AuxNs346 (fun l => algebraMap F E (z l)) →
      (∀ w : FinitePlace F, w N = 1 → ∃ b, ω.Λ b = ∅ ∧ ∀ l, w (z l) ≤ w (z b)) →
      ∃ (H : AddSubgroup (G.AuxStruct13 E)) (Q : G.AuxStruct13 E) (F' : IntermediateField F E) (_ : NumberField F')
        (y : Fin (r + 1) → F'), G.mvpolyFinsetDef_13 (A (g + finrank ℚ F)) H ∧ Q.AuxNs346 (fun l => (y l : E)) ∧ P - Q ∈ H ∧
        (∀ b ∈ H, (Q + b).aux_sym_7508 σ) ∧ finrank F F' ≤ A (g + finrank ℚ F) ∧
        logHeight y ≤ A (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)| + Real.log N)

end AuxNs3019.AuxNs3294
