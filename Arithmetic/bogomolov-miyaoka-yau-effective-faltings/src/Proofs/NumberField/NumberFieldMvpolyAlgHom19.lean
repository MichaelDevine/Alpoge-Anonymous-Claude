module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation44

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField MvPolynomial

def AuxNs3590.AuxNs4382.auxDef_120 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : AuxNs3590 ρ} (G : ω.AuxNs4382) : Prop :=
  ∃ T : Finset k, ∀ (L : Type) [Field L] [Algebra k L] (O : ValuationSubring L), (∀ t ∈ T, algebraMap k L t ∈ O) →
    ∀ (n : ℕ) (P : G.AuxStruct13 L) x y, n ≠ 0 → P.AuxNs346 x → (n • P).AuxNs346 y →
      (∃ o, ω.Λ o = ∅ ∧ y o ≠ 0 ∧ ∀ l, y l / y o ∈ O) → ∃ o, ω.Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, x l / x o ∈ O

def numberFieldFinsetDef_13 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι ι' : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    AuxNs70 ρ → ∀ (ω : AuxNs3590 ρ) (G : ω.AuxNs4382), ω.aux_decl_392 → ω.aux_sym_223 → G.auxDef_120 →
    ∀ (E : Type) [Field E] [Algebra k E] [IsAlgClosure k E] (σ : ι' → MvPolynomial (Fin (r + 1)) E), AuxNs70 σ →
    ∀ Γ Γ₀ : AddSubgroup (G.AuxStruct13 E), Γ₀.FG → (∀ γ ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ n • γ ∈ Γ₀) →
      ∃ s : Finset (G.AuxStruct13 E × AddSubgroup (G.AuxStruct13 E)), ∀ P, (P ∈ Γ ∧ P.aux_sym_7508 σ) ↔ ∃ c ∈ s, P - c.1 ∈ c.2

end AuxNs3019.AuxNs3294
