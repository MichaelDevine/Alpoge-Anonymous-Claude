module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation45

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Module MvPolynomial

def intermediateFieldNumberFieldDerivationDef_6 (p : ∀ {r : ℕ}, (Fin (r + 1) → Finset (Fin (r + 1))) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ →
  ∀ (ω : AuxNs3590 ρ) (G : ω.AuxNs4382), ω.aux_decl_392 → ω.aux_sym_223 → p ω.Λ →
  ∀ (E K : Type) [Field E] [Field K] [Algebra k E] [IsAlgClosure k E] [Algebra E K] [Algebra k K]
    [IsScalarTower k E K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.auxDef_5983 o ξ →
    IntermediateField.adjoin E (Set.range ξ) = ⊤ → ∀ Γ : AddSubgroup (G.AuxStruct13 E), Γ.FG →
    (∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q ≠ 0 → ∃ γ ∈ Γ, ∃ x, γ.AuxNs346 x ∧ eval x q ≠ 0 ∧
      ∀ q' : MvPolynomial (Fin (r + 1)) E, aeval ξ q' = 0 → eval x q' = 0) →
    derivationSubmoduleAlgHomDef (fun (D : Derivation E K K) a => ω.aux_sym_42 a o ξ D) fun _ => True

def intermediateFieldMvpolyDef : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ →
  ∀ (ω : AuxNs3590 ρ) (G : ω.AuxNs4382) (E : Type) [Field E] [Algebra k E] [Algebra.IsAlgebraic k E]
    (Γ : AddSubgroup (G.AuxStruct13 E)), Γ.FG → ∃ F : IntermediateField k E, FiniteDimensional k F ∧
      ∀ γ ∈ Γ, ∀ x b, γ.AuxNs346 x → x b = 1 → ∀ l, x l ∈ F

def AuxNs2642 : Prop := ∀ p : ∀ {r : ℕ}, (Fin (r + 1) → Finset (Fin (r + 1))) → Prop,
  intermediateFieldNumberFieldDerivationDef_6 p → AuxNs6160 → numberFieldMvpolyFinsetDef_3 p

end AuxNs3019.AuxNs3294
