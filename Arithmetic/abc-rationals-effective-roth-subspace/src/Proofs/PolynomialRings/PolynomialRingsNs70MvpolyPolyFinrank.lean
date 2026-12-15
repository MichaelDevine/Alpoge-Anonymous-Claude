import Proofs.WittSubspace.WittSubspaceNs86CardLePred108
import Proofs.WittSubspace.EffectiveFormTangent2Part2

noncomputable section

namespace ExplicitBounds.WittSubspaceNs86.PolynomialRingsNs70

open _root_.AbcStatement NumberField MvPolynomial Module

def IsMvpolyPolyFinrankLePred2 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : WittSubspaceNs1090 σ), Fintype.card (σ ⊕ ν) ≤ g →
    (∀ i, Arithmetic2.V.EffectiveForm.Bounded2 g (ρ i)) → S.AbelianHeightsNs38 g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), Arithmetic2.V.EffectiveForm.Tangent2 ρ x v →
        S.IsWittSubspacePropPred c (x ∘ .inl) →
        IsWittSubspacePropPred12 g x v → G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
        (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
          Arithmetic2.V.EffectiveForm.Exceptional (G g) (x ∘ .inl) ∨
            ∃ (S' : WittSubspaceNs1090 σ) (c' : S'.γ → F), S'.AbelianHeightsNs38 (G g) ∧
            S'.IsWittSubspacePropPred c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card

def IsPolynomialRingsEqPred732 : Prop :=
  ∀ G G', Arithmetic2.V.EffectiveForm.CoreArithmeticNs78 1 G G' → Arithmetic2.V.EffectiveForm.IsCardExistsPred100 G → IsSubmodulePrimeExistsPred4 G → IsMvpolyPolyFinrankLePred2 G'

def IsWittSubspaceEqPred384 : Prop :=
  ∀ G G', Arithmetic2.V.EffectiveForm.CoreArithmeticNs78 1 G G' → IsMvpolyPolyFinrankLePred2 G → IsMvpolyPolyDiscrLePred G'

theorem polynomial_rings_eq_lem_5774 (witt_subspace_eq_of_mvpoly_poly_lem_350 : Arithmetic2.V.EffectiveForm.IsPolynomialRingsLePred138) (level : IsPolynomialRingsEqPred732)
    (final : IsWittSubspaceEqPred384) :
    IsWittSubspaceEqPred890 :=
  fun G _ h next step => final _ _ ((witt_subspace_eq_of_mvpoly_poly_lem_350 G h.1).2.2.2.2.2.2.2.2.2.2 1 _ h).2
    (level G _ ⟨h.1, fun _ => le_rfl⟩ next step)

end ExplicitBounds.WittSubspaceNs86.PolynomialRingsNs70
