module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticNs1998

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries AbcStatement UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

def mvpolyPolySuppDef_28 (k : ℕ) (f : ℍ → ℂ) : ℍ × ℂ → ℂ := fun x => x.2 ^ k * f x.1

noncomputable def wittSubspaceDef_640 (γ : SL(2, ℤ)) (F : ℍ × ℂ → ℂ) : ℍ × ℂ → ℂ :=
  fun x => F (γ • x.1, x.2 / (((γ 1 0 : ℤ) : ℂ) * (x.1 : ℂ) + ((γ 1 1 : ℤ) : ℂ)))

noncomputable def wittSubspaceDef_52 {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) : ι ⊕ Fin 2 → ℍ × ℂ → ℂ :=
  Sum.elim (fun i => mvpolyPolySuppDef_28 (k i) (g i)) ![mvpolyPolySuppDef_28 4 ModularForm.E₄, mvpolyPolySuppDef_28 6 ModularForm.E₆]

noncomputable def wittSubspaceDef_374 {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) : Subalgebra ℂ (ℍ × ℂ → ℂ) :=
  Algebra.adjoin ℂ (Set.range (wittSubspaceDef_52 k g))

noncomputable def wittSubspaceDef_266 {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (j : ι ⊕ Fin 2) : wittSubspaceDef_374 k g :=
  ⟨wittSubspaceDef_52 k g j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

def CoreArithmeticNs2146 : Prop :=
  ∀ (G : Type) [Group G] (H : Subgroup G) (B : Type) [CommRing B] [Algebra ℂ B] [MulSemiringAction G B]
    [SMulCommClass G ℂ B] (φ ψ : B →ₐ[ℂ] ℂ), H.FiniteIndex → (∀ h ∈ H, ∀ b : B, h • b = b) →
    (∀ b : B, (∀ g : G, g • b = b) → φ b = ψ b) → ∃ g : G, ∀ b, φ (g • b) = ψ b

def WittSubspaceNs742 : Prop :=
  ∀ (w : ℕ) (f : ModularForm 𝒮ℒ w), ∃ P : MvPolynomial (Fin 2) ℂ, P.IsWeightedHomogeneous ![4, 6] w ∧
    ∀ τ, f τ = MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ] P

def MatrixLinearNs1522 : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)), 1 ≤ N →
    (∀ i (γ : SL(2, ℤ)), (g i : ℍ → ℂ) ∣[(k i : ℤ)] γ ∈
      Submodule.span ℂ {f : ℍ → ℂ | ∃ j, k j = k i ∧ f = g j}) →
    ∀ F ∈ wittSubspaceDef_374 k (fun i => g i), ∀ γ : SL(2, ℤ),
      wittSubspaceDef_640 γ F ∈ wittSubspaceDef_374 k (fun i => g i) ∧ (γ ∈ Gamma N → wittSubspaceDef_640 γ F = F)

def WittSubspaceNs270 : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)), 1 ≤ N →
    ∀ F ∈ wittSubspaceDef_374 k (fun i => g i), (∀ γ : SL(2, ℤ), wittSubspaceDef_640 γ F = F) →
      ∃ (W : ℕ) (f : ∀ w : ℕ, ModularForm 𝒮ℒ w), ∀ x : ℍ × ℂ,
        F x = ∑ w ∈ Finset.range (W + 1), x.2 ^ w * f w x.1

def IsWittSubspaceLePred90 : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)), 1 ≤ N →
    ∀ F ∈ wittSubspaceDef_374 k (fun i => g i), (∀ γ : SL(2, ℤ), wittSubspaceDef_640 γ F = F) →
      F ∈ Algebra.adjoin ℂ {mvpolyPolySuppDef_28 4 ModularForm.E₄, mvpolyPolySuppDef_28 6 ModularForm.E₆}

def WittSubspaceNs1168 : Prop := WittSubspaceNs742 → WittSubspaceNs270 → IsWittSubspaceLePred90

def PolynomialRingsNs1840 : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)) (σ : ℂ ≃+* ℂ)
    (u : Equiv.Perm ι), 1 ≤ N → (∀ i, k (u i) = k i) →
    (∀ i m, σ ((qExpansion N (g i)).coeff m) = (qExpansion N (g (u i))).coeff m) →
    ∀ P : MvPolynomial (ι ⊕ Fin 2) ℂ, MvPolynomial.aeval (wittSubspaceDef_52 k fun i => g i) P = 0 →
      MvPolynomial.aeval (wittSubspaceDef_52 k fun i => g i)
        (MvPolynomial.rename (Sum.map u id) (P.map (σ : ℂ →+* ℂ))) = 0

def IsCoeffExistsPred26 : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)) (σ : ℂ ≃+* ℂ)
    (u : Equiv.Perm ι) (τ : ℍ) (μ : ℂ), 1 ≤ N → (∀ i, k (u i) = k i) →
    (∀ i m, σ ((qExpansion N (g i)).coeff m) = (qExpansion N (g (u i))).coeff m) →
    ∃ ψ : wittSubspaceDef_374 k (fun i => g i) →ₐ[ℂ] ℂ,
      (∀ i, ψ (wittSubspaceDef_266 k (fun i => g i) (.inl (u i))) = σ (μ ^ k i * g i τ)) ∧
      ψ (wittSubspaceDef_266 k (fun i => g i) (.inr 0)) = σ (μ ^ 4 * ModularForm.E₄ τ) ∧
      ψ (wittSubspaceDef_266 k (fun i => g i) (.inr 1)) = σ (μ ^ 6 * ModularForm.E₆ τ)

def PolynomialRingsNs536 : Prop := PolynomialRingsNs1840 → IsCoeffExistsPred26

def CoreArithmeticNs1400 : Prop := CoreArithmeticNs2146 → MatrixLinearNs1522 → IsWittSubspaceLePred90 → IsCoeffExistsPred26 → IsSubmoduleCoeffAbsExistsPred

end Arithmetic2.Variants.MatrixLinearNs12
