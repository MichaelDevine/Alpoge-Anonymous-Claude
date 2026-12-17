module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix8

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 aux_sym_4157 UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

def aux_decl_587 (k : ℕ) (f : ℍ → ℂ) : ℍ × ℂ → ℂ := fun x => x.2 ^ k * f x.1

noncomputable def complexDef_380 (γ : SL(2, ℤ)) (F : ℍ × ℂ → ℂ) : ℍ × ℂ → ℂ :=
  fun x => F (γ • x.1, x.2 / (((γ 1 0 : ℤ) : ℂ) * (x.1 : ℂ) + ((γ 1 1 : ℤ) : ℂ)))

noncomputable def complexDef_29 {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) : ι ⊕ Fin 2 → ℍ × ℂ → ℂ :=
  Sum.elim (fun i => aux_decl_587 (k i) (g i)) ![aux_decl_587 4 ModularForm.E₄, aux_decl_587 6 ModularForm.E₆]

noncomputable def subalgebraComplexDef {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) : Subalgebra ℂ (ℍ × ℂ → ℂ) :=
  Algebra.adjoin ℂ (Set.range (complexDef_29 k g))

noncomputable def complexDef_144 {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (j : ι ⊕ Fin 2) : subalgebraComplexDef k g :=
  ⟨complexDef_29 k g j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

def AuxNs3677 : Prop :=
  ∀ (G : Type) [Group G] (H : Subgroup G) (B : Type) [CommRing B] [Algebra ℂ B] [MulSemiringAction G B]
    [SMulCommClass G ℂ B] (φ ψ : B →ₐ[ℂ] ℂ), H.FiniteIndex → (∀ h ∈ H, ∀ b : B, h • b = b) →
    (∀ b : B, (∀ g : G, g • b = b) → φ b = ψ b) → ∃ g : G, ∀ b, φ (g • b) = ψ b

def AuxNs4371 : Prop :=
  ∀ (w : ℕ) (f : ModularForm 𝒮ℒ w), ∃ P : MvPolynomial (Fin 2) ℂ, P.IsWeightedHomogeneous ![4, 6] w ∧
    ∀ τ, f τ = MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ] P

def AuxNs3776 : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)), 1 ≤ N →
    (∀ i (γ : SL(2, ℤ)), (g i : ℍ → ℂ) ∣[(k i : ℤ)] γ ∈
      Submodule.span ℂ {f : ℍ → ℂ | ∃ j, k j = k i ∧ f = g j}) →
    ∀ F ∈ subalgebraComplexDef k (fun i => g i), ∀ γ : SL(2, ℤ),
      complexDef_380 γ F ∈ subalgebraComplexDef k (fun i => g i) ∧ (γ ∈ Gamma N → complexDef_380 γ F = F)

def AuxNs1731 : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)), 1 ≤ N →
    ∀ F ∈ subalgebraComplexDef k (fun i => g i), (∀ γ : SL(2, ℤ), complexDef_380 γ F = F) →
      ∃ (W : ℕ) (f : ∀ w : ℕ, ModularForm 𝒮ℒ w), ∀ x : ℍ × ℂ,
        F x = ∑ w ∈ Finset.range (W + 1), x.2 ^ w * f w x.1

def complexDef_238 : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)), 1 ≤ N →
    ∀ F ∈ subalgebraComplexDef k (fun i => g i), (∀ γ : SL(2, ℤ), complexDef_380 γ F = F) →
      F ∈ Algebra.adjoin ℂ {aux_decl_587 4 ModularForm.E₄, aux_decl_587 6 ModularForm.E₆}

def AuxNs6706 : Prop := AuxNs4371 → AuxNs1731 → complexDef_238

def AuxNs5485 : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)) (σ : ℂ ≃+* ℂ)
    (u : Equiv.Perm ι), 1 ≤ N → (∀ i, k (u i) = k i) →
    (∀ i m, σ ((qExpansion N (g i)).coeff m) = (qExpansion N (g (u i))).coeff m) →
    ∀ P : MvPolynomial (ι ⊕ Fin 2) ℂ, MvPolynomial.aeval (complexDef_29 k fun i => g i) P = 0 →
      MvPolynomial.aeval (complexDef_29 k fun i => g i)
        (MvPolynomial.rename (Sum.map u id) (P.map (σ : ℂ →+* ℂ))) = 0

def ringHomAlgHomComplexDef_14 : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)) (σ : ℂ ≃+* ℂ)
    (u : Equiv.Perm ι) (τ : ℍ) (μ : ℂ), 1 ≤ N → (∀ i, k (u i) = k i) →
    (∀ i m, σ ((qExpansion N (g i)).coeff m) = (qExpansion N (g (u i))).coeff m) →
    ∃ ψ : subalgebraComplexDef k (fun i => g i) →ₐ[ℂ] ℂ,
      (∀ i, ψ (complexDef_144 k (fun i => g i) (.inl (u i))) = σ (μ ^ k i * g i τ)) ∧
      ψ (complexDef_144 k (fun i => g i) (.inr 0)) = σ (μ ^ 4 * ModularForm.E₄ τ) ∧
      ψ (complexDef_144 k (fun i => g i) (.inr 1)) = σ (μ ^ 6 * ModularForm.E₆ τ)

def AuxNs1698 : Prop := AuxNs5485 → ringHomAlgHomComplexDef_14

def AuxNs2457 : Prop := AuxNs3677 → AuxNs3776 → complexDef_238 → ringHomAlgHomComplexDef_14 → submoduleRingHomComplexDef

end aux_sym_5167.AuxNs105.aux_sym_66
