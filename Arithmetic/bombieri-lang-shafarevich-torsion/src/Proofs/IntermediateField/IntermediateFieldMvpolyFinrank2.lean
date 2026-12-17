import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix22

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620
open aux_sym_9078 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def aux_sym_8248 : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ aux_sym_8248 k x

def AuxNs781 {κ : Type} (K : Set ℂ) (δ : ℕ) (P : MvPolynomial κ ℂ) : Prop :=
  (∃ k ≤ δ, P.IsHomogeneous k) ∧ ∀ m, P.coeff m ∈ K

def complexDef_231 (K : Set ℂ) (M δ : ℕ) (V : Set (aux_sym_3628 g)) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial (aux_sym_6119 g M) ℂ), (∀ P ∈ 𝒢, AuxNs781 K δ P) ∧
    V = {τ ∈ aux_sym_5808 g | ∀ P ∈ 𝒢, eval (aux_sym_9136 M τ) P = 0}

def mvpolyComplexDef_10 (K : Set ℂ) (M w : ℕ) (ω : ℝ) (W : Set (aux_sym_3628 g)) : Prop :=
  ∀ c : Fin (w + 2) → aux_sym_6119 g M, ∃ (e : ℕ) (P : MvPolynomial (Fin (w + 2)) ℂ), (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ AuxNs781 K e P ∧
    ∀ τ ∈ W, eval (aux_sym_9136 M τ ∘ c) P = 0

def AuxNs317 (D : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (IntermediateField.adjoin ℚ (Set.range t)) ℂ),
    AlgebraicIndependent ℚ t ∧ FiniteDimensional (IntermediateField.adjoin ℚ (Set.range t)) K₀ ∧
      Module.finrank (IntermediateField.adjoin ℚ (Set.range t)) K₀ ≤ D ∧ K₀.restrictScalars ℚ = K

def submoduleDef_86 (Γ : Subgroup (aux_sym_5458 g)) (ω : ℝ) (S : Set (aux_sym_3628 g)) : Prop :=
  ∃ (γ : aux_sym_5458 g) (𝔥 : Lie g), S = aux_sym_1032 Γ (aux_sym_47 γ.1 '' aux_sym_108 𝔥) ∧
    ∀ A ∈ 𝔥, A ∈ Submodule.span ℚ {B | B ∈ 𝔥 ∧ ∃ Z : AuxNs196 g ℤ, B = aux_sym_345 Z ∧ ∀ i j, (|Z i j| : ℝ) ≤ ω}

def AuxNs1384 (Γ : Subgroup (aux_sym_5458 g)) (K : Set ℂ) (M : ℕ) (ω ω' : ℝ) (V : Set (aux_sym_3628 g)) : Prop :=
  {W | auxDef_1201 (aux_sym_4531 Γ) Γ V W}.Finite ∧ ({W | auxDef_1201 (aux_sym_4531 Γ) Γ V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, auxDef_1201 (aux_sym_4531 Γ) Γ V W → mvpolyComplexDef_10 K M (dim (aux_sym_4531 Γ) W) ω W ∧
      ∃ S, IsLeast {S | AuxNs5216 Γ S ∧ W ⊆ S} S ∧ submoduleDef_86 Γ ω' S

def AuxNs203 (g M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (aux_sym_5458 g), (∀ γ : aux_sym_5458 g, AuxNs1940 M γ.1 1 → γ ∈ Γ) → ∀ V, aux_sym_223 (aux_sym_4531 Γ) V →
    (∃ δ D K, AuxNs317 D K ∧ complexDef_231 K M δ V) ∧
    ∀ δ D e K, 0 < e → AuxNs317 D K → complexDef_231 K M δ V →
      AuxNs1384 Γ K M (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

def auxDef_122 : Prop := ∀ g, AuxNs1460 fun M => ∃ C κ, AuxNs203 g M C κ

def aux_sym_5807 (g : ℕ) : ℕ := (ack 5 (g + 99)).factorial
def aux_sym_10288 (M : ℕ) : ℕ := ack 5 (M + 999)
def aux_sym_1797 (g M δ e : ℕ) : ℕ := aux_sym_8248 (16 * g ^ 4 + 40) (δ + e + aux_sym_10288 M)

def AuxNs2938 : Prop := ∀ g M, 0 < M → aux_sym_5807 g ∣ M → AuxNs203 g M (aux_sym_1797 g M) (aux_sym_10288 M)

theorem AuxNs2938.aux_sym_250 (h : AuxNs2938) : auxDef_122 := fun g =>
  ⟨aux_sym_5807 g, Nat.factorial_pos _, fun M h₀ h₁ => ⟨_, _, h g M h₀ h₁⟩⟩

end aux_sym_3620
