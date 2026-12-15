import Proofs.MatrixLinear.MixedShimuraMatrixDetEq

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open Matrix PureShimura

variable {n : ℕ} (D : SchemesCurvesNs262 n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def ArtinGaloisNs2722 (S : Set (Fin n → ℂ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ), ∃ μ₁ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U ∧
    (∀ x ∈ U, ad D.L ℂ μ₁ *ᵥ matrix_det_eq_lem_2 ℂ x ∈ OptimalSubvarieties.submoduleDef_192 ℂ (U : Set (Fin n → ℚ))) ∧
    S = OptimalSubvarieties.IsAbsExistsPred14 (Eqv D Γ) {μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ | μ - μ₁ ∈ OptimalSubvarieties.submoduleDef_192 ℂ (U : Set (Fin n → ℚ))}

def matrix_linear_exists_of_coprime_lem_4 (μ : Fin n → ℂ) : Set (Fin n → ℂ) :=
  {μ' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ | ∃ (U : Submodule ℚ (Fin n → ℚ)) (φ : Matrix (Fin n) (Fin n) ℚ), D.u ≤ U ∧ μ ∈ IsAbsExistsPred6 D μ₀ U ∧
    (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U ∧ φ *ᵥ ad D.L ℚ x *ᵥ y - ad D.L ℚ (φ *ᵥ x) *ᵥ φ *ᵥ y ∈ D.u) ∧
    (∀ s ∈ D.u, φ *ᵥ s ∈ D.u) ∧ μ' - φ.map (Rat.cast : ℚ → ℂ) *ᵥ μ ∈ OptimalSubvarieties.submoduleDef_192 ℂ (D.u : Set (Fin n → ℚ))}

def IsSubmoduleAbsExistsPred86 (a : Fin n → ℂ) (S : Set (Fin n → ℂ)) : Prop :=
  ∃ G : Submodule ℚ (Fin n ⊕ Fin n → ℚ),
    (∀ x ∈ G, ∀ y ∈ G, Sum.elim (ad D.L ℚ (x ∘ .inl) *ᵥ y ∘ .inl) (ad D.L ℚ (x ∘ .inr) *ᵥ y ∘ .inr) ∈ G) ∧
    (∀ s ∈ D.u, Sum.elim s (fun _ => 0) ∈ G ∧ Sum.elim (fun _ => 0) s ∈ G) ∧ S.Nonempty ∧
    S = OptimalSubvarieties.IsAbsExistsPred14 (Eqv D Γ) {μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ | Sum.elim a μ ∈ OptimalSubvarieties.submoduleDef_192 ℂ (G : Set (Fin n ⊕ Fin n → ℚ))}

def IsFinrankMemPred2 : Prop :=
  ∀ (n : ℕ) (D : SchemesCurvesNs262 n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)), μ₀ ∈ matrix_linear_nonempty_lem_12 D → SchemesCurvesGaloisNs D μ₀ Γ → ∀ a ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀,
    OptimalSubvarieties.ZilberPinkHolds (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ) (IsSubmoduleAbsExistsPred86 D μ₀ Γ a) (Eqv D Γ) (matrixLinearDef_510 D μ₀ - Module.finrank ℚ D.u)

def IsCardExistsPred64 : Prop :=
  ∀ (n : ℕ) (D : SchemesCurvesNs262 n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)), μ₀ ∈ matrix_linear_nonempty_lem_12 D → SchemesCurvesGaloisNs D μ₀ Γ →
    ∀ V, OptimalSubvarieties.Subvariety (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ) V → {Q | Maximal (fun S => WittSubspaceNs904 D μ₀ Γ S ∧ S ⊆ V) Q}.Finite ∧
      ∀ S, WittSubspaceNs904 D μ₀ Γ S → S ⊆ V → ∃ Q, Maximal (fun S => WittSubspaceNs904 D μ₀ Γ S ∧ S ⊆ V) Q ∧ S ⊆ Q

def IsMatrixLinearEqZeroPred46 : Prop :=
  ∀ (n : ℕ) (D : SchemesCurvesNs262 n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)), μ₀ ∈ matrix_linear_nonempty_lem_12 D → SchemesCurvesGaloisNs D μ₀ Γ →
    ∀ V μ, OptimalSubvarieties.Subvariety (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ) V →
      (∀ F ∈ forms D μ₀ Γ, (∀ p ∈ V ∩ matrix_linear_exists_of_coprime_lem_4 D μ₀ μ, F p = 0) → ∀ p ∈ V, F p = 0) → ArtinGaloisNs2722 D μ₀ Γ V

end MixedShimura
