module
public import Proofs.Convex.ConvexMvpolyPoly7
public import Proofs.MvPolynomial.MvpolyMatrixComplex26
public import Proofs.MvPolynomial.MvpolyMatrixDet64

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

def matrixComplexExpDef_30 (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ) : ℂ :=
  ∑' n : Fin g → ℤ, exp (Real.pi * I * ((fun j => (n j : ℂ) + α j) ⬝ᵥ τ *ᵥ
      fun j => (n j : ℂ) + α j) +
    2 * Real.pi * I * ((fun j => (n j : ℂ) + α j) ⬝ᵥ fun j => (β j : ℂ)))

def aux_sym_2204 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    aux_sym_10374 g M ⊕ Frame g M → ℂ :=
  Sum.elim (matrixComplexDef_138 M τ) (auxDef_8630 M τ)

def auxDef_1708 (g M : ℕ) : aux_sym_10374 g M ⊕ Frame g M → ℕ :=
  Sum.elim (fun _ => 1) (fun _ => auxDef_4242 g)

def integralMatrixDetDef : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1421 τ → ∃ h : ℂ, h ^ 2 = (-(I • τ)).det ∧
    ∀ ξ : Fin g → ℝ,
      ∫ x : Fin g → ℝ, exp (Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (x j : ℂ)) -
          2 * Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ fun j => (ξ j : ℂ))) =
        h⁻¹ * exp (-(Real.pi * I * ((fun j => (ξ j : ℂ)) ⬝ᵥ τ⁻¹ *ᵥ fun j => (ξ j : ℂ))))

def integralMatrixComplexDef : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1421 τ → ∀ α β : Fin g → ℝ,
    matrixComplexExpDef_30 τ α β = ∑' m : Fin g → ℤ, ∫ x : Fin g → ℝ,
      exp (Real.pi * I * ((fun j => (x j : ℂ) + α j) ⬝ᵥ τ *ᵥ fun j => (x j : ℂ) + α j) +
        2 * Real.pi * I * ((fun j => (x j : ℂ) + α j) ⬝ᵥ fun j => (β j : ℂ)) -
        2 * Real.pi * I * ((fun j => (m j : ℂ)) ⬝ᵥ fun j => (x j : ℂ)))

def matrixDetComplexDef_57 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1421 τ → ∃ h : ℂ, h ^ 2 = (-(I • τ)).det ∧
    ∀ α β : Fin g → ℝ, matrixComplexExpDef_30 (-τ⁻¹) α β =
      h * exp (2 * Real.pi * I * (α ⬝ᵥ β : ℝ)) * matrixComplexExpDef_30 τ β (-α)

def matrixComplexExpDef_8 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1421 τ → ∀ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm →
    ∀ α β : Fin g → ℝ, matrixComplexExpDef_30 (τ + B.map (Int.cast : ℤ → ℂ)) α β =
      exp (-(Real.pi * I * ((α ⬝ᵥ B.map (Int.cast : ℤ → ℝ) *ᵥ α : ℝ) +
          (α ⬝ᵥ fun j => (B j j : ℝ) : ℝ)))) *
        matrixComplexExpDef_30 τ α (β + B.map (Int.cast : ℤ → ℝ) *ᵥ α + fun j => (B j j : ℝ) / 2)

def matrixDetComplexDef_50 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1421 τ → ∀ U : Matrix (Fin g) (Fin g) ℤ,
    IsUnit U.det → ∀ α β : Fin g → ℝ,
      matrixComplexExpDef_30 (U.map (Int.cast : ℤ → ℂ) * τ * (U.map (Int.cast : ℤ → ℂ))ᵀ) α β =
        matrixComplexExpDef_30 τ ((U.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ α) ((U.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ β)

def matrixComplexExpDef_21 : Prop :=
  ∀ g : ℕ, (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ) (k : Fin g → ℤ),
      matrixComplexExpDef_30 τ (α + fun j => (k j : ℝ)) β = matrixComplexExpDef_30 τ α β ∧
        matrixComplexExpDef_30 τ α (β + fun j => (k j : ℝ)) =
          exp (2 * Real.pi * I * (α ⬝ᵥ fun j => (k j : ℝ) : ℝ)) * matrixComplexExpDef_30 τ α β) ∧
    (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ), matrixComplexExpDef_30 τ (-α) (-β) = matrixComplexExpDef_30 τ α β) ∧
    ∀ (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : aux_sym_10374 g M),
      matrixComplexDef_138 M τ c =
        matrixComplexExpDef_30 τ (fun j => ((c.1 j : ℕ) : ℝ) / M) (fun j => ((c.2 j : ℕ) : ℝ) / M)

def matrixDetSubgroupDef : Prop :=
  ∀ g : ℕ, Subgroup.closure {γ : symplecticGroup (Fin g) ℤ | γ.1 = J (Fin g) ℤ ∨
      (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ.1 = fromBlocks 1 B 0 1) ∨
      ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ γ.1 = fromBlocks U 0 0 (U⁻¹)ᵀ} = ⊤

def matrixDetComplexDef_37 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ζ : aux_sym_10374 g M → ℂ),
      (∀ c, ‖ζ c‖ = 1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
        ∃ h : ℂ, h ^ 2 = (matrixComplexDef_19 γ τ).det ∧
          ∀ c, matrixComplexDef_138 M (matrixComplexDef_22 γ τ) c = h * ζ c * matrixComplexDef_138 M τ (σ c)

def matrixDetComplexDef_59 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ζ : aux_sym_10374 g M → ℂ),
      (∀ c, ‖ζ c‖ = 1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
        ∃ h : ℂ, h ^ 2 = (matrixComplexDef_19 γ τ).det ∧
          (∀ c, matrixComplexDef_138 M (matrixComplexDef_22 γ τ) c = h * ζ c * matrixComplexDef_138 M τ (σ c)) ∧
          ∀ f : Frame g M, auxDef_8630 M (matrixComplexDef_22 γ τ) f =
            h ^ auxDef_4242 g * (∏ s, ζ (f s)) * auxDef_8630 M τ (fun s => σ (f s))

def matrixDetComplexDef_31 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∃ L : ℕ, 0 < L ∧ ∀ C : Matrix (Fin g) (Fin g) ℤ, C.IsSymm →
    (∀ i j, (L : ℤ) ∣ C i j) → ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
      IsUnit (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
        AuxNs1421 (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) ∧
        ∃ κ : ℂ, κ ^ 2 = (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧ ∀ c : aux_sym_10374 g M,
          matrixComplexDef_138 M (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) c = κ * matrixComplexDef_138 M τ c

def matrixDetComplexDef_70 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∃ L : ℕ, 0 < L ∧ ∀ C : Matrix (Fin g) (Fin g) ℤ, C.IsSymm →
    (∀ i j, (L : ℤ) ∣ C i j) → ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
      IsUnit (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
        AuxNs1421 (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) ∧
        ∃ κ : ℂ, κ ^ 2 = (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
          (∀ c : aux_sym_10374 g M,
            matrixComplexDef_138 M (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) c =
              κ * matrixComplexDef_138 M τ c) ∧
          ∀ f : Frame g M, auxDef_8630 M (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) f =
            κ ^ auxDef_4242 g * auxDef_8630 M τ f

def mvpolyComplexAevalDef : Prop :=
  ∀ g M : ℕ, 1 ≤ g → 2 ∣ M → 0 < M → ∀ G : MvPolynomial (aux_sym_10374 g M ⊕ Frame g M) ℂ,
    (∀ τ, AuxNs1421 τ → aeval (aux_sym_2204 M τ) G = 0) →
      ∀ m τ, AuxNs1421 τ →
        aeval (aux_sym_2204 M τ) (weightedHomogeneousComponent (auxDef_1708 g M) m G) = 0

def matrixComplexDef_13 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∃ c : aux_sym_10374 g M, matrixComplexDef_138 M τ c ≠ 0

def matrixComplexNormDef_14 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∃ K : ℝ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ f : Frame g M,
      ∃ c : aux_sym_10374 g M, ‖auxDef_8630 M τ f‖ ≤ K * ‖matrixComplexDef_138 M τ c‖ ^ auxDef_4242 g

def auxDef_940 : Prop := integralMatrixDetDef → integralMatrixComplexDef → matrixDetComplexDef_57

def auxDef_6497 : Prop :=
  matrixDetComplexDef_57 → matrixComplexExpDef_8 → matrixDetComplexDef_50 → matrixComplexExpDef_21 →
    matrixDetSubgroupDef → matrixDetComplexDef_61 → matrixDetComplexDef_37

def auxDef_3991 : Prop :=
  matrixDetComplexDef_37 → mvpolyMatrixComplexDef_2 → matrixComplexDef_187 → matrixDetComplexDef_61 →
    matrixComplexDef_13 → matrixDetComplexDef_59

def auxDef_5026 : Prop :=
  matrixDetComplexDef_57 → matrixComplexExpDef_8 → matrixComplexExpDef_21 → matrixDetComplexDef_31

def auxDef_12675 : Prop :=
  matrixDetComplexDef_31 → mvpolyMatrixComplexDef_2 → matrixComplexDef_187 → matrixComplexDef_13 →
    matrixDetComplexDef_70

def auxDef_2694 : Prop := matrixDetComplexDef_70 → mvpolyComplexAevalDef

def auxDef_2710 : Prop :=
  matrixDetComplexDef_59 → matrixDetComplexDef_61 → matrixComplexDef_142 → mvpolyMatrixComplexDef_8 →
    matrixComplexDef_187 → matrixComplexNormDef_14

end aux_sym_5167.aux_sym_6953
