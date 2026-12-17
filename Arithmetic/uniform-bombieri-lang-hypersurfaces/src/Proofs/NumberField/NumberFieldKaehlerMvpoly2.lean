module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule14

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g M : ℕ}

def kaehlerSumDef (L' : Type) {K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (f : Fin (g + 1) → K') : ⋀[K']^g Ω[K'⁄L'] :=
  ∑ k : Fin (g + 1), ((-1 : K') ^ (k : ℕ) * f k) •
    exteriorPower.ιMulti K' g (fun j : Fin g => KaehlerDifferential.D L' K' (f (k.succAbove j)))

def matrixComplexOptionDef_5 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → aux_sym_10374 g M) (b : aux_sym_10374 g M) : ℂ :=
  matrixDetComplexDef_71 M τ z I / ((2 * Real.pi * Complex.I) ^ g * matrixComplexDef_138 M τ b ^ 2)

def auxDef_4157 (g M : ℕ) : aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℕ :=
  Sum.elim (fun _ => 0) (fun _ => 1)

def mvpolyMatrixComplexDef_11 (g M N₁ : ℕ) : Prop :=
  ∀ (I : Option (Fin g) → aux_sym_10374 g M) (b : aux_sym_10374 g M),
    ∃ (n : ℕ) (d : Fin n → MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℤ),
      (∀ j, (d j).IsWeightedHomogeneous (auxDef_4157 g M) ((j + 1) * (g + 1))) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → matrixComplexDef_138 M τ b ≠ 0 → ∀ z : Fin g → ℂ,
        (N₁ * matrixComplexOptionDef_5 M τ z I b) ^ n +
          ∑ j : Fin n, aeval (Sum.elim (fun c => matrixComplexDef_138 M τ c / matrixComplexDef_138 M τ b)
            (fun c => aux_sym_3667 M τ z c)) (d j) *
            (N₁ * matrixComplexOptionDef_5 M τ z I b) ^ (n - 1 - (j : ℕ)) = 0

def auxDef_9544 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∃ N₁ : ℕ, 0 < N₁ ∧
    mvpolyMatrixComplexDef_11 g M N₁

def kaehlerDef_5 : Prop :=
  ∀ (g : ℕ) (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] (f : Fin (g + 1) → K'),
    f 0 ≠ 0 →
      f 0 ^ (g + 1) • exteriorPower.ιMulti K' g
          (fun j : Fin g => KaehlerDifferential.D L' K' (f j.succ / f 0)) =
        kaehlerSumDef L' f

def algHomSumProdDef_3 : Prop :=
  ∀ (g : ℕ) (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] (ι : Type) [Fintype ι]
    (a : Fin (g + 1) → ι → L') (r : ι → K'),
    kaehlerSumDef L' (fun j => ∑ c, algebraMap L' K' (a j c) * r c) =
      ∑ e : Fin (g + 1) → ι, (∏ j, algebraMap L' K' (a j (e j))) •
        kaehlerSumDef L' (fun j => r (e j))

def numberFieldDef_141 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : AuxNs1953 L K g) (ω : ⋀[K]^g Ω[K⁄L]), ∃ e : K, ω = e • m.kaehlerAlgHomCoeffDef L K

def numberFieldAlgHomDef_7 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : AuxNs1953 L K g) (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type)
    [Field K'] [Algebra L' K'] [Algebra K K'] [Algebra L K'] [IsScalarTower L L' K']
    [IsScalarTower L K K'] (f : Fin (g + 1) → K) (e : K),
    kaehlerSumDef L f = e • m.kaehlerAlgHomCoeffDef L K →
      kaehlerSumDef L' (fun j => algebraMap K K' (f j)) = algebraMap K K' e • m.kaehlerAlgHomCoeffDef L' K'

def numberFieldMvpolyMatrixDef_52 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F), AuxNs1421 τ → mvpolyMatrixRingHomDef_8 L i τ M F ρ →
    ∀ k : intermediateFieldMvpolyAlgHomDef_5 hM ρ,
      (∀ᵐ z, mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ (k : F) z = 0) → k = 0

def numberFieldMvpolyMatrixDef_15 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F), AuxNs1421 τ → mvpolyMatrixRingHomDef_8 L i τ M F ρ →
    (∀ c, ∀ᵐ z, mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ (auxDef_13540 hM ρ c : F) z =
      aux_sym_3667 M τ z c / aux_sym_3667 M τ z (aux_sym_5276 hM)) ∧
    ∀ (ι : Type) [Fintype ι] (P : MvPolynomial ι L) (k : ι → intermediateFieldMvpolyAlgHomDef_5 hM ρ),
      ∀ᵐ z, mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ ((aeval k P : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F)
        z = eval₂ i (fun j => mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ (k j : F) z) P

def numberFieldMvpolyMatrixDef_26 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L) (κ : ℂ),
      matrixComplexDef_138 M τ = κ • (i ∘ y) → κ ≠ 0 →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → ∀ m₀ : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g,
          (∀ᵐ z, mvpolyMatrixDetDef_8 hM m₀ i τ (Equiv.refl _) (fun _ => 1) z =
            κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) →
          ∀ (b : aux_sym_10374 g M) (e : Fin (g + 1) → aux_sym_10374 g M)
            (V : intermediateFieldMvpolyAlgHomDef_5 hM ρ), y b ≠ 0 →
            kaehlerSumDef L (fun j => auxDef_13540 hM ρ (e j)) =
              V • (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (y b ^ 2) • m₀.kaehlerAlgHomCoeffDef L _) →
            ∀ᵐ z, mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ (V : F) z =
              matrixComplexOptionDef_5 M τ z (fun s => Option.elim s (e 0) fun j => e j.succ) b /
                aux_sym_3667 M τ z (aux_sym_5276 hM) ^ (g + 1)

def auxDef_6048 : Prop :=
  kaehlerDef_5 → algHomSumProdDef_3 → numberFieldDef_141 → numberFieldAlgHomDef_7 →
    numberFieldMvpolyMatrixDef_52 → numberFieldMvpolyMatrixDef_15 → numberFieldMvpolyMatrixDef_26 → matrixComplexFinsetDef →
    ∀ (g M : ℕ) (hM : 0 < M) (N₁ : ℕ), 4 ∣ M → mvpolyMatrixComplexDef_11 g M N₁ →
      numberFieldMvpolyMatrixDef_11 g M hM N₁


def mvpolyPolyMatrixDef_8 (g M : ℕ) : Prop :=
  ∀ I : Option (Fin g) → aux_sym_10374 g M,
    ∃ q : Polynomial (MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℚ), q.Monic ∧
      ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂˣ), AuxNs1421 τ →
        q.eval₂ (aeval (Sum.elim (fun c => (s : ℂ) * matrixComplexDef_138 M τ c)
            (fun c => (t : ℂ) * aux_sym_3667 M τ z c))).toRingHom
          ((s : ℂ) ^ 2 * (t : ℂ) ^ (g + 1) * (matrixDetComplexDef_71 M τ z I / (2 * Real.pi * Complex.I) ^ g)) = 0

def auxDef_12953 : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → mvpolyPolyMatrixDef_8 g M) →
    auxDef_9544

end aux_sym_5167.aux_sym_6953
