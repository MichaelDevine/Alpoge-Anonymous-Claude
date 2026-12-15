module
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPoly190

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

def wittSubspaceDef_512 (L' : Type) {K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (f : Fin (g + 1) → K') : ⋀[K']^g Ω[K'⁄L'] :=
  ∑ k : Fin (g + 1), ((-1 : K') ^ (k : ℕ) * f k) •
    exteriorPower.ιMulti K' g (fun j : Fin g => KaehlerDifferential.D L' K' (f (k.succAbove j)))

def matrixDef_166 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → CoreArithmeticNs3768 g M) (b : CoreArithmeticNs3768 g M) : ℂ :=
  matrixDef_878 M τ z I / ((2 * Real.pi * Complex.I) ^ g * matrixDef_668 M τ b ^ 2)

def wittSubspaceDef_348 (g M : ℕ) : CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℕ :=
  Sum.elim (fun _ => 0) (fun _ => 1)

def IsMvpolyPolyWeightedHomogExistsPred4 (g M N₁ : ℕ) : Prop :=
  ∀ (I : Option (Fin g) → CoreArithmeticNs3768 g M) (b : CoreArithmeticNs3768 g M),
    ∃ (n : ℕ) (d : Fin n → MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℤ),
      (∀ j, (d j).IsWeightedHomogeneous (wittSubspaceDef_348 g M) ((j + 1) * (g + 1))) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → matrixDef_668 M τ b ≠ 0 → ∀ z : Fin g → ℂ,
        (N₁ * matrixDef_166 M τ z I b) ^ n +
          ∑ j : Fin n, aeval (Sum.elim (fun c => matrixDef_668 M τ c / matrixDef_668 M τ b)
            (fun c => matrixDef_362 M τ z c)) (d j) *
            (N₁ * matrixDef_166 M τ z I b) ^ (n - 1 - (j : ℕ)) = 0

def IsWittSubspaceExistsPred220 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∃ N₁ : ℕ, 0 < N₁ ∧
    IsMvpolyPolyWeightedHomogExistsPred4 g M N₁

def IsWittSubspaceNeZeroPred22 : Prop :=
  ∀ (g : ℕ) (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] (f : Fin (g + 1) → K'),
    f 0 ≠ 0 →
      f 0 ^ (g + 1) • exteriorPower.ιMulti K' g
          (fun j : Fin g => KaehlerDifferential.D L' K' (f j.succ / f 0)) =
        wittSubspaceDef_512 L' f

def IsSumProdEqPred12 : Prop :=
  ∀ (g : ℕ) (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] (ι : Type) [Fintype ι]
    (a : Fin (g + 1) → ι → L') (r : ι → K'),
    wittSubspaceDef_512 L' (fun j => ∑ c, algebraMap L' K' (a j c) * r c) =
      ∑ e : Fin (g + 1) → ι, (∏ j, algebraMap L' K' (a j (e j))) •
        wittSubspaceDef_512 L' (fun j => r (e j))

def IsWittSubspaceExistsPred198 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : AbelianHeightsNs168 L K g) (ω : ⋀[K]^g Ω[K⁄L]), ∃ e : K, ω = e • m.primeSpectrumCoeffDef L K

def IsWittSubspaceEqPred438 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : AbelianHeightsNs168 L K g) (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type)
    [Field K'] [Algebra L' K'] [Algebra K K'] [Algebra L K'] [IsScalarTower L L' K']
    [IsScalarTower L K K'] (f : Fin (g + 1) → K) (e : K),
    wittSubspaceDef_512 L f = e • m.primeSpectrumCoeffDef L K →
      wittSubspaceDef_512 L' (fun j => algebraMap K K' (f j)) = algebraMap K K' e • m.primeSpectrumCoeffDef L' K'

def IsMvpolyPolyMatrixEqZeroPred14 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F), Siegel τ → IsMvpolyPolyPropPred40 L i τ M F ρ →
    ∀ k : mvpolyPolyDef_804 hM ρ,
      (∀ᵐ z, mvpolyPolyDef_1036 i τ (Equiv.refl _) (fun _ => 1) ρ (k : F) z = 0) → k = 0

def IsMvpolyPolyMatrixLtPred4 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F), Siegel τ → IsMvpolyPolyPropPred40 L i τ M F ρ →
    (∀ c, ∀ᵐ z, mvpolyPolyDef_1036 i τ (Equiv.refl _) (fun _ => 1) ρ (IsDiffMatrixMatrixEventuallyPred hM ρ c : F) z =
      matrixDef_362 M τ z c / matrixDef_362 M τ z (IsMatrixLinearLtPred38 hM)) ∧
    ∀ (ι : Type) [Fintype ι] (P : MvPolynomial ι L) (k : ι → mvpolyPolyDef_804 hM ρ),
      ∀ᵐ z, mvpolyPolyDef_1036 i τ (Equiv.refl _) (fun _ => 1) ρ ((aeval k P : mvpolyPolyDef_804 hM ρ) : F)
        z = eval₂ i (fun j => mvpolyPolyDef_1036 i τ (Equiv.refl _) (fun _ => 1) ρ (k j : F) z) P

def IsMvpolyPolyMatrixNeZeroPred6 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L) (κ : ℂ),
      matrixDef_668 M τ = κ • (i ∘ y) → κ ≠ 0 →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ → ∀ m₀ : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g,
          (∀ᵐ z, mvpolyPolyDef_400 hM m₀ i τ (Equiv.refl _) (fun _ => 1) z =
            κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) →
          ∀ (b : CoreArithmeticNs3768 g M) (e : Fin (g + 1) → CoreArithmeticNs3768 g M)
            (V : mvpolyPolyDef_804 hM ρ), y b ≠ 0 →
            wittSubspaceDef_512 L (fun j => IsDiffMatrixMatrixEventuallyPred hM ρ (e j)) =
              V • (algebraMap L (mvpolyPolyDef_804 hM ρ) (y b ^ 2) • m₀.primeSpectrumCoeffDef L _) →
            ∀ᵐ z, mvpolyPolyDef_1036 i τ (Equiv.refl _) (fun _ => 1) ρ (V : F) z =
              matrixDef_166 M τ z (fun s => Option.elim s (e 0) fun j => e j.succ) b /
                matrixDef_362 M τ z (IsMatrixLinearLtPred38 hM) ^ (g + 1)

def IsWittSubspaceLtPred26 : Prop :=
  IsWittSubspaceNeZeroPred22 → IsSumProdEqPred12 → IsWittSubspaceExistsPred198 → IsWittSubspaceEqPred438 →
    IsMvpolyPolyMatrixEqZeroPred14 → IsMvpolyPolyMatrixLtPred4 → IsMvpolyPolyMatrixNeZeroPred6 → IsMatrixExistsPred114 →
    ∀ (g M : ℕ) (hM : 0 < M) (N₁ : ℕ), 4 ∣ M → IsMvpolyPolyWeightedHomogExistsPred4 g M N₁ →
      IsMvpolyPolyMatrixExistsPred22 g M hM N₁


def IsMvpolyPolyMatrixExistsPred94 (g M : ℕ) : Prop :=
  ∀ I : Option (Fin g) → CoreArithmeticNs3768 g M,
    ∃ q : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℚ), q.Monic ∧
      ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂˣ), Siegel τ →
        q.eval₂ (aeval (Sum.elim (fun c => (s : ℂ) * matrixDef_668 M τ c)
            (fun c => (t : ℂ) * matrixDef_362 M τ z c))).toRingHom
          ((s : ℂ) ^ 2 * (t : ℂ) ^ (g + 1) * (matrixDef_878 M τ z I / (2 * Real.pi * Complex.I) ^ g)) = 0

def IsWittSubspaceExistsPred288 : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → IsMvpolyPolyMatrixExistsPred94 g M) →
    IsWittSubspaceExistsPred220

end Arithmetic2.AbelianHeights
