import Proofs.WittSubspace.WittSubspaceNs2FinPlaceDet

noncomputable section

namespace Arithmetic2.Parshin

open Module CoreArithmeticNs3662 NumberField DynamicalSetting WittSubspaceNs2
open scoped Classical

section

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s r : ℕ} (b : Fin s → k) (N : ℕ)

def IsWittSubspaceExistsPred130 (Q : Place k K) : Prop := Q.suppSumProdDef 0 X.x ∧ ∃ (i j : Fin s) (l : ℕ), l ≤ N ∧ Q.val X.x = b i + l * (b j - b i)

def IsWittSubspaceEqPred1374 (w : ℕ) (f : Fin r → K) : ℝ := ⨆ Q : {Q : Fin r → Place k K // ∀ j, IsWittSubspaceExistsPred130 X b N (Q j)}, wittSubspaceDef_946 v X b w f Q.1

end

def WittSubspaceLawsNs2 {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] (X : Frame ArtinGaloisStruct462 K) {s : ℕ} (b : Fin s → ArtinGaloisStruct462) (g N : ℕ) (V : ℝ) :
    Prop := ∃ (f : Fin g → K) (Z : Finset ArtinGaloisStruct462), LinearIndependent ArtinGaloisStruct462 f ∧ Submodule.span ArtinGaloisStruct462 (.range f) = X.R 1 0 ∧
  FinPlaceStruct2 fun E _ _ _ => ∀ T : Ext E, (∀ a ∈ Z, ArtinGaloisNs846 E a) →
    finrank ℚ E * V ≤ T.matrix_linear_eq_lem_60 fun v => -Real.log (IsWittSubspaceEqPred1374 v X b N 1 f)

def IsMvpolyPolyExistsPred216 : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (n₀ n₁ N₀ : ℕ) (A₀ : ℝ), 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧
  ∃ A : ℕ → ∀ s n', (Fin n' → MvPolynomial (Fin s) ℤ) → ℝ → ℝ, ∀ (F K : Type) [Field F] [NumberField F]
    [Algebra F ArtinGaloisStruct462] [Field K] [Algebra ArtinGaloisStruct462 K] [MatrixLinearNs232 ArtinGaloisStruct462 K] (C : Plane F K n), genus ArtinGaloisStruct462 K = g →
    ∃ (X : Frame ArtinGaloisStruct462 K) (s : ℕ) (b : Fin s → ArtinGaloisStruct462) (e : ∀ w, Fin (dim g w) → K) (V : ℝ),
      ConvexMeasurePermNs C g n₀ n₁ N₀ X b e A₀ ∧ WittSubspaceLawsNs2 X b g ((N₀ + 1) ^ 2) V ∧
      ∀ m ≥ 2, ∀ (r n' : ℕ) p (u : Fin r → Fin s → ArtinGaloisStruct462), CoreArithmeticNs2844 p b u → ∀ ε > 0,
        IsMatrixLinearExistsPred40 g n₀ n₁ N₀ m X b e u ε (V + ε * (C.H + 1) + A m s n' p ε)

def IsFinPlaceFinrankExistsPred16 : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), ∀ (d m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε → ∃ A : ℝ,
  ∀ (F K : Type) [Field F] [NumberField F] [Algebra F ArtinGaloisStruct462] [Field K] [Algebra ArtinGaloisStruct462 K] [MatrixLinearNs232 ArtinGaloisStruct462 K]
    (C : Plane F K n), finrank ℚ F ≤ d → genus ArtinGaloisStruct462 K = g → ∃ (Y : Frame ArtinGaloisStruct462 K) (s : ℕ) (b : Fin s → ArtinGaloisStruct462) (V : ℝ),
      MatrixLinearStruct222 C Y b N₀ ∧ ht b ≤ A₀ * (C.H + 1) ∧ WittSubspaceLawsNs2 Y b g ((N₀ + 1) ^ 2) V ∧ FinPlaceStruct2 fun E _ _ _ =>
        ∀ (X : Frame ArtinGaloisStruct462 K) (R : FinitePlace F →₀ ℕ) (N : ℕ) (f : Fin N → K)
          (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E),
          ArtinGaloisNs846 F ≤ ArtinGaloisNs846 E → C.WittSubspaceNs42 F X.x → (∀ l, 2 * g - 2 ≤ R l ∨ ∃ ν, IsSubmoduleSumFinPlaceIffPred C X g l ν ∧ 3 * ν ≤ R l) →
          LinearIndependent ArtinGaloisStruct462 f → Submodule.span ArtinGaloisStruct462 (.range f) = X.R m 0 → FinPlaceDetStruct C X m f γ γ' →
            convex_measure_eq_lem_7024 γ γ' ≤ finrank ℚ E * (V + m * (m - 1) / 2 *
              ((R.sum (fun l k => k * val_iff_lem_8 l) + (2 * g - 2 + ε) * IsSumLtPred F) / finrank ℚ F + ε * C.H) + A)

end Arithmetic2.Parshin
