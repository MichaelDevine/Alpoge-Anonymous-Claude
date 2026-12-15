import Proofs.WittSubspace.AllDegreesFormCalculusWittSubspaceNs46Part2
import Proofs.MatrixLinear.AllDegreesFormFieldSubmoduleExistsPred112

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField WittSubspaceNs70 Module
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex)

abbrev MvpolyPolyStruct418 (r : ℕ) : Type := Fin 10 ⊕ Fin (r ^ 2 + 1)

def mvpolyPolyMvpolyDef_270 {R : Type} [CommRing R] (r K : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) :
    Fin 5 → MvPolynomial (MvpolyPolyStruct418 r) R :=
  ![C (s₀ ^ r) * rename ![.inl 0, .inl 1] G - X (.inl 2) ^ r * X (.inl 3),
    C n₀ * rename ![.inl 0, .inl 1] G - (∏ j, X (.inr j) ^ ex r j) * X (.inl 6),
    X (.inl 4) * X (.inl 2) + X (.inl 5) * X (.inl 7) - C s₀,
    X (.inl 7) - X (.inl 0) ^ K * ∏ j, X (.inr j) ^ (ex r j - 1),
    X (.inl 8) * X (.inl 0) + X (.inl 9) * X (.inl 1) - C M]

def mvpolyPolyMvpolyDef_28 {R : Type} [CommRing R] (j : ℕ) (G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  aeval ![X 0 - C (j : R) * X 1, X 1] G

structure MvpolyPolyStruct354 {F : Type} [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (h N A o : ℝ)
    (z : MvpolyPolyStruct418 r → 𝓞 F) (s₀ n₀ M : 𝓞 F) : Prop where
  rel : ∀ i, eval z (mvpolyPolyMvpolyDef_270 r K G s₀ n₀ M i) = 0
  lead : eval ![0, 1] G ≠ 0
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ z (.inl 0) ≠ 0 ∧ z (.inl 7) ≠ 0
  witt_subspace_prop_of_exp_tot_deg_lem : r * logHeightFinrankDef_2 s₀ ≤ o ∧ logHeightFinrankDef_2 n₀ ≤ o ∧ logHeightFinrankDef_2 M ≤ o ∧ ∀ i, logHeightFinrankDef_2 (G.coeff i) ≤ o
  range : 0 ≤ A ∧ A ≤ q * h + o
  point : logHeightFinrankDef_2 (z (.inl 0)) ≤ h + o ∧ logHeightFinrankDef_2 (z (.inl 1)) ≤ h + o ∧ h - o ≤ logNorm (z (.inl 0))
  unit : r * logHeightFinrankDef_2 (z (.inl 2)) ≤ q * h - A + o ∧ logHeightFinrankDef_2 (z (.inl 3)) ≤ A + o
  wittSubspaceDef_534 : K * (h - o) + ((1 - 2 / r) * A - N - o) ≤ logNorm (z (.inl 7))
  all : ∀ l, logHeightFinrankDef_2 (z l) ≤ (K + q + 1) * (h + o)

def finrankLogDef_2 (q r : ℕ) (F : Type) [Field F] [NumberField F] (H : ℝ) : ℝ :=
  100 * ((q : ℝ) + r) ^ 5 * (H + (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F))

def MvpolyPolyExpStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ) (a b : 𝓞 F), 2 ≤ r →
    G.IsHomogeneous q → 0 ≤ H → (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) → b ≠ 0 → eval ![a, b] G ≠ 0 →
    finrankLogDef_2 q r F H ≤ AbcStatement.ht ((a : F) / b) →
    ∃ (j : ℕ) (A : ℝ) (z : MvpolyPolyStruct418 r → 𝓞 F) (s₀ n₀ M : 𝓞 F),
      MvpolyPolyStruct354 q r K (mvpolyPolyMvpolyDef_28 j G) (AbcStatement.ht ((a : F) / b)) (IsMvpolyPolyPrimeSpectrumLtPred q G a b) A (finrankLogDef_2 q r F H) z s₀ n₀ M

def IsPolynomialRingsEqPred1158 (Φ : (ℕ → ℕ) → ℕ → ℕ → ℕ) : Prop := ∀ B : ℕ → ℕ, IsWittSubspaceEqPred1580 B → IsAbelianHeightsLePred88 (Φ B)

theorem polynomial_rings_eq_lem_2120 {Φ : (ℕ → ℕ) → ℕ → ℕ → ℕ} {B : ℕ → ℕ} (hB : IsWittSubspaceEqPred1580 B) (h₁ : IsPolynomialRingsEqPred1158 Φ)
    (h₂ : IsAbelianHeightsEqPred750) (h₃ : IsDiscrLogAbsLePred) : IsAbelianHeightsEqPred190 (fun n => Φ B 3 (n + 1)) ∧
      IsAbelianHeightsEqPred268 fun n => 9 * Φ B 3 (n + 1) * (Φ B 3 (n + 1)).factorial :=
  have h : IsAbelianHeightsEqPred190 fun n => Φ B 3 (n + 1) := fun n => h₂ n _ (h₁ B hB 3 (n + 1) le_rfl)
  ⟨h, abelian_heights_eq_lem_2276 h₃ h⟩

end Arithmetic2.AllDegreesForm
