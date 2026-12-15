import Proofs.PolynomialRings.PolynomialRingsNs232MvpolyPolyAbs
import Proofs.WittSubspace.WittSubspaceNs82InfPlaceIdeal

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Arithmetic2.WittSubspaceNs70 Arithmetic2.WittSubspaceNs82

def MvpolyPolyStruct156 : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (r K : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) (i : Fin 5),
    map f (mvpolyPolyMvpolyDef_270 r K G s₀ n₀ M i) = mvpolyPolyMvpolyDef_270 r K (map f G) (f s₀) (f n₀) (f M) i

def PolynomialRingsDegreeNs : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : 𝓞 F) (o : ℝ), 2 ≤ r →
    G.IsHomogeneous q → 0 ≤ o → (∀ c, logHeightFinrankDef_2 (G.coeff c) ≤ o) → r * logHeightFinrankDef_2 s₀ ≤ o → logHeightFinrankDef_2 n₀ ≤ o → logHeightFinrankDef_2 M ≤ o →
    ∀ i, (mvpolyPolyMvpolyDef_270 r K G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K + 1 ∧
      ∀ c, logHeightFinrankDef_2 ((mvpolyPolyMvpolyDef_270 r K G s₀ n₀ M i).coeff c) ≤ 2 * o

def WittSubspaceNs340 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), logHeightFinrankDef_2 (x * y) ≤ logHeightFinrankDef_2 x + logHeightFinrankDef_2 y ∧ logNorm x ≤ logHeightFinrankDef_2 x

def WittSubspaceNs856 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {ι : Type} (n : ℕ) (z : ι → WittSubspaceNs46 p) (a : ι) (E : ℕ), 0 < n → IsUnit (z a) →
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) z (IsPolynomialRingsExistsPred102 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X a ^ E)) ≠ 0

def MvpolyPolyDerivStruct12 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q j : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ), 1 ≤ q → G.IsHomogeneous q →
    Squarefree (map (algebraMap (𝓞 F) F) G) → eval ![0, 1] (mvpolyPolyMvpolyDef_28 j G) ≠ 0 → 0 ≤ B →
    (∀ i, logHeightFinrankDef_2 ((mvpolyPolyMvpolyDef_28 j G).coeff i) ≤ B) →
    ∃ (h_step_hyp_61374 : 𝓞 F) (u w : Polynomial (𝓞 F)), h_step_hyp_61374 ≠ 0 ∧
      u * polyMvpolyPolyDef_2 (mvpolyPolyMvpolyDef_28 j G) + w * Polynomial.derivative (polyMvpolyPolyDef_2 (mvpolyPolyMvpolyDef_28 j G)) = Polynomial.C h_step_hyp_61374 ∧
      logHeightFinrankDef_2 h_step_hyp_61374 ≤ 8 * q ^ 2 * (B + 1)

def PolynomialRingsNs1356 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittSubspaceNs46 p) (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (h_step_hyp_61374 : 𝓞 F) (u w : Polynomial (𝓞 F)), 1 ≤ q → G.IsHomogeneous q →
    u * polyMvpolyPolyDef_2 G + w * Polynomial.derivative (polyMvpolyPolyDef_2 G) = Polynomial.C h_step_hyp_61374 → IsUnit (σ (eval ![0, 1] G)) →
    IsUnit (σ h_step_hyp_61374) → ∃ θ : Fin q → WittSubspaceNs46 p, Function.Injective (fun v => (θ v).coeff 0) ∧
      map σ G = mvpolyPolyProdDef_22 (σ (eval ![0, 1] G)) θ

def polynomialRingsDef_208 (s : ℕ) (supp_coeff_eq_lem_2 kf : ℕ → ℕ) (q n : ℕ) : ℕ :=
  matrixLinearDef_290 s (supp_coeff_eq_lem_2 (wittSubspaceDef_312 s q n)) (kf (wittSubspaceDef_312 s q n)) 1 q n

def polynomialRingsDef_354 (B : ℕ → ℕ) (s : ℕ) (supp_coeff_eq_lem_2 kf : ℕ → ℕ) (q n : ℕ) : ℕ :=
  100 * (q + wittSubspaceDef_336 q n) ^ 5 * (3 * wittSubspaceDef_772 q s (wittSubspaceDef_312 s q n) (supp_coeff_eq_lem_2 (wittSubspaceDef_312 s q n)) + 9 + B (polynomialRingsDef_208 s supp_coeff_eq_lem_2 kf q n)) +
    B (polynomialRingsDef_208 s supp_coeff_eq_lem_2 kf q n)

def IsPolynomialRingsLePred10 : Prop :=
  MvpolyPolyExpStruct → IsPrimeInjCoeffExistsPred → FinrankLogStruct6 → ∀ (B : ℕ → ℕ) (s : ℕ) (supp_coeff_eq_lem_2 kf : ℕ → ℕ) (q n : ℕ), 3 ≤ q →
    IsPrimeEqPred40 q s supp_coeff_eq_lem_2 kf → IsWittSubspaceEqPred1580 B → MvpolyPolyExpStruct2 q (1 / (n + 1)) (polynomialRingsDef_354 B s supp_coeff_eq_lem_2 kf q n)

def IsPolynomialRingsEqPred916 : Prop :=
  MvpolyPolyStruct156 → PolynomialRingsDegreeNs → WittSubspaceNs340 → WittSubspaceNs856 → MvpolyPolyDerivStruct12 → PolynomialRingsNs1356 → IsPolynomialRingsLePred10

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232
