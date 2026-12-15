import Proofs.WittSubspace.MatrixLinearNs2836MatrixStruct28
import Proofs.CoreArithmetic.CoreArithmeticNs2522Matrix804
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticNs194
import Proofs.CoreArithmetic.CombinatoricsGraphNs334CombinatoricsGraphNs98

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open MvPolynomial Arithmetic2.V.EffectiveForm NumberField Height Module Fintype CoreArithmeticNs2522 CombinatoricsGraphNs334
open scoped Nat

variable {g M : ℕ}

structure MatrixLinearNs2306 (s : CoreArithmeticNs160 g M) (Ω W : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    Prop where
  det : A.det ^ 4 = κ ^ 8
  null : matrixDef_668 M Ω = κ • s.null W
  gradient : ∀ e j, matrixDef_900 {j} M Ω 0 e = κ * s.phase e * ∑ i, matrixDef_900 {i} M W 0 (s.map e) * A i j
  harmonic : ∀ c P, mvpolyPolyDef_22 Ω c P = κ ^ 2 * s.phase c.1 * s.phase c.2 *
    mvpolyPolyDef_22 W (s.map c.1, s.map c.2) (aeval (fun j => ∑ i, X i * C (A i j)) P)

def PolynomialRingsNs1266 : Prop := ∀ g M, 0 < M → 4 ∣ M → ∀ T : CoreArithmeticNs194 (Fin g), ∃ (s : CoreArithmeticNs160 g M)
  (π : Equiv.Perm (MatrixStruct28 g M)), (∀ e, (π e).1 = s.map e.1) ∧
    ∀ Ω W κ, Siegel Ω → Siegel W → T.MatrixLinearNs1850 Ω W κ → ∃ A, MatrixLinearNs2306 s Ω W κ A

def CombinatoricsGraphNs1002 : Prop := ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M),
  Siegel τ → IsLinearMap ℂ (mvpolyPolyDef_22 τ c) ∧ ∀ (ι : Type) [DecidableEq ι] (s : Finset ι) (l : ι → Fin g),
    mvpolyPolyDef_22 τ c (∏ i ∈ s, X (l i)) = ∑ t ∈ s.powerset, Complex.I ^ (s \ t).card *
      (matrixDef_900 (t.val.map l) M τ 0 c.1 * matrixDef_900 ((s \ t).val.map l) M τ 0 c.2)

section Vector
variable (M) {δ : Type} (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ)

def IsAbelianHeightsExistsPred164 (k : ℕ) : Prop := ∀ T : CoreArithmeticNs194 (Fin g), ∃ (s : CoreArithmeticNs160 g M) (π : Equiv.Perm δ) (ζ : δ → ℂ),
  (∀ j, ζ j ^ (4 * M ^ 2) = 1) ∧ ∀ Ω W κ, Siegel Ω → Siegel W → T.MatrixLinearNs1850 Ω W κ →
    matrixDef_668 M Ω = κ • s.null W ∧ ∀ j, Φ Ω j ^ 4 = κ ^ (4 * k) * (ζ j * Φ W (π j)) ^ 4

structure NormAbsStruct [Fintype δ] (n A : ℕ) : Prop where
  pos : 0 < n
  card_le : card δ ≤ A
  combinatorics_graph_exists_lem_66 : ∀ j, CombinatoricsGraphNs868 {ξ | Siegel (matrixSumDef M ξ)} A fun ξ => n * Φ (matrixSumDef M ξ) j
  norm_le : ∀ Ω, Siegel Ω → MatrixLinearNs242 (1 / (4 * (g + 1)! : ℕ)) Ω → ∀ j, ‖n * Φ Ω j‖ ≤ A

def IsMatrixExpNormExistsPred10 (r : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∀ Ω, CombinatoricsGraphNs10 Ω → ∃ j, c * Real.exp (-(r * CoreArithmeticNs2522.matrixSumMatrixDef_2 Ω)) ≤ ‖Φ Ω j‖
end Vector

def IsMatrixMatrixLePred12 (P : ∀ (g _ _ _ _ : ℕ) (δ : Type) [Fintype δ], (Matrix (Fin g) (Fin g) ℂ → δ → ℂ) → Prop) : Prop :=
  ∀ (g M k n A : ℕ) (δ : Type) [Fintype δ] (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ), coreArithmeticDef_1530 g ≤ M → 4 ∣ M → 0 < k →
    IsAbelianHeightsExistsPred164 M Φ k → NormAbsStruct M Φ n A → P g M k n A δ Φ

def matrixDef_550 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (E : Fin g → MatrixStruct28 g M) : ℂ :=
  matrixDetMatrixDef_14 M τ (Subtype.val ∘ E)

variable (G : ℕ → ℕ)

def IsAbelianHeightsExistsPred40 : Prop := IsMatrixMatrixLePred12 fun g M k n A δ _ Φ => ∃ (S : Type) (_ : Fintype S)
  (X : CombinatoricsGraphNs98 (Sym2 (Fin g)) (CoreArithmeticNs3768 g M) Unit δ S (4 * k) 0), X.Sized2 (G (g + M + A)) ∧
    (∀ χ, PolynomialRingsNs452 χ → X.IsExpNormExistsPred4 χ (Real.pi / (32 * (g + 1)!))) ∧ (∀ r, IsMatrixExpNormExistsPred10 Φ r → X.ConvexMeasureConeNs24 (4 * r)) ∧
    (∀ s ξ, X.fibre s ξ = 1) ∧ X.denominator = 0 ∧ ∃ s, ∀ Ω, Siegel Ω → ∃ ξ ∈ X.domain,
      X.base s ξ = matrixDef_668 M Ω ∧ X.form s ξ = fun j => (n * Φ Ω j) ^ 4

def IsLogHeightFinrankExistsPred14 : Prop := IsMatrixMatrixLePred12 fun g M k _ A δ _ Φ => ∀ τ, Siegel τ → ∀ (L : Type) [Field L] [NumberField L]
  (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L), IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y →
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ) (w : δ → L'),
      i'.comp (algebraMap L L') = i ∧ IsAbelianHeightsExistsPred10 i' (Φ τ) w ∧
        abelianHeightsDef_280 L w ≤ (k + 1) * logHeight y + G (g + M + k + A) * finrank ℚ L

def IsLogHeightFinrankNeZeroPred6 : Prop := IsMatrixMatrixLePred12 fun g M k _ A δ _ Φ => ∀ (e : ℕ) (r : ℝ), IsMatrixExpNormExistsPred10 Φ r →
  4 ^ g * (e + 1) * (4 * r) < Real.pi / (32 * (g + 1)!) → ∀ τ, Siegel τ → Φ τ ≠ 0 ∧ ∀ (L : Type) [Field L]
    [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L) (w : δ → L), IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y →
      IsAbelianHeightsExistsPred10 i (Φ τ) w →
        (k - 1 / (e + 1 : ℝ)) * logHeight y ≤ logHeight w + G (g + M + k + A + e) * finrank ℚ L

def IsAbelianHeightsLtPred : Prop := ∀ g M, 0 < M → 4 ∣ M → IsAbelianHeightsExistsPred164 M (matrixDef_550 (g := g) M) (g + 2) ∧
  ∀ s D, IsAbelianHeightsExistsPred164 M (fun τ => matrixDef_238 (g := g) (M := M) (s := s) (D := D) τ) (D * (g + 1) + 2 * s)

def IsAbelianHeightsLtPred16 : Prop := ∀ g M, 0 < M → NormAbsStruct M (matrixDef_550 (g := g) M) (M ^ g) (G (g + M)) ∧
  ∀ s D, NormAbsStruct M (fun τ => matrixDef_238 (g := g) (M := M) (s := s) (D := D) τ) (M ^ (g * D)) (G (g + M + s + D))

def CombinatoricsGraphNs1098 (N : ℕ → ℕ) : Prop := ∀ g M, N g ≤ M → 4 ∣ M → IsMatrixExpNormExistsPred10 (matrixDef_550 (g := g) M) (N g / M ^ 2)

def abelianHeightsDef_54 (M₁ : ℕ → ℕ → ℕ) (N : ℕ → ℕ) (g n : ℕ) : ℕ :=
  M₁ g n * (4 * (coreArithmeticDef_1530 g + 128 * 4 ^ g * (n + 1) * (g + 1)! * N g))

def CombinatoricsGraphNs492 : Prop := ∀ G G', Lift G G' → IsAbelianHeightsExistsPred40 G'
def ArtinGaloisNs2118 : Prop := ∀ G G', Lift G G' → IsAbelianHeightsExistsPred40 G → IsLogHeightFinrankExistsPred14 G'
def AbelianHeightsNs504 : Prop := ∀ G G', Lift G G' → IsAbelianHeightsExistsPred40 G → IsLogHeightFinrankNeZeroPred6 G'
def CombinatoricsGraphNs984 : Prop := PolynomialRingsNs1266 → CombinatoricsGraphNs1002 → IsAbelianHeightsLtPred
def PolynomialRingsNs968 : Prop := CombinatoricsGraphNs1002 → ∀ G G', Lift G G' → IsAbelianHeightsLtPred16 G'
def AbelianHeightsNs344 : Prop := CombinatoricsGraphNs492 → ArtinGaloisNs2118 → AbelianHeightsNs504 → IsAbelianHeightsLtPred →
  (∀ G G', Lift G G' → IsAbelianHeightsLtPred16 G') → ∀ M₁ N, PolynomialRingsNs312 M₁ → CombinatoricsGraphNs1098 N →
    IsWittSubspaceEqPred2 (abelianHeightsDef_54 M₁ N)

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
