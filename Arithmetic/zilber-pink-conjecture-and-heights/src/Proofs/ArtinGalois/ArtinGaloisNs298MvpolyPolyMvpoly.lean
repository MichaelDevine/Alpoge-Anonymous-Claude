import Proofs.TensorLiouville.OptimalSubvarietiesSub

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298
open MatrixLinearNs2372 OptimalSubvarieties MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def IsMvpolyPolyMvpolyLePred2 (M : ℕ) (T : ArtinGaloisNs1088 (g + r)) : tensorLiouvilleDef_74 g r M → ℂ :=
  let t : Fin (g + r) → ℂ := Fin.addCases (fun _ => 1) fun _ => (M : ℂ)⁻¹
  co M (Matrix.of fun i j => t i * t j * T i j)
def IsMvpolyPolyLogHeightExistsPred56 (M δ D : ℕ) (H : ℝ) (V : Set (ArtinGaloisNs1088 (g + r))) : Prop :=
  ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (𝒢 : Set (MvPolynomial (tensorLiouvilleDef_74 g r M) K)), Module.finrank ℚ K ≤ D ∧
    (∀ P ∈ 𝒢, (∃ k ≤ δ, P.IsHomogeneous k) ∧ ∀ m, Height.logHeight₁ (P.coeff m) ≤ H * Module.finrank ℚ K) ∧
    V = {T ∈ absDef_574 g r | ∀ P ∈ 𝒢, aeval (IsMvpolyPolyMvpolyLePred2 M T) P = 0}
def PolynomialRingsLemmasNs (M w : ℕ) (ω : ℝ) (W : Set (ArtinGaloisNs1088 (g + r))) : Prop := ∀ c : Fin (w + 2) → tensorLiouvilleDef_74 g r M,
  ∃ (e : ℕ) (P : MvPolynomial (Fin (w + 2)) ℂ), (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ T ∈ W, eval (IsMvpolyPolyMvpolyLePred2 M T ∘ c) P = 0
def IsSubmoduleAbsExistsPred56 (Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + r))) (ω : ℝ) (S : Set (ArtinGaloisNs1088 (g + r))) : Prop :=
  ∃ (γ : IsMultiplicativeSpectrumPoint (g + r)) (𝔥 : Lie (g + r)), MatrixLinearNs1276 γ ∧ S = IsAbsExistsPred14 (IsMatrixLinearExistsPred106 Γ) (arithmeticAction γ.1 '' IsSubmoduleAbsExistsPred22 𝔥) ∧
    ∀ A ∈ 𝔥, A ∈ Submodule.span ℚ {B | B ∈ 𝔥 ∧ ∃ Z : AbelianHeightsNs14 (g + r) ℤ, B = combinatoricsGraphDef_32 Z ∧ ∀ i j, (|Z i j| : ℝ) ≤ ω}
def FewOptimal (Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + r))) (M : ℕ) (ω : ℝ) (V : Set (ArtinGaloisNs1088 (g + r))) : Prop :=
  {W | Optimal (absDef_574 g r) (IsMatrixAbsSumExistsPred4 Γ) (IsMatrixLinearExistsPred438 Γ) V W}.Finite ∧
    ({W | Optimal (absDef_574 g r) (IsMatrixAbsSumExistsPred4 Γ) (IsMatrixLinearExistsPred438 Γ) V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, Optimal (absDef_574 g r) (IsMatrixAbsSumExistsPred4 Γ) (IsMatrixLinearExistsPred438 Γ) V W → PolynomialRingsLemmasNs M (dim (absDef_574 g r) (IsMatrixAbsSumExistsPred4 Γ) W) ω W ∧
      ∃ S, IsLeast {S | IsMatrixLinearExistsPred438 Γ S ∧ W ⊆ S} S ∧ IsSubmoduleAbsExistsPred56 Γ ω S
def core_arithmetic_eq_of_matrix_lem_476 (g : ℕ) : ℕ := (ack 5 (g + 66000)).factorial
def polynomialRingsDef_1234 (g r M δ : ℕ) : ℕ := ack 5 (M + δ + 1500 * (g + r + 2) ^ 2)

def IsMvpolyPolyAbsExistsPred16 : Prop := ∀ g r M, 0 < M → core_arithmetic_eq_of_matrix_lem_476 g ∣ M → ∀ Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + r)), (∀ γ ∈ Γ, MatrixLinearNs1276 γ) →
  (∀ γ : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 γ → (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) → ∀ V, Closed2 (absDef_574 g r) (IsMatrixAbsSumExistsPred4 Γ) V →
    (∃ 𝒢 : Set (MvPolynomial (tensorLiouvilleDef_74 g r M) ℂ), (∀ P ∈ 𝒢, ∃ k, P.IsHomogeneous k) ∧
      V = {T ∈ absDef_574 g r | ∀ P ∈ 𝒢, eval (IsMvpolyPolyMvpolyLePred2 M T) P = 0}) ∧
    ∀ (δ D : ℕ) (H : ℝ), 0 ≤ H → IsMvpolyPolyLogHeightExistsPred56 M δ D H V → FewOptimal Γ M ((D + H + 2) ^ polynomialRingsDef_1234 g r M δ) V

variable {n : ℕ}
def matrixDef_298 (p : matrixLinearDef_306 g n) (t : ℂ) : ArtinGaloisNs1088 (g + (n + 1)) :=
  let z : Matrix (Fin g) (Fin (n + 1)) ℂ := Matrix.of fun i => Fin.cons (p.2.1 i) 0
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks p.1 z z.transpose
    (Matrix.diagonal (Fin.cons t fun j => Complex.log (p.2.2 j) / (Real.pi * Complex.I))))
def IsMvpolyPolyLogHeightIffPred (M δ D : ℕ) (H : ℝ) (V : Set (matrixLinearDef_306 g n)) : Prop :=
  ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (𝒢 : Set (MvPolynomial (tensorLiouvilleDef_74 g (n + 1) M) K)), Module.finrank ℚ K ≤ D ∧
    (∀ P ∈ 𝒢, (∃ k ≤ δ, P.IsHomogeneous k) ∧ ∀ m, Height.logHeight₁ (P.coeff m) ≤ H * Module.finrank ℚ K) ∧
    ∀ p ∈ convex_measure_eq_lem g n, ∀ t, p ∈ V ↔ ∀ P ∈ 𝒢, aeval (co M (matrixDef_298 p t)) P = 0
def IsMvpolyPolyExistsPred56 (M w : ℕ) (ω : ℝ) (W : Set (matrixLinearDef_306 g n)) : Prop := ∀ c : Fin (w + 3) → tensorLiouvilleDef_74 g (n + 1) M,
  ∃ (e : ℕ) (P : MvPolynomial (Fin (w + 3)) ℂ), (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ P.IsHomogeneous e ∧
    ∀ p ∈ W, ∀ t, eval (co M (matrixDef_298 p t) ∘ c) P = 0
def IsAbsExistsPred46 (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (M : ℕ) (ω : ℝ) (S : Set (matrixLinearDef_306 g n)) : Prop :=
  ∃ (𝔥 : Lie (g + (n + 1))) (N : ℕ), (N : ℝ) ≤ ω ∧ MatrixLinearNs466 𝔥 N ∧
    S = IsAbsExistsPred14 (IsMatrixLinearExistsPred542 Γ) {p ∈ convex_measure_eq_lem g n | ∃ T ∈ IsSubmoduleAbsExistsPred22 𝔥, ConvexMeasureNs1122 (co M T) (co M (matrixDef_298 p 0))}
def IsNcardAbsExistsPred34 (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (M : ℕ) (ω : ℝ) (V : Set (matrixLinearDef_306 g n)) : Prop :=
  {W | Optimal (convex_measure_eq_lem g n) (IsSubmoduleAbsSumExistsPred2 Γ n) (IsSubmoduleAbsExistsPred4 Γ) V W}.Finite ∧
    ({W | Optimal (convex_measure_eq_lem g n) (IsSubmoduleAbsSumExistsPred2 Γ n) (IsSubmoduleAbsExistsPred4 Γ) V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, Optimal (convex_measure_eq_lem g n) (IsSubmoduleAbsSumExistsPred2 Γ n) (IsSubmoduleAbsExistsPred4 Γ) V W → IsMvpolyPolyExistsPred56 M (dim (convex_measure_eq_lem g n) (IsSubmoduleAbsSumExistsPred2 Γ n) W) ω W ∧
      ∃ S, IsLeast {S | IsSubmoduleAbsExistsPred4 Γ S ∧ W ⊆ S} S ∧ IsAbsExistsPred46 Γ M ω S

def IsMvpolyPolyIffPred14 : Prop := ∀ g n M, 0 < M → core_arithmetic_eq_of_matrix_lem_476 g ∣ M → ∀ Γ : Subgroup (IsMultiplicativeSpectrumPoint g),
  (∀ γ : IsMultiplicativeSpectrumPoint g, (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) → ∀ V, Closed2 (convex_measure_eq_lem g n) (IsSubmoduleAbsSumExistsPred2 Γ n) V →
    (∃ 𝒢 : Set (MvPolynomial (tensorLiouvilleDef_74 g (n + 1) M) ℂ), (∀ P ∈ 𝒢, ∃ k, P.IsHomogeneous k) ∧
      ∀ p ∈ convex_measure_eq_lem g n, ∀ t, p ∈ V ↔ ∀ P ∈ 𝒢, eval (co M (matrixDef_298 p t)) P = 0) ∧
    ∀ (δ D : ℕ) (H : ℝ), 0 ≤ H → IsMvpolyPolyLogHeightIffPred M δ D H V → IsNcardAbsExistsPred34 Γ M ((D + H + 2) ^ polynomialRingsDef_1234 g (n + 1) M (δ + n + 1)) V
end ArtinGaloisNs298
