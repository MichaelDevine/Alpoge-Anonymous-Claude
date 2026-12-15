module
public import Proofs.ArtinGalois.WittSubspaceNs1056MatrixLinear134

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.WittSubspaceNs82

def ArtinGaloisNs2116 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m k : ℕ)
    (ρ : Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)) (j : Fin 5), 1 ≤ k →
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (map (mvpolyPolyDef_18 p K m) (ρ j)) ∈ submoduleDef_232 p K r m k ρ

def WittSubspaceNs1074 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m k : ℕ)
    (ρ : Fin d → Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)) (i : Fin d),
    (submoduleDef_232 p K r m k (ρ i)).map (matrixLinearDef_244 p K d r m i).toLinearMap ≤ submoduleDef_148 p K d r m k ρ ∧
    (∀ f : MvPolynomial (CoreArithmeticNs2806 r) K,
      matrixLinearDef_244 p K d r m i (IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K f) = IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d r m) K (rename (fun y => (y, i)) f)) ∧
    ∀ (τ : CoreArithmeticNs2806 r → ℝ) (x : ℝ) (Q : CoreArithmeticNs16 K (matrixLinearDef_134 r m)), Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K τ x →
      matrixLinearDef_244 p K d r m i Q ∈ IsSubmoduleAbsLePred p (wittSubspaceDef_56 d r m) K (fun y => τ y.1) x

def PolynomialRingsNs166 : Prop :=
  ∀ (K : Type) [Field K] (d r : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ) (c : K) (i : Fin d),
    h i ≠ 0 → (h i).IsHomogeneous (δ i) → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (CoreArithmeticNs2806 r × Fin d) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ i ∧ Q₃.totalDegree ≤ 2 * G + δ i ∧
      C c ^ G * X (CoreArithmeticNs2806.coreArithmeticDef_472, i) ^ δ i =
        mvpolyPolyMvpolyDef_162 K d r h i * Q₁ + X (CoreArithmeticNs2806.coreArithmeticDef_472, i) ^ G * Q₂ + mvpolyPolyDef_144 K d r c i * Q₃

def PolynomialRingsNs1636 : Prop :=
  ∀ (K : Type) [Field K] (d r val_ne_zero_lem_8 : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ),
    IsMvpolyPolyProdLePred K d r val_ne_zero_lem_8 E h δ d = ∏ i, X (CoreArithmeticNs2806.coreArithmeticDef_472, i) ^ mvpolyPolySumDef_84 d val_ne_zero_lem_8 E δ i

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
