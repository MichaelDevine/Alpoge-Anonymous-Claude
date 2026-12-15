module
public import Proofs.PolynomialRings.AbelianHeightsAbelianHeightsNs38
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyStruct100
public import Proofs.PolynomialRings.Arithmetic2PolynomialRings1122

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2

def PrimeStruct106 (C₀ p₀ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : WittSubspaceNs72 ι) (N k T k₁ : ℕ),
    V.AbelianHeightsNs38 N → k ≤ N → T ≤ N → k₁ ≤ N → ∀ a : ℕ, 0 < a →
    ∀ (p : ℕ) [Fact p.Prime], max (p₀ N) (k' N a) < p →
      ∀ (τ : ι → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1) → ∀ (u : ι) (γ : ℝ)
        (P R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2))
        (B : V.dependent → Fin 2 → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)),
        P ∈ IsSubmoduleAbsLePred p _ _ 1 k → R ∈ IsSubmoduleAbsLePred p _ _ 1 k → P ∈ IsSubmoduleAbsLePred p _ _ τ γ → (∀ i j, B i j ∈ IsSubmoduleAbsLePred p _ _ 1 k₁) →
        V.primeDef_178 p ^ T * (P - IsPolynomialRingsExistsPred102 p _ _ (X u) * R) = ∑ i, ∑ j, B i j * (V.primePrimeDef p i).coeff j →
        ∀ z : ι → ℤ, (∀ i, eval z (V.eqn i) = 0) → ¬ (p : ℤ) ∣ eval z V.Δ →
        ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z) P ≠ 0 →
        ∃ P' ∈ null p (MatrixLinearNs370.AlgClosureLoc6 p) 2 (k' N a) (V.primePrimeDef p) τ (fun _ => a * γ + C₀ N)
            (fun _ (_ : Unit) => IsPolynomialRingsExistsPred102 p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) (X u) ^ a) 1,
          ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z) P' ≠ 0

def IsComputableExistsPred120 : Prop :=
  ∃ (C₀ p₀ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ), Computable C₀ ∧ Computable p₀ ∧ Computable₂ k' ∧
    PrimeStruct106 C₀ p₀ k'

def PrimeStruct54 (J₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : WittSubspaceNs72 ι) (N k n : ℕ), V.ArtinGaloisNs92 →
    V.AbelianHeightsNs38 N → 0 < k → k ≤ N →
    ∀ (J : ℝ) (z : ι → ℤ) (τ : ι → ℝ) (u : ι) (γ : ℝ) (M : ℤ),
      (J₀ N n : ℝ) ≤ J → (∀ l, artinGaloisDef (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
      (∀ i, eval z (V.eqn i) = 0) → 0 < z u → 0 ≤ γ → M ≠ 0 → eval z V.Δ ∣ M → artinGaloisDef M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∃ P R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2),
          P ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ R ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ P ∈ IsSubmoduleAbsLePred p _ _ τ γ ∧
          ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z) P ≠ 0 ∧
          ∀ (S : Type) [Field S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p ι S), V.IsWittSubspacePropPred52 x →
            ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x P = ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (IsPolynomialRingsExistsPred102 p _ _ (X u) * R)) →
      artinGaloisDef (z u) ≤ (γ + 1 / (n + 1 : ℝ)) * J

def IsComputableExistsPred156 : Prop := ∃ J₀ : ℕ → ℕ → ℕ, Computable₂ J₀ ∧ PrimeStruct54 J₀

def IsComputableEqPred72 : Prop :=
  ∀ B : ℕ → ℕ, Computable B → IsCardLePred14 B → IsComputableExistsPred168 → IsComputableExistsPred120 →
    IsComputableExistsPred156

end Arithmetic2.AbelianHeights
