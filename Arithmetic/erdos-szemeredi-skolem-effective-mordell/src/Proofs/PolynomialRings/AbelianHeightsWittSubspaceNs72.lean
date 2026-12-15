module
public import Proofs.CoreArithmetic.CoreCardExistsPred32

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2

structure WittSubspaceNs72 (ι : Type) [DecidableEq ι] where
  dependent : Finset ι
  eqn : dependent → MvPolynomial ι ℤ
  Δ : MvPolynomial ι ℤ
  matrix_det_dvd_fld : (Matrix.of fun i j : dependent => pderiv (j : ι) (eqn i)).det ∣ Δ

namespace WittSubspaceNs72

variable {ι : Type} [DecidableEq ι] (V : WittSubspaceNs72 ι)

def IsWittSubspacePropPred52 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (x : ArtinGaloisNs1088 p ι S) : Prop :=
  (∀ i, aeval x (V.eqn i) = 0) ∧ IsUnit ((aeval x V.Δ).coeff 0)

def primePrimeDef (p : ℕ) [Fact p.Prime] : ArtinGaloisNs1088 p V.dependent (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => 2) :=
  fun i => aeval (threeSiteGhzOrWittVar p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p)) (V.eqn i)

def primeDef_178 (p : ℕ) [Fact p.Prime] : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => 2 :=
  IsPolynomialRingsExistsPred102 p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) (map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) V.Δ)

end WittSubspaceNs72

def MvpolyPolyPrimeStruct10 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : WittSubspaceNs72 ι), ∃ T C p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ (K : Type) [Field K] [CharP K p] (f : MvPolynomial ι K),
      (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
        aeval x V.Δ ≠ 0 → aeval x f = 0) →
      ∃ c : V.dependent → MvPolynomial ι K, (∀ i, (c i).totalDegree ≤ f.totalDegree + C) ∧
        map (Int.castRingHom K) V.Δ ^ T * f = ∑ i, c i * map (Int.castRingHom K) (V.eqn i)

def PrimeStruct32 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : WittSubspaceNs72 ι) (k : ℕ), ∃ T k₁ p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ A : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2),
      A ∈ IsSubmoduleAbsLePred p _ _ 1 k →
      (∀ (S : Type) [Field S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p ι S), V.IsWittSubspacePropPred52 x →
        ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x A = 0) →
      ∃ B : V.dependent → Fin 2 → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2),
        (∀ i j, B i j ∈ IsSubmoduleAbsLePred p _ _ 1 k₁) ∧
        V.primeDef_178 p ^ T * A = ∑ i, ∑ j, B i j * (V.primePrimeDef p i).coeff j

def IsPolynomialRingsEqPred802 : Prop := MvpolyPolyPrimeStruct10 → PrimeStruct32

def PrimeStruct46 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : WittSubspaceNs72 ι) (k T k₁ : ℕ),
    ∃ (C₀ : ℝ) (p₀ : ℕ), ∀ a : ℕ, 0 < a → ∃ k' : ℕ, ∀ (p : ℕ) [Fact p.Prime], max p₀ k' < p →
      ∀ (τ : ι → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1) → ∀ (u : ι) (γ : ℝ)
        (P R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2))
        (B : V.dependent → Fin 2 → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)),
        P ∈ IsSubmoduleAbsLePred p _ _ 1 k → R ∈ IsSubmoduleAbsLePred p _ _ 1 k → P ∈ IsSubmoduleAbsLePred p _ _ τ γ → (∀ i j, B i j ∈ IsSubmoduleAbsLePred p _ _ 1 k₁) →
        V.primeDef_178 p ^ T * (P - IsPolynomialRingsExistsPred102 p _ _ (X u) * R) = ∑ i, ∑ j, B i j * (V.primePrimeDef p i).coeff j →
        ∀ z : ι → ℤ, (∀ i, eval z (V.eqn i) = 0) → ¬ (p : ℤ) ∣ eval z V.Δ →
        ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z) P ≠ 0 →
        ∃ P' ∈ null p (MatrixLinearNs370.AlgClosureLoc6 p) 2 k' (V.primePrimeDef p) τ (fun _ => a * γ + C₀)
            (fun _ (_ : Unit) => IsPolynomialRingsExistsPred102 p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) (X u) ^ a) 1,
          ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z) P' ≠ 0

def PrimeStruct66 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : WittSubspaceNs72 ι) (k : ℕ), 0 < k →
    ∀ η : ℝ, 0 < η → ∃ J₀ : ℝ, ∀ (J : ℝ) (z : ι → ℤ) (τ : ι → ℝ) (u : ι) (γ : ℝ) (M : ℤ),
      J₀ ≤ J → (∀ l, artinGaloisDef (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
      (∀ i, eval z (V.eqn i) = 0) → 0 < z u → 0 ≤ γ → M ≠ 0 → eval z V.Δ ∣ M → artinGaloisDef M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∃ P R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2),
          P ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ R ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ P ∈ IsSubmoduleAbsLePred p _ _ τ γ ∧
          ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z) P ≠ 0 ∧
          ∀ (S : Type) [Field S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p ι S), V.IsWittSubspacePropPred52 x →
            ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x P = ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (IsPolynomialRingsExistsPred102 p _ _ (X u) * R)) →
      artinGaloisDef (z u) ≤ (γ + η) * J

def IsPolynomialRingsEqPred1272 : Prop :=
  Arithmetic2.WittSubspaceWeightNs10.Core.IsCardExistsPred32 → PrimeStruct32 → PrimeStruct46 → PrimeStruct66

end Arithmetic2.AbelianHeights
