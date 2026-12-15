import Proofs.PolynomialRings.PolynomialRingsNs1018PolynomialRingsNs10Part2
import Proofs.PolynomialRings.EConstantM
import Proofs.MatrixLinear.ConstantTupleSubmodulePrime4

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple.PolynomialRingsNs1018
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)
open Arithmetic2.E

variable [PolynomialRingsNs10]

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def IsPolynomialRingsLePred62 (x : CoreArithmeticNs30 ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + polynomialRingsDef_244 k / k ≤ absDef_454 x l ∧ (absDef_454 x l : ℝ) ≤ τ l + polynomialRingsDef_244 k / k + 3 / PolynomialRingsNs10.sz k) ∧
  (∀ i : Fin s, γ i + 2 * polynomialRingsDef_244 k ≤ polynomialRingsDef_682 x i)

open Classical in
def HeightGap (x : CoreArithmeticNs30 ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, polynomialRingsDef_222 k s (i + 1) (polynomialRingsDef_682 x i) + mvpoly_poly_coeff_le_lem_92 k s (i + 1) * polynomialRingsDef_244 k ≤
      ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * polynomialRingsDef_214 k s (i + 1) (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * polynomialRingsDef_214 k s (i + 1) (x.2.2.1 i f) ≤ mvpoly_poly_coeff_le_lem_92 k s (i + 1) * (k : ℝ) ^ 2 / 3)
end

def CardStruct128 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → ConvexMeasureConeNs24 ι κ φ n s k →
  k < PolynomialRingsNs10.sz k ∧ ∀ x : CoreArithmeticNs30 ι φ s k, (polynomialRingsDef_1060 ι κ φ n s k x).MatrixLinearNs126

def CardSumStruct16 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ), Fintype.card ι ≤ k →
    Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (core_arithmetic_eq_lem_9948 : ℕ → φ → ℝ),
      (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ core_arithmetic_eq_lem_9948 j f ∧ core_arithmetic_eq_lem_9948 j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f,
        g j f * core_arithmetic_eq_lem_9948 j f) →
    ∃ x : CoreArithmeticNs30 ι φ s k, IsPolynomialRingsLePred62 x g τ γ ∧ HeightGap x (fun i f => core_arithmetic_eq_lem_9948 i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (PolynomialRingsNs10.sz k : ℝ) ≤ core_arithmetic_eq_lem_9948 i f)

def PrimeCardStruct2 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CoreArithmeticNs30 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ),
    IsPolynomialRingsLePred62 x g τ γ → (PolynomialRingsNs10.sz k : ℝ) ≤ N →
        ∀ (i : Fin s) (m : ℕ) (P : Fin m → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n)),
    (m : ℝ) ≤ mvpoly_poly_coeff_le_lem_92 k s (i + 1) * N → (∀ a, P a ∈ IsSubmoduleAbsLePred p _ _ 1 k ⊓ IsSubmoduleAbsLePred p _ _ τ (γ i)) →
    ∀ R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s),
        R ∈ IsSubmoduleAbsLePred p _ _ (wittSubspaceDef_564 (IsAbsLePred118 κ i)) (polynomialRingsDef_974 k s (i + 1) * N) →
      (∏ a, IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        IsSubmoduleAbsLtPred2 p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (fun l => (polynomialRingsDef_1220 κ x i l : ℝ))
                (polynomialRingsDef_222 k s (i + 1) (polynomialRingsDef_682 x i) * N)

def PolynomialRingsStruct70 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (x : CoreArithmeticNs30 ι φ s k), 1 ≤ k →
  ∀ l, (polynomialRingsDef_1060 ι κ φ n s k x).τ l ≤ 1

end Arithmetic2.ConstantTuple.PolynomialRingsNs1018
