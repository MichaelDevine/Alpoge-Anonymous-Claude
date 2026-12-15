import Proofs.WittSubspace.WittSubspaceNs908WittTeichmullerPrime

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 PolynomialRingsStruct392 coreArithmeticDef_1746 polynomialRingsDef_220 polynomialRingsDef_772 ackermannBound polynomialRingsDef_150 polynomialRingsDef_1130 absDef_50 mvpolyPolyDef_390 polynomialRingsDef_592 absDef_130 wittDef wittSubspaceDef_96 IsSubmoduleAbsLtPred WittSubspaceHomNs PrimeStruct134 PrimeStruct24 IsWittPrimeSuppEqZeroPred MatrixLinearNs1910
  wittSubspaceDef_510 wittSumDef_2 absDef_464 polynomial_rings_eq_of_mvpoly_poly_lem_1040 absDef_500)

section
variable (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ)
def wittMvpolyPolyDef_66 (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n) :=
  fun i => eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ i)
def mvpolyPolyDef_288 (u : ℕ → ι) (g : ℕ → ℕ) : ℕ → Unit → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n :=
  fun j _ => IsPolynomialRingsExistsPred102 p _ _ (X (u j)) ^ g j
end

def IsSuppTotDegMvpolyLePred {ι κ : Type} (n k : ℕ) (τ : ι → ℝ) {R : Type} [CommSemiring R] (ρ : κ → MvPolynomial ι R) (E : κ → ℕ) : Prop :=
  ∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (ackermannBound n k τ) a ≤ E i) ∧ E i ≤ (n + 1) * k ^ 3

def MvpolyPolyPrimeStruct30 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    IsSuppTotDegMvpolyLePred n k τ ρ E →
  ∀ i < s, ∀ P ∈ ConstantTuple.submodulePrimeDef_4 p n k (wittMvpolyPolyDef_66 p n ρ) τ γ (mvpolyPolyDef_288 p n u g) i,
    wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ P ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_130 n k τ) (MatrixLinearNs1910 n k γ i) ∧
    wittDef p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ (MatrixLinearNs1910 n k γ i) (wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ P) ∈
      null p (MatrixLinearNs370.AlgClosureLoc6 p) n (polynomialRingsDef_150 k) (wittMvpolyPolyDef_66 p n (relativeLogHeight n k τ E ρ u)) (polynomialRingsDef_928 n k τ u) (polynomialRingsDef_592 k γ)
        (mvpolyPolyDef_288 p n (mvpolyPolyDef_1218 s) g) (i + 1)

def WittSubspaceNs1182 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (ackermannBound n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (WittVector.map (wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ).toRingHom (wittMvpolyPolyDef_66 p n ρ i)).coeff j =
    (wittSumDef_2 (ι := ι) (φ := Unit) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n (E i) *
      eval₂ (WittVector.map C) (absDef_464 p (MatrixLinearNs370.AlgClosureLoc6 p) n) (mvpolyPolySuppDef_24 (s := s) (ackermannBound n k τ) (E i) (ρ i))).coeff j ∧
  polynomial_rings_eq_of_mvpoly_poly_lem_1040 (MatrixLinearNs370.AlgClosureLoc6 p) n hn ((wittMvpolyPolyDef_66 p n (relativeLogHeight (s := s) n k τ E ρ u) (Sum.inl i)).coeff j) =
    (eval₂ (WittVector.map C) (absDef_464 p (MatrixLinearNs370.AlgClosureLoc6 p) n) (mvpolyPolySuppDef_24 (s := s) (ackermannBound n k τ) (E i) (ρ i))).coeff j

def WittSubspaceNs1192 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (ackermannBound n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (wittMvpolyPolyDef_66 p n (relativeLogHeight (s := s) n k τ E ρ u) (Sum.inl i)).coeff j ∈ IsSubmoduleAbsLtPred p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ (E i * p ^ j)

def MvpolyPolyPrimeStruct28 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → IsSuppTotDegMvpolyLePred n k τ ρ E →
  ∀ c ∈ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k (wittMvpolyPolyDef_66 p n ρ), ∀ A ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 k,
    wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ (c * A) ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_130 n k τ) (wittSubspaceDef_510 n k) ∧
    wittDef p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ (wittSubspaceDef_510 n k) (wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ (c * A)) ∈
      submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n (polynomialRingsDef_150 k) (wittMvpolyPolyDef_66 p n (relativeLogHeight n k τ E ρ u)) * IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 (2 * (wittSubspaceDef_510 n k : ℝ))

def IsWittSubspaceEqPred974 : Prop := WittSubspaceHomNs → PrimeStruct134 → PrimeStruct24 → IsWittPrimeSuppEqZeroPred → WittSubspaceNs1182 → WittSubspaceNs1192 → MvpolyPolyPrimeStruct28

def MatrixLinearNs1528 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, g j ≤ k → ∀ A ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 k,
    wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ (mvpolyPolyDef_288 p n u g j () * A) ∈
      IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_130 n k τ) (wittSubspaceDef_510 n k) ∧
    wittDef p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ (wittSubspaceDef_510 n k) (wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ (mvpolyPolyDef_288 p n u g j () * A)) ∈
      (Submodule.span _ {mvpolyPolyDef_288 p n (mvpolyPolyDef_1218 (ι := ι) s) g j ()} ⊔
        submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n (polynomialRingsDef_150 k) (wittMvpolyPolyDef_66 p n (relativeLogHeight n k τ E ρ u))) * IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 (2 * (wittSubspaceDef_510 n k : ℝ))

def MvpolyPolyPrimeStruct38 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), 1 ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (E : κ → ℕ) (j : Fin s),
  ((wittMvpolyPolyDef_66 p n (relativeLogHeight n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) ∈
      submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n (polynomialRingsDef_150 k) (wittMvpolyPolyDef_66 p n (relativeLogHeight n k τ E ρ u)) ∧
  ∀ a G : ℕ, ∃ α β γ : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct44 ι Unit s => n),
    α ∈ IsSubmoduleAbsLePred p _ _ 1 (2 * (a + G)) ∧ β ∈ IsSubmoduleAbsLePred p _ _ 1 (2 * (a + G)) ∧ γ ∈ IsSubmoduleAbsLePred p _ _ 1 (2 * (a + G)) ∧
    1 = absDef_500 p _ n hn ^ a * α + IsPolynomialRingsExistsPred102 p _ _ (X (polynomialRingsDef_220 j () 0)) ^ G * β +
      ((wittMvpolyPolyDef_66 p n (relativeLogHeight n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) * γ

def WittSubspaceStruct250 : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ), 0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
  (∀ l, (ackermannBound n k τ l : ℝ) ≤ polynomialRingsDef_772 n k * τ l + 1 ∧ ackermannBound n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ i < s, (polynomialRingsDef_772 n k : ℝ) * γ i + n * k ≤ MatrixLinearNs1910 n k γ i ∧ n * k + MatrixLinearNs1910 n k γ i ≤ wittSubspaceDef_510 n k ∧ absDef_50 n k * MatrixLinearNs1910 n k γ i ≤ polynomialRingsDef_592 k γ i) ∧
  4 * wittSubspaceDef_510 n k + 2 * k ≤ polynomialRingsDef_150 k

def IsWittSubspaceEqPred368 : Prop := WittSubspaceHomNs → PrimeStruct134 → MvpolyPolyPrimeStruct28 → MatrixLinearNs1528 → MvpolyPolyPrimeStruct38 → WittSubspaceStruct250 → MvpolyPolyPrimeStruct30

def MatrixLinearNs2436 : Prop := MvpolyPolyPrimeStruct30 → PrimeStruct22 → MvpolyPolyPrimeStruct8

end Arithmetic2.AllDegreesForm.WittSubspaceNs908
