import Proofs.WittSubspace.WittSubspaceNs908Abs130

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
def IsSubmoduleAbsLePred12 (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) :=
  restrictSupport K {a | IsWittSubspaceLePred124 p n k τ a ≤ N}
def IsSubmoduleAbsLtPred (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) :=
  restrictSupport K {a | IsWittSubspaceLePred124 p n k τ a = N}
open Classical in
def polynomial_rings_eq_of_mvpoly_poly_lem_1040 (n : ℕ) (hn : 0 < n) : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n) →ₐ[K] CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n) :=
  aeval fun v => if v = absDef_12 n hn then 1 else X v
def absDef_76 : PolynomialRingsStruct44 ι φ s → ℝ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0
def absDef_500 (n : ℕ) (hn : 0 < n) : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n) := X (absDef_12 n hn) ^ p ^ (n - 1)
def absDef_464 (n : ℕ) : ArtinGaloisNs1088 p (PolynomialRingsStruct44 ι φ s) (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n))
  | Sum.inr (Sum.inl u) => 1 + IsWittLtPred4 p K n
  | l => threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) K l
end

def wittSubspaceDef_510 (n k : ℕ) : ℕ := 3 * polynomialRingsDef_772 n k * k ^ 3

def WittSubspaceHomNs : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (N N' : ℕ) (F G : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)),
  (F ∈ IsSubmoduleAbsLePred12 p K n k τ N → G ∈ IsSubmoduleAbsLePred12 p K n k τ N' → ConvexMeasureNs2026 p K n k hn τ (N + N') (F * G) = ConvexMeasureNs2026 p K n k hn τ N F * ConvexMeasureNs2026 p K n k hn τ N' G) ∧
  ConvexMeasureNs2026 (ι := ι) (φ := φ) (s := s) p K n k hn τ N' 1 = X (absDef_12 n hn) ^ N' ∧
  ConvexMeasureNs2026 p K n k hn τ N (F + G) = ConvexMeasureNs2026 p K n k hn τ N F + ConvexMeasureNs2026 p K n k hn τ N G ∧
  (∀ c : K, ConvexMeasureNs2026 p K n k hn τ N (c • F) = c • ConvexMeasureNs2026 p K n k hn τ N F) ∧
  (F ∈ IsSubmoduleAbsLePred12 p K n k τ N → ConvexMeasureNs2026 p K n k hn τ N F ∈ IsSubmoduleAbsLtPred p K n k τ N) ∧
  (∀ d : ℝ, F ∈ IsSubmoduleAbsLePred p _ K 1 d → ConvexMeasureNs2026 p K n k hn τ N F ∈ IsSubmoduleAbsLePred p _ K 1 (d + N / (p : ℝ) ^ (n - 1))) ∧
  (∀ d : ℝ, F ∈ IsSubmoduleAbsLePred p _ K (absDef_76 (ι := ι) (φ := φ) (s := s)) d → ConvexMeasureNs2026 p K n k hn τ N F ∈ IsSubmoduleAbsLePred p _ K absDef_76 d) ∧
  (∀ E : ℕ, F ∈ IsSubmoduleAbsLePred p _ K (absDef_130 n k τ) E ↔ F ∈ IsSubmoduleAbsLePred12 p K n k τ (p ^ (n - 1) * E)) ∧
  (G ∈ IsSubmoduleAbsLtPred p K n k τ N → ConvexMeasureNs2026 p K n k hn τ N (polynomial_rings_eq_of_mvpoly_poly_lem_1040 K n hn G) = G)

def PrimeStruct134 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (P : CoreArithmeticNs16 K (fun _ : ι => n)),
  wittSubspaceDef_96 (s := s) (φ := φ) p K n k τ P ∈ restrictSupport K {a | a (absDef_12 n hn) = 0} ∧
  wittSubspaceDef_96 (s := s) (φ := φ) p K n k τ P ∈ IsSubmoduleAbsLePred p _ K absDef_76 0 ∧
  (∀ d e : ℝ, P ∈ IsSubmoduleAbsLePred p _ K 1 d → P ∈ IsSubmoduleAbsLePred p _ K (fun l => (ackermannBound n k τ l : ℝ)) e →
    wittSubspaceDef_96 (s := s) (φ := φ) p K n k τ P ∈ IsSubmoduleAbsLePred p _ K (absDef_130 n k τ) (e + (n - 1) * d) ∧
    wittSubspaceDef_96 (s := s) (φ := φ) p K n k τ P ∈ IsSubmoduleAbsLePred p _ K 1 (n * d)) ∧
  ∀ U : MvPolynomial ι ℤ, wittSubspaceDef_96 (s := s) (φ := φ) p K n k τ (IsPolynomialRingsExistsPred102 p _ K (MvPolynomial.map (Int.castRingHom K) U)) =
    IsPolynomialRingsExistsPred102 p _ K (MvPolynomial.map (Int.castRingHom K) (rename (Sum.inl : ι → PolynomialRingsStruct44 ι φ s) U))

def WittMvpolyPolyStruct10 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
  (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : κ), ∀ j < n,
  (WittVector.map (wittSubspaceDef_96 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ).toRingHom (mvpolyPolyMvpolyDef_216 p n ρ i)).coeff j =
    (wittSumDef_2 p (MatrixLinearNs370.AlgClosureLoc6 p) n (mvpolyPolySuppDef_14 (ackermannBound n k τ) (ρ i)) *
      aeval (absDef_464 p (MatrixLinearNs370.AlgClosureLoc6 p) n) (hom (s := s) (ackermannBound n k τ) (mvpolyPolySuppDef_14 (ackermannBound n k τ) (ρ i)) (ρ i))).coeff j ∧
  polynomial_rings_eq_of_mvpoly_poly_lem_1040 (MatrixLinearNs370.AlgClosureLoc6 p) n hn ((mvpolyPolyDef_494 (s := s) p n k τ ρ u (Sum.inl i)).coeff j) =
    (aeval (absDef_464 p (MatrixLinearNs370.AlgClosureLoc6 p) n) (hom (s := s) (ackermannBound n k τ) (mvpolyPolySuppDef_14 (ackermannBound n k τ) (ρ i)) (ρ i))).coeff j

def MvpolyPolyPrimeStruct44 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (τ : ι → ℝ)
  (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : κ), ∀ j < n,
  (mvpolyPolyDef_494 (s := s) p n k τ ρ u (Sum.inl i)).coeff j ∈ IsSubmoduleAbsLtPred p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ (mvpolyPolySuppDef_14 (ackermannBound n k τ) (ρ i) * p ^ j)

def MvpolyPolyPrimeStruct48 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime],
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  ∀ c ∈ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyMvpolyDef_216 p n ρ), ∀ A ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 k,
    wittSubspaceDef_96 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ (c * A) ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_130 n k τ) (wittSubspaceDef_510 n k) ∧
    wittDef p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ (wittSubspaceDef_510 n k) (wittSubspaceDef_96 (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ (c * A)) ∈
      submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n (polynomialRingsDef_150 k) (mvpolyPolyDef_494 (s := s) p n k τ ρ u) * IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 (2 * (wittSubspaceDef_510 n k : ℝ))

def PrimeStruct24 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (IsCoreArithmeticLePred110 : ℕ), ∀ j < n,
  (wittSumDef_2 (ι := ι) (φ := φ) (s := s) p K n IsCoreArithmeticLePred110).coeff j ∈ IsSubmoduleAbsLePred12 p K n k τ ((n - 1) * p ^ j) ⊓
    restrictSupport K {a : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι φ s => n) | ∀ v, a v ≠ 0 → v.1.1 = coreArithmeticDef_1746 ∧ 0 < v.1.2}

def IsWittPrimeSuppEqZeroPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : ℕ), ∀ a ∈ (WittVector.wittMul p j).support, ∀ b : Fin 2,
  (∑ i ∈ Finset.range (j + 1), a (b, i) * p ^ i = p ^ j) ∧ ∀ i, j < i → a (b, i) = 0

def IsWittSubspaceEqPred482 : Prop := WittSubspaceHomNs → PrimeStruct134 → PrimeStruct24 → IsWittPrimeSuppEqZeroPred → WittMvpolyPolyStruct10 → MvpolyPolyPrimeStruct44 → MvpolyPolyPrimeStruct48

def ValStruct60 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (p : ℕ) [Fact p.Prime],
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, ∀ f, (u j f).totalDegree ≤ k → g j f ≤ k → ∀ A ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 k,
    wittSubspaceDef_96 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ (mvpolyPolyMvpolyDef_430 p n u g j f * A) ∈
      IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_130 n k τ) (wittSubspaceDef_510 n k) ∧
    wittDef p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ (wittSubspaceDef_510 n k) (wittSubspaceDef_96 (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ (mvpolyPolyMvpolyDef_430 p n u g j f * A)) ∈
      (Submodule.span _ {mvpolyPolyDef_304 (s := s) p n g j f} ⊔ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n (polynomialRingsDef_150 k) (mvpolyPolyDef_494 (s := s) p n k τ ρ u)) *
        IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 (2 * (wittSubspaceDef_510 n k : ℝ))

def MvpolyPolyPrimeStruct54 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (j : Fin s) (f : φ)
  (a G : ℕ), ∃ α β γ : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct44 ι φ s => n),
    α ∈ IsSubmoduleAbsLePred p _ _ 1 (2 * (a + G)) ∧ β ∈ IsSubmoduleAbsLePred p _ _ 1 (2 * (a + G)) ∧ γ ∈ IsSubmoduleAbsLePred p _ _ 1 (2 * (a + G)) ∧
    1 = absDef_500 p _ n hn ^ a * α + IsPolynomialRingsExistsPred102 p _ _ (X (polynomialRingsDef_220 j f 0)) ^ G * β +
      ((mvpolyPolyDef_494 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) * γ

def MvpolyPolyPrimeStruct : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), 0 < n → 1 ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : PolynomialRingsStruct392 κ φ s),
  ((mvpolyPolyDef_494 (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) =
      IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (MvPolynomial.map (Int.castRingHom _) (mvpolyPolyAbsDef_80 n k τ ρ u i)) ∧
    ((mvpolyPolyDef_494 (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) ∈ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n (polynomialRingsDef_150 k) (mvpolyPolyDef_494 (s := s) p n k τ ρ u)

def WittSubspaceNs268 : Prop := WittSubspaceHomNs → PrimeStruct134 → MvpolyPolyPrimeStruct → ValStruct60

def MvpolyPolyCardStruct58 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card φ ≤ k → 0 < n → n ≤ k →
  ∀ (IsAbsExistsPred382 : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ), 0 < J → ConstantTuple.IsMvpolyPolyPropPred182 s k IsAbsExistsPred382 J z ρ u g τ γ →
  (∀ l, 0 ≤ τ l ∧ (ackermannBound n k τ l : ℝ) ≤ polynomialRingsDef_772 n k * τ l + 1 ∧ ackermannBound n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ i < s, 0 ≤ γ i ∧ γ i ≤ (k : ℝ) ^ 2 / 4 ∧ (polynomialRingsDef_772 n k : ℝ) * γ i + n * k ≤ MatrixLinearNs1910 n k γ i ∧
    n * k + MatrixLinearNs1910 n k γ i ≤ wittSubspaceDef_510 n k ∧ absDef_50 n k * MatrixLinearNs1910 n k γ i ≤ polynomialRingsDef_592 k γ i) ∧
  4 * wittSubspaceDef_510 n k + 2 * k ≤ polynomialRingsDef_150 k

def IsWittSubspaceEqPred1552 : Prop := WittSubspaceHomNs → PrimeStruct134 → MvpolyPolyPrimeStruct48 → ValStruct60 → MvpolyPolyPrimeStruct54 → MvpolyPolyPrimeStruct → MvpolyPolyCardStruct58 → MvpolyPolyPrimeStruct24

end Arithmetic2.E.WittSubspaceNs908
