import Proofs.PolynomialRings.PolynomialRingsNs340PolynomialRingsStruct210

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.PolynomialRingsNs340
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]

def IsSuppLePred2 (n k : ℕ) (τ : ι → ℝ) : PolynomialRingsStruct210 ι φ s → ℝ
  | Sum.inl l => mvpolyPolyDef_696 n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def wittSubspaceDef_796 (n : ℕ) (hn : 0 < n) : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct210 ι φ s => n) := ⟨(polynomialRingsDef_282, 0), hn⟩

def absDef_540 (n k : ℕ) (τ : ι → ℝ) : PolynomialRingsStruct210 ι φ s → ℕ
  | Sum.inl l => mvpolyPolyDef_696 n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def matrixDef_272 (n k : ℕ) (τ : ι → ℝ) (a : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct210 ι φ s => n)) : ℕ :=
  Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct210 ι φ s => n) =>
    absDef_540 n k τ v.1.1 * p ^ v.1.2) a

def wittSubspaceDef_804 (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (N : ℕ)
    (F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n)) : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n) :=
  ∑ a ∈ F.support,
    monomial (a + Finsupp.single (wittSubspaceDef_796 n hn) (N - matrixDef_272 p n k τ a)) (F.coeff a)

def wittSubspaceDef_532 (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (E : ℕ)
    (F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n)) : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n) :=
  wittSubspaceDef_804 p K n k hn τ (p ^ (n - 1) * E) F

def IsWittLtPred2 (n : ℕ) : WittVector p (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n)) :=
  WittVector.mk p fun j => if h : 0 < j ∧ j < n then X ⟨(polynomialRingsDef_282, j), h.2⟩ else 0

def wittSumDef (n m : ℕ) : WittVector p (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n)) :=
  ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((m + i - 1).choose i : ℤ) : ℤ) : WittVector p _) *
    IsWittLtPred2 (ι := ι) (φ := φ) (s := s) p K n ^ i

def mvpolyPolyDef_1212 (n k : ℕ) (τ : ι → ℝ) :
    CoreArithmeticNs16 K (fun _ : ι => n) →ₐ[K] CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n) :=
  ev K (fun _ : ι => n) (fun l =>
    threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct210 ι φ s => n) K (Sum.inl l) *
      wittSumDef p K n (mvpolyPolyDef_696 n k τ l))

def mvpolyPolyDef_168 (n k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℕ := ⌈(polynomialRingsDef_386 n k : ℝ) * γ j⌉₊ + n * k

def mvpolyPolyDef_948 (n : ℕ) (ρ : κ → MvPolynomial ι ℤ) :
    ArtinGaloisNs1088 p κ (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n) :=
  fun i => aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ i)

def mvpolyPolyDef_1252 (n : ℕ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) :
    ℕ → φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n :=
  fun j f => IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f

def mvpolyPolyDef_568 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) :
    ArtinGaloisNs1088 p (PolynomialRingsStruct410 κ φ s) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct210 ι φ s => n) :=
  fun i => aeval (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct210 ι φ s => n) (MatrixLinearNs370.AlgClosureLoc6 p))
    (mvpolyPolyAbsDef_20 n k τ ρ u i)

def wittSubspaceDef_396 (n : ℕ) (g : ℕ → φ → ℕ) :
    ℕ → φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct210 ι φ s => n :=
  fun j f => IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (X (IsMvpolyPolyLtPred26 s j f))) ^ g j f

end

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

def mvpolyPolyDef_922 (n k : ℕ) (τ : ι → ℝ) (N : ℕ) :
    Submodule K (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n)) :=
  restrictSupport K {a | matrixDef_272 p n k τ a ≤ N}

def submoduleDef_56 (n k : ℕ) (τ : ι → ℝ) (N : ℕ) :
    Submodule K (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n)) :=
  restrictSupport K {a | matrixDef_272 p n k τ a = N}

open Classical in
def mvpolyPolyDef_462 (n : ℕ) (hn : 0 < n) :
    CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n) →ₐ[K] CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n) :=
  aeval fun v => if v = wittSubspaceDef_796 n hn then 1 else X v

def absDef_254 : PolynomialRingsStruct210 ι φ s → ℝ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0

def absDef_502 (n : ℕ) (hn : 0 < n) : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n) :=
  X (wittSubspaceDef_796 n hn) ^ p ^ (n - 1)

def absDef_486 (n : ℕ) : ArtinGaloisNs1088 p (PolynomialRingsStruct210 ι φ s) (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n))
  | Sum.inr (Sum.inl _) => 1 + IsWittLtPred2 p K n
  | l => threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct210 ι φ s => n) K l

end

def wittSubspaceDef_180 (n k : ℕ) : ℕ := 3 * polynomialRingsDef_386 n k * k ^ 3

end ExplicitBounds.PolynomialRingsNs340
