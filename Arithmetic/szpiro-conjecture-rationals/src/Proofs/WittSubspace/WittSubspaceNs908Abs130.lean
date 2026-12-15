import Proofs.PolynomialRings.WittSubspaceNs908CardStruct148
import Proofs.MatrixLinear.ConstantTuplePolynomialRingsLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]

def absDef_130 (n k : ℕ) (τ : ι → ℝ) : PolynomialRingsStruct44 ι φ s → ℝ
  | Sum.inl l => ackermannBound n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def absDef_12 (n : ℕ) (hn : 0 < n) : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι φ s => n) := ⟨(coreArithmeticDef_1746, 0), hn⟩

def absDef_346 (n k : ℕ) (τ : ι → ℝ) : PolynomialRingsStruct44 ι φ s → ℕ
  | Sum.inl l => ackermannBound n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def IsWittSubspaceLePred124 (n k : ℕ) (τ : ι → ℝ) (a : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι φ s => n)) : ℕ :=
  Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι φ s => n) => absDef_346 n k τ v.1.1 * p ^ v.1.2) a

def ConvexMeasureNs2026 (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (N : ℕ) (F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n) :=
  ∑ a ∈ F.support, monomial (a + Finsupp.single (absDef_12 n hn) (N - IsWittSubspaceLePred124 p n k τ a)) (F.coeff a)

def wittDef (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n) :=
  ConvexMeasureNs2026 p K n k hn τ (p ^ (n - 1) * E) F

def IsWittLtPred4 (n : ℕ) : WittVector p (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) :=
  WittVector.mk p fun j => if h : 0 < j ∧ j < n then X ⟨(coreArithmeticDef_1746, j), h.2⟩ else 0

def wittSumDef_2 (n IsCoreArithmeticLePred110 : ℕ) : WittVector p (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) :=
  ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((IsCoreArithmeticLePred110 + i - 1).choose i : ℤ) : ℤ) : WittVector p _) * IsWittLtPred4 (ι := ι) (φ := φ) (s := s) p K n ^ i

def wittSubspaceDef_96 (n k : ℕ) (τ : ι → ℝ) : CoreArithmeticNs16 K (fun _ : ι => n) →ₐ[K] CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n) :=
  ev K (fun _ : ι => n) (fun l => threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) K (Sum.inl l) * wittSumDef_2 p K n (ackermannBound n k τ l))

def MatrixLinearNs1910 (n k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℕ := ⌈(polynomialRingsDef_772 n k : ℝ) * γ j⌉₊ + n * k

def mvpolyPolyMvpolyDef_216 (n : ℕ) (ρ : κ → MvPolynomial ι ℤ) : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n) :=
  fun i => aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ i)
def mvpolyPolyMvpolyDef_430 (n : ℕ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) : ℕ → φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n :=
  fun j f => IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f
def mvpolyPolyDef_494 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    ArtinGaloisNs1088 p (PolynomialRingsStruct392 κ φ s) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct44 ι φ s => n) :=
  fun i => aeval (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (mvpolyPolyAbsDef_80 n k τ ρ u i)
def mvpolyPolyDef_304 (n : ℕ) (g : ℕ → φ → ℕ) : ℕ → φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct44 ι φ s => n :=
  fun j f => IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (X (IsMvpolyPolyLtPred4 s j f))) ^ g j f
end

def MvpolyPolyPrimeStruct24 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → n ≤ k → s ≤ k →
  ∀ (IsAbsExistsPred382 : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ), 0 < J → ConstantTuple.IsMvpolyPolyPropPred182 s k IsAbsExistsPred382 J z ρ u g τ γ →
  ∀ (p : ℕ) [Fact p.Prime], ∀ i < s,
  ∀ P ∈ ConstantTuple.submodulePrimeDef_4 p n k (mvpolyPolyMvpolyDef_216 p n ρ) τ γ (mvpolyPolyMvpolyDef_430 p n u g) i,
    wittSubspaceDef_96 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ P ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_130 (s := s) n k τ) (MatrixLinearNs1910 n k γ i) ∧
    wittDef (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ (MatrixLinearNs1910 n k γ i) (wittSubspaceDef_96 (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ P) ∈
      null p (MatrixLinearNs370.AlgClosureLoc6 p) n (polynomialRingsDef_150 k) (mvpolyPolyDef_494 (s := s) p n k τ ρ u) (mvpolyPolyDef_390 (s := s) n k τ u) (polynomialRingsDef_592 k γ) (mvpolyPolyDef_304 (s := s) p n g) (i + 1)

def MvpolyPolyPrimeStruct50 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (J : ℝ) (z : ι → ℤ)
  (u : ℕ → φ → MvPolynomial ι ℤ) (τ : ι → ℝ) (q p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ q →
  ∀ (E : ℕ) (P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n)),
    wittSubspaceDef_96 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ P ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_130 (s := s) n k τ) E →
  ∀ z' : PolynomialRingsStruct44 ι φ s → ℤ, IsPolynomialRingsEqPred136 q ((p : ℤ) ^ n) (y' n k q J z u) (e' n k q J τ z u) z' →
    ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z') (wittDef (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ E (wittSubspaceDef_96 (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ P)) = 0 →
    ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z) P = 0

def IsWittSubspaceEqPred1542 : Prop := MvpolyPolyPrimeStruct24 → MvpolyPolyPrimeStruct50 → MvpolyPolyPrimeStruct8

end Arithmetic2.E.WittSubspaceNs908
