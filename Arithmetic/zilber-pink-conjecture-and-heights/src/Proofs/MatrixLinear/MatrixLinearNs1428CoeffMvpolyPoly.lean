import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428AnalyticExpNorm
import Proofs.MatrixLinear.OptimalSubvarietiesEuclideanPlaneR2
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {d : Type}
def IsCoeffMvpolyPolyEqPred (K : Subfield ℂ) (P : Polynomial (MvPolynomial d ℂ)) : Prop := ∀ n, Over K (P.coeff n)
def IsMatrixLinearExistsPred456 (K : Subfield ℂ) (a : d → ℂ) (y : ℂ) : Prop := ∃ P, P ≠ 0 ∧ IsCoeffMvpolyPolyEqPred K P ∧ zmodDef_250 P a y = 0
def IsMatrixEventuallyPred [Fintype d] (K : Subfield ℂ) (a : d → ℂ) (ψ : (d → ℂ) → ℂ) : Prop :=
  AnalyticAt ℂ ψ a ∧ ∃ P, P ≠ 0 ∧ IsCoeffMvpolyPolyEqPred K P ∧ ∀ᶠ w in 𝓝 a, zmodDef_250 P w (ψ w) = 0
def PolynomialRingsNs2058 {n : Type} [Fintype d] (ω : d → (d → ℂ) → Matrix n n ℂ) (a : d → ℂ) (s : Finset d) (μ : d → s → (d → ℂ) → ℂ) : Prop :=
  ∀ᶠ w in 𝓝 a, LinearIndependent ℂ (fun k : s => ω k.1 w) ∧ ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w
structure MatrixLinearStruct22 {G : ℕ} {m : Type} [Fintype m] [Fintype d] (U : MatrixLinearNs1134 G m) (IsPrimeAbsMemPred : complexAnalyticDef_90 G → AbelianHeightsNs14 G ℂ)
    (Q : ComplexAnalyticNs60 d (m ⊕ PolynomialRingsNs1822 G × PolynomialRingsNs1822 G)) (D : Set (d → ℂ)) (a : d → ℂ) (s : (d → ℂ) → complexAnalyticDef_90 G) (artinGaloisDef_1108 : (d → ℂ) → AbelianHeightsNs14 G ℂ)
    (A : AbelianHeightsNs14 G ℂ) : Prop where
  dom : IsOpen D ∧ Convex ℝ D ∧ a ∈ D
  matrix_linear_eq_lem_6810 : AnalyticOnNhd ℂ s D ∧ IsAnalyticMatrixMatrixEqPred ℂ artinGaloisDef_1108 D
  IsSubmoduleMatrixMatrixIffPred : ∀ w ∈ D, CoreArithmeticOneNs U Q w (s w, fun x : PolynomialRingsNs1822 G × PolynomialRingsNs1822 G => artinGaloisDef_1108 w x.1 x.2) ∧ (artinGaloisDef_1108 w).det ≠ 0
  one : A * artinGaloisDef_1108 a = IsPrimeAbsMemPred (s a)
end

def IsMvpolyPolyEqPred36 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 G d e)) Γ
  (L : (e → ℂ) ≃L[ℂ] (e → ℂ)), AnalyticMvpolyPolyStruct h S Γ → AnalyticMvpolyPolyStruct h ((fun p : WittSubspaceNs134 G d e => (p.1, p.2.1, L p.2.2)) '' S) Γ
def IsPolynomialRingsEqPred1350 : Prop := ∀ (g r : ℕ) (m d : Type) [Fintype m] [Fintype d] [DecidableEq d] (U : MatrixLinearNs1134 (g + r) m) v1
  (C : ComplexAnalyticNs122 U v1) Q (D : Set (d → ℂ)) a s artinGaloisDef_1108 A, MatrixLinearNs2462 U → Full U C → MatrixLinearStruct22 U C.IsPrimeAbsMemPred Q D a s artinGaloisDef_1108 A →
    let c := fun w => A * artinGaloisDef_1108 w * (C.IsPrimeAbsMemPred (s w))⁻¹
    let H := Submodule.span ℂ (Set.range fun i => artinGaloisDef_26 c i a)
    LinearRecurrenceNs12 c a → IsSubmoduleMatrixMemPred H → (∀ w ∈ D, ∀ j, artinGaloisDef_26 c j w ∈ H) →
    ∃ (S : Set (WittSubspaceNs134 (g + r) d (PolynomialRingsNs1822 (g + r) × PolynomialRingsNs1822 (g + r)))) (Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + r))) (𝔩 : Lie (g + r)) (𝔫 : Lie g),
      MvpolyPolyStruct162 Q.h S Γ ∧ SubmoduleStruct64 ((fun p => sym p.2.1) '' S) Γ 𝔩 𝔫 ∧
      (∀ w ∈ D, (w, s w, fun x : PolynomialRingsNs1822 (g + r) × PolynomialRingsNs1822 (g + r) => (A * artinGaloisDef_1108 w) x.1 x.2) ∈ S) ∧
      ∀ E : Submodule ℂ (ArtinGaloisNs1088 (g + r)), (∀ x ∈ H, ev (sym (s a)) x ∈ E) → OptimalSubvarieties.finrankDef_12 𝔩 (sym (s a)) ≤ Module.finrank ℂ E
def IsMatrixLinearEqPred136 : Prop := PolynomialRingsNs994 → MatrixLinearNs2372.MatrixLinearNs1428.SchemesCurvesNs34 → MatrixLinearNs2372.MatrixLinearNs1428.MatrixStruct112 → SchemesCurvesNs650 → MatrixLinearNs2372.MatrixLinearNs1428.PolynomialRingsNs120 → IsMvpolyPolyEqPred36 → IsPolyDiffExistsPred → IsMvpolyPolyExistsPred42 → ArtinGaloisStruct484 → IsMvpolyPolyExistsPred184 → IsComplexAnalyticNeZeroPred → IsSubmoduleEventuallyPred2 → IsMatrixLinearEqPred862 → IsPolynomialRingsEqPred1350
def IsMatrixLinearEqPred1738 : Prop := WittSubspaceWeightNs10 → MatrixLinearNs1506 → IsComplexAnalyticEqPred148 → IsComplexAnalyticEqPred184 → IsDerivEqZeroPred2 → MatrixLinearNs2746 → MatrixLinearNs2372.MatrixLinearNs1428.WittSubspaceNs1172 → NormStruct38 → SumStruct94 → IsMatrixLinearIffPred28 → IsMvpolyPolyAnalyticEventuallyPred → IsComplexAnalyticExistsPred46 → IsPolynomialRingsEqPred1350 → IsTensorLiouvilleExistsPred50
def IsMvpolyPolyIdealExistsPred170 : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : MatrixLinearNs1134 G m) (P : Ideal (MvPolynomial m ℂ)), P.IsPrime →
  MvPolynomial.zeroLocus ℂ P ⊆ U.x '' U.Ω → ∃ (n : ℕ) (i : Fin n → m) (Q : ComplexAnalyticNs60 (Fin n) (m ⊕ Empty))
    (S : Set (WittSubspaceNs134 G (Fin n) Empty)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint G)), Γ ≤ U.Γ ∧ AnalyticMvpolyPolyStruct Q.h S Γ ∧ IsConnected S ∧
      (∀ p ∈ S, CoreArithmeticOneNs U Q p.1 p.2 ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) ∧
      ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) Q.h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def IsComplexAnalyticEqPred242 : Prop := ComplexAnalyticStruct24 → MvpolyPolyStruct14 → MatrixLinearNs2372.MatrixLinearNs1428.SchemesCurvesNs34 → MatrixLinearNs2372.MatrixLinearNs1428.MatrixStruct112 → CardZmodStruct → PolynomialRingsNs1186 → PolynomialRingsNs2176 → MatrixLinearNs1284 → IsMvpolyPolyIdealExistsPred170
def IsMatrixLinearEqPred1780 : Prop := IsAbelianHeightsLtPred4 → IsMatrixLinearIffPred6 → ConvexMeasureNs1604 → CoreArithmeticNs2082 → IsComplexAnalyticEqPred162 → MvpolyPolyIdealStruct112 → IsDerivInjExistsPred8 → IsPolyDiffExistsPred → IsMvpolyPolyIdealExistsPred170 → IsMvpolyPolyExistsPred42 → IsComplexAnalyticLePred2 → IsTensorLiouvilleExistsPred4

def IsMatrixLinearEqPred1250 : Prop := ConvexMeasureNs1604 → MatrixLinearNs996 → DiffOnDiffAnalyticStruct → MvpolyPolyIdealStruct112 → IsZmodEqPred → IsDerivInjExistsPred8 → IsAnalyticDerivInjMemPred → IsAnalyticAbsExistsPred4 → IsDerivInjExistsPred6 → IsDiffOnDiffMatrixLePred

def IsComplexAnalyticEqPred54 : Prop := ∀ (d ι : Type) [Fintype ι] (K : Subfield ℂ) (P : ι → Polynomial (MvPolynomial d ℂ)),
  (∀ j, P j ≠ 0 ∧ IsCoeffMvpolyPolyEqPred K (P j)) → ∃ Q : ComplexAnalyticNs60 d ι, Over K Q.h ∧ ∀ j, IsCoeffMvpolyPolyEqPred K (Q.P j) ∧ (∃ n, 0 < n ∧ P j ∣ Q.P j ^ n) ∧
    ∃ u v, IsCoeffMvpolyPolyEqPred K u ∧ IsCoeffMvpolyPolyEqPred K v ∧ u * Q.P j + v * Polynomial.derivative (Q.P j) = Polynomial.C Q.h
def DerivStruct22 : Prop := ∀ (d : Type) [Fintype d] [DecidableEq d] (K : Subfield ℂ) (a : d → ℂ), AlgebraicIndependent K a →
  ∃ 𝒩 : Subring ((d → ℂ) → ℂ), (∀ ψ, ψ ∈ 𝒩 ↔ IsMatrixEventuallyPred K a ψ) ∧ (∀ t ∈ K, (fun _ => t) ∈ 𝒩) ∧ (∀ i, (fun w => w i) ∈ 𝒩) ∧
    ∀ ψ ∈ 𝒩, (∀ i, (fun w => fderiv ℂ ψ w (Pi.single i 1)) ∈ 𝒩) ∧ (ψ a ≠ 0 → (fun w => (ψ w)⁻¹) ∈ 𝒩) ∧
      (ψ a = 0 → ∀ᶠ w in 𝓝 a, ψ w = 0) ∧
      ∀ D : Derivation ℚ ℂ ℂ, (∀ t ∈ K, D t = 0) → D (ψ a) = fderiv ℂ ψ a fun i => D (a i)
def IsMatrixLinearEqPred876 : Prop := IsComplexAnalyticEqPred54 → DerivStruct22
def IsMatrixLinearExistsPred512 : Prop := ∀ (ι₁ ι₂ κ : Type) [Fintype ι₁] [Fintype ι₂] [Fintype κ] (K : Subfield ℂ) (x₁ : ι₁ → ℂ) (x₂ : ι₂ → ℂ)
  (y : κ → ℂ), ∃ (n₁ n₂ : ℕ) (a : Fin n₁ ⊕ Fin n₂ → ℂ), AlgebraicIndependent K a ∧ n₁ ≤ IsAbsExistsPred332 K x₁ + IsAbsExistsPred332 K x₂ ∧
    (∀ t, IsAlgebraic ↥(K ⊔ Subfield.closure (Set.range x₁ ∪ Set.range x₂)) t → IsMatrixLinearExistsPred456 K (a ∘ .inl) t) ∧ ∀ k, IsMatrixLinearExistsPred456 K a (y k)
def MvpolyPolyContStruct2 : Prop := ∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (x : (κ → ℂ) → κ → ℂ) (φ : (κ → ℂ) → ℂ) (v : κ → ℂ)
  (P : Polynomial (MvPolynomial κ ℂ)), AnalyticAt ℂ x v → Function.Injective (fderiv ℂ x v) → ContinuousAt φ v → P ≠ 0 →
    IsCoeffMvpolyPolyEqPred K P → (∀ᶠ y in 𝓝 v, zmodDef_250 P (x y) (φ y) = 0) → IsAlgebraic ↥(K ⊔ Subfield.closure (Set.range (x v))) (φ v)
def IsMatrixLinearEqPred1496 : Prop := DerivInjStruct → MvpolyPolyContStruct2
def IsDerivInjEventuallyPred : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : MatrixLinearNs1134 G m) (f : complexAnalyticDef_106 G → m), CoreArithmeticNs82 U → ∀ v ∈ U.Ω,
  Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v) → ∃ ψ : complexAnalyticDef_90 G → complexAnalyticDef_90 G, AnalyticAt ℂ ψ (U.x v ∘ f) ∧
    ψ (U.x v ∘ f) = v ∧ ∀ᶠ z in 𝓝 (U.x v), z ∈ U.x '' U.Ω → U.x (ψ (z ∘ f)) = z
def IsMatrixLinearEqPred450 : Prop := IsComplexAnalyticEqPred162 → DerivInjStruct → IsDerivInjEventuallyPred
def MatrixStruct110 : Prop := ∀ (d n : Type) [Fintype d] [Fintype n] (K : Subfield ℂ) (a : d → ℂ) (ω : d → (d → ℂ) → Matrix n n ℂ),
  AlgebraicIndependent K a → (∀ i p q, IsMatrixEventuallyPred K a fun w => ω i w p q) → ∃ s μ, PolynomialRingsNs2058 ω a s μ ∧ ∀ i k, IsMatrixEventuallyPred K a (μ i k)
def IsMatrixLinearEqPred682 : Prop := DerivStruct22 → MatrixStruct110
def IsWittCoeffIffPred : Prop := ∀ (d ι : Type) [Fintype d] (K : Subfield ℂ) (a : d → ℂ) (ξ : ι → (d → ℂ) → d → ℂ),
  AlgebraicIndependent K a → (∀ l i, IsMatrixEventuallyPred K a fun w => ξ l w i) →
    (∀ ψ, IsMatrixEventuallyPred K a ψ → (∀ l, fderiv ℂ ψ a (ξ l a) = 0) → ψ a ∈ K) → ∀ ψ, AnalyticAt ℂ ψ a → (∃ D ∈ 𝓝 a, IsMatrixLinearEqPred582 D ψ) →
      (∀ l, ∀ᶠ w in 𝓝 a, fderiv ℂ ψ w (ξ l w) = 0) → ∀ᶠ w in 𝓝 a, ψ w = ψ a
def IsMatrixLinearEqPred722 : Prop := DerivStruct22 → IsWittCoeffIffPred
def AnalyticSubmoduleStruct : Prop := ∀ (d n ι : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] (K : Subfield ℂ) (a : d → ℂ)
  (c : (d → ℂ) → Matrix n n ℂ) (D : ι → Derivation ℚ ℂ ℂ) s μ, AlgebraicIndependent K a → (∀ t, t ∈ K ↔ ∀ j, D j t = 0) →
    IsAnalyticMatrixMatrixEqPred ℂ c {a} → (c a).det ≠ 0 → PolynomialRingsNs2058 (artinGaloisDef_26 c) a s μ → (∀ i k, IsMatrixEventuallyPred K a (μ i k)) →
    (∀ j, convexMeasureDef_96 ℂ c a (fun i => D j (a i)) = 0) → LinearRecurrenceNs12 c a
def IsConvexMeasureEqPred192 : Prop := PolynomialRingsNs994 → DerivStruct22 → IsWittCoeffIffPred → AnalyticSubmoduleStruct
def HasSumCoeffSumStruct : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (D : Set (d → ℂ)) a s μ, IsOpen D → IsPreconnected D → a ∈ D → IsAnalyticMatrixMatrixEqPred ℂ c D →
    (∀ w ∈ D, (c w).det ≠ 0) → (∀ i p q, ∃ D' ∈ 𝓝 a, IsMatrixLinearEqPred582 D' fun w => artinGaloisDef_26 c i w p q) → PolynomialRingsNs2058 (artinGaloisDef_26 c) a s μ →
    (∀ i k, AnalyticAt ℂ (μ i k) a) → LinearRecurrenceNs12 c a → IsSubmoduleMatrixMemPred (Submodule.span ℂ (Set.range fun i => artinGaloisDef_26 c i a)) ∧
      ∀ w ∈ D, ∀ j, artinGaloisDef_26 c j w ∈ Submodule.span ℂ (Set.range fun i => artinGaloisDef_26 c i a)
def IsMatrixLinearEqPred1864 : Prop := PolynomialRingsNs994 → PolynomialRingsNs2000 → MatrixLinearNs996 → NormStruct24 → HasSumCoeffSumStruct
def IsFinrankLinIndepSubmoduleExistsPred : Prop := ∀ G : ℕ, (∀ (d1 d2 : Type) [Fintype d1] [Fintype d2] (z : ℕ) (τ : ArtinGaloisNs1088 G) (ω : d1 ⊕ d2 → AbelianHeightsNs14 G ℂ)
    (t : Fin z → d1 ⊕ d2 → ℂ), (∀ i, ev τ (ω (.inr i)) = 0) → (∀ j, ∑ i, t j i • ω i = 0) →
    LinearIndependent ℂ (fun j => t j ∘ Sum.inl) → ∃ E : Submodule ℂ (ArtinGaloisNs1088 G), Module.finrank ℂ E + z ≤ Fintype.card d1 ∧
      ∀ b ∈ Submodule.span ℂ (Set.range ω), ev τ b ∈ E) ∧
  ∀ (σ τ : ArtinGaloisNs1088 G) (A y x : AbelianHeightsNs14 G ℂ), (A * y).det ≠ 0 → y.toBlocks₁₂ = σ * y.toBlocks₂₂ →
    (A * y).toBlocks₁₂ = τ * (A * y).toBlocks₂₂ → ev σ x = 0 → ev τ (A * x * A⁻¹) = 0
def IsMvpolyPolyIdealNeZeroPred8 : Prop := ∀ (G : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1] [DecidableEq d2]
  (U : MatrixLinearNs1134 G m) v1 (C : ComplexAnalyticNs122 U v1) (K : Subfield ℂ) (𝒢 : Set (MvPolynomial m ℂ)) (a : d1 ⊕ d2 → ℂ) (σ : complexAnalyticDef_90 G)
  (y : AbelianHeightsNs14 G ℂ), ∀ v ∈ U.Ω, CoreArithmeticNs82 U → Full U C → 𝒢.Finite → (∀ P ∈ 𝒢, Over K P) → IsMvpolyPolyPrimeEqPred U (Ideal.span 𝒢) →
    AlgebraicIndependent K a → (∀ p, IsMatrixLinearExistsPred456 K (a ∘ .inl) (σ p)) → (∀ j, IsMatrixLinearExistsPred456 K (a ∘ .inl) (U.x v j)) →
    (∀ i j, IsMatrixLinearExistsPred456 K a (y i j)) → y.det ≠ 0 → y.toBlocks₁₂ = sym σ * y.toBlocks₂₂ →
    ∃ Q D s artinGaloisDef_1108, MatrixLinearStruct22 U C.IsPrimeAbsMemPred Q D a s artinGaloisDef_1108 (C.IsPrimeAbsMemPred v * y⁻¹) ∧ s a = v ∧ artinGaloisDef_1108 a = y ∧ (∀ j, IsCoeffMvpolyPolyEqPred K (Q.P j)) ∧
      (∀ j, IsMatrixEventuallyPred K a fun w => U.x (s w) j) ∧ (∀ z, (∀ i, z (.inl i) = 0) → fderiv ℂ s a z = 0) ∧
      (∀ i p q, IsMatrixEventuallyPred K a fun w => artinGaloisDef_26 (fun w => artinGaloisDef_1108 w * (C.IsPrimeAbsMemPred (s w))⁻¹) i w p q) ∧
      (∀ i, ev (sym σ) (artinGaloisDef_26 (fun w => artinGaloisDef_1108 w * (C.IsPrimeAbsMemPred (s w))⁻¹) (.inr i) a) = 0) ∧
      ∀ δ : Derivation ℚ ℂ ℂ, (∀ t ∈ K, δ t = 0) → y.map δ = y * ∑ k, δ (U.x v (C.f k)) • C.B k v →
        convexMeasureDef_96 ℂ (fun w => artinGaloisDef_1108 w * (C.IsPrimeAbsMemPred (s w))⁻¹) a (fun i => δ (a i)) = 0
def IsMatrixLinearEqPred540 : Prop := PolynomialRingsNs994 → PolynomialRingsNs2000 → MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs100 → ArtinGaloisNs2224 → NormStruct38 → IsComplexAnalyticEqPred54 → DerivStruct22 → IsDerivInjEventuallyPred → IsMvpolyPolyIdealNeZeroPred8
def IsMatrixLinearEqPred850 : Prop := ArtinGaloisNs94 → PolynomialRingsNs2336 → IsMatrixLinearIffPred122 → IsMatrixLinearIffPred6 → IsMatrixLinearMemPred62 → IsMatrixLinearIffPred28 → AnalyticStruct → IsMvpolyPolyAbsExistsPred4 → IsAbelianHeightsLtPred4 → ConvexMeasureNs1604 → MatrixLinearNs996 → IsMvpolyPolyAnalyticEventuallyPred → IsHasDerivEventuallyPred4 → IsComplexAnalyticLePred2 → IsComplexAnalyticExistsPred46 → IsPolynomialRingsEqPred1350 →
  DerivStruct22 → IsMatrixLinearExistsPred512 → MvpolyPolyContStruct2 → MatrixStruct110 → AnalyticSubmoduleStruct → HasSumCoeffSumStruct → IsFinrankLinIndepSubmoduleExistsPred → IsMvpolyPolyIdealNeZeroPred8 → IsMatrixLinearExistsPred96

end OptimalSubvarieties.MatrixLinearNs1428
