module
public import Proofs.WittSubspace.CoreArithmeticNs156Matrix690
public import Proofs.WittSubspace.WittSubspaceNs404MvpolyPolyEqPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

def WittSubspaceNs630 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ) (S : Type) [CommRing S] [Algebra K S]
    (φ : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →ₐ[K] S) (θ : WittVector p K) (e : ℕ),
    ArtinGaloisNs1088.map (φ : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* S) (coreArithmeticDef_2142 p K m θ e) =
      WittJetPolynomials.arithmeticAction (matrixDef_690 θ)
        ![ArtinGaloisNs1088.map (φ : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* S) (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K) 1 ^ e *
            ArtinGaloisNs1088.map (φ : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* S) (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K) 2,
          ArtinGaloisNs1088.map (φ : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* S) (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K) 0]

def PolynomialRingsNs674 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (m q : ℕ)
    (θ : Fin q → WittVector p K) (μ₁ μ₂ T : ℕ) (Q : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))),
    WittJetPolynomials.IsValidWittAuxiliaryPolynomial (fun v => matrixDef_690 (θ v)) m μ₁ μ₂ T (rename (fun v : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) => v.1) Q) →
    ∀ (v : Fin q) (e : ℕ), ¬ p ∣ e → ∀ (I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) (a : CombinatoricsGraphNs4 (primeDef_54 3 (m + 1))),
      a ∈ (ev K _ (coreArithmeticDef_2142 p K m (θ v) e) (D p K I Q)).support →
      μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * WittSubspaceNs404.wt p I ≤ a (submoduleDef_8 m)

def IsPrimeEqPred82 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))),
    deg_ne_lem p 1 a = (Finsupp.weight (WittJetPolynomials.sumDef_514 p) (a.mapDomain fun v : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) => v.1) : ℝ) / (p : ℝ) ^ m

def IsWittSubspaceEqPred264 : Prop := ∀ q c m l : ℕ, IsWittMatrixPrimeExistsPred 2 q c m l → IsPrimeExistsPred152 q (c + 2) m l

end Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
