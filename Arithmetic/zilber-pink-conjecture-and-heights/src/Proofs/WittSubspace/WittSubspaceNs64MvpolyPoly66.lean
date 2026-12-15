import Proofs.WittSubspace.CoreArithmeticNs174MvpolyPolyPred184
import Proofs.ArtinGalois.ArtinGaloisNs3096PrimePrime

noncomputable section
namespace Arithmetic2.WittSubspaceNs64
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module AbcStatement V
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)

def mvpolyPolyDef_66 {p : ℕ} [Fact p.Prime] {n : ℕ} {ζ S : Type} [CommRing S] [Algebra (AlgClosureLoc6 p) S] (β : WittVector p S)
    (R : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : ζ => n) (z : ArtinGaloisNs1088 p ζ S) : S := β.coeff 0 ^ p ^ (n - 1) * ev (AlgClosureLoc6 p) _ z R

def IsWittMvpolyPolyExistsPred50 {γ σ ν ζ φ : Type} (𝒜 : CombinatoricsGraphNs30 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : γ → WittVector p (AlgClosureLoc6 p), MatrixLinearNs402 I c →
    ∃ (m : ℕ) (A : Fin m → CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : σ => n) (R : Fin m → φ → CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : ζ => n)
      (h : MvPolynomial σ (AlgClosureLoc6 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ (∀ i, A i ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ ∀ f, R i f ∈ IsSubmoduleAbsLePred p _ _ 1 k) ∧
      ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (σ ⊕ ν) S) (Θ : WittVector p S)
        (β : φ → WittVector p S) (Z : φ → ArtinGaloisNs1088 p ζ S), let c' := fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g)
        (abelianHeightsDef_36 c' x 𝒜.D).coeff 0 ≠ 0 → mvpolyPolyDef_1352 c' x Θ 𝒜.W = 0 →
        (∀ f i, abelianHeightsDef_36 c' x 𝒜.D * Z f i = mvpolyPolyDef_1352 c' x Θ (𝒜.z f i)) →
        (∀ f, abelianHeightsDef_36 c' x 𝒜.D * β f = mvpolyPolyDef_1352 c' x Θ (𝒜.β f)) →
        ∃ q : Fin m → S, (∀ i f, q i = mvpolyPolyDef_66 (β f) (R i f) (Z f)) ∧
          ev (AlgClosureLoc6 p) _ (fun l => x (.inl l)) (IsPolynomialRingsExistsPred102 p (fun _ : σ => n) _ h) =
            ∑ i, ev (AlgClosureLoc6 p) _ (fun l => x (.inl l)) (A i) * q i

def IsMvpolyPolyIdealLtPred14 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : CombinatoricsGraphNs30 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d : ℕ), q 𝒜.W.natDegree → 0 < n → 𝒜.ArtinGaloisNs90 I → IsWittMvpolyPolyExistsPred50 𝒜 I n k e →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, 𝒜.IsInfPlaceFinPlaceMvpolyExistsPred I d e δ C
def IsWittSubspaceEqPred718 : Prop := IsWittSubspaceExistsPred298 → IsMvpolyPolyIdealLtPred14 (· = 1)
def IsWittSubspaceEqPred1064 : Prop := IsMvpolyPolyIdealLtPred14 (· = 1) → IsMvpolyPolyIdealLtPred14 fun _ => True

def WittMvpolyPolyStruct28 : Prop := ∀ (γ Φ B : Type) (s : ℕ) (𝓜 : ArtinGaloisNs80 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)), PolyDerivProdStruct 𝓜 I →
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (AlgClosureLoc6 p)) (Q : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n), MatrixLinearNs402 I c →
    (∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (AlgClosureLoc6 p) S] T Θ (v : ArtinGaloisNs1088 p Φ S),
      WittSubspaceNs48.IsWittSubspacePropPred52 𝓜 (fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g)) T Θ v → ev (AlgClosureLoc6 p) _ v Q = 0) →
    ∀ (S : Type) [CommRing S] [Algebra (AlgClosureLoc6 p) S] T Θ (v : ArtinGaloisNs1088 p Φ S),
      WittSubspaceNs48.IsWittSubspacePropPred52 𝓜 (fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g)) T Θ v → ev (AlgClosureLoc6 p) _ v Q = 0

def IsWittPrimePropPred4 {γ Φ B ψ ζ : Type} {s : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B) (β : ψ → Φ) (z : ψ → ζ → Option Φ)
    (p : ℕ) [Fact p.Prime] (n k : ℕ) (c : γ → WittVector p (AlgClosureLoc6 p)) : Prop :=
  ∃ (m : ℕ) (R : Fin m → ψ → CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : ζ => n), (∀ i f, R i f ∈ IsSubmoduleAbsLePred p _ _ 1 k) ∧
    ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (AlgClosureLoc6 p) S] T Θ (v : ArtinGaloisNs1088 p Φ S),
      WittSubspaceNs48.IsWittSubspacePropPred52 𝓜 (fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g)) T Θ v →
      ∃ q : Fin m → S, (∀ i f, q i = mvpolyPolyDef_66 (v (β f)) (R i f) fun j => (z f j).elim 0 v) ∧
        (Function.Injective (ev (AlgClosureLoc6 p) (fun _ : Fin s => n) T) → q ≠ 0)

def PolynomialRingsNs1394 : Prop := ∀ (γ Φ B ψ ζ : Type) [Fintype Φ] [Fintype ψ] [Nonempty ψ] [Fintype ζ] (s : ℕ)
  (𝓜 : ArtinGaloisNs80 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) (β : ψ → Φ) (z : ψ → ζ → Option Φ) (n : ℕ),
  PolyDerivProdStruct 𝓜 I → IsPolyDerivMvpolyExistsPred 𝓜 I → 0 < n → ∃ D' : ℕ, ∀ k a : ℕ, ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (AlgClosureLoc6 p), MatrixLinearNs402 I c → IsWittPrimePropPred4 𝓜 β z p n k c →
      ∃ (m : ℕ) (A : Fin m → CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Fin s => n) (R : Fin m → ψ × Φ → CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : ζ ⊕ Option Φ => n)
        (h : MvPolynomial (Fin s) (AlgClosureLoc6 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
        (∀ i, A i ∈ IsSubmoduleAbsLePred p _ _ 1 e ∧ ∀ f, R i f ∈ IsSubmoduleAbsLePred p _ _ 1 e) ∧
        ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (AlgClosureLoc6 p) S] T Θ (v : ArtinGaloisNs1088 p Φ S),
          WittSubspaceNs48.IsWittSubspacePropPred52 𝓜 (fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g)) T Θ v →
          ∃ q : Fin m → S, (∀ i f, q i = mvpolyPolyDef_66 (v (β f.1) ^ a * v f.2 ^ D') (R i f)
              (Sum.elim (fun j => (z f.1 j).elim 0 v) fun o => o.elim 1 v * v (𝓜.inv f.2))) ∧
            ev (AlgClosureLoc6 p) _ T (IsPolynomialRingsExistsPred102 p (fun _ : Fin s => n) _ h) = ∑ i, ev (AlgClosureLoc6 p) _ T (A i) * q i
def IsWittSubspaceEqPred496 : Prop :=
  WittMvpolyPolyStruct28 → WittSubspaceNs48.WittMvpolyPolyStruct32 → WittSubspaceNs48.IsWittPrimeCoeffExistsPred2 → WittSubspaceNs48.IsMvpolyPolyPrimeExistsPred50 → PolynomialRingsNs1394

def IsWittPrimeExistsPred10 (X : PolynomialRingsNs44) {ψ ζ : Type} (β : ψ → X.K) (z : ψ → ζ → X.K) (n k : ℕ) : Prop :=
  ∃ (S G : Finset X.K), (∀ y ∈ S, y ∈ X.κ) ∧ ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : X.K → WittVector p (AlgClosureLoc6 p),
    ∃ (m : ℕ) (R : Fin m → ψ → CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : ζ => n), (∀ i f, R i f ∈ IsSubmoduleAbsLePred p _ _ 1 k) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (AlgClosureLoc6 p) Ω] (A : Subring X.K) (χ : A →+* WittVector p Ω)
        (hβ : ∀ f, β f ∈ A) (hz : ∀ f j, z f j ∈ A) (hT : ∀ i, X.T i ∈ A), (∀ y ∈ G, y ∈ A) →
        (∀ y ∈ S, ∃ hy : y ∈ A, χ ⟨y, hy⟩ = WittVector.map (algebraMap (AlgClosureLoc6 p) Ω) (c y)) →
        ∃ q : Fin m → Ω, (∀ i f, q i = mvpolyPolyDef_66 (χ ⟨β f, hβ f⟩) (R i f) fun j => χ ⟨z f j, hz f j⟩) ∧
          (Function.Injective (ev (AlgClosureLoc6 p) (fun _ : Fin X.s => n) fun i => χ ⟨X.T i, hT i⟩) → q ≠ 0)

def IsInfPlaceFinPlaceDiscrExistsPred : Prop := ∀ (X : PolynomialRingsNs44) (ψ ζ : Type) [Fintype ψ] [Fintype ζ] (β : ψ → X.K) (z : ψ → ζ → X.K)
  (n k : ℕ), 0 < n → (∀ f, β f ≠ 0) → IsWittPrimeExistsPred10 X β z n k →
    ∃ S G : Finset X.K, (∀ y ∈ S, y ∈ X.κ) ∧ ∀ δ > (0 : ℝ), ∀ (C : ℝ) (d : ℕ), ∃ e : ℕ, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (E : Type) [Field E] [NumberField E], finrank ℚ E = d → ∀ (y : CoreArithmeticNs62 X.K E) (J : ℝ) (a : InfinitePlace E → ψ)
        (b : FinitePlace E → ψ), (∀ g ∈ G, g ∈ y.A) → 1 + Real.log |(discr E : ℝ)| ≤ ρ * J →
        (∀ g ∈ S, ht (y.val g) ≤ ρ * J) → (∀ g ∈ G, ht (y.val g) ≤ C * J) →
        (∀ (w : FinitePlace E) j, w (y.val (z (b w) j)) ≤ 1) → (∀ (w : InfinitePlace E) j, w (y.val (z (a w) j)) ≤ 1) →
        δ * J ≤ infPlaceFinPlaceDef_2 (fun f => y.val (β f)) a b → IsMvpolyPolyExistsPred246 e (r * J) fun i => y.val (X.T i)
def IsWittSubspaceExistsPred314 : Prop := ∀ (X : PolynomialRingsNs44) (γ : Type) (c : γ → X.K) (G : Finset X.K), 0 < X.s →
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : ArtinGaloisNs80 γ X.s Φ Unit) (ϑ : X.K)
    (v : Φ → X.K) (A : Subring X.K) (hc : ∀ j, c j ∈ A) (core_arithmetic_eq_lem_15176 : ∀ f, v f ∈ A),
    PolyDerivProdStruct 𝓜 (ArtinGaloisNs3096.primePrimeDef c) ∧ IsPolyDerivMvpolyExistsPred 𝓜 (ArtinGaloisNs3096.primePrimeDef c) ∧ WittSubspaceNs48.IsWittSubspacePropPred52 𝓜 c X.T ϑ v ∧
    (∀ g ∈ G, g = 0 ∨ ∃ f, v f = g) ∧
    ∀ (S : Type) [CommRing S] (c' : γ → S) T Θ (v' : Φ → S), MatrixLinearNs402 (ArtinGaloisNs3096.primePrimeDef c) c' →
      WittSubspaceNs48.IsWittSubspacePropPred52 𝓜 c' T Θ v' → ∃ χ : A →+* S, (∀ j, χ ⟨c j, hc j⟩ = c' j) ∧ ∀ f, χ ⟨v f, core_arithmetic_eq_lem_15176 f⟩ = v' f
def IsWittSubspaceEqPred1322 : Prop :=
  IsWittSubspaceExistsPred314 → PolynomialRingsNs1394 → CoreArithmeticNs174.InfPlaceFinPlaceLogHeightStruct → (IsMvpolyPolyIdealLtPred14 fun _ => True) → IsInfPlaceFinPlaceDiscrExistsPred

end Arithmetic2.WittSubspaceNs64
