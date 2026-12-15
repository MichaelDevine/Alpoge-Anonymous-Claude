import Proofs.WittSubspace.VAbelianHeights608Part2
import Proofs.WittSubspace.CoreCoreArithmeticInjPart2

section

noncomputable section
namespace Arithmetic2.V
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module AbcStatement
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)

def abelianHeightsDef_36 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim c x)

def mvpolyPolyDef_1352 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S := a.eval₂ (abelianHeightsDef_36 c x) Θ

def MatrixLinearNs402 {γ S : Type} [CommRing S] (I : Ideal (MvPolynomial γ ℤ)) (c : γ → S) : Prop :=
  ∀ g ∈ I, aeval c g = 0

def IsMvpolyPolyExistsPred246 {σ F : Type} [Field F] [NumberField F] (e : ℕ) (r : ℝ) (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ r) ∧ eval t H = 0

def infPlaceFinPlaceDef_2 {F φ : Type} [Field F] [NumberField F] (β : φ → F) (a : InfinitePlace F → φ)
    (b : FinitePlace F → φ) :
    ℝ := -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ᶠ w : FinitePlace F,
        Real.log (w (β (b w))))

structure CombinatoricsGraphNs30 (γ ι ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  z : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  β : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  monic : W.Monic

namespace CombinatoricsGraphNs30
variable {γ σ ν ζ φ : Type} (𝒜 : CombinatoricsGraphNs30 γ (σ ⊕ ν) ζ φ)

def ArtinGaloisNs90 (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [Field S] (c : γ → S) (x : σ ⊕ ν → S) (Θ : S),
  MatrixLinearNs402 I c → abelianHeightsDef_36 c x 𝒜.D ≠ 0 → mvpolyPolyDef_1352 c x Θ 𝒜.W = 0 →
      mvpolyPolyDef_1352 c x Θ (Polynomial.derivative 𝒜.W) ≠ 0

def PolynomialRingsNs232 (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (f : φ)
    (Q₀ : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : σ => n) (R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
      (Θ β : WittVector p S)
    (Z : ArtinGaloisNs1088 p ζ S), let c' := fun g => WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S) (c g)
    (abelianHeightsDef_36 c' x 𝒜.D).coeff 0 ≠ 0 → mvpolyPolyDef_1352 c' x Θ 𝒜.W = 0 →
    (∀ i, abelianHeightsDef_36 c' x 𝒜.D * Z i = mvpolyPolyDef_1352 c' x Θ (𝒜.z f i)) → abelianHeightsDef_36 c' x 𝒜.D * β =
        mvpolyPolyDef_1352 c' x Θ (𝒜.β f) →
    ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => x (.inl l)) Q₀ =
        β.coeff 0 ^ p ^ (n - 1) * ev (MatrixLinearNs370.AlgClosureLoc6 p) _ Z R

def SchemesCurvesNs68 (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p), MatrixLinearNs402 I c →
    ∃ (m : ℕ) (Q A : Fin m → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : σ => n)
        (R : Fin m → φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ζ => n)
      (h : MvPolynomial σ (MatrixLinearNs370.AlgClosureLoc6 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ IsPolynomialRingsExistsPred102 p _ _ h = ∑ i,
          A i * Q i ∧
      ∀ i, A i ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ ∀ f, R i f ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ 𝒜.PolynomialRingsNs232 p n c f (Q i) (R i f)

end CombinatoricsGraphNs30

def PolyDerivProdStruct {γ Φ B : Type} {s : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S), MatrixLinearNs402 I c →
    IsUnit (abelianHeightsDef_36 c T 𝓜.dl) → mvpolyPolyDef_1352 c T Θ 𝓜.W = 0 →
        (∀ f, abelianHeightsDef_36 c T 𝓜.dl * v f = mvpolyPolyDef_1352 c T Θ (𝓜.el f)) →
    IsUnit (mvpolyPolyDef_1352 c T Θ (Polynomial.derivative 𝓜.W)) ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.absDef_232 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, abelianHeightsDef_36 c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * abelianHeightsDef_36 c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * abelianHeightsDef_36 c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.absDef_232 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.absDef_232 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def IsPolyDerivMvpolyExistsPred {γ Φ B : Type} {s : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∃ a a' b e : Φ, ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S),
      MatrixLinearNs402 I c →
    IsUnit (abelianHeightsDef_36 c T 𝓜.dl) → mvpolyPolyDef_1352 c T Θ 𝓜.W = 0 →
        (∀ f, abelianHeightsDef_36 c T 𝓜.dl * v f = mvpolyPolyDef_1352 c T Θ (𝓜.el f)) →
    v a - v a' = Θ ∧ v b * abelianHeightsDef_36 c T 𝓜.dl = 1 ∧
        v e * mvpolyPolyDef_1352 c T Θ (Polynomial.derivative 𝓜.W) = 1

end Arithmetic2.V
