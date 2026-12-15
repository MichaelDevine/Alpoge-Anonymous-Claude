import Proofs.WittSubspace.PolynomialRingsNs52PolynomialRingsNs1084Part2
import Proofs.WittSubspace.CombinatoricsGraphNs30WittSubmoduleWittPart2
import Proofs.WittSubspace.CoreArithmeticNs174MvpolyPolyPred184Part2

section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 NumberField Module AbcStatement Arithmetic2.V.CombinatoricsGraphNs30 Arithmetic2.V.CoreArithmeticNs174
  Arithmetic2.V.WittSubspaceNs48
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80 PolynomialRingsNs1582)
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 PolynomialRingsNs54)
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4 (WittSubspaceNs1086)
open Fintype (card)
variable (G : ℕ → ℕ)

section Covers
open Polynomial

def IsMvpolyPolyExistsPred22 : Prop := ∀ N E : ℕ, ∃ τ : MvPolynomial (Fin N) ℤ, Bounded2 (G (N + E)) τ ∧
    WittMvpolyPolyStruct34 E τ

def IsMvpolyPolyNatDegExistsPred16 : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : CombinatoricsGraphNs30 γ (σ ⊕ ν) ζ φ)
    (M g : ℕ)
  (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ), M + card ζ + card φ ≤ g → PolynomialRingsNs1084 g 𝒜 → Bounded2 g τ →
    ∃ ℬ, PolynomialRingsNs1084 (G g) ℬ ∧ CoreArithmeticValuesNs 𝒜 M τ ℬ

def IsMvpolyPolyIdealLtPred4 : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : CombinatoricsGraphNs30 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ))
  (M E : ℕ) τ ℬ (d e : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.ArtinGaloisNs90 I → WittMvpolyPolyStruct34 E τ → CoreArithmeticValuesNs 𝒜 M τ ℬ →
    IsMvpolyPolyPropPred164 ℬ I d e δ C r ρ → IsMvpolyPolyPropPred164 𝒜 I d e δ C r ρ
end Covers

open MvPolynomial

def WittMvpolyPolyStruct8 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ)
    (𝓜 : ArtinGaloisNs80 γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), PolyDerivProdStruct 𝓜 I → IsPolyDerivMvpolyExistsPred 𝓜 I → PolynomialRingsNs1628 g 𝓜 →
      ∃ N ≤ G g,
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ)
    (c : γ → WittVector p K), 0 < n → MatrixLinearNs402 I c → ∃ ρ :
        ArtinGaloisNs1088 p Φ (CoreArithmeticNs16 (MatrixLinearNs166 K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧ ∀ J,
          ((ρ f).coeff j).coeff J ∈ IsSubmoduleAbsLePred p _ K 1 (N * deg_ne_lem p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : ArtinGaloisNs1088 p (Fin s) A) (Θ : WittVector p A)
          (v : ArtinGaloisNs1088 p Φ A),
        IsWittSubspacePropPred52 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : CombinatoricsGraphNs4 fun _ : Fin s => n, t ≤ deg_ne_lem p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (witt_fld : WittVector p A) (v' : ArtinGaloisNs1088 p Φ A),
          IsWittSubspacePropPred52 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) witt_fld v' ∧ ∀ f,
              PolynomialRingsNs1582 n (v' f) (v f *
            (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x =>
                (ε x.1.1).coeff x.1.2) (ρ f)))

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
