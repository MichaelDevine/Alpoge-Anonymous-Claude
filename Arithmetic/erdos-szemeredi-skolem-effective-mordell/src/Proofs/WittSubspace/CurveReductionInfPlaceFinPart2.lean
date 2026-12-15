module
public import Proofs.MatrixLinear.WittSubspaceNs70FieldArtinGaloisFrames

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module AbcStatement
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)

def IsInfPlaceFinPlaceMvpolyEqZeroPred {ι S : Type} [CommRing S] (I : Ideal (MvPolynomial ι ℤ)) (x : ι → S) : Prop := ∀ g ∈ I, aeval x g = 0

def infPlaceFinPlaceDef_2 {F φ : Type} [Field F] [NumberField F] (β : φ → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ) :
    ℝ := -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ᶠ w : FinitePlace F, Real.log (w (β (b w))))

def mvpolyPolyDef_66 {ι ζ φ : Type} (p : ℕ) [Fact p.Prime] (z : φ → ζ → ι) (β : φ → ι)
    (R : φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ζ => 2) (x : ArtinGaloisNs1088 p ι (MatrixLinearNs370.AlgClosureLoc6 p)) (f : φ) : MatrixLinearNs370.AlgClosureLoc6 p :=
  (x (β f)).coeff 0 ^ p * ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun i => x (z f i)) (R f)

def IsPrimeCoeffMvpolyExistsPred {ι ζ φ : Type} (I : Ideal (MvPolynomial ι ℤ)) (z : φ → ζ → ι) (β : φ → ι) (k : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : ArtinGaloisNs1088 p ι (MatrixLinearNs370.AlgClosureLoc6 p), IsInfPlaceFinPlaceMvpolyEqZeroPred I x₀ → (∀ f, (x₀ (β f)).coeff 0 ≠ 0) →
    ∃ R : φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ζ => 2, (∀ f, R f ∈ IsSubmoduleAbsLePred p _ _ 1 k) ∧ (∀ f, mvpolyPolyDef_66 p z β R x₀ f ≠ 0) ∧
      ∀ x : ArtinGaloisNs1088 p ι (MatrixLinearNs370.AlgClosureLoc6 p), IsInfPlaceFinPlaceMvpolyEqZeroPred I x → (∀ f, (x (β f)).coeff 0 ≠ 0) → ∀ f f', mvpolyPolyDef_66 p z β R x f = mvpolyPolyDef_66 p z β R x f'

def IsMvpolyPolyInfPlaceExistsPred2 : Prop :=
  ∀ (ι ζ φ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] (I : Ideal (MvPolynomial ι ℤ)) (z : φ → ζ → ι) (β : φ → ι)
    (k : ℕ), IsPrimeCoeffMvpolyExistsPred I z β k → ∀ (d : ℕ), ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ ρ > (0 : ℝ),
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (J : ℝ) (t : ι → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), discrLogAbsDef_6 F ≤ ρ * J → IsInfPlaceFinPlaceMvpolyEqZeroPred I t →
        (∀ l, ht (t l) ≤ C * J) → (∀ f, t (β f) ≠ 0) → (∀ (w : FinitePlace F) i, w (t (z (b w) i)) ≤ 1) →
        (∀ (v : InfinitePlace F) i, v (t (z (a v) i)) ≤ Real.exp (ρ * J)) →
        infPlaceFinPlaceDef_2 (fun f => t (β f)) a b < δ * J

def MvpolyPolyIdealStruct64 {ι ι' : Type} (I : Ideal (MvPolynomial (ι ⊕ ι') ℤ)) : Prop :=
  ∀ (K : Type) [Field K] (x : ι ⊕ ι' → K), IsInfPlaceFinPlaceMvpolyEqZeroPred I x →
    ∀ l, x (.inr l) ∈ Subfield.closure (Set.range fun i => x (.inl i))

def IsPrimeMvpolyPolyExistsPred {ι ι' : Type} (I : Ideal (MvPolynomial (ι ⊕ ι') ℤ)) (u : ι) (k : ℕ) (τ : ι → ℝ) (γ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : ArtinGaloisNs1088 p (ι ⊕ ι') (MatrixLinearNs370.AlgClosureLoc6 p), IsInfPlaceFinPlaceMvpolyEqZeroPred I x₀ →
    ∃ P R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => 2, P ∈ IsSubmoduleAbsLePred p _ _ τ γ ∧ P ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ R ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => x₀ (.inl l)) P ≠ 0 ∧
      ∀ x : ArtinGaloisNs1088 p (ι ⊕ ι') (MatrixLinearNs370.AlgClosureLoc6 p), IsInfPlaceFinPlaceMvpolyEqZeroPred I x →
        ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => x (.inl l)) P =
          (x (.inl u)).coeff 0 ^ p * ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => x (.inl l)) R

def IsMvpolyPolyIdealExistsPred30 : Prop :=
  ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (I : Ideal (MvPolynomial (ι ⊕ ι') ℤ)) (u : ι) (k d : ℕ), 0 < k →
    MvpolyPolyIdealStruct64 I → ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (J γ : ℝ) (x : ι → 𝓞 F) (t : ι' → F) (τ : ι → ℝ), discrLogAbsDef_6 F ≤ ρ * J →
        IsInfPlaceFinPlaceMvpolyEqZeroPred I (Sum.elim (fun l => (x l : F)) t) → (∀ l, logHeightFinrankDef_2 (x l) ≤ τ l * J ∧ τ l ≤ k) → 0 ≤ γ →
        IsPrimeMvpolyPolyExistsPred I u k τ γ → artinGaloisDef (Algebra.norm ℤ (x u)) < (d * γ + 1 / k) * J

end Arithmetic2.CurveReduction
