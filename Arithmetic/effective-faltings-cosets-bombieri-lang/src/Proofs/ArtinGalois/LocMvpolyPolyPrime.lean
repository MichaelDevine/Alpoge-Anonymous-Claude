module
public import Proofs.CoreArithmetic.LocCoreArithmeticEq
public import Proofs.WittSubspace.WittSubspaceNs38Bounded2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.Loc
open Polynomial NumberField PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.WittSubspaceWeightNs10.Core

def IsMvpolyPolyPrimeEqPred4 (δ n coreArithmeticDef_2748 : ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype η] [Fintype ζ] (𝒜 : WittSubspaceNs1056 γ (σ ⊕ ν) η ζ φ) (inf_place_fld_8 k M N : ℕ)
    (f : Option φ) (D' : MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ)
    (c : γ → ℤ) (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) Ω]
    (x : ArtinGaloisNs1088 p (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ) Ω) (r : ArtinGaloisNs1088 p (Fin M) Ω) (Q₀ : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : σ => n)
    (R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : η ⊕ ζ => n),
    0 < n → 0 < 𝒜.W.natDegree → (∀ i, (𝒜.witt_subspace_eq_lem_2366 (f.getD 𝒜.inf) i).natDegree ≤ δ) →
    IsArtinGaloisPropPred28 (mvpolyPolyDef_878 𝒜 δ f) (coreArithmeticDef_2748 * inf_place_fld_8) (linear_recurrence_eq_lem_500 coreArithmeticDef_2748 inf_place_fld_8 k) D' N b → 𝒜.MatrixLinearNs622 c →
    R ∈ IsSubmoduleAbsLePred p _ _ 1 k → R ∈ IsSubmoduleAbsLePred p _ _ (Sum.elim 0 1) inf_place_fld_8 → 𝒜.PolynomialRingsNs232 c p n (f.getD 𝒜.inf) Q₀ R →
    (mvpolyPolyDef_454 c x D').coeff 0 ≠ 0 → (∀ a, mvpolyPolyDef_454 c x D' ^ N * r a = mvpolyPolyDef_454 c x (b a)) →
    ∃ R' ∈ IsSubmoduleAbsLePred p (fun _ : Fin M => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (2 * linear_recurrence_eq_lem_500 coreArithmeticDef_2748 inf_place_fld_8 k + 2 : ℕ),
      ev _ _ (fun l => x (.inl l)) Q₀ = (x (artinGaloisDef_450 f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R'

def IsGaloisLogCardExistsPred {γ σ ν η ζ φ : Type} [Fintype η] [Fintype ζ] (𝒜 : WittSubspaceNs1056 γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) (g : φ) (e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L),
    ArtinGaloisStruct162 𝒜 δ k J c t L ϑ →
    ∃ (A : Type) (E : ζ → Type) (_ : Fintype A) (_ : ∀ i, Fintype (E i)) (_ : ∀ i, DecidableEq (E i))
      (S : (artinGaloisDef_318 𝒜 g c t).ConvexMeasureNs1308 (algebraMap ℚ L) A E) (a₀ : A) (V : ℕ),
      S.Θ a₀ = ϑ ∧ Fintype.card A ≤ δ ∧ (∀ i, Fintype.card (E i) ≤ δ) ∧ 0 < V ∧ Real.log V ≤ e * J ∧
      (∀ (w : CoreArithmeticInjNs2 L) (q : ℕ), Over w q →
        let v : ℚ[X] → L → L := fun a x => aeval x a / ((artinGaloisDef_318 𝒜 g c t).D : L)
        Bounded2 S.Θ w q (padicValNat q V) ∧ (∀ i, Bounded2 (S.ρ i) w q (padicValNat q V)) ∧
        (∀ a, ArtinGaloisNs3068 w q (-(padicValNat q V : ℤ)) (v (artinGaloisDef_318 𝒜 g c t).be (S.Θ a)) ∧
          ∀ j, ArtinGaloisNs3068 w q (-(padicValNat q V : ℤ)) (v ((artinGaloisDef_318 𝒜 g c t).y j) (S.Θ a))) ∧
        (∀ i σ, ArtinGaloisNs3068 w q (-(padicValNat q V : ℤ)) (v ((artinGaloisDef_318 𝒜 g c t).submoduleDef_176 i) (S.ρ i σ))) ∧
        w.valuation L ((q : L) ^ padicValNat q V) ≤ w.valuation L (v (artinGaloisDef_318 𝒜 g c t).be (S.Θ a₀))) ∧
      ∀ τ : L →+* ℂ,
        let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / ((artinGaloisDef_318 𝒜 g c t).D : L))‖
        (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp (e * J) ∧ v (artinGaloisDef_318 𝒜 g c t).be (S.Θ a) ≤ Real.exp (e * J) ∧
          (∀ j, v ((artinGaloisDef_318 𝒜 g c t).y j) (S.Θ a) ≤ Real.exp (e * J)) ∧
          ∀ a' ≠ a, Real.exp (-(e * J)) ≤ ‖τ (S.Θ a - S.Θ a')‖) ∧
        (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp (e * J) ∧ v ((artinGaloisDef_318 𝒜 g c t).submoduleDef_176 i) (S.ρ i σ) ≤ Real.exp (e * J) ∧
          ∀ σ' ≠ σ, Real.exp (-(e * J)) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) ∧
        Real.exp (-(e * J)) ≤ v (artinGaloisDef_318 𝒜 g c t).be (S.Θ a₀)

def IsMvpolyPolyPropPred92 {γ σ ν η ζ φ : Type} (𝒜 : WittSubspaceNs1056 γ (σ ⊕ ν) η ζ φ) (δ k k₁ : ℕ) {M : ℕ} (N : ℕ) (g : φ)
    (D' : MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ) (e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
      (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes) (w : Nat.Primes → CoreArithmeticInjNs2 L),
      ArtinGaloisStruct162 𝒜 δ k J c t L ϑ → ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
      (∀ q ∈ Ps, Over (w q) q ∧ (∀ i, (w q).valuation L (𝒜.artinGaloisDef_864 c t ϑ g i) ≤ 1) ∧
        (∀ i, (w q).valuation L (𝒜.artinGaloisDef_98 c t ϑ g i) ≤ 1) ∧
        (𝒜.schemes_curves_eq_lem_2522 g = false → δ < (q : ℕ) ∧ ∀ i, ArtinGaloisNs1938 (w q) (𝒜.convexMeasureDef_152 c t ϑ g i))) →
      ∃ Y : IsArtinGaloisLtPred22 ζ δ → ℚ, (∀ v, Height.logHeight₁ (Y v) ≤ e * J) ∧ Y (.inr (.inr 1)) ≠ 0 ∧
        (∀ q ∈ Ps, matrix_linear_eventually_lem_124 (w q) q (𝒜.wittSubspaceDef_30 c t ϑ g) - 1 - artinGaloisDef_152 δ (𝒜.schemes_curves_eq_lem_2522 g) * (k₁ + 1) ≤
          padicValRat q (Y (.inr (.inr 1)))) ∧
        ∀ t' : σ ⊕ ArtinGaloisStruct252 ν ζ φ δ → ℚ, t' ∘ core_arithmetic_eq_lem_15082 = t → (∀ v, t' (artinGaloisDef_450 (some g) v) = Y v) →
          mvpolyPolyDef_454 c t' D' ≠ 0 ∧ ∀ q ∈ Ps, ∀ a, 0 ≤ padicValRat q (mvpolyPolyDef_454 c t' (b a) / mvpolyPolyDef_454 c t' D' ^ N)

def IsMvpolyPolyPropPred100 {γ σ ν η ζ φ : Type} (𝒜 : WittSubspaceNs1056 γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) {M : ℕ} (N : ℕ)
    (D' : MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ) (e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
      (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (τ : L →+* ℂ) (h : ℝ),
      ArtinGaloisStruct162 𝒜 δ k J c t L ϑ → 0 ≤ h → (∀ i, ‖τ (𝒜.artinGaloisDef_864 c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      (∀ i, ‖τ (𝒜.artinGaloisDef_98 c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      ∃ Y : IsArtinGaloisLtPred22 ζ δ → ℚ, (∀ v, Height.logHeight₁ (Y v) ≤ e * J) ∧ Y (.inr (.inr 1)) ≠ 0 ∧
        |(Y (.inr (.inr 1)) : ℝ)| ≤ 2 * ‖τ (𝒜.wittSubspaceDef_30 c t ϑ 𝒜.inf)‖ ∧
        ∀ t' : σ ⊕ ArtinGaloisStruct252 ν ζ φ δ → ℚ, t' ∘ core_arithmetic_eq_lem_15082 = t → (∀ v, t' (artinGaloisDef_450 none v) = Y v) →
          mvpolyPolyDef_454 c t' D' ≠ 0 ∧ ∀ a, |((mvpolyPolyDef_454 c t' (b a) / mvpolyPolyDef_454 c t' D' ^ N : ℚ) : ℝ)| ≤ Real.exp (e * (h + 1))

def IsCardLePred106 (e : ℕ → ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : WittSubspaceNs1056 γ (σ ⊕ ν) η ζ φ)
    (δ k G : ℕ) (g : φ), WittSubspaceNs38.IsWittSubspaceEqPred650 G 𝒜 →
    δ + k + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ ≤ G → IsGaloisLogCardExistsPred 𝒜 δ k g (e G)

def IsMvpolyPolyCardLePred (e : ℕ → ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : WittSubspaceNs1056 γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N G : ℕ) (g : φ) (D' : MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ)
    (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ), WittSubspaceNs38.IsWittSubspaceEqPred650 G 𝒜 →
    δ + k + k₁ + k₂ + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ ≤ G →
    0 < k₂ → IsArtinGaloisPropPred28 (mvpolyPolyDef_878 𝒜 δ (some g)) k₁ k₂ D' N b → IsMvpolyPolyPropPred92 𝒜 δ k k₁ N g D' b (e G)

def IsMvpolyPolyCardLePred36 (e : ℕ → ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : WittSubspaceNs1056 γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N G : ℕ) (D' : MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ)
    (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ), WittSubspaceNs38.IsWittSubspaceEqPred650 G 𝒜 →
    δ + k + k₁ + k₂ + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ ≤ G →
    0 < k₂ → IsArtinGaloisPropPred28 (mvpolyPolyDef_878 𝒜 δ none) k₁ k₂ D' N b → IsMvpolyPolyPropPred100 𝒜 δ k N D' b (e G)

def ArtinGaloisNs950.Bounded2 {ι η ζ : Type} (𝒞 : ArtinGaloisNs950 (MvPolynomial ι ℤ) η ζ) (G : ℕ) : Prop :=
  (WittSubspaceNs38.Bounded2 G 𝒞.D ∧ WittSubspaceNs38.Bounded2 G 𝒞.vp ∧ WittSubspaceNs38.Bounded2 G 𝒞.β) ∧
    (WittSubspaceNs38.PolynomialRingsNs1488 G 𝒞.W ∧ WittSubspaceNs38.PolynomialRingsNs1488 G 𝒞.be ∧ WittSubspaceNs38.PolynomialRingsNs1488 G 𝒞.e) ∧ (∀ j, WittSubspaceNs38.PolynomialRingsNs1488 G (𝒞.y j)) ∧
    ∀ i, WittSubspaceNs38.PolynomialRingsNs1488 G (𝒞.mvpolyPolyDef_720 i) ∧ WittSubspaceNs38.PolynomialRingsNs1488 G (𝒞.witt_subspace_eq_lem_2366 i) ∧ WittSubspaceNs38.PolynomialRingsNs1488 G (𝒞.submoduleDef_176 i) ∧
      WittSubspaceNs38.PolynomialRingsNs1488 G (𝒞.θ i) ∧ WittSubspaceNs38.PolynomialRingsNs1488 G (𝒞.e' i)

def IsMvpolyPolyCardExistsPred34 (ce : ℕ → ℕ) : Prop :=
  ∀ (ι η ζ : Type) [Fintype η] [Fintype ζ] (𝒞 : ArtinGaloisNs950 (MvPolynomial ι ℤ) η ζ) (k₁ k₂ G : ℕ), 𝒞.W.Monic →
    (∀ i, (𝒞.witt_subspace_eq_lem_2366 i).Monic) → k₁ + k₂ + Fintype.card η + Fintype.card ζ ≤ G → 𝒞.Bounded2 G →
    ∃ (D' : MvPolynomial ι ℤ) (M N : ℕ) (b : Fin M → MvPolynomial ι ℤ), IsArtinGaloisPropPred28 𝒞 k₁ k₂ D' N b ∧ M ≤ ce G ∧ N ≤ ce G ∧
      WittSubspaceNs38.Bounded2 (ce G) D' ∧ ∀ a, WittSubspaceNs38.Bounded2 (ce G) (b a)

end Arithmetic2.WittSubspaceWeightNs10.Loc
