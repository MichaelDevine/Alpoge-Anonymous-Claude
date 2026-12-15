module
public import Proofs.ArtinGalois.LocTensorLiouvilleUltra
public import Proofs.WittSubspace.LocCoprimeInjCoeff

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.Loc
open Polynomial NumberField PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.WittSubspaceWeightNs10.Core

structure ArtinGaloisNs950 (B : Type) [CommRing B] (η ζ : Type) where
  D : B
  vp : B
  β : B
  W : B[X]
  be : B[X]
  e : B[X]
  y : η → B[X]
  mvpolyPolyDef_720 : ζ → B[X]
  witt_subspace_eq_lem_2366 : ζ → B[X]
  submoduleDef_176 : ζ → B[X]
  θ : ζ → B[X]
  e' : ζ → B[X]

structure ArtinGaloisNs950.ConvexMeasureNs1308 {B η ζ : Type} [CommRing B] (𝒞 : ArtinGaloisNs950 B η ζ) {R : Type} [CommRing R] (χ : B →+* R) (A : Type)
    (E : ζ → Type) [Fintype A] [∀ i, Fintype (E i)] where
  Θ : A → R
  ρ : ∀ i, E i → R
  s : ∀ i, A → E i
  inj : Function.Injective Θ ∧ ∀ i, Function.Injective (ρ i)
  prod_mem_of_submodule_lem_12 : 𝒞.W.map χ = ∏ a, (X - C (Θ a)) ∧ ∀ i, (𝒞.witt_subspace_eq_lem_2366 i).map χ = ∏ σ, (X - C (ρ i σ))
  mvpolyPolyDef_720 : ∀ i a, (𝒞.mvpolyPolyDef_720 i).eval₂ χ (Θ a) = ρ i (s i a)

section
variable {B η ζ R A : Type} {E : ζ → Type} [CommRing B] [CommRing R] [Fintype A] [∀ i, Fintype (E i)]
  {𝒞 : ArtinGaloisNs950 B η ζ} {χ : B →+* R} (S : 𝒞.ConvexMeasureNs1308 χ A E)

def ArtinGaloisNs950.ConvexMeasureNs1308.MatrixLinearNs364 (T : AbelianHeightsNs136 R η ζ A E) : Prop :=
  T.s = S.s ∧ T.vp = χ 𝒞.vp ∧ T.β = χ 𝒞.β ∧
    (∀ i σ, T.mvpolyPolyDef_720 i σ = (𝒞.θ i).eval₂ χ (S.ρ i σ) ∧ T.ep' i σ = (𝒞.e' i).eval₂ χ (S.ρ i σ) ∧
      χ 𝒞.D * T.z i σ = (𝒞.submoduleDef_176 i).eval₂ χ (S.ρ i σ)) ∧
    ∀ a, T.tensor_liouville_eq_lem a = 𝒞.e.eval₂ χ (S.Θ a) ∧ χ 𝒞.D * T.be a = 𝒞.be.eval₂ χ (S.Θ a) ∧
      ∀ j, χ 𝒞.D * T.y j a = (𝒞.y j).eval₂ χ (S.Θ a)

def ArtinGaloisNs950.ConvexMeasureNs1308.GeneralPosition (k₂ : ℕ) : Prop :=
  χ 𝒞.D ≠ 0 ∧ χ 𝒞.vp ≠ 0 ∧ χ 𝒞.β ≠ 0 ∧ (∀ i, Function.Injective fun σ => (𝒞.θ i).eval₂ χ (S.ρ i σ)) ∧
    (∀ i σ, (𝒞.e' i).eval₂ χ (S.ρ i σ) ≠ 0) ∧ ∑ a, 𝒞.e.eval₂ χ (S.Θ a) ^ k₂ ≠ 0
end

def IsArtinGaloisPropPred28 {B η ζ : Type} [CommRing B] [Fintype η] [Fintype ζ] (𝒞 : ArtinGaloisNs950 B η ζ) (k₁ k₂ : ℕ) {M : ℕ} (D' : B) (N : ℕ)
    (b : Fin M → B) : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] (χ : B →+* R),
    (IsUnit (χ D') → IsUnit (χ 𝒞.D) ∧ IsUnit (χ 𝒞.vp) ∧ (𝒞.W.map χ).Separable ∧ ∀ i, ((𝒞.witt_subspace_eq_lem_2366 i).map χ).Separable) ∧
    ∀ (A : Type) (E : ζ → Type) [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.ConvexMeasureNs1308 χ A E),
      (S.GeneralPosition k₂ → χ D' ≠ 0) ∧
      (IsUnit (χ D') → ∃ (T : AbelianHeightsNs136 R η ζ A E) (r : Fin M → R), S.MatrixLinearNs364 T ∧ T.ConvexMeasureSitesNs2 k₁ k₂ ∧
        (∀ a, χ D' ^ N * r a = χ (b a)) ∧ Set.range r = T.forms)

def CoreArithmeticNs156 : Prop :=
  ∀ (B η ζ : Type) [CommRing B] [Fintype η] [Fintype ζ] (𝒞 : ArtinGaloisNs950 B η ζ) (k₁ k₂ : ℕ), 𝒞.W.Monic → (∀ i, (𝒞.witt_subspace_eq_lem_2366 i).Monic) →
    ∃ (D' : B) (M N : ℕ) (b : Fin M → B), IsArtinGaloisPropPred28 𝒞 k₁ k₂ D' N b

def ArtinGaloisNs950.artinGaloisDef_14 {B η ζ : Type} [CommRing B] (𝒞 : ArtinGaloisNs950 B η ζ) (θ e' : ζ → B[X]) (e : B[X]) (vp β : B) : ArtinGaloisNs950 B η ζ :=
  { 𝒞 with θ := θ, e' := e', e := e, vp := vp, β := β }

def ArtinGaloisNs950.ConvexMeasureNs1308.artinGaloisDef_14 {B η ζ : Type} [CommRing B] {𝒞 : ArtinGaloisNs950 B η ζ} {R : Type} [CommRing R] {χ : B →+* R} {A : Type}
    {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.ConvexMeasureNs1308 χ A E) (θ e' : ζ → B[X]) (e : B[X]) (vp β : B) :
    (𝒞.artinGaloisDef_14 θ e' e vp β).ConvexMeasureNs1308 χ A E :=
  { Θ := S.Θ, ρ := S.ρ, s := S.s, inj := S.inj, prod_mem_of_submodule_lem_12 := S.prod_mem_of_submodule_lem_12, mvpolyPolyDef_720 := S.mvpolyPolyDef_720 }

def ConvexMeasurePermNs {ζ : Type} (δ : ℕ) (h : ℝ) (θ e' : ζ → ℚ[X]) (e : ℚ[X]) (vp β : ℚ) : Prop :=
  (∀ a ∈ Set.range θ ∪ Set.range e' ∪ {e}, a.degree < δ ∧ ∀ k, Height.logHeight₁ (a.coeff k) ≤ h) ∧
    Height.logHeight₁ vp ≤ h ∧ Height.logHeight₁ β ≤ h

def artinGaloisDef_152 (δ : ℕ) (schemes_curves_eq_lem_2522 : Bool) : ℕ := if schemes_curves_eq_lem_2522 then δ * (δ + 1) ^ 4 else 0

def IsGaloisCardExistsPred2 : Prop :=
  ∀ δ k₁ k₂ : ℕ, 0 < k₂ → ∃ cN : ℕ, ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : ArtinGaloisNs950 ℚ η ζ)
    (S : 𝒞.ConvexMeasureNs1308 (algebraMap ℚ L) A E) (a₀ : A) (schemes_curves_eq_lem_2522 : Bool) (Ps : Finset ℕ) (w : ℕ → CoreArithmeticInjNs2 L) (MatrixLinearNs1248 : ℕ → ℕ),
    Nat.card (L ≃ₐ[ℚ] L) ≤ δ → Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → 𝒞.D ≠ 0 →
    let v : ℚ[X] → L → L := fun a x => aeval x a / (𝒞.D : L)
    (∀ q ∈ Ps, Over (w q) q ∧ Bounded2 S.Θ (w q) q (MatrixLinearNs1248 q) ∧ (∀ i, Bounded2 (S.ρ i) (w q) q (MatrixLinearNs1248 q)) ∧
      (∀ a, ArtinGaloisNs3068 (w q) q (-MatrixLinearNs1248 q) (v 𝒞.be (S.Θ a)) ∧ ∀ j, ArtinGaloisNs3068 (w q) q (-MatrixLinearNs1248 q) (v (𝒞.y j) (S.Θ a))) ∧
      (∀ i σ, ArtinGaloisNs3068 (w q) q (-MatrixLinearNs1248 q) (v (𝒞.submoduleDef_176 i) (S.ρ i σ))) ∧
      (∀ j, ArtinGaloisNs3068 (w q) q 0 (v (𝒞.y j) (S.Θ a₀))) ∧ (∀ i, ArtinGaloisNs3068 (w q) q 0 (v (𝒞.submoduleDef_176 i) (S.ρ i (S.s i a₀)))) ∧
      (w q).valuation L ((q : L) ^ MatrixLinearNs1248 q) ≤ (w q).valuation L (v 𝒞.be (S.Θ a₀)) ∧
      (schemes_curves_eq_lem_2522 = false → δ < q ∧ ∀ i, ArtinGaloisNs1938 (w q) (S.ρ i (S.s i a₀)))) →
    ∃ θ e' e vp β, ConvexMeasurePermNs δ (cN * (1 + ∑ q ∈ Ps, (MatrixLinearNs1248 q + 1) * Real.log q)) θ e' e vp β ∧
      (S.artinGaloisDef_14 θ e' e vp β).GeneralPosition k₂ ∧ ∀ q ∈ Ps,
        (∀ T, (S.artinGaloisDef_14 θ e' e vp β).MatrixLinearNs364 T → T.ConvexMeasureSitesNs2 k₁ k₂ → ∀ t ∈ T.forms, ArtinGaloisNs3068 (w q) q 0 t) ∧
        matrix_linear_eventually_lem_124 (w q) q (v 𝒞.be (S.Θ a₀)) - 1 - artinGaloisDef_152 δ schemes_curves_eq_lem_2522 * (k₁ + 1) ≤ padicValRat q β

def IsGaloisCardExistsPred : Prop :=
  ∀ δ k₁ k₂ c : ℕ, 0 < k₂ → ∃ cN : ℕ, ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : ArtinGaloisNs950 ℚ η ζ)
    (S : 𝒞.ConvexMeasureNs1308 (algebraMap ℚ L) A E) (a₀ : A) (τ : L →+* ℂ) (B h : ℝ),
    Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → Fintype.card η + Fintype.card ζ ≤ c → 𝒞.D ≠ 0 →
    0 ≤ B → 0 ≤ h →
    let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / (𝒞.D : L))‖
    (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp B ∧ v 𝒞.be (S.Θ a) ≤ Real.exp B ∧ (∀ j, v (𝒞.y j) (S.Θ a) ≤ Real.exp B) ∧
      ∀ a' ≠ a, Real.exp (-B) ≤ ‖τ (S.Θ a - S.Θ a')‖) →
    (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp B ∧ v (𝒞.submoduleDef_176 i) (S.ρ i σ) ≤ Real.exp B ∧
      ∀ σ' ≠ σ, Real.exp (-B) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) →
    Real.exp (-B) ≤ v 𝒞.be (S.Θ a₀) → (∀ j, v (𝒞.y j) (S.Θ a₀) ≤ Real.exp h) →
    (∀ i, v (𝒞.submoduleDef_176 i) (S.ρ i (S.s i a₀)) ≤ Real.exp h) →
    ∃ θ e' e vp β, ConvexMeasurePermNs δ (cN * (B + 1)) θ e' e vp β ∧ (S.artinGaloisDef_14 θ e' e vp β).GeneralPosition k₂ ∧
      (∀ T, (S.artinGaloisDef_14 θ e' e vp β).MatrixLinearNs364 T → T.ConvexMeasureSitesNs2 k₁ k₂ → ∀ t ∈ T.forms, ‖τ t‖ ≤ Real.exp (cN * (h + 1))) ∧
      |(β : ℝ)| ≤ 2 * v 𝒞.be (S.Θ a₀)

def MvpolyPolyLogHeightStruct20 : Prop :=
  ∀ (γ ι : Type) [Fintype γ] [Fintype ι] (m a : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (k : ℕ), m.Monic → ∃ e : ℕ,
    ∀ (J : ℝ) (c : γ → ℤ) (t : ι → ℚ), 1 ≤ J → (∀ g, artinGaloisDef (c g) ≤ J) → (∀ l, Height.logHeight₁ (t l) ≤ k * J) →
    ∃ V : ℕ, 0 < V ∧ Real.log V ≤ e * J ∧ ∀ (L : Type) [Field L] [NumberField L] (x : L),
      zmodDef_250 c (fun l => (t l : L)) x m = 0 → IsIntegral ℤ (V * zmodDef_250 c (fun l => (t l : L)) x a) ∧
        house (V * zmodDef_250 c (fun l => (t l : L)) x a) ≤ Real.exp (e * J)

def FinrankLogExpStruct : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (δ : ℕ) (x : L) (H : ℝ), Module.finrank ℚ L ≤ δ → IsIntegral ℤ x → x ≠ 0 →
    0 ≤ H → house x ≤ Real.exp H →
    ∃ N : ℕ, 0 < N ∧ Real.log N ≤ δ * H ∧ IsIntegral ℤ (N / x) ∧ ∀ τ : L →+* ℂ, Real.exp (-(δ * H)) ≤ ‖τ x‖

def PadicValStruct : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : CoreArithmeticInjNs2 L) (q V : ℕ) (x : L), Over w q → 0 < V →
    IsIntegral ℤ ((V : L) * x) → ArtinGaloisNs3068 w q (-(padicValNat q V : ℤ)) x

def IsPadicValLogPrimeLePred : Prop :=
  ∀ (V : ℕ) (Ps : Finset ℕ), 0 < V → (∀ q ∈ Ps, q.Prime) → ∑ q ∈ Ps, (padicValNat q V : ℝ) * Real.log q ≤ Real.log V

def MvpolyPolyStruct262 : Prop :=
  ∀ (γ ι : Type) [Fintype γ] (F : MvPolynomial (γ ⊕ ι) ℤ), ∃ k, ∀ Q, ∃ J₀ Q' : ℕ, ∀ (J : ℝ) (c : γ → ℤ), J₀ ≤ J →
    (∀ g, Q' * artinGaloisDef (c g) ≤ J) → ArtinGaloisNs60 k Q J (mvpolyPolyDef_454 c MvPolynomial.X F)

end Arithmetic2.WittSubspaceWeightNs10.Loc
