module
public import Proofs.ArtinGalois.LocArtinGaloisNs950

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.Loc
open Polynomial NumberField PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.WittSubspaceWeightNs10.Core

abbrev IsArtinGaloisLtPred22 (ζ : Type) (δ : ℕ) : Type := (ζ × Fin 2 × Fin δ) ⊕ Fin δ ⊕ Fin 2

abbrev ArtinGaloisStruct252 (ν ζ φ : Type) (δ : ℕ) : Type := ν ⊕ Unit ⊕ Option φ × IsArtinGaloisLtPred22 ζ δ

def artinGaloisDef_450 {σ ν ζ φ : Type} {δ : ℕ} (f : Option φ) (v : IsArtinGaloisLtPred22 ζ δ) : σ ⊕ ArtinGaloisStruct252 ν ζ φ δ := .inr (.inr (.inr (f, v)))

def core_arithmetic_eq_lem_15082 {σ ν ζ φ : Type} {δ : ℕ} : σ ⊕ ν → σ ⊕ ArtinGaloisStruct252 ν ζ φ δ := Sum.map id .inl

def mvpolyPolyDef_878 {γ σ ν η ζ φ : Type} (𝒜 : WittSubspaceNs1056 γ (σ ⊕ ν) η ζ φ) (δ : ℕ) (f : Option φ) :
    ArtinGaloisNs950 (MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ) η ζ :=
  let up := (MvPolynomial.rename (R := ℤ) (Sum.map id (core_arithmetic_eq_lem_15082 (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom
  let g := f.getD 𝒜.inf
  let V := fun v => MvPolynomial.X (R := ℤ) (Sum.inr (artinGaloisDef_450 (σ := σ) (ν := ν) f v) : γ ⊕ _)
  { D := up 𝒜.D, W := 𝒜.W.map up, be := (𝒜.be g).map up, y := fun j => (𝒜.y g j).map up,
    mvpolyPolyDef_720 := fun i => (𝒜.mvpolyPolyDef_720 g i).map up, witt_subspace_eq_lem_2366 := fun i => (𝒜.witt_subspace_eq_lem_2366 g i).map up, submoduleDef_176 := fun i => (𝒜.submoduleDef_176 g i).map up,
    vp := V (.inr (.inr 0)), β := V (.inr (.inr 1)), e := ∑ k : Fin δ, C (V (.inr (.inl k))) * X ^ (k : ℕ),
    θ := fun i => ∑ k : Fin δ, C (V (.inl (i, 0, k))) * X ^ (k : ℕ),
    e' := fun i => ∑ k : Fin δ, C (V (.inl (i, 1, k))) * X ^ (k : ℕ) }

def artinGaloisDef_318 {γ σ ν η ζ φ : Type} (𝒜 : WittSubspaceNs1056 γ (σ ⊕ ν) η ζ φ) (g : φ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) : ArtinGaloisNs950 ℚ η ζ :=
  { D := mvpolyPolyDef_454 c t 𝒜.D, W := 𝒜.W.map (mvpolyPolyDef_454 c t), be := (𝒜.be g).map (mvpolyPolyDef_454 c t), y := fun j => (𝒜.y g j).map (mvpolyPolyDef_454 c t),
    mvpolyPolyDef_720 := fun i => (𝒜.mvpolyPolyDef_720 g i).map (mvpolyPolyDef_454 c t), witt_subspace_eq_lem_2366 := fun i => (𝒜.witt_subspace_eq_lem_2366 g i).map (mvpolyPolyDef_454 c t),
    submoduleDef_176 := fun i => (𝒜.submoduleDef_176 g i).map (mvpolyPolyDef_454 c t), vp := 1, β := 1, e := 1, θ := fun _ => 1, e' := fun _ => 1 }

structure ArtinGaloisStruct162 {γ σ ν η ζ φ : Type} (𝒜 : WittSubspaceNs1056 γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
    (L : Type) [Field L] [NumberField L] (ϑ : L) : Prop where
  deg : 𝒜.W.natDegree ≤ δ ∧ ∀ f i, (𝒜.witt_subspace_eq_lem_2366 f i).natDegree ≤ δ
  size : 1 ≤ J ∧ (∀ g, artinGaloisDef (c g) ≤ J) ∧ ∀ l, Height.logHeight₁ (t l) ≤ k * J
  conjecture_proved_entry : 𝒜.MatrixLinearNs622 c ∧ mvpolyPolyDef_454 c t 𝒜.D ≠ 0 ∧ ∀ f i, ((𝒜.witt_subspace_eq_lem_2366 f i).map (mvpolyPolyDef_454 c t)).Separable
  field : Nat.card (L ≃ₐ[ℚ] L) ≤ δ ∧ (𝒜.W.map (mvpolyPolyDef_454 c (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L))).Splits ∧
    (∀ f i, ((𝒜.witt_subspace_eq_lem_2366 f i).map (mvpolyPolyDef_454 c (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L))).Splits) ∧ zmodDef_250 c (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L) ϑ 𝒜.W = 0
  ne : ∀ f, 𝒜.wittSubspaceDef_30 c t ϑ f ≠ 0

def ConvexMeasureNs2232 : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : WittSubspaceNs1056 γ (σ ⊕ ν) η ζ φ) (δ k : ℕ)
    (g : φ), ∃ e : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L),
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

def IsMvpolyPolyPrimeExistsPred72 : Prop :=
  ∀ δ n : ℕ, ∃ coreArithmeticDef_2748 : ℕ, ∀ (γ σ ν η ζ φ : Type) [Fintype η] [Fintype ζ] (𝒜 : WittSubspaceNs1056 γ (σ ⊕ ν) η ζ φ) (inf_place_fld_8 k M N : ℕ)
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

def IsMvpolyPolyGaloisExistsPred : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : WittSubspaceNs1056 γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N : ℕ) (g : φ) (D' : MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ)
    (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ),
    0 < k₂ → IsArtinGaloisPropPred28 (mvpolyPolyDef_878 𝒜 δ (some g)) k₁ k₂ D' N b → ∃ e : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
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

def IsMvpolyPolyGaloisExistsPred2 : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : WittSubspaceNs1056 γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N : ℕ) (D' : MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ),
    0 < k₂ → IsArtinGaloisPropPred28 (mvpolyPolyDef_878 𝒜 δ none) k₁ k₂ D' N b → ∃ e : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
      (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (τ : L →+* ℂ) (h : ℝ),
      ArtinGaloisStruct162 𝒜 δ k J c t L ϑ → 0 ≤ h → (∀ i, ‖τ (𝒜.artinGaloisDef_864 c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      (∀ i, ‖τ (𝒜.artinGaloisDef_98 c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      ∃ Y : IsArtinGaloisLtPred22 ζ δ → ℚ, (∀ v, Height.logHeight₁ (Y v) ≤ e * J) ∧ Y (.inr (.inr 1)) ≠ 0 ∧
        |(Y (.inr (.inr 1)) : ℝ)| ≤ 2 * ‖τ (𝒜.wittSubspaceDef_30 c t ϑ 𝒜.inf)‖ ∧
        ∀ t' : σ ⊕ ArtinGaloisStruct252 ν ζ φ δ → ℚ, t' ∘ core_arithmetic_eq_lem_15082 = t → (∀ v, t' (artinGaloisDef_450 none v) = Y v) →
          mvpolyPolyDef_454 c t' D' ≠ 0 ∧ ∀ a, |((mvpolyPolyDef_454 c t' (b a) / mvpolyPolyDef_454 c t' D' ^ N : ℚ) : ℝ)| ≤ Real.exp (e * (h + 1))

end Arithmetic2.WittSubspaceWeightNs10.Loc
