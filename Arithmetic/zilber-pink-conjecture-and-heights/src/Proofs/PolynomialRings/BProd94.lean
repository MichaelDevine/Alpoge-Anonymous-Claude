import Mathlib
import Proofs.ComplexAnalytic.FAckermannBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.B

open scoped NNReal ENNReal Topology
open Filter

noncomputable section

def prodDef_94 {σ : Type} [Fintype σ] {A : Type} [CommMonoid A] (x : σ → A) (α : σ →₀ ℕ) : A :=
  ∏ i, x i ^ α i

def wt {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) : ℝ≥0∞ :=
  ∏ i, (ρ i : ℝ≥0∞) ^ α i

def coeffNormSumDef_2 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) : ℝ≥0∞ :=
  ∑' α : σ →₀ ℕ, (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α

def IsAbsLtPred30 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) : Set (MvPowerSeries σ ℂ) :=
  {f | coeffNormSumDef_2 ρ f < ⊤}

def IsPolynomialRingsLtPred8 {σ : Type} (ρ : σ → ℝ≥0) : Prop := ∀ i, 0 < ρ i

def IsAbsExistsPred254 (σ : Type) [Fintype σ] : Set (MvPowerSeries σ ℂ) :=
  {f | ∃ ρ : σ → ℝ≥0, IsPolynomialRingsLtPred8 ρ ∧ coeffNormSumDef_2 ρ f < ⊤}

def polynomialRingsDef_784 {σ : Type} [Fintype σ] {A : Type} [NormedCommRing A] [NormedAlgebra ℂ A] (y : σ → A)
    (f : MvPowerSeries σ ℂ) : A :=
  ∑' α : σ →₀ ℕ, MvPowerSeries.coeff α f • prodDef_94 y α

def ev {σ : Type} [Fintype σ] (f : MvPowerSeries σ ℂ) (x : σ → ℂ) : ℂ := polynomialRingsDef_784 x f

def polynomialRingsDef_500 {Λ X : Type} (γ : Λ →₀ ℕ) (β : X →₀ ℕ) : Λ ⊕ X →₀ ℕ :=
  Finsupp.sumFinsuppEquivProdFinsupp.symm (γ, β)

def slice {Λ X : Type} (f : MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) : MvPowerSeries Λ ℂ :=
  fun γ => MvPowerSeries.coeff (polynomialRingsDef_500 γ β) f

open Classical in
def coeffDef_74 {Λ X : Type} (a : MvPowerSeries Λ ℂ) : MvPowerSeries (Λ ⊕ X) ℂ :=
  fun γ => if (Finsupp.sumFinsuppEquivProdFinsupp γ).2 = 0 then
    MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp γ).1 a else 0

def polynomialRingsDef_100 {Λ X : Type} (β : X →₀ ℕ) : MvPowerSeries (Λ ⊕ X) ℂ :=
  MvPowerSeries.monomial (polynomialRingsDef_500 0 β) 1

open Classical in
def polynomialRingsDef_204 {σ : Type} [Fintype σ] (S : Finset σ) (n : ℕ) (f : MvPowerSeries σ ℂ) :
    MvPowerSeries σ ℂ :=
  fun α => if (∑ i ∈ S, α i) < n ∧ ∀ i, i ∉ S → α i = 0 then MvPowerSeries.coeff α f else 0

def polynomialRingsDef_778 {Y : Type} (s : ℂ) (y : Y → ℂ) : Option Y → ℂ := fun o => Option.elim o s y

def polynomialRingsDef_82 {Y R ArtinGaloisStruct252 : Type} (γ : Y ⊕ (R ⊕ ArtinGaloisStruct252) →₀ ℕ) : ArtinGaloisStruct252 →₀ ℕ :=
  (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp γ).2).2

def IsPolynomialRingsPropPred30 {σ : Type} [Fintype σ] {J : Type} [Fintype J] (a : J → MvPowerSeries σ ℂ)
    (f : MvPowerSeries σ ℂ) : Prop :=
  ∃ h : J → MvPowerSeries σ ℂ, (∀ j, h j ∈ IsAbsExistsPred254 σ) ∧ f = ∑ j, h j * a j

def matrix_linear_eq_lem_128 {D R : Type} [Fintype D] [Fintype R] [DecidableEq D] (h : (D → ℂ) → (R → ℂ))
    (x : D → ℂ) : Matrix R D ℂ :=
  LinearMap.toMatrix' ((fderiv ℂ h x : (D → ℂ) →L[ℂ] (R → ℂ)) : (D → ℂ) →ₗ[ℂ] (R → ℂ))

def mvpolyPolyIdealDef_40 {V : Type} (ConvexMeasureNs1902 : Finset V) (G : V → MvPolynomial V ℂ) :
    Set (Ideal (MvPolynomial V ℂ)) :=
  {𝔭 | 𝔭.IsPrime ∧ (∀ j, j ∉ ConvexMeasureNs1902 → G j ∈ 𝔭) ∧
    ∀ f ∈ MvPolynomial.supported ℂ (ConvexMeasureNs1902 : Set V), f ∈ 𝔭 → f = 0}

def NormStruct24 : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ : σ → ℝ≥0) (f g : MvPowerSeries σ ℂ) (c : ℂ),
    coeffNormSumDef_2 ρ (f + g) ≤ coeffNormSumDef_2 ρ f + coeffNormSumDef_2 ρ g ∧
      coeffNormSumDef_2 ρ (c • f) = (‖c‖₊ : ℝ≥0∞) * coeffNormSumDef_2 ρ f ∧ coeffNormSumDef_2 ρ 1 = 1

def PolynomialRingsStruct182 : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ : σ → ℝ≥0) (f g : MvPowerSeries σ ℂ),
    coeffNormSumDef_2 ρ (f * g) ≤ coeffNormSumDef_2 ρ f * coeffNormSumDef_2 ρ g

def PolynomialRingsStruct418 : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ ρ' : σ → ℝ≥0), (∀ i, ρ i ≤ ρ' i) →
    ∀ f : MvPowerSeries σ ℂ, coeffNormSumDef_2 ρ f ≤ coeffNormSumDef_2 ρ' f

def HasSumCoeffSumStruct : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ : σ → ℝ≥0), IsPolynomialRingsLtPred8 ρ → ∀ F : ℕ → MvPowerSeries σ ℂ,
    ∑' k, coeffNormSumDef_2 ρ (F k) < ⊤ → ∃ f : MvPowerSeries σ ℂ,
      (∀ α, HasSum (fun k => MvPowerSeries.coeff α (F k)) (MvPowerSeries.coeff α f)) ∧
        coeffNormSumDef_2 ρ f ≤ ∑' k, coeffNormSumDef_2 ρ (F k)

def HasSumCoeffNormStruct : Prop :=
  ∀ (σ : Type) [Fintype σ] (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
    ‖(1 : A)‖ ≤ 1 → ∀ (ρ : σ → ℝ≥0) (y : σ → A), (∀ i, ‖y i‖ ≤ (ρ i : ℝ)) →
      ∀ f ∈ IsAbsLtPred30 ρ, ∀ g ∈ IsAbsLtPred30 ρ,
        HasSum (fun α => MvPowerSeries.coeff α f • prodDef_94 y α) (polynomialRingsDef_784 y f) ∧
          ‖polynomialRingsDef_784 y f‖ ≤ (coeffNormSumDef_2 ρ f).toReal ∧ polynomialRingsDef_784 y (f + g) = polynomialRingsDef_784 y f + polynomialRingsDef_784 y g ∧
          polynomialRingsDef_784 y (f * g) = polynomialRingsDef_784 y f * polynomialRingsDef_784 y g ∧ polynomialRingsDef_784 y (1 : MvPowerSeries σ ℂ) = 1 ∧
          ∀ c : ℂ, polynomialRingsDef_784 y (c • f) = c • polynomialRingsDef_784 y f

def PolynomialRingsStruct56 : Prop :=
  ∀ (σ : Type) [Fintype σ] (Φ : (σ → ℂ) → ℂ),
    AnalyticAt ℂ Φ 0 ↔ ∃ f ∈ IsAbsExistsPred254 σ, Φ =ᶠ[𝓝 0] ev f

def IsPolynomialRingsMemPred2 : Prop :=
  ∀ f ∈ IsAbsExistsPred254 Unit, ∀ g ∈ IsAbsExistsPred254 Unit, ev f =ᶠ[𝓝 0] ev g → f = g

def NormStruct38 : Prop :=
  ∀ (σ : Type) [Fintype σ] (S : Finset σ) (ρ r₁ r₂ : ℝ≥0) (n : ℕ) (f : MvPowerSeries σ ℂ)
    (x : σ → ℂ), 0 < ρ → r₁ ≤ ρ → r₂ ≤ ρ → coeffNormSumDef_2 (fun _ => ρ) f < ⊤ →
    (∀ i ∈ S, ‖x i‖ ≤ (r₁ : ℝ)) → (∀ i, i ∉ S → ‖x i‖ ≤ (r₂ : ℝ)) →
    ‖ev (f - polynomialRingsDef_204 S n f) x‖ ≤
      (coeffNormSumDef_2 (fun _ => ρ) f).toReal * (((r₁ : ℝ) / ρ) ^ n + (r₂ : ℝ) / ρ)

def SumStruct94 : Prop :=
  ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (h_step_hyp_25870 : Λ → ℝ≥0) (h_step_hyp_15456 : X → ℝ≥0)
    (f : MvPowerSeries (Λ ⊕ X) ℂ),
    coeffNormSumDef_2 (Sum.elim h_step_hyp_25870 h_step_hyp_15456) f = ∑' β : X →₀ ℕ, coeffNormSumDef_2 h_step_hyp_25870 (slice f β) * wt h_step_hyp_15456 β

def InjCoeffStruct : Prop :=
  ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (ρ : σ → ℝ≥0) (ρ' : τ → ℝ≥0)
    (e : (σ →₀ ℕ) → (τ →₀ ℕ)), Function.Injective e → (∀ α, wt ρ' (e α) ≤ wt ρ α) →
    ∀ (f : MvPowerSeries σ ℂ) (g : MvPowerSeries τ ℂ),
      (∀ α, MvPowerSeries.coeff (e α) g = MvPowerSeries.coeff α f) →
      (∀ β, β ∉ Set.range e → MvPowerSeries.coeff β g = 0) → coeffNormSumDef_2 ρ' g ≤ coeffNormSumDef_2 ρ f

def coeffDef_82 {σ τ : Type} (e : σ ≃ τ) (f : MvPowerSeries σ ℂ) : MvPowerSeries τ ℂ :=
  fun β => MvPowerSeries.coeff (Finsupp.equivMapDomain e.symm β) f

def IsHasSumNormLePred : Prop :=
  (∀ (Λ X : Type) [Fintype Λ] [Fintype X] (h_step_hyp_25870 : Λ → ℝ≥0) (h_step_hyp_15456 : X → ℝ≥0)
      (f : MvPowerSeries (Λ ⊕ X) ℂ), coeffNormSumDef_2 (Sum.elim h_step_hyp_25870 h_step_hyp_15456) f < ⊤ →
      ∀ (lam : Λ → ℂ) (x : X → ℂ), (∀ i, ‖lam i‖ ≤ (h_step_hyp_25870 i : ℝ)) → (∀ i, ‖x i‖ ≤ (h_step_hyp_15456 i : ℝ)) →
        HasSum (fun β : X →₀ ℕ => ev (slice f β) lam * prodDef_94 x β) (ev f (Sum.elim lam x))) ∧
  (∀ (Λ X : Type) [Fintype Λ] [Fintype X] (a : MvPowerSeries Λ ℂ) (lam : Λ → ℂ) (x : X → ℂ),
      ev (coeffDef_74 (X := X) a) (Sum.elim lam x) = ev a lam) ∧
  (∀ (σ τ : Type) [Fintype σ] [Fintype τ] (e : σ ≃ τ) (f : MvPowerSeries σ ℂ) (y : τ → ℂ),
      ev (coeffDef_82 e f) y = ev f (fun i => y (e i)))

def ArtinGaloisNs1758 : Prop :=
  ∀ (σ J : Type) [Fintype σ] [Fintype J] (ρ : σ → ℝ≥0), IsPolynomialRingsLtPred8 ρ →
    ∀ (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ), (∀ j, coeffNormSumDef_2 ρ (u j) ≤ wt ρ (α j) / 2) →
    ∀ f ∈ IsAbsLtPred30 ρ, ∃ (h : J → MvPowerSeries σ ℂ) (r : MvPowerSeries σ ℂ),
      f = ∑ j, h j * (MvPowerSeries.monomial (α j) 1 + u j) + r ∧
        ∑ j, coeffNormSumDef_2 ρ (h j) * wt ρ (α j) ≤ 2 * coeffNormSumDef_2 ρ f ∧
        ∀ β, MvPowerSeries.coeff β r ≠ 0 → ∀ j, ¬ α j ≤ β

def CoeffSumStruct : Prop :=
  ∀ (σ : Type) [Fintype σ] (ω : σ → ℕ), (∀ i, 0 < ω i) →
    ∀ (g : MvPowerSeries σ ℂ) (α₀ : σ →₀ ℕ), g ∈ IsAbsExistsPred254 σ → MvPowerSeries.coeff α₀ g = 1 →
    (∀ α, α ≠ α₀ → MvPowerSeries.coeff α g ≠ 0 → ∑ i, ω i * α₀ i < ∑ i, ω i * α i) →
    ∀ᶠ θ in 𝓝[>] (0 : ℝ≥0),
      coeffNormSumDef_2 (fun i => θ ^ ω i) (g - MvPowerSeries.monomial α₀ 1) ≤ wt (fun i => θ ^ ω i) α₀ / 2

def CoeffStruct2 : Prop :=
  ∀ (Y : Type) [Fintype Y] (P : MvPowerSeries (Option Y) ℂ) (μ : ℕ), P ∈ IsAbsExistsPred254 (Option Y) →
    (∀ k < μ, MvPowerSeries.coeff (Finsupp.single none k) P = 0) →
    MvPowerSeries.coeff (Finsupp.single none μ) P ≠ 0 →
    ∀ f ∈ IsAbsExistsPred254 (Option Y), ∃ h ∈ IsAbsExistsPred254 (Option Y),
      ∀ α : Option Y →₀ ℕ, μ ≤ α none → MvPowerSeries.coeff α (f - h * P) = 0

def PolynomialRingsStruct364 : Prop :=
  ∀ (Y : Type) [Fintype Y] (f : (Option Y → ℂ) → ℂ), AnalyticAt ℂ f 0 → ¬ (f =ᶠ[𝓝 0] 0) →
    ∃ c : Y → ℤ, ¬ ((fun s : ℂ => f (polynomialRingsDef_778 s (fun i => s * (c i : ℂ)))) =ᶠ[𝓝 0] 0)

def SumStruct74 : Prop :=
  ∀ (σ K : Type) [Fintype σ] [Fintype K] (J : K → Type) [∀ k, Fintype (J k)]
    (a : ∀ k, J k → MvPowerSeries σ ℂ), (∀ k j, a k j ∈ IsAbsExistsPred254 σ) →
    ∀ ε : ℝ≥0, 0 < ε → ∃ ρ : σ → ℝ≥0, IsPolynomialRingsLtPred8 ρ ∧ (∀ i, ρ i < ε) ∧ ∃ C : ℝ≥0,
      ∀ k, ∀ f ∈ IsAbsLtPred30 ρ, IsPolynomialRingsPropPred30 (a k) f →
        ∃ h : J k → MvPowerSeries σ ℂ, f = ∑ j, h j * a k j ∧
          ∀ j, coeffNormSumDef_2 ρ (h j) ≤ (C : ℝ≥0∞) * coeffNormSumDef_2 ρ f

def PolynomialRingsStruct152 : Prop :=
  ∀ (σ : Type) [Fintype σ] (S : Set (MvPowerSeries σ ℂ)), S ⊆ IsAbsExistsPred254 σ →
    ∃ F : Finset (MvPowerSeries σ ℂ), (↑F : Set (MvPowerSeries σ ℂ)) ⊆ S ∧
      ∀ f ∈ S, IsPolynomialRingsPropPred30 (fun x : F => (x : MvPowerSeries σ ℂ)) f

def MatrixLinearNs1352 : Prop :=
  ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (Φ : MvPowerSeries (Λ ⊕ X) ℂ), Φ ∈ IsAbsExistsPred254 (Λ ⊕ X) →
    ∃ (A : Finset (X →₀ ℕ)) (U : (X →₀ ℕ) → MvPowerSeries (Λ ⊕ X) ℂ),
      (∀ β ∈ A, slice Φ β ≠ 0) ∧ (∀ β ∈ A, U β ∈ IsAbsExistsPred254 (Λ ⊕ X) ∧ slice (U β) 0 = 1) ∧
        Φ = ∑ β ∈ A, coeffDef_74 (slice Φ β) * polynomialRingsDef_100 β * U β

def MatrixLinearNs1398 : Prop :=
  ∀ (Y ArtinGaloisStruct252 : Type) [Fintype Y] [Fintype ArtinGaloisStruct252] (ℓ : ℕ)
    (lt : (ArtinGaloisStruct252 →₀ ℕ) → (ArtinGaloisStruct252 →₀ ℕ) → Prop), IsStrictTotalOrder (ArtinGaloisStruct252 →₀ ℕ) lt →
    (∀ a b c, lt a b → lt (a + c) (b + c)) → (∀ b, b ≠ 0 → lt 0 b) →
    ∀ κ : ArtinGaloisStruct252 → Fin ℓ → ℚ,
    ∃ (r : ℕ) (β β' : Fin r → ArtinGaloisStruct252 →₀ ℕ),
      (∀ i, lt (β' i) (β i) ∧ TensorLiouvilleNs66.F.ackermannBound κ (β i) = TensorLiouvilleNs66.F.ackermannBound κ (β' i)) ∧
      ∀ Φ ∈ IsAbsExistsPred254 (Y ⊕ ArtinGaloisStruct252), ∃ h_step_hyp_26664 ∈ IsAbsExistsPred254 (Y ⊕ (Fin r ⊕ ArtinGaloisStruct252)),
        (∀ γ γ' : Y ⊕ (Fin r ⊕ ArtinGaloisStruct252) →₀ ℕ, MvPowerSeries.coeff γ h_step_hyp_26664 ≠ 0 →
          MvPowerSeries.coeff γ' h_step_hyp_26664 ≠ 0 → TensorLiouvilleNs66.F.ackermannBound κ (polynomialRingsDef_82 γ) = TensorLiouvilleNs66.F.ackermannBound κ (polynomialRingsDef_82 γ') →
          polynomialRingsDef_82 γ = polynomialRingsDef_82 γ') ∧
        ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ C : ℕ, ∀ (y : Y → ℂ) (lam : Fin r → ℂ) (ν : ArtinGaloisStruct252 → ℂ),
          (∀ i, ‖y i‖ < (ρ : ℝ)) → (∀ j, ‖ν j‖ < (ρ : ℝ)) → (∀ i, ‖lam i‖ ≤ (ρ : ℝ) ^ C) →
          (∀ i, prodDef_94 ν (β i) = lam i * prodDef_94 ν (β' i)) →
          ev h_step_hyp_26664 (Sum.elim y (Sum.elim lam ν)) = ev Φ (Sum.elim y ν)

def DetDerivCardStruct : Prop :=
  ∀ (D R : Type) [Fintype D] [Fintype R] [DecidableEq D] (h : (D → ℂ) → (R → ℂ)),
    ContDiffAt ℂ 1 h 0 →
    (∀ (k : ℕ) (e₁ : Fin k → R) (e₂ : Fin k → D), ((matrix_linear_eq_lem_128 h 0).submatrix e₁ e₂).det = 0 →
      ∀ᶠ x in 𝓝 0, ((matrix_linear_eq_lem_128 h x).submatrix e₁ e₂).det = 0) →
    (matrix_linear_eq_lem_128 h 0).rank < Fintype.card D →
    ∃ γ : ℂ → (D → ℂ), γ 0 = 0 ∧ AnalyticAt ℂ γ 0 ∧ deriv γ 0 ≠ 0 ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), h (γ w) = h 0

def MvpolyPolyCardStruct34 : Prop :=
  ∀ (V : Type) [Fintype V] (ConvexMeasureNs1902 : Finset V) (δ : ℕ) (G : V → MvPolynomial V ℂ),
    (∀ j, j ∉ ConvexMeasureNs1902 → G j ≠ 0 ∧ G j ∈ MvPolynomial.supported ℂ (insert j (↑ConvexMeasureNs1902 : Set V)) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ) →
    (mvpolyPolyIdealDef_40 ConvexMeasureNs1902 G).Finite ∧ (mvpolyPolyIdealDef_40 ConvexMeasureNs1902 G).ncard ≤ δ ^ (Fintype.card V - ConvexMeasureNs1902.card)

def WittSubspaceWeightNs6 : Prop :=
  NormStruct24 → PolynomialRingsStruct182 → PolynomialRingsStruct418 → HasSumCoeffSumStruct → HasSumCoeffNormStruct → PolynomialRingsStruct56 → IsPolynomialRingsMemPred2 → NormStruct38 → SumStruct94 → InjCoeffStruct → IsHasSumNormLePred → ArtinGaloisNs1758 → CoeffSumStruct → CoeffStruct2 → SumStruct74 → PolynomialRingsStruct152 →
    MatrixLinearNs1352 → MatrixLinearNs1398 → DetDerivCardStruct → MvpolyPolyCardStruct34 →
      TensorLiouvilleNs66.F.AnalyticOrderSumStruct ∧ TensorLiouvilleNs66.F.IsComplexAnalyticExistsPred6 ∧ TensorLiouvilleNs66.F.IsNormSumProdEventuallyPred ∧ TensorLiouvilleNs66.F.IsFinrankMatrixDetEventuallyPred ∧ MvpolyPolyCardStruct34

theorem mvpoly_poly_supp_ne_zero_lem_2 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) : coeffNormSumDef_2 ρ 0 = 0 := by
  simp [coeffNormSumDef_2]

theorem mvpoly_poly_supp_ne_zero_lem_10 (V : Type) [Fintype V] (δ : ℕ) (G : V → MvPolynomial V ℂ) :
    ∀ j, j ∉ (Finset.univ : Finset V) → G j ≠ 0 ∧
      G j ∈ MvPolynomial.supported ℂ (insert j (↑(Finset.univ : Finset V) : Set V)) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ :=
  fun j hj => absurd (Finset.mem_univ j) hj

theorem polynomial_rings_ne_zero_lem_436 :
    IsStrictTotalOrder (Empty →₀ ℕ) (fun _ _ => False) ∧
      (∀ a b c : Empty →₀ ℕ, False → (fun _ _ => False) (a + c) (b + c)) ∧
      ∀ b : Empty →₀ ℕ, b ≠ 0 → False :=
  ⟨{ trichotomous := fun a b _ _ => Subsingleton.elim a b,
     irrefl := fun _ h => h, trans := fun _ _ _ h _ => h },
   fun _ _ _ h => h, fun _ hb => hb (Subsingleton.elim _ _)⟩

end

end TensorLiouvilleNs66.B
