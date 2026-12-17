import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDet53

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.B

open scoped NNReal ENNReal Topology
open Filter

noncomputable section

def aux_decl_790 {σ : Type} [Fintype σ] {A : Type} [CommMonoid A] (x : σ → A) (α : σ →₀ ℕ) : A :=
  ∏ i, x i ^ α i

def wt {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) : ℝ≥0∞ :=
  ∏ i, (ρ i : ℝ≥0∞) ^ α i

def coeffSumDef_14 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) : ℝ≥0∞ :=
  ∑' α : σ →₀ ℕ, (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α

def aux_sym_7891 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) : Set (MvPowerSeries σ ℂ) :=
  {f | coeffSumDef_14 ρ f < ⊤}

def nnrealDef_6 {σ : Type} (ρ : σ → ℝ≥0) : Prop := ∀ i, 0 < ρ i

def complexNnrealDef (σ : Type) [Fintype σ] : Set (MvPowerSeries σ ℂ) :=
  {f | ∃ ρ : σ → ℝ≥0, nnrealDef_6 ρ ∧ coeffSumDef_14 ρ f < ⊤}

def aux_sym_6737 {σ : Type} [Fintype σ] {A : Type} [NormedCommRing A] [NormedAlgebra ℂ A] (y : σ → A)
    (f : MvPowerSeries σ ℂ) : A :=
  ∑' α : σ →₀ ℕ, MvPowerSeries.coeff α f • aux_decl_790 y α

def ev {σ : Type} [Fintype σ] (f : MvPowerSeries σ ℂ) (x : σ → ℂ) : ℂ := aux_sym_6737 x f

def auxDef_5687 {Λ X : Type} (γ : Λ →₀ ℕ) (β : X →₀ ℕ) : Λ ⊕ X →₀ ℕ :=
  Finsupp.sumFinsuppEquivProdFinsupp.symm (γ, β)

def slice {Λ X : Type} (f : MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) : MvPowerSeries Λ ℂ :=
  fun γ => MvPowerSeries.coeff (auxDef_5687 γ β) f

open Classical in
def complexCoeffFinsuppDef_3 {Λ X : Type} (a : MvPowerSeries Λ ℂ) : MvPowerSeries (Λ ⊕ X) ℂ :=
  fun γ => if (Finsupp.sumFinsuppEquivProdFinsupp γ).2 = 0 then
    MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp γ).1 a else 0

def aux_sym_890 {Λ X : Type} (β : X →₀ ℕ) : MvPowerSeries (Λ ⊕ X) ℂ :=
  MvPowerSeries.monomial (auxDef_5687 0 β) 1

open Classical in
def aux_sym_1769 {σ : Type} [Fintype σ] (S : Finset σ) (n : ℕ) (f : MvPowerSeries σ ℂ) :
    MvPowerSeries σ ℂ :=
  fun α => if (∑ i ∈ S, α i) < n ∧ ∀ i, i ∉ S → α i = 0 then MvPowerSeries.coeff α f else 0

def complexOptionDef_8 {Y : Type} (s : ℂ) (y : Y → ℂ) : Option Y → ℂ := fun o => Option.elim o s y

def finsuppDef_5 {Y R aux_sym_4414 : Type} (γ : Y ⊕ (R ⊕ aux_sym_4414) →₀ ℕ) : aux_sym_4414 →₀ ℕ :=
  (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp γ).2).2

def complexSumDef_31 {σ : Type} [Fintype σ] {J : Type} [Fintype J] (a : J → MvPowerSeries σ ℂ)
    (f : MvPowerSeries σ ℂ) : Prop :=
  ∃ h : J → MvPowerSeries σ ℂ, (∀ j, h j ∈ complexNnrealDef σ) ∧ f = ∑ j, h j * a j

def aux_sym_211 {D R : Type} [Fintype D] [Fintype R] [DecidableEq D] (h : (D → ℂ) → (R → ℂ))
    (x : D → ℂ) : Matrix R D ℂ :=
  LinearMap.toMatrix' ((fderiv ℂ h x : (D → ℂ) →L[ℂ] (R → ℂ)) : (D → ℂ) →ₗ[ℂ] (R → ℂ))

def mvpolyIdealComplexDef_11 {V : Type} (aux_sym_9461 : Finset V) (G : V → MvPolynomial V ℂ) :
    Set (Ideal (MvPolynomial V ℂ)) :=
  {𝔭 | 𝔭.IsPrime ∧ (∀ j, j ∉ aux_sym_9461 → G j ∈ 𝔭) ∧
    ∀ f ∈ MvPolynomial.supported ℂ (aux_sym_9461 : Set V), f ∈ 𝔭 → f = 0}

def complexDef_319 : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ : σ → ℝ≥0) (f g : MvPowerSeries σ ℂ) (c : ℂ),
    coeffSumDef_14 ρ (f + g) ≤ coeffSumDef_14 ρ f + coeffSumDef_14 ρ g ∧
      coeffSumDef_14 ρ (c • f) = (‖c‖₊ : ℝ≥0∞) * coeffSumDef_14 ρ f ∧ coeffSumDef_14 ρ 1 = 1

def complexDef_247 : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ : σ → ℝ≥0) (f g : MvPowerSeries σ ℂ),
    coeffSumDef_14 ρ (f * g) ≤ coeffSumDef_14 ρ f * coeffSumDef_14 ρ g

def complexDef_580 : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ ρ' : σ → ℝ≥0), (∀ i, ρ i ≤ ρ' i) →
    ∀ f : MvPowerSeries σ ℂ, coeffSumDef_14 ρ f ≤ coeffSumDef_14 ρ' f

def complexDef_407 : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ : σ → ℝ≥0), nnrealDef_6 ρ → ∀ F : ℕ → MvPowerSeries σ ℂ,
    ∑' k, coeffSumDef_14 ρ (F k) < ⊤ → ∃ f : MvPowerSeries σ ℂ,
      (∀ α, HasSum (fun k => MvPowerSeries.coeff α (F k)) (MvPowerSeries.coeff α f)) ∧
        coeffSumDef_14 ρ f ≤ ∑' k, coeffSumDef_14 ρ (F k)

def complexNormNnrealDef_3 : Prop :=
  ∀ (σ : Type) [Fintype σ] (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
    ‖(1 : A)‖ ≤ 1 → ∀ (ρ : σ → ℝ≥0) (y : σ → A), (∀ i, ‖y i‖ ≤ (ρ i : ℝ)) →
      ∀ f ∈ aux_sym_7891 ρ, ∀ g ∈ aux_sym_7891 ρ,
        HasSum (fun α => MvPowerSeries.coeff α f • aux_decl_790 y α) (aux_sym_6737 y f) ∧
          ‖aux_sym_6737 y f‖ ≤ (coeffSumDef_14 ρ f).toReal ∧ aux_sym_6737 y (f + g) = aux_sym_6737 y f + aux_sym_6737 y g ∧
          aux_sym_6737 y (f * g) = aux_sym_6737 y f * aux_sym_6737 y g ∧ aux_sym_6737 y (1 : MvPowerSeries σ ℂ) = 1 ∧
          ∀ c : ℂ, aux_sym_6737 y (c • f) = c • aux_sym_6737 y f

def aux_sym_1229 : Prop :=
  ∀ (σ : Type) [Fintype σ] (Φ : (σ → ℂ) → ℂ),
    AnalyticAt ℂ Φ 0 ↔ ∃ f ∈ complexNnrealDef σ, Φ =ᶠ[𝓝 0] ev f

def nhdsDef : Prop :=
  ∀ f ∈ complexNnrealDef Unit, ∀ g ∈ complexNnrealDef Unit, ev f =ᶠ[𝓝 0] ev g → f = g

def complexDef_538 : Prop :=
  ∀ (σ : Type) [Fintype σ] (S : Finset σ) (ρ r₁ r₂ : ℝ≥0) (n : ℕ) (f : MvPowerSeries σ ℂ)
    (x : σ → ℂ), 0 < ρ → r₁ ≤ ρ → r₂ ≤ ρ → coeffSumDef_14 (fun _ => ρ) f < ⊤ →
    (∀ i ∈ S, ‖x i‖ ≤ (r₁ : ℝ)) → (∀ i, i ∉ S → ‖x i‖ ≤ (r₂ : ℝ)) →
    ‖ev (f - aux_sym_1769 S n f) x‖ ≤
      (coeffSumDef_14 (fun _ => ρ) f).toReal * (((r₁ : ℝ) / ρ) ^ n + (r₂ : ℝ) / ρ)

def complexSumDef_40 : Prop :=
  ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (h_step_22866 : Λ → ℝ≥0) (h_step_13644 : X → ℝ≥0)
    (f : MvPowerSeries (Λ ⊕ X) ℂ),
    coeffSumDef_14 (Sum.elim h_step_22866 h_step_13644) f = ∑' β : X →₀ ℕ, coeffSumDef_14 h_step_22866 (slice f β) * wt h_step_13644 β

def complexNnrealCoeffDef : Prop :=
  ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (ρ : σ → ℝ≥0) (ρ' : τ → ℝ≥0)
    (e : (σ →₀ ℕ) → (τ →₀ ℕ)), Function.Injective e → (∀ α, wt ρ' (e α) ≤ wt ρ α) →
    ∀ (f : MvPowerSeries σ ℂ) (g : MvPowerSeries τ ℂ),
      (∀ α, MvPowerSeries.coeff (e α) g = MvPowerSeries.coeff α f) →
      (∀ β, β ∉ Set.range e → MvPowerSeries.coeff β g = 0) → coeffSumDef_14 ρ' g ≤ coeffSumDef_14 ρ f

def complexCoeffFinsuppDef_4 {σ τ : Type} (e : σ ≃ τ) (f : MvPowerSeries σ ℂ) : MvPowerSeries τ ℂ :=
  fun β => MvPowerSeries.coeff (Finsupp.equivMapDomain e.symm β) f

def complexNormNnrealDef_2 : Prop :=
  (∀ (Λ X : Type) [Fintype Λ] [Fintype X] (h_step_22866 : Λ → ℝ≥0) (h_step_13644 : X → ℝ≥0)
      (f : MvPowerSeries (Λ ⊕ X) ℂ), coeffSumDef_14 (Sum.elim h_step_22866 h_step_13644) f < ⊤ →
      ∀ (lam : Λ → ℂ) (x : X → ℂ), (∀ i, ‖lam i‖ ≤ (h_step_22866 i : ℝ)) → (∀ i, ‖x i‖ ≤ (h_step_13644 i : ℝ)) →
        HasSum (fun β : X →₀ ℕ => ev (slice f β) lam * aux_decl_790 x β) (ev f (Sum.elim lam x))) ∧
  (∀ (Λ X : Type) [Fintype Λ] [Fintype X] (a : MvPowerSeries Λ ℂ) (lam : Λ → ℂ) (x : X → ℂ),
      ev (complexCoeffFinsuppDef_3 (X := X) a) (Sum.elim lam x) = ev a lam) ∧
  (∀ (σ τ : Type) [Fintype σ] [Fintype τ] (e : σ ≃ τ) (f : MvPowerSeries σ ℂ) (y : τ → ℂ),
      ev (complexCoeffFinsuppDef_4 e f) y = ev f (fun i => y (e i)))

def aux_sym_6115 : Prop :=
  ∀ (σ J : Type) [Fintype σ] [Fintype J] (ρ : σ → ℝ≥0), nnrealDef_6 ρ →
    ∀ (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ), (∀ j, coeffSumDef_14 ρ (u j) ≤ wt ρ (α j) / 2) →
    ∀ f ∈ aux_sym_7891 ρ, ∃ (h : J → MvPowerSeries σ ℂ) (r : MvPowerSeries σ ℂ),
      f = ∑ j, h j * (MvPowerSeries.monomial (α j) 1 + u j) + r ∧
        ∑ j, coeffSumDef_14 ρ (h j) * wt ρ (α j) ≤ 2 * coeffSumDef_14 ρ f ∧
        ∀ β, MvPowerSeries.coeff β r ≠ 0 → ∀ j, ¬ α j ≤ β

def complexEventuallyNhdsDef_16 : Prop :=
  ∀ (σ : Type) [Fintype σ] (ω : σ → ℕ), (∀ i, 0 < ω i) →
    ∀ (g : MvPowerSeries σ ℂ) (α₀ : σ →₀ ℕ), g ∈ complexNnrealDef σ → MvPowerSeries.coeff α₀ g = 1 →
    (∀ α, α ≠ α₀ → MvPowerSeries.coeff α g ≠ 0 → ∑ i, ω i * α₀ i < ∑ i, ω i * α i) →
    ∀ᶠ θ in 𝓝[>] (0 : ℝ≥0),
      coeffSumDef_14 (fun i => θ ^ ω i) (g - MvPowerSeries.monomial α₀ 1) ≤ wt (fun i => θ ^ ω i) α₀ / 2

def complexCoeffFinsuppDef : Prop :=
  ∀ (Y : Type) [Fintype Y] (P : MvPowerSeries (Option Y) ℂ) (μ : ℕ), P ∈ complexNnrealDef (Option Y) →
    (∀ k < μ, MvPowerSeries.coeff (Finsupp.single none k) P = 0) →
    MvPowerSeries.coeff (Finsupp.single none μ) P ≠ 0 →
    ∀ f ∈ complexNnrealDef (Option Y), ∃ h ∈ complexNnrealDef (Option Y),
      ∀ α : Option Y →₀ ℕ, μ ≤ α none → MvPowerSeries.coeff α (f - h * P) = 0

def complexAnalyticNhdsDef_4 : Prop :=
  ∀ (Y : Type) [Fintype Y] (f : (Option Y → ℂ) → ℂ), AnalyticAt ℂ f 0 → ¬ (f =ᶠ[𝓝 0] 0) →
    ∃ c : Y → ℤ, ¬ ((fun s : ℂ => f (complexOptionDef_8 s (fun i => s * (c i : ℂ)))) =ᶠ[𝓝 0] 0)

def complexEnnrealNnrealDef_2 : Prop :=
  ∀ (σ K : Type) [Fintype σ] [Fintype K] (J : K → Type) [∀ k, Fintype (J k)]
    (a : ∀ k, J k → MvPowerSeries σ ℂ), (∀ k j, a k j ∈ complexNnrealDef σ) →
    ∀ ε : ℝ≥0, 0 < ε → ∃ ρ : σ → ℝ≥0, nnrealDef_6 ρ ∧ (∀ i, ρ i < ε) ∧ ∃ C : ℝ≥0,
      ∀ k, ∀ f ∈ aux_sym_7891 ρ, complexSumDef_31 (a k) f →
        ∃ h : J k → MvPowerSeries σ ℂ, f = ∑ j, h j * a k j ∧
          ∀ j, coeffSumDef_14 ρ (h j) ≤ (C : ℝ≥0∞) * coeffSumDef_14 ρ f

def complexFinsetDef_5 : Prop :=
  ∀ (σ : Type) [Fintype σ] (S : Set (MvPowerSeries σ ℂ)), S ⊆ complexNnrealDef σ →
    ∃ F : Finset (MvPowerSeries σ ℂ), (↑F : Set (MvPowerSeries σ ℂ)) ⊆ S ∧
      ∀ f ∈ S, complexSumDef_31 (fun x : F => (x : MvPowerSeries σ ℂ)) f

def aux_sym_5200 : Prop :=
  ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (Φ : MvPowerSeries (Λ ⊕ X) ℂ), Φ ∈ complexNnrealDef (Λ ⊕ X) →
    ∃ (A : Finset (X →₀ ℕ)) (U : (X →₀ ℕ) → MvPowerSeries (Λ ⊕ X) ℂ),
      (∀ β ∈ A, slice Φ β ≠ 0) ∧ (∀ β ∈ A, U β ∈ complexNnrealDef (Λ ⊕ X) ∧ slice (U β) 0 = 1) ∧
        Φ = ∑ β ∈ A, complexCoeffFinsuppDef_3 (slice Φ β) * aux_sym_890 β * U β

def aux_sym_5329 : Prop :=
  ∀ (Y aux_sym_4414 : Type) [Fintype Y] [Fintype aux_sym_4414] (ℓ : ℕ)
    (lt : (aux_sym_4414 →₀ ℕ) → (aux_sym_4414 →₀ ℕ) → Prop), IsStrictTotalOrder (aux_sym_4414 →₀ ℕ) lt →
    (∀ a b c, lt a b → lt (a + c) (b + c)) → (∀ b, b ≠ 0 → lt 0 b) →
    ∀ κ : aux_sym_4414 → Fin ℓ → ℚ,
    ∃ (r : ℕ) (β β' : Fin r → aux_sym_4414 →₀ ℕ),
      (∀ i, lt (β' i) (β i) ∧ aux_sym_2662.F.aux_sym_10288 κ (β i) = aux_sym_2662.F.aux_sym_10288 κ (β' i)) ∧
      ∀ Φ ∈ complexNnrealDef (Y ⊕ aux_sym_4414), ∃ h_step_23591 ∈ complexNnrealDef (Y ⊕ (Fin r ⊕ aux_sym_4414)),
        (∀ γ γ' : Y ⊕ (Fin r ⊕ aux_sym_4414) →₀ ℕ, MvPowerSeries.coeff γ h_step_23591 ≠ 0 →
          MvPowerSeries.coeff γ' h_step_23591 ≠ 0 → aux_sym_2662.F.aux_sym_10288 κ (finsuppDef_5 γ) = aux_sym_2662.F.aux_sym_10288 κ (finsuppDef_5 γ') →
          finsuppDef_5 γ = finsuppDef_5 γ') ∧
        ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ C : ℕ, ∀ (y : Y → ℂ) (lam : Fin r → ℂ) (ν : aux_sym_4414 → ℂ),
          (∀ i, ‖y i‖ < (ρ : ℝ)) → (∀ j, ‖ν j‖ < (ρ : ℝ)) → (∀ i, ‖lam i‖ ≤ (ρ : ℝ) ^ C) →
          (∀ i, aux_decl_790 ν (β i) = lam i * aux_decl_790 ν (β' i)) →
          ev h_step_23591 (Sum.elim y (Sum.elim lam ν)) = ev Φ (Sum.elim y ν)

def detComplexAnalyticDef_2 : Prop :=
  ∀ (D R : Type) [Fintype D] [Fintype R] [DecidableEq D] (h : (D → ℂ) → (R → ℂ)),
    ContDiffAt ℂ 1 h 0 →
    (∀ (k : ℕ) (e₁ : Fin k → R) (e₂ : Fin k → D), ((aux_sym_211 h 0).submatrix e₁ e₂).det = 0 →
      ∀ᶠ x in 𝓝 0, ((aux_sym_211 h x).submatrix e₁ e₂).det = 0) →
    (aux_sym_211 h 0).rank < Fintype.card D →
    ∃ γ : ℂ → (D → ℂ), γ 0 = 0 ∧ AnalyticAt ℂ γ 0 ∧ deriv γ 0 ≠ 0 ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), h (γ w) = h 0

def mvpolyComplexFinsetDef_10 : Prop :=
  ∀ (V : Type) [Fintype V] (aux_sym_9461 : Finset V) (δ : ℕ) (G : V → MvPolynomial V ℂ),
    (∀ j, j ∉ aux_sym_9461 → G j ≠ 0 ∧ G j ∈ MvPolynomial.supported ℂ (insert j (↑aux_sym_9461 : Set V)) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ) →
    (mvpolyIdealComplexDef_11 aux_sym_9461 G).Finite ∧ (mvpolyIdealComplexDef_11 aux_sym_9461 G).ncard ≤ δ ^ (Fintype.card V - aux_sym_9461.card)

def AuxNs5739 : Prop :=
  complexDef_319 → complexDef_247 → complexDef_580 → complexDef_407 → complexNormNnrealDef_3 → aux_sym_1229 → nhdsDef → complexDef_538 → complexSumDef_40 → complexNnrealCoeffDef → complexNormNnrealDef_2 → aux_sym_6115 → complexEventuallyNhdsDef_16 → complexCoeffFinsuppDef → complexEnnrealNnrealDef_2 → complexFinsetDef_5 →
    aux_sym_5200 → aux_sym_5329 → detComplexAnalyticDef_2 → mvpolyComplexFinsetDef_10 →
      aux_sym_2662.F.complexAnalyticNhdsDef_2 ∧ aux_sym_2662.F.complexAnalyticEventuallyDef_6 ∧ aux_sym_2662.F.complexAnalyticEventuallyDef_14 ∧ aux_sym_2662.F.matrixDetFinrankDef_4 ∧ mvpolyComplexFinsetDef_10

theorem aux_sym_1570 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) : coeffSumDef_14 ρ 0 = 0 := by
  simp [coeffSumDef_14]

theorem mvpoly_complex_ne_zero_lem_39 (V : Type) [Fintype V] (δ : ℕ) (G : V → MvPolynomial V ℂ) :
    ∀ j, j ∉ (Finset.univ : Finset V) → G j ≠ 0 ∧
      G j ∈ MvPolynomial.supported ℂ (insert j (↑(Finset.univ : Finset V) : Set V)) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ :=
  fun j hj => absurd (Finset.mem_univ j) hj

theorem aux_ne_zero_lem_1021 :
    IsStrictTotalOrder (Empty →₀ ℕ) (fun _ _ => False) ∧
      (∀ a b c : Empty →₀ ℕ, False → (fun _ _ => False) (a + c) (b + c)) ∧
      ∀ b : Empty →₀ ℕ, b ≠ 0 → False :=
  ⟨{ trichotomous := fun a b _ _ => Subsingleton.elim a b,
     irrefl := fun _ h => h, trans := fun _ _ _ h _ => h },
   fun _ _ _ h => h, fun _ hb => hb (Subsingleton.elim _ _)⟩

end

end aux_sym_2662.B
