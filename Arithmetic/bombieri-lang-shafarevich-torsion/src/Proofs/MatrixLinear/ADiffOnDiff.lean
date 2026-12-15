import Mathlib
import Proofs.ArtinGalois.PolynomialRingsNs360ComplexAnalytic42

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.A

open Complex Metric

noncomputable section

def IsDiffOnDiffNormExistsPred (μ : ℕ) (κ ρ : ℝ) (f : ℂ → ℂ) (ζ : ℂ) : Prop :=
  1 ≤ κ ∧ DifferentiableOn ℂ f (ball ζ (2 * ρ)) ∧
    ∃ l ≤ μ, artinGaloisDef_152 l f ζ ≠ 0 ∧ ∀ t ∈ closedBall ζ ρ, ‖f t‖ ≤ κ * ‖artinGaloisDef_152 l f ζ‖ * ρ ^ l

def matrixLinearDef_20 (μ : ℕ) (κ : ℝ) : ℝ := 1 / (16 * κ * 8 ^ (μ + 1))

def sig (μ : ℕ) : ℝ := ((4 * ((μ : ℝ) + 1)) ^ (3 * (μ + 1) ^ 2))⁻¹ / 2

def CoreArithmeticNs3170 {I : Type} (b : I → ℝ) (N : I → ℤ) (L s : ℝ) : Prop :=
  ∃ k, ∀ l, l ≠ k → L * b l * Real.exp ((N l : ℝ) * s) ≤ b k * Real.exp ((N k : ℝ) * s)

def sumDef_542 {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) : ℂ :=
  ∑ i : Fin (δ + 1), u ^ (i : ℕ) * ∑ j, w i j * g j (complexAnalyticDef_42 u)

def CoreArithmeticNs3162 : Set ℂ := {u | -1 ≤ u.re ∧ u.re ≤ 2 ∧ 3 / 4 ≤ u.im}

def IsNormLePred42 : Prop :=
  ∀ (f : ℂ → ℂ) (ζ : ℂ) (ρ M : ℝ), 0 < ρ → DiffContOnCl ℂ f (ball ζ ρ) →
    (∀ t ∈ closedBall ζ ρ, ‖f t‖ ≤ M) → ∀ l : ℕ, ‖artinGaloisDef_152 l f ζ‖ * ρ ^ l ≤ M

def IsNormSumLePred14 : Prop :=
  ∀ (f : ℂ → ℂ) (ζ : ℂ) (ρ M : ℝ), 0 < ρ → DiffContOnCl ℂ f (ball ζ ρ) →
    (∀ t ∈ closedBall ζ ρ, ‖f t‖ ≤ M) → ∀ (n : ℕ) (t : ℂ), ‖t - ζ‖ ≤ ρ / 2 →
      ‖f t - ∑ j ∈ Finset.range n, artinGaloisDef_152 j f ζ * (t - ζ) ^ j‖ ≤ 2 * M * (‖t - ζ‖ / ρ) ^ n

def IsNormSumExistsPred : Prop :=
  ∀ (μ : ℕ) (κ ρ : ℝ) (f : ℂ → ℂ) (ζ : ℂ), 0 < ρ → IsDiffOnDiffNormExistsPred μ κ ρ f ζ → ∀ t : ℂ, ‖t - ζ‖ ≤ ρ / 2 →
    ∃ l ≤ μ, ‖f t - ∑ j ∈ Finset.range (μ + 1), artinGaloisDef_152 j f ζ * (t - ζ) ^ j‖ ≤
      2 * κ * (‖t - ζ‖ / ρ) * (‖artinGaloisDef_152 l f ζ‖ * ‖t - ζ‖ ^ l)

def IsDiffOnDiffAbsExistsPred : Prop :=
  ∀ f : ℂ → ℂ, DifferentiableOn ℂ f MatrixLinearNs4 → (∃ u ∈ MatrixLinearNs4, f u ≠ 0) → {u | u ∈ MatrixLinearNs4 ∧ f u = 0}.Countable

def IsDiffOnDiffCompactExistsPred2 : Prop :=
  ∀ (N : ℕ) (g : Fin N → ℂ → ℂ) (Ω K : Set ℂ) (ρ : ℝ), IsOpen Ω → IsConnected Ω →
    (∀ j, DifferentiableOn ℂ (g j) Ω) → IsCompact K → 0 < ρ → ρ ≤ 1 →
    (∀ ζ ∈ K, ball ζ (2 * ρ) ⊆ Ω) →
    ∃ (μ : ℕ) (κ : ℝ), ∀ v : Fin N → ℂ, (∃ u ∈ Ω, ∑ j, v j * g j u ≠ 0) →
      ∀ ζ ∈ K, IsDiffOnDiffNormExistsPred μ κ ρ (fun u => ∑ j, v j * g j u) ζ

def IsDiffOnDiffCompactExistsPred : Prop :=
  ∀ (N : ℕ) (g : Fin N → ℂ → ℂ) (Ω K : Set ℂ) (ρ : ℝ), IsOpen Ω → IsConnected Ω →
    (∀ j, DifferentiableOn ℂ (g j) Ω) → IsCompact K → 0 < ρ → ρ ≤ 1 →
    (∀ ζ ∈ K, ball ζ (2 * ρ) ⊆ Ω) → LinearIndependent ℂ (fun j => fun u : Ω => g j u) →
    ∃ (μ : ℕ) (κ : ℝ), ∀ v : Fin N → ℂ, ∀ ζ ∈ K,
      (v ≠ 0 → IsDiffOnDiffNormExistsPred μ κ ρ (fun u => ∑ j, v j * g j u) ζ) ∧
        ∃ l ≤ μ, ‖v‖ ≤ κ * ‖artinGaloisDef_152 l (fun u => ∑ j, v j * g j u) ζ‖

def LogInjCardStruct2 : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (b : I → ℝ) (N : I → ℤ) (L : ℝ),
    (∀ i, 0 ≤ b i) → Function.Injective N → 1 < L →
    ∃ c : Fin (Fintype.card I ^ 2) → ℝ, ∀ s : ℝ, ¬ CoreArithmeticNs3170 b N L s → ∃ j, |s - c j| < Real.log L

def LogInjCardStruct : Prop :=
  ∀ (J : Type) [Fintype J] (I : J → Type) [∀ j, Fintype (I j)] [∀ j, Nonempty (I j)]
    (b : ∀ j, I j → ℝ) (N : ∀ j, I j → ℤ) (L : ℝ) (P : ℕ) (s0 : ℝ),
    (∀ j i, 0 ≤ b j i) → (∀ j, Function.Injective (N j)) → 1 < L →
    ∑ j, Fintype.card (I j) ^ 2 ≤ P →
    ∃ i : ℕ, i ≤ P ∧ ∀ j, CoreArithmeticNs3170 (b j) (N j) L (s0 + 3 * (i : ℝ) * Real.log L)

def MatrixLinearNs2338 : Prop :=
  ∀ (μ : ℕ) (κ ρ : ℝ) (f : ℂ → ℂ) (ζ : ℂ), 0 < ρ → IsDiffOnDiffNormExistsPred μ κ ρ f ζ →
    {z | z ∈ ball ζ (matrixLinearDef_20 μ κ * ρ) ∧ f z = 0}.encard ≤ μ

def MatrixLinearNs224 : Prop :=
  ∀ (μ : ℕ) (κ ρ : ℝ) (f : ℂ → ℂ) (t : ℂ) (s : ℝ), 0 < ρ → IsDiffOnDiffNormExistsPred μ κ ρ f t → 0 < s →
    s ≤ matrixLinearDef_20 μ κ * ρ → (∀ z ∈ ball t s, f z ≠ 0) →
    ∀ z ∈ ball t (sig μ * s), ‖f z‖ ≤ 2 * ‖f t‖

def PolynomialRingsNs1828 : Prop :=
  ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c F : ∀ a, ℂ → J a → ℂ)
    (U : Set ℂ) (ζ : ℂ) (h σ r η : ℝ), 0 < h → 0 < σ → 0 < r → 0 ≤ η → U ⊆ ball ζ (2 * h) →
    (∀ u0 ∈ U, ∀ a, DifferentiableOn ℂ (F a) (ball u0 (σ * h)) ∧ F a u0 ≠ 0 ∧
      ∀ z ∈ ball u0 (σ * h), ‖F a z‖ ≤ 2 * ‖F a u0‖) →
    (∀ u ∈ U, ∀ u0 ∈ U, ∀ a, ∃ lam : ℂ, ‖lam • c a u - F a u‖ ≤ η * ‖F a u0‖) →
    CoreArithmeticNs1474 c r η U ((8 / (r * σ) + 2) ^ 2)

def ArtinGaloisNs1548 : Prop :=
  ∀ (μ : ℕ) (κ : ℝ) (m p : ℕ), ∃ C : ℝ,
    ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
      (h_step_hyp_4124 : ℂ) (ρ r η : ℝ), Fintype.card ι ≤ p → (∀ a, Fintype.card (J a) ≤ m) → 0 < ρ →
      (∀ a α, (∀ z ∈ ball h_step_hyp_4124 (3 * ρ), c a z α = 0) ∨
        ∀ ζ ∈ ball h_step_hyp_4124 (matrixLinearDef_20 μ κ * ρ), IsDiffOnDiffNormExistsPred μ κ ρ (fun z => c a z α) ζ) →
      (∀ a, ∃ α, ∃ z ∈ ball h_step_hyp_4124 (3 * ρ), c a z α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      CoreArithmeticNs1474 c r η (ball h_step_hyp_4124 (matrixLinearDef_20 μ κ * ρ / 2)) (C * r⁻¹ ^ 2 * Real.log (1 / η))

def IsSumEqZeroPred30 : Prop :=
  ∀ (δ : ℕ) (φ : Fin (δ + 1) → ℂ → ℂ), (∀ u ∈ MatrixLinearNs4, ∑ i : Fin (δ + 1), u ^ (i : ℕ) * φ i (complexAnalyticDef_42 u) = 0) →
    ∀ i, ∀ u ∈ MatrixLinearNs4, φ i (complexAnalyticDef_42 u) = 0

def IsDiffOnDiffExistsPred4 : Prop :=
  ∀ (N δ : ℕ) (g : Fin N → ℂ → ℂ), (∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) →
    ∃ (μ : ℕ) (κ : ℝ), ∀ w : Fin (δ + 1) → Fin N → ℂ, (∃ u ∈ MatrixLinearNs4, sumDef_542 g w u ≠ 0) →
      ∀ ζ ∈ CoreArithmeticNs3162, IsDiffOnDiffNormExistsPred μ κ (1 / 4) (sumDef_542 g w) ζ

def IsDiffOnDiffCardExistsPred2 : Prop :=
  ∀ (N : ℕ) (g : Fin N → ℂ → ℂ) (m p : ℕ), (∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) →
    ∃ C : ℝ, ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)]
      (c : ∀ a, ℂ → J a → ℂ) (w : ∀ a, J a → Fin N → ℂ) (r η : ℝ),
      Fintype.card ι ≤ p → (∀ a, Fintype.card (J a) ≤ m) →
      (∀ a α, ∀ q ∈ ball (0 : ℂ) 1, c a q α = ∑ j, w a α j * g j q) →
      (∀ a, ∃ α, ∃ q ∈ ball (0 : ℂ) 1, c a q α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      CoreArithmeticNs1474 c r η (closedBall 0 (1 / 4)) (C * r⁻¹ ^ 2 * Real.log (1 / η))

def IsDiffOnDiffCardExistsPred : Prop :=
  ∀ (N δ : ℕ) (g : Fin N → ℂ → ℂ) (m p : ℕ), (∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) →
    ∃ C : ℝ, ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)]
      (c : ∀ a, ℂ → J a → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (r η Y : ℝ),
      Fintype.card ι ≤ p → (∀ a, Fintype.card (J a) ≤ m) →
      (∀ a α, ∀ u ∈ MatrixLinearNs4, c a u α = sumDef_542 g (w a α) u) →
      (∀ a, ∃ α, ∃ u ∈ MatrixLinearNs4, c a u α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 → 2 ≤ Y →
      CoreArithmeticNs1474 c r η (R ∩ {u | u.im ≤ Y}) (C * r⁻¹ ^ 2 * Real.log (Y / η) ^ 2)

abbrev IsMatrixLinearEqPred956 : Prop := IsDiffOnDiffCardExistsPred

theorem matrix_linear_eq_lem_4582 : IsDiffOnDiffNormExistsPred 0 1 1 (fun _ => (1 : ℂ)) 0 := by
  refine ⟨le_rfl, differentiableOn_const _, 0, le_rfl, ?_, ?_⟩
  · simp [artinGaloisDef_152]
  · intro t _
    simp [artinGaloisDef_152]

theorem matrix_linear_eq_lem_11962 (μ : ℕ) (κ ρ : ℝ) (ζ : ℂ) : ¬ IsDiffOnDiffNormExistsPred μ κ ρ (fun _ => (0 : ℂ)) ζ := by
  rintro ⟨-, -, l, -, hl, -⟩
  apply hl
  simp [artinGaloisDef_152]

theorem matrix_linear_eq_lem_8372 (b : Unit → ℝ) (N : Unit → ℤ) (L s : ℝ) : CoreArithmeticNs3170 b N L s :=
  ⟨(), fun l hl => absurd (Subsingleton.elim l ()) hl⟩

theorem matrix_linear_eq_lem_11508 :
    ¬ CoreArithmeticNs3170 (fun _ : Bool => (1 : ℝ)) (fun i => if i then 1 else 0) 2 0 := by
  rintro ⟨k, hk⟩
  have h := hk (!k) (by cases k <;> simp)
  norm_num at h

theorem matrix_linear_lt_lem_164 (μ : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) : 0 < matrixLinearDef_20 μ κ := by
  unfold matrixLinearDef_20
  have : 0 < κ := by linarith
  positivity

end

end PolynomialRingsNs360.A
