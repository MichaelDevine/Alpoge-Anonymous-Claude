import Mathlib
import Proofs.MatrixLinear.ADiffOnDiff

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.A

open Complex Metric

noncomputable section

def IsCoreArithmeticLePred276 : Prop :=
  ∀ (μ μ' : ℕ) (κ κ' ρ : ℝ) (f : ℂ → ℂ) (ζ : ℂ),
    IsDiffOnDiffNormExistsPred μ κ ρ f ζ → μ ≤ μ' → κ ≤ κ' → IsDiffOnDiffNormExistsPred μ' κ' ρ f ζ

theorem core_arithmetic_eq_lem_1468 : IsCoreArithmeticLePred276 := by
  intro μ μ' κ κ' ρ f ζ h hμ hκ
  obtain ⟨h1, hd, l, hl, ha, hb⟩ := h
  refine ⟨h1.trans hκ, hd, l, hl.trans hμ, ha, fun t ht => ?_⟩
  have hρ : 0 ≤ ρ := le_trans dist_nonneg (mem_closedBall.1 ht)
  calc ‖f t‖ ≤ κ * ‖artinGaloisDef_152 l f ζ‖ * ρ ^ l := hb t ht
    _ ≤ κ' * ‖artinGaloisDef_152 l f ζ‖ * ρ ^ l := by gcongr

theorem core_arithmetic_le_lem_2254 {μ : ℕ} {κ ρ : ℝ} {f : ℂ → ℂ} {ζ : ℂ} (h : IsDiffOnDiffNormExistsPred μ κ ρ f ζ) : 1 ≤ κ := h.1

def coreArithmeticDef_2214 {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (i : Fin (δ + 1)) (q : ℂ) :
    ℂ :=
  ∑ j, w i j * g j q

def coreArithmeticDef_2576 {N δ : ℕ} (K : ℕ) (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) :
    Fin (K + 1) → Fin (δ + 1) → ℂ :=
  fun k i => artinGaloisDef_152 (k : ℕ) (coreArithmeticDef_2214 g w i) 0

def sumDef_556 {δ K : ℕ} (e : Fin (K + 1) → Fin (δ + 1) → ℂ) (u : ℂ) : ℂ :=
  ∑ k : Fin (K + 1), ∑ i : Fin (δ + 1), e k i * u ^ (i : ℕ) * complexAnalyticDef_42 ((k : ℂ) * u)

def coreArithmeticDef_16 {N δ : ℕ} (K : ℕ) (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) : ℂ :=
  sumDef_556 (coreArithmeticDef_2576 K g w) u

def IsDiffOnDiffNormExistsPred6 : Prop :=
  ∀ (N δ : ℕ) (g : Fin N → ℂ → ℂ), (∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) →
    ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ w : Fin (δ + 1) → Fin N → ℂ,
      (∀ u : ℂ, ‖complexAnalyticDef_42 u‖ ≤ 1 / 4 →
        ‖sumDef_542 g w u - coreArithmeticDef_16 K g w u‖ ≤
          C * ‖coreArithmeticDef_2576 K g w‖ * ‖complexAnalyticDef_42 u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ) ∧
      ((∃ u ∈ MatrixLinearNs4, sumDef_542 g w u ≠ 0) → coreArithmeticDef_2576 K g w ≠ 0)

theorem core_arithmetic_prop_of_sum_lem_6 {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) :
    sumDef_542 g w u = ∑ i : Fin (δ + 1), u ^ (i : ℕ) * coreArithmeticDef_2214 g w i (complexAnalyticDef_42 u) := rfl

theorem core_arithmetic_eq_zero_lem_1014 (k : ℕ) (u : ℂ) : complexAnalyticDef_42 ((k : ℂ) * u) = complexAnalyticDef_42 u ^ k := by
  unfold complexAnalyticDef_42
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem core_arithmetic_eq_zero_lem_462 {N δ : ℕ} (K : ℕ) (g : Fin N → ℂ → ℂ) :
    coreArithmeticDef_2576 K g (0 : Fin (δ + 1) → Fin N → ℂ) = 0 := by
  funext k i
  have h0 : coreArithmeticDef_2214 g (0 : Fin (δ + 1) → Fin N → ℂ) i = 0 := by
    funext q
    simp [coreArithmeticDef_2214]
  simp only [coreArithmeticDef_2576, h0, artinGaloisDef_152, Pi.zero_apply]
  rw [iteratedDeriv_eq_iteratedFDeriv]
  simp

theorem core_arithmetic_ne_lem_162 :
    coreArithmeticDef_2576 0 (fun _ : Fin 1 => fun _ : ℂ => (1 : ℂ)) (fun _ _ => (1 : ℂ)) ≠ (0 : Fin 1 → Fin 1 → ℂ) := by
  intro h
  have h0 := congrFun (congrFun h 0) 0
  simp [coreArithmeticDef_2576, coreArithmeticDef_2214, artinGaloisDef_152] at h0

end

end PolynomialRingsNs360.A
