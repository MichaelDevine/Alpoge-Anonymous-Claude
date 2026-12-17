import Mathlib
import Proofs.Calculus.LinIndepComplexDeriv

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.A

open Complex Metric

noncomputable section

def complexDef_358 : Prop :=
  ∀ (μ μ' : ℕ) (κ κ' ρ : ℝ) (f : ℂ → ℂ) (ζ : ℂ),
    aux_sym_2685 μ κ ρ f ζ → μ ≤ μ' → κ ≤ κ' → aux_sym_2685 μ' κ' ρ f ζ

theorem aux_lem_2062 : complexDef_358 := by
  intro μ μ' κ κ' ρ f ζ h hμ hκ
  obtain ⟨h1, hd, l, hl, ha, hb⟩ := h
  refine ⟨h1.trans hκ, hd, l, hl.trans hμ, ha, fun t ht => ?_⟩
  have hρ : 0 ≤ ρ := le_trans dist_nonneg (mem_closedBall.1 ht)
  calc ‖f t‖ ≤ κ * ‖aux_sym_905 l f ζ‖ * ρ ^ l := hb t ht
    _ ≤ κ' * ‖aux_sym_905 l f ζ‖ * ρ ^ l := by gcongr

theorem le_of_complex_lem_42 {μ : ℕ} {κ ρ : ℝ} {f : ℂ → ℂ} {ζ : ℂ} (h : aux_sym_2685 μ κ ρ f ζ) : 1 ≤ κ := h.1

def complexSumDef_53 {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (i : Fin (δ + 1)) (q : ℂ) :
    ℂ :=
  ∑ j, w i j * g j q

def complexDef_572 {N δ : ℕ} (K : ℕ) (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) :
    Fin (K + 1) → Fin (δ + 1) → ℂ :=
  fun k i => aux_sym_905 (k : ℕ) (complexSumDef_53 g w i) 0

def complexSumDef_63 {δ K : ℕ} (e : Fin (K + 1) → Fin (δ + 1) → ℂ) (u : ℂ) : ℂ :=
  ∑ k : Fin (K + 1), ∑ i : Fin (δ + 1), e k i * u ^ (i : ℕ) * aux_sym_2758 ((k : ℂ) * u)

def aux_decl_56 {N δ : ℕ} (K : ℕ) (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) : ℂ :=
  complexSumDef_63 (complexDef_572 K g w) u

def complexDerivDistDef_10 : Prop :=
  ∀ (N δ : ℕ) (g : Fin N → ℂ → ℂ), (∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) →
    ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ w : Fin (δ + 1) → Fin N → ℂ,
      (∀ u : ℂ, ‖aux_sym_2758 u‖ ≤ 1 / 4 →
        ‖complexSumDef_57 g w u - aux_decl_56 K g w u‖ ≤
          C * ‖complexDef_572 K g w‖ * ‖aux_sym_2758 u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ) ∧
      ((∃ u ∈ AuxNs14, complexSumDef_57 g w u ≠ 0) → complexDef_572 K g w ≠ 0)

theorem sum_eq_of_complex_lem_2 {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) :
    complexSumDef_57 g w u = ∑ i : Fin (δ + 1), u ^ (i : ℕ) * complexSumDef_53 g w i (aux_sym_2758 u) := rfl

theorem complex_eq_lem_716 (k : ℕ) (u : ℂ) : aux_sym_2758 ((k : ℂ) * u) = aux_sym_2758 u ^ k := by
  unfold aux_sym_2758
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem complex_eq_zero_lem_25 {N δ : ℕ} (K : ℕ) (g : Fin N → ℂ → ℂ) :
    complexDef_572 K g (0 : Fin (δ + 1) → Fin N → ℂ) = 0 := by
  funext k i
  have h0 : complexSumDef_53 g (0 : Fin (δ + 1) → Fin N → ℂ) i = 0 := by
    funext q
    simp [complexSumDef_53]
  simp only [complexDef_572, h0, aux_sym_905, Pi.zero_apply]
  rw [iteratedDeriv_eq_iteratedFDeriv]
  simp

theorem complex_ne_lem_7 :
    complexDef_572 0 (fun _ : Fin 1 => fun _ : ℂ => (1 : ℂ)) (fun _ _ => (1 : ℂ)) ≠ (0 : Fin 1 → Fin 1 → ℂ) := by
  intro h
  have h0 := congrFun (congrFun h 0) 0
  simp [complexDef_572, complexSumDef_53, aux_sym_905] at h0

end

end aux_sym_1422.A
