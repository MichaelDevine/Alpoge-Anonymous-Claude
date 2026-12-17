module

public import Proofs.Measure.MeasureDistLogLe14
public import Proofs.Measure.MeasureZmodNnreal15
public import Proofs.Measure.MeasureZmodDistLe66
public import Proofs.Measure.MeasurableMeasureIntegrableLe73
public import Proofs.Measure.MeasureDetZmodLe
public import Proofs.Measure.MeasureZmodDistEq6
import Proofs.Measure.MeasureDistExpLe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs853

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

theorem aux_le_lem_3572 {k K a ε σ' T e₀ M Θ c aux_sym_8270 h_step_46425 δ₁ sM D : ℝ}
    (hk : 1 ≤ k) (hK0 : 0 ≤ K) (hK : K ≤ k + 1) (ha0 : 0 ≤ a) (h_step_22780 : a ≤ T) (ha : a ≤ 2 * (sM * Θ))
    (hA1 : sM * Θ ≤ M * Θ ^ 2) (hA2 : sM * Θ ≤ sM * Θ ^ 2) (h_step_50085 : 0 ≤ M * Θ ^ 2) (h_step_51023 : 0 ≤ sM * Θ ^ 2)
    (hc : 200 ≤ c) (hε0 : 0 ≤ ε) (aux_sym_3785 : ε ≤ 1) (hσ : 1 ≤ σ') (hT : 100 ≤ T) (he₀ : 0 ≤ e₀)
    (hD0 : 0 ≤ D) (h_step_24382 : D ≤ T) (hnx : aux_sym_8270 ≤ a + ε) (hδ : δ₁ = 1 + D * σ' * ε)
    (h_step_27243 : h_step_46425 ≤ K * δ₁ + 3 * k * σ' * T) :
    aux_sym_8270 * (K * (δ₁ + 4) + 10 * K) + a * (K * (e₀ + 2)) + (h_step_46425 + (K * (δ₁ + 4) + 10 * K)) * ε ≤
      c * Θ ^ 2 * (M * k + (k + 1) * e₀ * sM) / 2 + k * σ' * (3 * T ^ 2 * ε) := by
  subst hδ
  have aux_sym_6142 : 0 ≤ k := by linarith
  have h_step_41279 : 0 ≤ σ' := by linarith
  have aux_sym_4786 : 0 ≤ T := by linarith
  have hP : 0 ≤ k * σ' * ε := by positivity
  have hK2 : K ≤ 2 * k := by linarith
  have hW : 0 ≤ K * (1 + D * σ' * ε + 4) + 10 * K := by positivity
  have aux_sym_1305 : aux_sym_8270 * (K * (1 + D * σ' * ε + 4) + 10 * K) ≤ (a + ε) * (K * (1 + D * σ' * ε + 4) + 10 * K) :=
    mul_le_mul_of_nonneg_right hnx hW
  have g1 : K * D * a ≤ 2 * k * T * T :=
    mul_le_mul (mul_le_mul hK2 h_step_24382 hD0 (by positivity)) h_step_22780 ha0 (by positivity)
  have f1 : K * D * a * (σ' * ε) ≤ 2 * k * T * T * (σ' * ε) := mul_le_mul_of_nonneg_right g1 (by positivity)
  have g2 : K * D ≤ 2 * k * T := mul_le_mul hK2 h_step_24382 hD0 (by positivity)
  have h_step_54695 : K * D * (σ' * ε) ≤ 2 * k * T * (σ' * ε) := mul_le_mul_of_nonneg_right g2 (by positivity)
  have f2 : K * D * (σ' * ε) * ε ≤ K * D * (σ' * ε) :=
    mul_le_of_le_one_right (by positivity) aux_sym_3785
  have aux_sym_2616 : K * ε ≤ 2 * k * σ' * ε := by
    have := mul_le_mul hK2 hσ (by norm_num) (by positivity)
    nlinarith
  have aux_sym_9157 : K * a ≤ 2 * k * (2 * (sM * Θ)) := mul_le_mul hK2 ha ha0 (by positivity)
  have aux_sym_3991 : K * e₀ * a ≤ (k + 1) * e₀ * (2 * (sM * Θ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hK he₀) ha ha0 (by positivity)
  have aux_sym_2362 : k * (sM * Θ) ≤ k * (M * Θ ^ 2) := mul_le_mul_of_nonneg_left hA1 aux_sym_6142
  have aux_sym_6272 : (k + 1) * e₀ * (sM * Θ) ≤ (k + 1) * e₀ * (sM * Θ ^ 2) :=
    mul_le_mul_of_nonneg_left hA2 (by positivity)
  have aux_sym_1203 : 200 * (k * (M * Θ ^ 2)) ≤ c * (k * (M * Θ ^ 2)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have aux_sym_8625 : 200 * ((k + 1) * e₀ * (sM * Θ ^ 2)) ≤ c * ((k + 1) * e₀ * (sM * Θ ^ 2)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have aux_sym_3508 : k * σ' * ε * (9 * T + 62) ≤ k * σ' * ε * T ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) hP
  have h_step_31304 : h_step_46425 * ε ≤ (K * (1 + D * σ' * ε) + 3 * k * σ' * T) * ε := mul_le_mul_of_nonneg_right h_step_27243 hε0
  have h_step_49911 : K * D * (σ' * ε) * ε ≤ 2 * k * T * (σ' * ε) := f2.trans h_step_54695
  have hX1 : 0 ≤ k * (M * Θ ^ 2) := mul_nonneg aux_sym_6142 h_step_50085
  have hX2 : 0 ≤ (k + 1) * e₀ * (sM * Θ ^ 2) := by positivity
  linarith [aux_sym_1305, f1, aux_sym_2616, aux_sym_9157, aux_sym_3991, aux_sym_2362, aux_sym_6272, aux_sym_1203, aux_sym_8625, aux_sym_3508, h_step_31304, h_step_49911]

theorem dist_le_of_nnreal_lem_70 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] (y : AuxStruct302 w Γ) {t : ℝ≥0} (ht : 1 ≤ t) {R : ℕ} {o : ℝ}
    (hy : AuxNs207.AuxNs5581 y ((R : ℝ) / t) o) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) :
    dist (t • y.Y X) (aux_sym_10033.aux_decl_664 R (t • y.Y X)) ≤ 2 * (t * o) + 1 := by
  obtain ⟨u, hu, hd⟩ := hy X hX
  have aux_sym_9449 : t ≠ 0 := (lt_of_lt_of_le one_pos ht).ne'
  have aux_sym_6778 : (0 : ℝ) < t := lt_of_lt_of_le one_pos (by exact_mod_cast ht)
  have hu' : aux_sym_740 (t • u) (R : ℝ) := by
    have := AuxNs5031.of_nnreal_lem_469 hu aux_sym_9449
    rwa [mul_div_cancel₀ _ aux_sym_6778.ne'] at this
  have hd' : dist (t • y.Y X) (t • u) ≤ t * o := by
    rw [aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm]
    exact mul_le_mul_of_nonneg_left hd aux_sym_6778.le
  have h1 := AuxNs5031.dist_nnreal_le_lem_10 (x := t • y.Y X) hu'
  have h2 := AuxNs5031.dist_nnreal_le_lem_24 R (t • y.Y X)
  linarith

theorem dist_le_of_log_nnreal_lem_4 {w : aux_sym_9833.AuxNs1686} {Γ₁ Γ₂ : Type} {X₁ : aux_sym_1797 → Γ₁} {X₂ : aux_sym_1797 → Γ₂} (h1 : Loc X₁) (h2 : Loc X₂)
    {T δ : ℝ} (hT : 1 ≤ T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hn1 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 X₁) ≤ T)
    (hn2 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 X₂) ≤ T) (t : ℝ≥0) {R : ℕ}
    (hR : (t : ℝ) * (2 * (20 * T * (1 + Real.log (T / δ)))) ≤ R) :
    dist (aux_sym_10033.aux_decl_664 R (t • aux_sym_9505 w.A.toAuxStruct53 X₁ ⊞₂ t • aux_sym_9505 w.A.toAuxStruct53 X₂))
      (t • aux_sym_9505 w.A.toAuxStruct53 X₁ ⊞₂ t • aux_sym_9505 w.A.toAuxStruct53 X₂) ≤ 4 * t * δ + 1 := by
  have h_step_6656 : H X₁ ≤ T ^ 2 := by
    rw [← aux_eq_lem_12804 (W := w.A.toAuxStruct53) h1]
    exact pow_le_pow_left₀ (aux_sym_6881 _) hn1 2
  have h_step_43708 : H X₂ ≤ T ^ 2 := by
    rw [← aux_eq_lem_12804 (W := w.A.toAuxStruct53) h2]
    exact pow_le_pow_left₀ (aux_sym_6881 _) hn2 2
  obtain ⟨y₁, hy₁, hd₁, -⟩ := dist_log_le_lem_12 w.aux_sym_8186 h1 hT hδ hδ1 h_step_6656
  obtain ⟨y₂, hy₂, hd₂, -⟩ := dist_log_le_lem_12 w.aux_sym_8186 h2 hT hδ hδ1 h_step_43708
  set x := t • aux_sym_9505 w.A.toAuxStruct53 X₁ ⊞₂ t • aux_sym_9505 w.A.toAuxStruct53 X₂ with hx
  have aux_sym_9449 : (0 : ℝ) ≤ t := t.2
  have hu : aux_sym_740 (t • y₁ ⊞₂ t • y₂) ((R : ℕ) : ℝ) :=
    ((hy₁.range.smul t).box (hy₂.range.smul t)).mono (by linarith)
  have hd : dist x (t • y₁ ⊞₂ t • y₂) ≤ 2 * t * δ := by
    have e := aux_sym_10020.dist_lem_19 (t • aux_sym_9505 w.A.toAuxStruct53 X₁) (t • aux_sym_9505 w.A.toAuxStruct53 X₂) (t • y₁) (t • y₂)
    rw [aux_sym_10020.dist_eq_of_nnreal_lem, aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm (aux_sym_9505 w.A.toAuxStruct53 X₁), dist_comm (aux_sym_9505 w.A.toAuxStruct53 X₂)] at e
    have e1 := mul_le_mul_of_nonneg_left hd₁ aux_sym_9449
    have e2 := mul_le_mul_of_nonneg_left hd₂ aux_sym_9449
    linarith
  have h3 := AuxNs5031.dist_nnreal_le_lem_10 (x := x) hu
  have h4 := AuxNs5031.dist_nnreal_le_lem_24 R x
  rw [dist_comm]
  linarith

theorem log_card_le_lem_48 {σ : Type} [Fintype σ] [DecidableEq σ] {N : σ → ℕ} [∀ α, NeZero (N α)] {T : ℝ}
    (hT : 0 ≤ T) (hM : (Fintype.card σ : ℝ) ≤ T) (hN : ∀ α, Real.log (N α) ≤ T / 100) :
    Real.log (Fintype.card (Box N)) ≤ T ^ 2 := by
  have hcard : ((Fintype.card (Box N) : ℕ) : ℝ) = ∏ α, (N α : ℝ) := by
    simp only [aux_sym_5838.Box, Fintype.card_pi, ZMod.card]
    push_cast
    rfl
  rw [hcard, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (N α))]
  have hsum : ∑ α, Real.log (N α) ≤ Fintype.card σ * (T / 100) := by
    have := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hN α
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  nlinarith

end aux_sym_10207.AuxNs124.AuxNs853
