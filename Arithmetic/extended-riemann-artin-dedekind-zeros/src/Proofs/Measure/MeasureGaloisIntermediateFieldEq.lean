module

public import Proofs.Measure.MeasureGaloisNumberField199
public import Proofs.Measure.MeasureGaloisIntermediateFieldLe
public import Proofs.Measure.MeasureGaloisIntermediateFieldLe2
public import Proofs.Measure.MeasureGaloisNumberFieldLe30

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_10207.AuxNs214.AuxNs3052
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_10207.AuxNs214

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem aux_sym_288 (w₀ : AuxNs1686 L) {ϖ : 𝓞 L} (hgen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤)
    (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ)
    (aux_sym_10268 : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L))
    (w : AuxNs1686 L) (hw : w.toAuxStruct6 = w₀.toAuxStruct6) {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G)
    {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (h_step_20149 : c₀ ≤ 1)
    (hP : ∀ P ∈ ω.S, max (Classical.choose (aux_sym_5632 w₀ hgen hconj aux_sym_10268)) (Classical.choose (nnreal_card_le_lem_3 w₀ hgen hconj))
      ≤ (P : ℝ) ∧ r < (P : ℕ))
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {β₀ : ℝ} (h_step_3053 : AuxNs6111 ω n k f β₀ h η) (hS : S ^ 12 ≤ h) (hG : h / c₀ ≤ G)
    {q₁ m : ℕ} [NeZero q₁] [NeZero m] (hm : Classical.choose (nnreal_card_le_lem_3 w₀ hgen hconj) ^ r * S ^ 30 ≤ m)
    (h_step_12671 : (4 : ℝ) ^ r * S ^ 30 ≤ m) (h_step_34892 : aux_sym_6058 ω S n q₁)
    (h_step_34073 : (Fintype.card w.D : ℝ) * Real.log (q₁ * m * m) ≤ S)
    {B₁ e₁ ν : ℝ} (hB₁ : 0 ≤ B₁) (he₁ : 0 ≤ e₁) (hν : 0 ≤ ν) (he : e₁ + 3 / S ≤ 1)
    (h_step_27561 : B₁ + S ^ 31 + Classical.choose (aux_sym_5632 w₀ hgen hconj aux_sym_10268) *
        (h / c₀ * (ν + 3 * (e₁ + 1 / S) + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / c₀)) + S ^ 40 ≤ G)
    (h_step_37846 : ∀ P ∈ ω.S, ∀ (s : ZMod ((P : ℕ) ^ n))
      (E : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n)),
      AuxNs2909 (fun o i => E i o) → aux_sym_2804 (algHomZmodNnrealDef w P n (fun β i => c₀ • aux_sym_3673 (n := k) f h η r β i) (fun _ => s) E) ≤ ν)
    (hQ : w.aux_sym_345.AuxNs346 ω S n (fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) =>
      c₀ • aux_sym_3673 (n := k) f h η r ν.1 ν.2.1) (fun _ => q₁ * m * m) B₁ e₁)
    (τ : L ≃ₐ[ℚ] L) :
    AuxNs6885 w ω S n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
        c₀ • auxDef_8707 (n := k) f h η r h ν.1.1 (if ν.2 = τ then ν.1.2 else Fin.rev ν.1.2))
      (fun _ => q₁)
      (B₁ + S ^ 31 + Classical.choose (aux_sym_5632 w₀ hgen hconj aux_sym_10268) *
        (h / c₀ * (ν + 3 * (e₁ + 1 / S) + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / c₀)) + S ^ 40)
      (e₁ + 3 / S) := by
  classical
  have h_step_4953 : 100 ≤ S := hreg.1.1
  have hS1 : 1 ≤ S := by linarith
  have h_step_49122 : 0 < S := by linarith
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have aux_sym_2439 : 0 < q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
  haveI : NeZero (q₁ * m) := ⟨Nat.mul_ne_zero (NeZero.ne q₁) (NeZero.ne m)⟩
  haveI : NeZero (q₁ * m * m) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne m)⟩
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by
    have hc : Fintype.card w.D = Module.finrank ℚ L := by
      rw [← Module.finrank_eq_card_basis w.ω, NumberField.RingOfIntegers.rank]
    have h1 : 1 ≤ Fintype.card w.D := by
      rw [hc]
      exact Module.finrank_pos
    exact_mod_cast h1
  have aux_sym_2961 : q₁ ≤ q₁ * m := Nat.le_mul_of_pos_right q₁ hm0
  have aux_sym_7560 : q₁ * m ≤ q₁ * m * m := Nat.le_mul_of_pos_right _ hm0
  have h4 : 4 * S ^ 20 ≤ S ^ 80 := by
    have h_step_14821 : (4 : ℝ) ≤ S ^ 60 := le_trans (by linarith) (le_self_pow₀ hS1 (by norm_num))
    calc 4 * S ^ 20 ≤ S ^ 60 * S ^ 20 := by gcongr
      _ = S ^ 80 := by ring
  have h_step_41471 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ), q₁ ≤ q → q ≤ q₁ * m * m →
      w.AuxNs2627 ω S n (fun _ : σ => q) := by
    intro σ _ _ q hlo hhi α
    refine ⟨?_, fun P hP' => ?_⟩
    · have h_step_27044 : (0 : ℝ) < q := by exact_mod_cast lt_of_lt_of_le aux_sym_2439 hlo
      have hle : Real.log q ≤ Real.log  ((q₁ : ℝ) * m * m) := Real.log_le_log h_step_27044 (by exact_mod_cast hhi)
      exact le_trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)) h_step_34073
    · have h_step_43576 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
      calc 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 = ((P : ℕ)    : ℝ) ^ n * (4 * S ^ 20) := by ring
        _ ≤ ((P : ℕ) : ℝ) ^ n * S ^ 80 := mul_le_mul_of_nonneg_left h4 h_step_43576
        _ ≤ q₁ := h_step_34892 P hP'
        _ ≤ q := by exact_mod_cast hlo
  have h_step_32021 : aux_sym_6058 ω S n (q₁ * m) := fun P hP' => le_trans (h_step_34892 P hP') (by exact_mod_cast aux_sym_2961)
  have h_step_38524 : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ S := by
    intro P hP'
    have h_step_5230 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
    have h80 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ hS1
    have h_step_43576 : ((P : ℕ) : ℝ) ^ n ≤ (q₁ : ℝ) * m * m := by
      have hb := h_step_34892 P hP'
      have hq : (q₁ : ℝ) ≤ (q₁ : ℝ) * m * m := by exact_mod_cast le_trans aux_sym_2961 aux_sym_7560
      have h_step_51406 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
      nlinarith
    have aux_sym_5417 : (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ Real.log ((q₁ : ℝ) * m * m) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h_step_43576
    have h_step_46413 : 0 ≤ Real.log ((q₁ : ℝ) * m * m) := by
      have := Real.log_natCast_nonneg (q₁ * m * m)
      push_cast at this
      exact this
    exact le_trans aux_sym_5417 (le_trans (le_mul_of_one_le_left h_step_46413 hD1) h_step_34073)
  have h_step_29253 : ∀ P ∈ ω.S, r < (P : ℕ) := fun P hP' => (hP P hP').2
  have h_step_9163 : (0 : ℝ) < c₀ := by exact_mod_cast hc₀
  have h_step_33197 : (c₀ : ℝ) ≤ 1 := by exact_mod_cast h_step_20149
  have h_step_23650 : 1 ≤ h := h_step_3053.2.2.2.2.2.2.1
  have h_step_10688 := Classical.choose_spec (aux_sym_5632 w₀ hgen hconj aux_sym_10268)
  have h_step_8071 := Classical.choose_spec (nnreal_card_le_lem_3 w₀ hgen hconj)
  have hX : 0 ≤ Classical.choose (aux_sym_5632 w₀ hgen hconj aux_sym_10268) *
      (h / c₀ * (ν + 3 * (e₁ + 1 / S) + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / c₀)) := by
    have aux_sym_4548 : 1 ≤ S ^ 5 := one_le_pow₀ hS1
    have h_step_21392 : 1 ≤ 2 * h * S ^ 5 / c₀ := by
      rw [le_div_iff₀ h_step_9163]
      nlinarith
    have hlg : 0 ≤ Real.log (2 * h * S ^ 5 / c₀) := Real.log_nonneg h_step_21392
    have h_step_15177 : 0 ≤ h / c₀ := div_nonneg (by linarith) h_step_9163.le
    exact mul_nonneg h_step_10688.1.le (add_nonneg (mul_nonneg h_step_15177 (sq_nonneg _)) (mul_nonneg (by positivity) hlg))
  have h_step_14537 : 0 ≤ S ^ 40 := by positivity
  have h_step_24868 : 0 ≤ S ^ 31 := by positivity
  have h_step_41538 : B₁ ≤ G := by linarith
  have h_step_7473 : B₁ + S ^ 31 ≤ G := by linarith
  have h_step_6343 : 0 < S⁻¹ := inv_pos.mpr h_step_49122
  have h_step_1022 : S⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h_step_4953
  have h_step_36010 : (0 : ℝ) ≤ S⁻¹ ^ 10 := by positivity
  have hδ1 : S⁻¹ ^ 11 ≤ S⁻¹ ^ 10 := pow_le_pow_of_le_one h_step_6343.le (by linarith) (by norm_num)
  have hδ2 : 3 * S⁻¹ ^ 11 + S⁻¹ ^ 11 ≤ S⁻¹ ^ 10 := by
    have : 3 * S⁻¹ ^ 11 + S⁻¹ ^ 11 = (4 * S⁻¹) * S⁻¹ ^ 10 := by ring
    rw [this]
    exact mul_le_of_le_one_left h_step_36010 (by linarith)
  have h_step_30505 : 3 * S ^ 5 + 20 ≤ S ^ 6 := by
    have aux_sym_4548 : 1 ≤ S ^ 5 := one_le_pow₀ hS1
    have : S ^ 6 = S * S ^ 5 := by ring
    rw [this]
    nlinarith
  have hiS : 0 ≤ 1 / S := by positivity
  have h_step_45310 : 3 / S = 3 * (1 / S) := by ring
  have h_step_22622 : aux_sym_9833.AuxNs2627 ω S n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D => q₁ * m * m) := by
    intro α
    obtain ⟨h1, h2⟩ := (h_step_41471 (σ := (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) (q₁ * m * m)
      (le_trans aux_sym_2961 aux_sym_7560) le_rfl) α
    exact ⟨le_trans (le_mul_of_one_le_left (Real.log_natCast_nonneg _) hD1) h1, h2⟩
  have h_step_25907 := h_step_10688.2 w hw hreg (fun P hP' => le_trans (le_max_left _ _) (hP P hP').1) f h η hc₀ h_step_20149 hcard h_step_29253
    h_step_3053 hS hG (q₂ := q₁ * m) h_step_32021 (h_step_41471 (q₁ * m) aux_sym_2961 aux_sym_7560) (one_le_pow₀ hS1) le_rfl h_step_7473 (by linarith)
    (by linarith) (by positivity) hδ1 hν h_step_37846
    (fun v hv1 h_step_38136 => enter hreg f h η hc₀ h_step_20149 hcard h_step_29253 (q₂ := q₁ * m) (q₃ := q₁ * m * m) (m := m) rfl h_step_32021 h_step_12671
      (h_step_41471 (q₁ * m) aux_sym_2961 aux_sym_7560) h_step_22622
      (MeasureGaloisNs197.of_alg_hom_log_lem w f h η h_step_20149 hcard h_step_3053 h_step_38524) h_step_41538 (by linarith) hQ v ⟨hv1, h_step_38136⟩) τ
  have h_step_32078 := h_step_8071.2 w hw hreg (fun P hP' => le_trans (le_max_right _ _) (hP P hP').1) f h η hc₀ h_step_20149 hcard h_step_29253
    h_step_3053 (q₁ := q₁) (q₂ := q₁ * m) (m := m) rfl hm h_step_34892 (h_step_41471 q₁ le_rfl (le_trans aux_sym_2961 aux_sym_7560))
    (h_step_41471 (q₁ * m) aux_sym_2961 aux_sym_7560) (MeasureGaloisNs197.alg_hom_of_log_nnreal_lem_2 w.aux_sym_545 f h η h_step_20149 hcard h_step_3053 h_step_38524) h_step_30505 h_step_27561 (by positivity)
    (by linarith) hδ2 τ h_step_25907
  have h_step_9279 : e₁ + 1 / S + 1 / S + 1 / S = e₁ + 3 / S := by ring
  rw [← h_step_9279]
  exact h_step_32078

end aux_sym_10207.AuxNs214.AuxNs3052
