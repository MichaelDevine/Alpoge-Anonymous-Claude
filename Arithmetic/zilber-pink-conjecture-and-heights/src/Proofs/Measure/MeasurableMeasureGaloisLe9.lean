module
public import Proofs.Measure.MeasureGaloisNumberField375
public import Proofs.Measure.MeasurableMeasureLogLe5

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305.MeasurableMeasureNs122
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

private lemma aux_le_lem_5859 {S g : ℝ} {om : ℕ → ℝ} (hg : g ≤ 1) (hom : ∀ i, om i ≤ S - 1) (i : ℕ) :
    AuxNs5789.aux_sym_8356 g om i ≤ S := by
  unfold AuxNs5789.aux_sym_8356
  split_ifs with h
  · have := hom 0
    have : max g 0 ≤ 1 := max_le hg zero_le_one
    linarith
  · have := hom (i - 1)
    linarith

private lemma measurable_of_nnreal_lem_6 {γ : ℝ → ℝ} {e : ℝ} {om : ℕ → ℝ → ℝ≥0} (h_step_23577 : Measurable γ)
    (hom : ∀ m, Measurable (om m)) (i : ℕ) : Measurable (auxDef_4841 γ e om i) := by
  unfold auxDef_4841 AuxNs5789.auxDef_4841 AuxNs5789.aux_sym_8356
  have hc : ∀ j, Measurable fun μ => ((om j μ : ℝ≥0) : ℝ) := fun j => (hom j).coe_nnreal_real
  split_ifs with h
  · exact ((((((hc 0).add (h_step_23577.max measurable_const)).add (hc i)).div_const 2).sub_const e).max
      measurable_const).real_toNNReal
  · exact (((((hc (i - 1)).add (hc i)).div_const 2).sub_const e).max measurable_const).real_toNNReal

private lemma measurable_of_nnreal_lem_9 {e : ℝ} {om : ℕ → ℝ → ℝ≥0} (hom : ∀ m, Measurable (om m)) (i : ℕ) :
    Measurable (auxDef_2225 e om i) := by
  unfold auxDef_2225 AuxNs5789.auxDef_2225
  have hc : ∀ j, Measurable fun μ => ((om j μ : ℝ≥0) : ℝ) := fun j => (hom j).coe_nnreal_real
  exact (((((hc i).add (hc (i + 1))).div_const 2).sub_const e).max measurable_const).real_toNNReal

theorem of_measurable_nnreal_lem_33 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L) {ω : AuxNs26} {S : ℝ}
    {n : ℕ} {V : Fin 2 → aux_sym_1797 → 𝓞 L} {γ : ℝ → ℝ} {e : ℝ} {i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (h_step_23577 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) (he₀ : 0 ≤ e) (hi₀ : i₀ + 1 ≤ n)
    (hom : AuxNs5949 i₀ om) (h_step_43260 : ∀ i μ, (om i μ : ℝ) ≤ S - 1) (ht : w.AuxNs5212 ω S n (fun _ => ![om, om]) V) :
    w.AuxNs5212 ω S n (fun _ => ![auxDef_4841 γ e om, auxDef_2225 e om]) V := by
  obtain ⟨hmeas, -, hanti, aux_sym_6647⟩ := hom
  have hS1 : 1 ≤ S := by have := h_step_43260 0 0; have := (om 0 0).2; linarith
  have h_step_53387 : ∀ i μ, (auxDef_4841 γ e om i μ : ℝ) ≤ S := by
    intro i μ
    unfold auxDef_4841 AuxNs5789.auxDef_4841
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    refine max_le ?_ (by linarith)
    have h1 := aux_le_lem_5859 (om := fun j => (om j μ : ℝ)) (hγ μ) (fun j => h_step_43260 j μ) i
    have h2 := h_step_43260 i μ
    linarith
  have h_step_36684 : ∀ i μ, (auxDef_2225 e om i μ : ℝ) ≤ S := by
    intro i μ
    unfold auxDef_2225 AuxNs5789.auxDef_2225
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    refine max_le ?_ (by linarith)
    have h1 := h_step_43260 i μ
    have h2 := h_step_43260 (i + 1) μ
    linarith
  have hX : AuxNs5949 n (auxDef_4841 γ e om) := by
    refine ⟨measurable_of_nnreal_lem_6 h_step_23577 hmeas, ⟨S.toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
      exact h_step_53387 m μ
    · unfold auxDef_4841 AuxNs5789.auxDef_4841
      refine Real.toNNReal_le_toNNReal (max_le_max ?_ le_rfl)
      have hp : AuxNs5789.aux_sym_8356 (γ μ) (fun j => (om j μ : ℝ)) (m + 1) = om m μ := by
        simp [AuxNs5789.aux_sym_8356]
      rw [hp]
      have h1 : (om (m + 1) μ : ℝ) ≤ AuxNs5789.aux_sym_8356 (γ μ) (fun j => (om j μ : ℝ)) m := by
        unfold AuxNs5789.aux_sym_8356
        split_ifs with h0
        · subst h0
          have := hanti 0 μ
          have : (0 : ℝ) ≤ max (γ μ) 0 := le_max_right _ _
          push_cast at *
          linarith [(NNReal.coe_le_coe.mpr (hanti 0 μ))]
        · have h3 : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)
          have a1 := NNReal.coe_le_coe.mpr (hanti m μ)
          have a2 := NNReal.coe_le_coe.mpr (hanti (m - 1) μ)
          rw [h3] at a2
          simp only at *
          linarith
      linarith
    · funext μ
      have hm0 : m ≠ 0 := by omega
      have aux_sym_7014 := aux_sym_6647 m (by omega)
      have aux_sym_619 := aux_sym_6647 (m - 1) (by omega)
      simp [auxDef_4841, AuxNs5789.auxDef_4841, AuxNs5789.aux_sym_8356, hm0, aux_sym_7014, aux_sym_619, he₀]
  have hY : AuxNs5949 n (auxDef_2225 e om) := by
    refine ⟨measurable_of_nnreal_lem_9 hmeas, ⟨S.toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
      exact h_step_36684 m μ
    · unfold auxDef_2225 AuxNs5789.auxDef_2225
      refine Real.toNNReal_le_toNNReal (max_le_max ?_ le_rfl)
      have a1 := NNReal.coe_le_coe.mpr (hanti (m + 1) μ)
      have a2 := NNReal.coe_le_coe.mpr (hanti m μ)
      linarith
    · funext μ
      have aux_sym_7014 := aux_sym_6647 m (by omega)
      have aux_sym_619 := aux_sym_6647 (m + 1) (by omega)
      simp [auxDef_2225, AuxNs5789.auxDef_2225, aux_sym_7014, aux_sym_619, he₀]
  obtain ⟨hloc, hcard, hP⟩ := ht
  refine ⟨hloc, hcard, fun P h_step_32314 => ?_⟩
  obtain ⟨-, -, hn, hE⟩ := hP P h_step_32314
  refine ⟨fun α => ?_, fun α m μ => ?_, hn, hE⟩
  · fin_cases α
    · exact hX
    · exact hY
  · fin_cases α
    · exact h_step_53387 m μ
    · exact h_step_36684 m μ

theorem log_le_lem_618 {S G σ lam ρ₀ c : ℝ} (hS : 100 ≤ S) (hc0 : 0 ≤ c) (h_step_13127 : c ≤ S) (hG : 1 ≤ G)
    (h_step_46111 : Real.log G ≤ S) (hσ : 1 ≤ σ) (h_step_23319 : σ ≤ S) (aux_sym_6910 : 1 ≤ lam) (h_step_12495 : lam ≤ G) (h_step_44265 : 4 ≤ ρ₀)
    (hρ : ρ₀ ≤ 200 * S ^ 2) :
    2 * c * (σ + 1) + 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G +
      c * (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) ≤ S ^ 30 := by
  have hS0 : 0 < S := by linarith
  have h_step_49051 : 0 ≤ Real.log G := Real.log_nonneg hG
  have h_step_14704 : 0 ≤ Real.log (48 * lam * ρ₀) := Real.log_nonneg (by nlinarith)
  have hL : Real.log (48 * lam * ρ₀) ≤ 47 + S + 200 * S ^ 2 := by
    rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) (by linarith)]
    have a1 : Real.log 48 ≤ 48 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have a2 : Real.log lam ≤ Real.log G := Real.log_le_log (by linarith) h_step_12495
    have a3 : Real.log ρ₀ ≤ ρ₀ - 1 := Real.log_le_sub_one_of_pos (by linarith)
    linarith
  have hS2 : 100 * S ^ 2 ≤ S ^ 3 := by
    have : S ^ 3 = S * S ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hS (by positivity)
  have hS1 : 100 * S ≤ S ^ 2 := by nlinarith
  have hA : S ^ 3 + ρ₀ + 1 ≤ 4 * S ^ 3 := by nlinarith
  have hC : S ^ 3 + 8 * ρ₀ ≤ 17 * S ^ 3 := by nlinarith
  have hL' : Real.log (48 * lam * ρ₀) ≤ 202 * S ^ 2 := by nlinarith
  have t1 : 2 * (σ + 1) ≤ 2 * S + 2 := by linarith
  have t2 : 40 * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ 40 * (4 * S ^ 3) * S :=
    mul_le_mul (by linarith) h_step_46111 h_step_49051 (by positivity)
  have aux_sym_9222 : (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) ≤ (17 * S ^ 3) * (202 * S ^ 2) :=
    mul_le_mul hC hL' h_step_14704 (by positivity)
  have aux_sym_2784 : S ^ 4 ≤ S ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_53261 : S ≤ S ^ 5 := by
    calc S = S ^ 1 := (pow_one S).symm
      _ ≤ S ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have e2 : 40 * (4 * S ^ 3) * S = 160 * S ^ 4 := by ring
  have aux_sym_7858 : (17 * S ^ 3) * (202 * S ^ 2) = 3434 * S ^ 5 := by ring
  have h_step_54353 : 0 ≤ 2 * (σ + 1) + 40 * (S ^ 3 + ρ₀ + 1) * Real.log G +
      (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) := by
    have : 0 ≤ 40 * (S ^ 3 + ρ₀ + 1) * Real.log G := mul_nonneg (by positivity) h_step_49051
    have : 0 ≤ (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) := mul_nonneg (by positivity) h_step_14704
    linarith
  have hX : 2 * (σ + 1) + 40 * (S ^ 3 + ρ₀ + 1) * Real.log G +
      (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) ≤ 4000 * S ^ 5 := by nlinarith
  have h_step_43846 : (4000 : ℝ) ≤ S ^ 24 := by
    calc (4000 : ℝ) ≤ 100 ^ 24 := by norm_num
      _ ≤ S ^ 24 := pow_le_pow_left₀ (by norm_num) hS 24
  have key : S * (4000 * S ^ 5) ≤ S ^ 30 := by
    have e : S ^ 30 = S ^ 6 * S ^ 24 := by ring
    have e' : S * (4000 * S ^ 5) = S ^ 6 * 4000 := by ring
    rw [e, e']
    exact mul_le_mul_of_nonneg_left h_step_43846 (by positivity)
  have e : 2 * c * (σ + 1) + 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G +
      c * (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) = c * (2 * (σ + 1) + 40 * (S ^ 3 + ρ₀ + 1) * Real.log G +
      (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀)) := by ring
  rw [e]
  calc _ ≤ S * (4000 * S ^ 5) := mul_le_mul h_step_13127 hX h_step_54353 hS0.le
    _ ≤ S ^ 30 := key

theorem log_le_lem_226 {S G σ lam ρ₀ B c : ℝ} (hS : 100 ≤ S) (h_step_50900 : S ^ 50 ≤ G) (h_step_46111 : Real.log G ≤ S)
    (hσ : 1 ≤ σ) (h_step_23319 : σ ≤ S) (hc0 : 0 ≤ c) (h_step_13127 : c ≤ S) (h_step_41741 : 0 ≤ lam) (h_step_12495 : lam ≤ G)
    (h_step_5499 : 4 ≤ ρ₀) (hρ : ρ₀ ≤ 200 * S ^ 2) (hB₀ : 0 ≤ B) (hB : B ≤ G) :
    lam * (B + 2 * c * (σ + 1) + 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G) ≤ G ^ 3 := by
  have hS0 : 0 < S := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS2 : 100 * S ^ 2 ≤ S ^ 3 := by
    have : S ^ 3 = S * S ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hS (by positivity)
  have h_step_24237 : 100 * S ≤ S ^ 2 := by nlinarith
  have h_step_36010 : S ^ 10 ≤ G := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) h_step_50900
  have h_step_50859 : 200 * S ^ 5 ≤ S ^ 10 := by
    have e : S ^ 10 = S ^ 5 * S ^ 5 := by ring
    have h5 : (200 : ℝ) ≤ S ^ 5 := by
      calc (200 : ℝ) ≤ 100 ^ 5 := by norm_num
        _ ≤ S ^ 5 := pow_le_pow_left₀ (by norm_num) hS 5
    rw [e, mul_comm]
    exact mul_le_mul_of_nonneg_left h5 (by positivity)
  have aux_sym_4939 : (1 : ℝ) ≤ G := le_trans (one_le_pow₀ hS1) h_step_50900
  have h_step_298 : (100 : ℝ) ≤ G := le_trans (le_trans hS (le_self_pow₀ hS1 (by norm_num))) h_step_50900
  have h_step_49051 : 0 ≤ Real.log G := Real.log_nonneg aux_sym_4939
  have hA : S ^ 3 + ρ₀ + 1 ≤ 4 * S ^ 3 := by nlinarith
  have t1 : 2 * c * (σ + 1) ≤ 2 * S * (S + 1) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
  have t2 : 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ 40 * S * (4 * S ^ 3) * S :=
    mul_le_mul (mul_le_mul (by linarith) hA (by positivity) (by positivity)) h_step_46111 h_step_49051 (by positivity)
  have aux_sym_2784 : S ^ 4 ≤ S ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have aux_sym_6639 : S ^ 2 ≤ S ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have h_step_53261 : S ≤ S ^ 5 := by
    calc S = S ^ 1 := (pow_one S).symm
      _ ≤ S ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have e2 : 2 * S * (S + 1) = 2 * S ^ 2 + 2 * S := by ring
  have aux_sym_7858 : 40 * S * (4 * S ^ 3) * S = 160 * S ^ 5 := by ring
  have hB' : B + 2 * c * (σ + 1) + 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ G ^ 2 := by nlinarith
  have h_step_1735 : 0 ≤ B + 2 * c * (σ + 1) + 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G := by
    have : 0 ≤ 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G := mul_nonneg (by positivity) h_step_49051
    have : 0 ≤ 2 * c * (σ + 1) := by positivity
    linarith
  have e : G ^ 3 = G * G ^ 2 := by ring
  rw [e]
  exact mul_le_mul h_step_12495 hB' h_step_1735 (by linarith)

end aux_sym_9833.Field.AuxNs305.MeasurableMeasureNs122
