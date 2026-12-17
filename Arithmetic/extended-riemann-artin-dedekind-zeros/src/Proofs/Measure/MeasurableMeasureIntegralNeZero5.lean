module

public import Proofs.Measure.MeasurableMeasureIntegral70
public import Proofs.Measure.MeasureIntegralGalois4
public import Proofs.Measure.MeasurableMeasureIntegralNeZero6
public import Proofs.Measure.MeasureIntegralComplexLe10
public import Proofs.Measure.MeasurableMeasureIntegralLe44
public import Proofs.Measure.MeasurableMeasureIntegrableEqZero5
public import Proofs.Measure.MeasureExpLogLe18
public import Proofs.Measure.MeasurableMeasureIntegrable130

@[expose] public section

namespace aux_sym_10207

open Complex MeasureTheory AuxNs1330

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

set_option maxHeartbeats 800000 in
theorem measure_integral_ne_zero_of_complex_lem (hq : logFinsetCardDef_9 sh) (h_step_45126 : aux_sym_9833.AuxNs6334 sh) (γ : ℝ) (ψ : G → ℂ)
    (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (m : ℕ) (β : ℝ), 4 ≤ m → 0 < β → β ≤ 1 / (4 * m) →
      ∃ (K0 : ℕ) (A C1 : ℝ), ∀ ε δ aux_sym_8380 : ℝ, 0 < ε → ε < 1 / 8 → 0 < δ →
        ∃ T ≥ aux_sym_8380, ∃ F aux_sym_918 aux_sym_3199 : G → ℝ → ℝ,
          auxDef_8083 T F ∧ (∀ τ u, 0 ≤ F τ u) ∧
          ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2 ≤ C0 * (2 * ε * T) ∧
          (∀ τ u, F τ u = target γ ψ (2 * ε * T) T τ u + aux_sym_918 τ u + aux_sym_3199 τ u) ∧
          (∀ τ, IntervalIntegrable (aux_sym_918 τ) volume 0 T ∧ IntervalIntegrable (aux_sym_3199 τ) volume 0 T) ∧
          (∀ τ t, ‖integralComplexDef_11 T (aux_sym_918 τ) t‖ ≤ C0 * m * logDef_16 (2 * ε * T) T * β ∧
            (t ≠ 0 → ‖integralComplexDef_11 T (aux_sym_918 τ) t‖ ≤ C0 * m * logDef_16 (2 * ε * T) T / |t|)) ∧
          (∀ τ t, ‖integralComplexDef_11 T (aux_sym_3199 τ) t‖ ≤ C0 * (1 + |γ|) * logDef_16 (2 * ε * T) T / m ∧
            (t ≠ 0 → ‖integralComplexDef_11 T (aux_sym_3199 τ) t‖ ≤ C0 * (1 + |γ|) * logDef_16 (2 * ε * T) T / |t|)) ∧
          integralPrimeLogDef_2 sh K0 T (expDef_29 F) ≤
            integralSumDef_3 T (expDef_29 F) * aux_sym_127 T (expDef_29 F) / Fintype.card G +
              A * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) +
                  δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := by
  classical
  refine ⟨1100 * ((Fintype.card G : ℝ) + 1), by positivity, ?_⟩
  intro m β hm h_step_45916 h_step_6429
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h_step_12318 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have h_step_44357 : β ≤ 1 / 16 := by
    refine h_step_6429.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨c1, hc1, C1, K0, h_step_16276⟩ := hq β h_step_45916 (by linarith)
  refine ⟨K0, 7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1), C1, ?_⟩
  intro ε δ aux_sym_8380 hε h_step_12429 hδ
  obtain ⟨T, h_step_23329, η, hη, h_step_18742, φ, h_step_17733, h_step_47166, h_step_32964, hQ⟩ :=
    h_step_16276 ε hε (by linarith) δ hδ (max aux_sym_8380 (1 / (2 * ε) + 4 * Real.log (1 / ε + 1) + 2))
  have h_step_40325 : aux_sym_8380 ≤ T := le_trans (le_max_left _ _) h_step_23329
  have h_step_27005 : 1 / (2 * ε) + 4 * Real.log (1 / ε + 1) + 2 ≤ T := le_trans (le_max_right _ _) h_step_23329
  have h_step_46413 : 0 ≤ Real.log (1 / ε + 1) := Real.log_nonneg (by
    have : 0 < 1 / ε := by positivity
    linarith)
  have h_step_34907 : 0 < 1 / (2 * ε) := by positivity
  have aux_sym_10464 : 2 ≤ T := by linarith
  have aux_sym_4786 : 0 < T := by linarith
  have hu0 : 1 ≤ 2 * ε * T := by
    have h1 : 1 / (2 * ε) ≤ T := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have h_step_36546 : 4 * Real.log (1 / ε + 1) ≤ T := by linarith
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = 1 / (m : ℝ) := ⟨_, rfl⟩
  have h_step_36501 : 0 < Δ := by rw [hΔ]; positivity
  have h_step_16249 : Δ ≤ 1 / 4 := by rw [hΔ, div_le_div_iff₀ hm0 (by norm_num)]; linarith
  have h_step_31844 : 4 * β ≤ Δ := by
    rw [hΔ]
    have h1 : β ≤ 1 / (4 * m) := h_step_6429
    rw [le_div_iff₀ (by positivity)] at h1
    rw [le_div_iff₀ hm0]
    linarith
  have h_step_32645 : (m : ℝ) = 1 / Δ := by rw [hΔ, one_div_one_div]
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌊T / Δ⌋₊ - 1 := ⟨_, rfl⟩
  have h_step_7483 : 1 ≤ ⌊T / Δ⌋₊ := by
    rw [Nat.one_le_floor_iff, le_div_iff₀ h_step_36501]
    linarith
  have hRT : (R : ℝ) * Δ ≤ T := by
    have h1 : (R : ℝ) + 1 = ⌊T / Δ⌋₊ := by rw [hR]; push_cast [Nat.cast_sub h_step_7483]; ring
    have h2 : (⌊T / Δ⌋₊ : ℝ) * Δ ≤ T := by
      have := Nat.floor_le (show 0 ≤ T / Δ by positivity)
      rwa [le_div_iff₀ h_step_36501] at this
    nlinarith
  have hTR : T ≤ ((R : ℝ) + 2) * Δ := by
    have h1 : (R : ℝ) + 1 = ⌊T / Δ⌋₊ := by rw [hR]; push_cast [Nat.cast_sub h_step_7483]; ring
    have h2 := Nat.lt_floor_add_one (T / Δ)
    rw [div_lt_iff₀ h_step_36501] at h2
    nlinarith
  have hM1 : 1 ≤ logDef_16 (2 * ε * T) T := by
    unfold logDef_16
    have h5 : (5 : ℝ) ≤ 1 + T / (2 * ε * T) := by
      rw [show T / (2 * ε * T) = 1 / (2 * ε) by field_simp]
      rw [le_div_iff₀ (by positivity)] at *
      have : 4 ≤ 1 / (2 * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have hl : 1 ≤ Real.log (1 + T / (2 * ε * T)) := by
      have aux_sym_10106 : (1 : ℝ) ≤ Real.log 5 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have := Real.exp_one_lt_d9
        norm_num at this ⊢
        linarith
      exact aux_sym_10106.trans (Real.log_le_log (by norm_num) h5)
    nlinarith
  have h_step_19888 := fun τ : G => AuxNs1330.measurable_integral_ne_zero_of_complex_lem hψ (u0 := 2 * ε * T) (T := T) (Δ := Δ) (β := β)
    (R := R) τ hu0 h_step_36501 h_step_16249 h_step_45916 hRT hTR hM1
    (AuxNs1330.auxDef_2118 φ η β ε T Δ τ) (AuxNs1330.integralComplexDef_4 φ η β ε T Δ γ ψ τ)
    (fun r => AuxNs1330.finsetSumDef_143 η β (AuxNs1330.auxDef_11451 φ ε T Δ τ r))
    (fun r => div_nonneg
      (intervalIntegral.integral_nonneg (by nlinarith) fun u _ =>
        ((AuxNs1330.aux_lem_18248 hψ (γ := γ) (by linarith : (0 : ℝ) < 2 * ε * T) aux_sym_4786.le τ).2.1 u).1)
      (intervalIntegral.integral_nonneg (by linarith) fun u _ =>
        ((AuxNs1330.measurable_integral_eq_zero_lem hη h_step_18742 h_step_31844 (by linarith) (by positivity : (0 : ℝ) ≤ (r : ℝ) * Δ)
          (fun k => (h_step_17733 _ _ _ _).1) (fun k hk => h_step_47166 _ _ _ _ hk)).2.1 u).1))
    (fun r => (AuxNs1330.measurable_integral_eq_zero_lem hη h_step_18742 h_step_31844 (by linarith) (by positivity)
          (fun k => (h_step_17733 _ _ _ _).1) (fun k hk => h_step_47166 _ _ _ _ hk)).1)
    (fun r => (AuxNs1330.measurable_integral_eq_zero_lem hη h_step_18742 h_step_31844 (by linarith) (by positivity)
          (fun k => (h_step_17733 _ _ _ _).1) (fun k hk => h_step_47166 _ _ _ _ hk)).2.1)
    (fun r => (AuxNs1330.measurable_integral_eq_zero_lem hη h_step_18742 h_step_31844 (by linarith) (by positivity)
          (fun k => (h_step_17733 _ _ _ _).1) (fun k hk => h_step_47166 _ _ _ _ hk)).2.2.1)
    (fun r => (AuxNs1330.measurable_integral_eq_zero_lem hη h_step_18742 h_step_31844 (by linarith) (by positivity)
          (fun k => (h_step_17733 _ _ _ _).1) (fun k hk => h_step_47166 _ _ _ _ hk)).2.2.2.2.1)
    (fun r => (AuxNs1330.measurable_integral_eq_zero_lem hη h_step_18742 h_step_31844 (by linarith) (by positivity)
          (fun k => (h_step_17733 _ _ _ _).1) (fun k hk => h_step_47166 _ _ _ _ hk)).2.2.2.2.2.1)
    (fun r => (AuxNs1330.measurable_integral_eq_zero_lem hη h_step_18742 h_step_31844 (by linarith) (by positivity)
          (fun k => (h_step_17733 _ _ _ _).1) (fun k hk => h_step_47166 _ _ _ _ hk)).2.2.2.2.2.2.1)
    (fun r hr => by
      have h_step_16153 : (r : ℝ) * Δ ≤ T := by
        have : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr
        nlinarith
      obtain ⟨-, -, -, -, -, h_step_23440, -, -⟩ := AuxNs1330.exp_log_le_of_finset_lem (φ := φ) (c1 := c1) hη h_step_18742
        h_step_44357 hε h_step_12429 hc1 h_step_36501 hu0 h_step_36546 h_step_17733 h_step_32964 h_step_16153 τ
      have h_step_42243 := (AuxNs1330.measurable_integral_eq_zero_lem hη h_step_18742 h_step_31844 (by linarith) (by positivity : (0 : ℝ) ≤ (r : ℝ) * Δ)
          (fun k => (h_step_17733 τ ⌊(r : ℝ) * Δ⌋₊ (AuxNs1330.expDef_58 ε T Δ r) k).1)
          (fun k hk => h_step_47166 τ ⌊(r : ℝ) * Δ⌋₊ (AuxNs1330.expDef_58 ε T Δ r) k hk)).2.2.2.2.2.1
      have hI : 0 < ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, AuxNs1330.auxDef_2118 φ η β ε T Δ τ r u :=
        lt_of_lt_of_le (by positivity) h_step_42243
      show (AuxNs1330.integralComplexDef_4 φ η β ε T Δ γ ψ τ r) * _ = _
      unfold AuxNs1330.integralComplexDef_4
      exact div_mul_cancel₀ _ hI.ne')
  have aux_sym_5024 := fun τ : G => AuxNs1330.measurable_integral_le_of_complex_lem hψ (γ := γ) hu0 h_step_36501 (by linarith) hRT hTR τ
  have aux_sym_8993 := fun τ : G => AuxNs1330.aux_lem_18248 hψ (γ := γ) (by linarith : (0 : ℝ) < 2 * ε * T) aux_sym_4786.le τ
  refine ⟨T, h_step_40325, complexFinsetSumDef φ η β ε T Δ γ ψ R,
    fun τ u => complexFinsetSumDef φ η β ε T Δ γ ψ R τ u - AuxNs1330.integralComplexFinsetDef γ ψ (2 * ε * T) T Δ R τ u,
    fun τ u => AuxNs1330.integralComplexFinsetDef γ ψ (2 * ε * T) T Δ R τ u - target γ ψ (2 * ε * T) T τ u,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ
    obtain ⟨h1, h2, h3, -⟩ := h_step_19888 τ
    exact ⟨h1, h2, h3⟩
  · intro τ u
    exact ((h_step_19888 τ).2.2.2.1 u).1
  · calc ∑ τ : G, ∫ u in (0 : ℝ)..T, complexFinsetSumDef φ η β ε T Δ γ ψ R τ u ^ 2 ≤ ∑ τ : G, 512 * (2 * ε * T) :=
          Finset.sum_le_sum fun τ _ => (h_step_19888 τ).2.2.2.2.1
      _ = (Fintype.card G : ℝ) * (512 * (2 * ε * T)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ 1100 * ((Fintype.card G : ℝ) + 1) * (2 * ε * T) := by nlinarith
  · intro τ u
    ring
  · intro τ
    have h_step_41131 : ∀ u, 0 ≤ complexFinsetSumDef φ η β ε T Δ γ ψ R τ u ∧ complexFinsetSumDef φ η β ε T Δ γ ψ R τ u ≤ 16 :=
      fun u => (h_step_19888 τ).2.2.2.1 u
    have h_step_6425 := (h_step_19888 τ).1
    obtain ⟨h_step_1237, hPb, -, -, -⟩ := aux_sym_5024 τ
    have htm := (aux_sym_8993 τ).1
    have h_step_41956 : Measurable (fun u => complexFinsetSumDef φ η β ε T Δ γ ψ R τ u - AuxNs1330.integralComplexFinsetDef γ ψ (2 * ε * T) T Δ R τ u) := by
      have : (fun u => complexFinsetSumDef φ η β ε T Δ γ ψ R τ u - AuxNs1330.integralComplexFinsetDef γ ψ (2 * ε * T) T Δ R τ u) =
          fun u => complexFinsetSumDef φ η β ε T Δ γ ψ R τ u - target γ ψ (2 * ε * T) T τ u -
            (AuxNs1330.integralComplexFinsetDef γ ψ (2 * ε * T) T Δ R τ u - target γ ψ (2 * ε * T) T τ u) := by
        funext u; ring
      rw [this]
      exact (h_step_6425.sub htm).sub h_step_1237
    constructor
    · refine AuxNs1330.measure_of_measurable_lem_6 h_step_41956 (K := 22) (fun u => ?_) 0 T
      obtain ⟨h_step_55372, h1b⟩ := h_step_41131 u
      obtain ⟨h_step_30231, h2b⟩ := abs_le.1 (hPb u)
      obtain ⟨h3a, h_step_13057⟩ := (aux_sym_8993 τ).2.1 u
      have h4 : 2 * ε * T / (2 * ε * T + max u 0) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [le_max_right u 0]
      rw [abs_le]
      constructor <;> linarith
    · exact AuxNs1330.measure_of_measurable_lem_6 h_step_1237 hPb 0 T
  · intro τ t
    obtain ⟨-, -, -, -, -, h_step_21884, h_step_24862⟩ := h_step_19888 τ
    have aux_sym_7333 : 0 ≤ logDef_16 (2 * ε * T) T := by linarith
    have hC : (128 : ℝ) ≤ 1100 * ((Fintype.card G : ℝ) + 1) := by
      have : (0 : ℝ) ≤ Fintype.card G := by positivity
      nlinarith
    have hmM : 0 ≤ (m : ℝ) * logDef_16 (2 * ε * T) T := by positivity
    constructor
    · refine (h_step_21884 t).trans ?_
      rw [← h_step_32645]
      have := mul_le_mul_of_nonneg_right hC (mul_nonneg hmM h_step_45916.le)
      nlinarith
    · intro ht
      refine (h_step_24862 t ht).trans ?_
      rw [← h_step_32645]
      have hC' : (208 : ℝ) ≤ 1100 * ((Fintype.card G : ℝ) + 1) := by
        have : (0 : ℝ) ≤ Fintype.card G := by positivity
        nlinarith
      have := mul_le_mul_of_nonneg_right hC' hmM
      rw [div_le_div_iff_of_pos_right (abs_pos.2 ht)]
      nlinarith
  · intro τ t
    obtain ⟨h_step_1237, hPb, hPi, h_step_32923, h_step_22719⟩ := aux_sym_5024 τ
    have hγ : 0 ≤ |γ| := abs_nonneg γ
    have hM := hM1
    have hcard : (0 : ℝ) ≤ Fintype.card G := by positivity
    constructor
    · refine (AuxNs1330.integral_norm_le_of_measure_lem_2 aux_sym_4786.le
        (AuxNs1330.measure_of_measurable_lem_6 h_step_1237 hPb 0 T) t).trans ?_
      refine hPi.trans ?_
      rw [show 1100 * ((Fintype.card G : ℝ) + 1) * (1 + |γ|) * logDef_16 (2 * ε * T) T / (m : ℝ) =
          1100 * ((Fintype.card G : ℝ) + 1) * (1 + |γ|) * (Δ * logDef_16 (2 * ε * T) T) by
        rw [hΔ]; ring]
      have h1 : 8 * (1 + |γ|) * Δ * (1 + logDef_16 (2 * ε * T) T) ≤
          16 * (1 + |γ|) * (Δ * logDef_16 (2 * ε * T) T) := by
        have := mul_le_mul_of_nonneg_left hM (show 0 ≤ 8 * (1 + |γ|) * Δ by positivity)
        nlinarith
      have h2 : 16 * (1 + |γ|) * (Δ * logDef_16 (2 * ε * T) T) ≤
          1100 * ((Fintype.card G : ℝ) + 1) * (1 + |γ|) * (Δ * logDef_16 (2 * ε * T) T) := by
        have : 0 ≤ (1 + |γ|) * (Δ * logDef_16 (2 * ε * T) T) := by positivity
        nlinarith
      calc _ ≤ _ := h1
        _ ≤ _ := h2
        _ = _ := by ring
    · intro ht
      refine (AuxNs1330.norm_le_of_measurable_lem_2 aux_sym_4786.le h_step_1237 h_step_32923 (fun u _ => hPb u) ht).trans ?_
      rw [div_le_div_iff_of_pos_right (abs_pos.2 ht)]
      have h1 : 2 * (2 * 4 + (eVariationOn (fun u => AuxNs1330.integralComplexFinsetDef γ ψ (2 * ε * T) T Δ R τ u -
          target γ ψ (2 * ε * T) T τ u) (Set.Icc 0 T)).toReal) ≤
          96 * (1 + |γ|) * logDef_16 (2 * ε * T) T := by
        have := mul_le_mul_of_nonneg_left hM (show 0 ≤ 20 * (1 + |γ|) by positivity)
        nlinarith
      have h2 : 96 * (1 + |γ|) * logDef_16 (2 * ε * T) T ≤
          1100 * ((Fintype.card G : ℝ) + 1) * (1 + |γ|) * logDef_16 (2 * ε * T) T := by
        have : 0 ≤ (1 + |γ|) * logDef_16 (2 * ε * T) T := by positivity
        nlinarith
      exact h1.trans h2
  · exact AuxNs1330.card_le_of_finset_lem_66 (m := m) hm hΔ hη h_step_18742 h_step_6429 hRT hψ hε h_step_12429 hc1 hδ hu0 h_step_36546 h_step_17733 h_step_47166 h_step_32964 hQ
      (fun τ u => (h_step_19888 τ).2.2.2.1 u)

end aux_sym_10207
