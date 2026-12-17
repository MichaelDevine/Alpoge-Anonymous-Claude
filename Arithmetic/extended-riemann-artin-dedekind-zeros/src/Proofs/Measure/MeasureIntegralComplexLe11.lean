module

public import Proofs.Measure.MeasureExpLogLe18
public import Proofs.Measure.MeasurableMeasureIntegrableEqZero5
public import Proofs.Measure.MeasurableMeasureIntegralLe44

@[expose] public section

namespace aux_sym_10207.AuxNs1330

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

set_option maxHeartbeats 800000 in
theorem exp_log_le_of_complex_lem {φ : G → ℕ → ℕ → ℕ → ℝ} {η β ε T Δ c1 C1 δ γ : ℝ} {ψ : G → ℂ}
    (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) (hη : 0 < η) (h_step_18742 : η ≤ β) (h_step_44357 : β ≤ 1 / 16) (h_step_31844 : 4 * β ≤ Δ)
    (h_step_16249 : Δ ≤ 1 / 4) (hε : 0 < ε) (h_step_12429 : ε < 1 / 8) (hc1 : 0 < c1) (hδ : 0 ≤ δ)
    (hu0 : 1 ≤ 2 * ε * T) (h_step_36546 : 4 * Real.log (1 / ε + 1) ≤ T)
    (h_step_17733 : ∀ (τ : G) (b n k : ℕ), 0 ≤ φ τ b n k ∧ φ τ b n k ≤ n)
    (h_step_47166 : ∀ (τ : G) (b n k : ℕ), β < ((k : ℝ) + 1) * η → φ τ b n k = 0)
    (h_step_32964 : ∀ (τ : G) (b n : ℕ), Real.exp (ε * T) ≤ n → (n : ℝ) ≤ Real.exp (9 / 10 * T) →
      c1 * n ≤ η * ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), φ τ b n k)
    {r : ℕ} (hr : (r : ℝ) * Δ + Δ ≤ T) (τ : G)
    (h_step_972 : ∀ s ∈ finsetDef_172 η β ((r : ℝ) * Δ) Δ, ⌊(s : ℝ) * η⌋₊ = ⌊(r : ℝ) * Δ⌋₊) :
    (∀ s : ℕ, 0 ≤ integralComplexDef_4 φ η β ε T Δ γ ψ τ r * expDef_69 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2)) ∧
      ∑ s ∈ finsetDef_172 η β ((r : ℝ) * Δ) Δ, integralComplexDef_4 φ η β ε T Δ γ ψ τ r * expDef_69 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) ≤ 1 ∧
      ∑ s ∈ finsetDef_172 η β ((r : ℝ) * Δ) Δ, integralComplexDef_4 φ η β ε T Δ γ ψ τ r * expDef_69 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
          ((expDef_58 ε T Δ r : ℝ) ^ 2 * Real.exp (-((s : ℝ) * η)) *
              (C1 * Real.log (expDef_58 ε T Δ r) + δ * T) +
            integralSumDef_3 T (auxDef_12545 η φ τ (expDef_58 ε T Δ r) s) *
              aux_sym_127 T (auxDef_12545 η φ τ (expDef_58 ε T Δ r) s) / Fintype.card G) ≤
        expDef_69 ε T Δ c1 ^ 2 * (730 * Δ ^ 2 / c1 ^ 2 *
          ((2 * ε * T / (2 * ε * T + r * Δ)) ^ 2 +
            ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) *
          (|C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1)) := by
  classical
  have h_step_45916 : 0 < β := lt_of_lt_of_le hη h_step_18742
  have hΔ : 0 < Δ := by linarith
  have aux_sym_4786 : 0 < T := by nlinarith
  have hr0 : (0 : ℝ) ≤ r * Δ := by positivity
  have h_step_16153 : (r : ℝ) * Δ ≤ T := by linarith
  obtain ⟨hn1, hn2, aux_sym_8036, h_step_53358, aux_sym_5417, h_step_23440, h_step_21305, h_step_5347⟩ :=
    exp_log_le_of_finset_lem (φ := φ) (c1 := c1) hη h_step_18742 h_step_44357 hε h_step_12429 hc1 hΔ hu0 h_step_36546 h_step_17733 h_step_32964 h_step_16153 τ
  have h_step_43690 : ∀ k, 0 ≤ auxDef_11451 φ ε T Δ τ r k := fun k => (h_step_17733 _ _ _ _).1
  have h_step_5275 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → auxDef_11451 φ ε T Δ τ r k = 0 :=
    fun k hk => h_step_47166 _ _ _ _ hk
  obtain ⟨h_step_47644, h_step_28942, h_step_7629, h_step_44626, h_step_29782, h_step_14799, h_step_398, h_step_47082⟩ :=
    measurable_integral_eq_zero_lem (a := (r : ℝ) * Δ) hη h_step_18742 h_step_31844 (by linarith) hr0 h_step_43690 h_step_5275
  obtain ⟨htm, aux_sym_8993, -, -⟩ := aux_lem_18248 hψ (γ := γ) (u0 := 2 * ε * T) (by linarith) aux_sym_4786.le τ
  have h_step_48081 : Real.exp (Δ / 2) ≤ 73 / 64 := by
    have h1 : |Δ / 2| ≤ 1 := by rw [abs_of_pos (by positivity)]; linarith
    have h2 := Real.abs_exp_sub_one_sub_id_le h1
    have h3 := le_abs_self (Real.exp (Δ / 2) - 1 - Δ / 2)
    nlinarith
  set n : ℝ := (expDef_58 ε T Δ r : ℝ) with hn
  set aux_sym_5807 := finsetSumDef_143 η β (auxDef_11451 φ ε T Δ τ r) with h_step_30461
  set N := expDef_69 ε T Δ c1 with h_step_50861
  set b := 2 * ε * T / (2 * ε * T + r * Δ) with h_step_48490
  set I := ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, expSumDef_5 η β ((r : ℝ) * Δ) Δ
    (auxDef_11451 φ ε T Δ τ r) u with h_step_23368
  set W := ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ (2 * ε * T) T τ u with h_step_33335
  have aux_sym_989 : 0 < b := by positivity
  have hb1 : b ≤ 1 := by rw [h_step_48490, div_le_one (by positivity)]; linarith
  have aux_sym_1930 : 0 < n := lt_of_lt_of_le (Real.exp_pos _) aux_sym_8036
  have h_step_14462 : 1 ≤ n := le_trans (Real.one_le_exp (by positivity)) aux_sym_8036
  have aux_sym_6804 : 0 < N := by rw [h_step_50861]; unfold expDef_69; positivity
  have h_step_14311 : 0 < I := lt_of_lt_of_le (by positivity) h_step_14799
  have h_step_30850 : 0 ≤ W := intervalIntegral.integral_nonneg (by nlinarith) (fun u _ => (aux_sym_8993 u).1)
  have hW : W ≤ 2 * b * Δ := by
    have hI : IntervalIntegrable (target γ ψ (2 * ε * T) T τ) MeasureTheory.volume
        ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ) := by
      refine (intervalIntegrable_const (c := (2 : ℝ))).mono_fun htm.aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun u => ?_
      show ‖target γ ψ (2 * ε * T) T τ u‖ ≤ ‖(2 : ℝ)‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (aux_sym_8993 u).1]
      have h1 := (aux_sym_8993 u).2
      have h2 : 2 * ε * T / (2 * ε * T + max u 0) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [le_max_right u 0]
      norm_num; linarith
    calc W ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, 2 * b := by
          refine intervalIntegral.integral_mono_on (by nlinarith) hI intervalIntegrable_const ?_
          intro u hu
          refine (aux_sym_8993 u).2.trans ?_
          have h1 : (r : ℝ) * Δ ≤ max u 0 := le_trans hu.1 (le_max_left _ _)
          have h2 : 2 * ε * T / (2 * ε * T + max u 0) ≤ b :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
          linarith
      _ = 2 * b * Δ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hcc : integralComplexDef_4 φ η β ε T Δ γ ψ τ r = W / I := rfl
  set cc := integralComplexDef_4 φ η β ε T Δ γ ψ τ r with h_step_45189
  have h_step_37600 : 0 ≤ cc := by rw [hcc]; exact div_nonneg h_step_30850 h_step_14311.le
  have h_step_37874 : cc * aux_sym_5807 ≤ 16 * b := by
    have h1 : aux_sym_5807 * Δ ≤ 8 * I := by linarith [h_step_14799]
    have h2 : cc * (aux_sym_5807 * Δ) ≤ cc * (8 * I) := mul_le_mul_of_nonneg_left h1 h_step_37600
    have h3 : cc * (8 * I) = 8 * W := by rw [hcc]; field_simp
    have h4 : cc * aux_sym_5807 * Δ ≤ 16 * b * Δ := by linarith [h2, h3, hW]
    exact le_of_mul_le_mul_right h4 hΔ
  have h_step_50726 : cc * n * c1 ≤ 16 * b * η := by
    have h1 : cc * (c1 * n) ≤ cc * (η * aux_sym_5807) := mul_le_mul_of_nonneg_left h_step_21305 h_step_37600
    have h2 : cc * (η * aux_sym_5807) = η * (cc * aux_sym_5807) := by ring
    have h3 : η * (cc * aux_sym_5807) ≤ η * (16 * b) := mul_le_mul_of_nonneg_left h_step_37874 hη.le
    linarith
  have hw0 : ∀ s : ℕ, 0 ≤ cc * N * Real.exp ((s : ℝ) * η / 2) := fun s =>
    mul_nonneg (mul_nonneg h_step_37600 aux_sym_6804.le) (Real.exp_pos _).le
  have hsS : ∀ s ∈ finsetDef_172 η β ((r : ℝ) * Δ) Δ, (r : ℝ) * Δ ≤ (s : ℝ) * η := by
    intro s hs
    unfold finsetDef_172 at hs
    exact (Finset.mem_filter.1 hs).2.1
  have h_step_38198 : N * (Δ / η * Real.exp (((r : ℝ) * Δ + Δ) / 2)) =
      c1 * (Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) / ε) * Real.exp (Δ / 2) /
        (40 * b * η) := by
    rw [show ((r : ℝ) * Δ + Δ) / 2 = (r : ℝ) * Δ / 2 + Δ / 2 by ring, Real.exp_add, h_step_50861]
    unfold expDef_69
    field_simp
  have h_step_47169 : ∑ s ∈ finsetDef_172 η β ((r : ℝ) * Δ) Δ, cc * N * Real.exp ((s : ℝ) * η / 2) ≤ 1 := by
    rw [← Finset.mul_sum]
    calc cc * N * ∑ s ∈ finsetDef_172 η β ((r : ℝ) * Δ) Δ, Real.exp ((s : ℝ) * η / 2)
        ≤ cc * N * (Δ / η * Real.exp (((r : ℝ) * Δ + Δ) / 2)) :=
          mul_le_mul_of_nonneg_left h_step_47082 (mul_nonneg h_step_37600 aux_sym_6804.le)
      _ = cc * (c1 * (Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) / ε)) *
            Real.exp (Δ / 2) / (40 * b * η) := by rw [mul_assoc cc N, h_step_38198]; ring
      _ ≤ cc * (c1 * n) * Real.exp (Δ / 2) / (40 * b * η) := by
          gcongr
      _ ≤ 16 * b * η * Real.exp (Δ / 2) / (40 * b * η) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith [h_step_50726]) (Real.exp_pos _).le
      _ = 2 / 5 * Real.exp (Δ / 2) := by field_simp; ring
      _ ≤ 1 := by linarith
  refine ⟨hw0, h_step_47169, ?_⟩
  have h_step_11388 : 0 < Real.log (2 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
  have h_step_54353 : 0 ≤ |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1 := by
    have h1 : 0 ≤ |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) :=
      mul_nonneg (abs_nonneg _) (by positivity)
    have h2 : 0 ≤ δ * T := mul_nonneg hδ aux_sym_4786.le
    linarith
  set X := |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1 with h_step_47152
  have h_step_46531 : 0 ≤ Real.log n := Real.log_nonneg h_step_14462
  have h_step_12338 : ∀ s ∈ finsetDef_172 η β ((r : ℝ) * Δ) Δ,
      n ^ 2 * Real.exp (-((s : ℝ) * η)) * (C1 * Real.log n + δ * T) +
          integralSumDef_3 T (auxDef_12545 η φ τ (expDef_58 ε T Δ r) s) *
            aux_sym_127 T (auxDef_12545 η φ τ (expDef_58 ε T Δ r) s) / Fintype.card G ≤
        n ^ 2 * Real.exp (-((s : ℝ) * η)) * X := by
    intro s hs
    obtain ⟨hcs, h_step_26051, hci, h_step_17530⟩ := integral_exp_ne_zero_lem hη hr0 h_step_43690 h_step_5275 hs (T := T) (by linarith)
    have aux_sym_9897 : ∀ τ' u, auxDef_12545 η φ τ (expDef_58 ε T Δ r) s τ' u =
        if τ = τ' then aux_sym_7892 η (auxDef_11451 φ ε T Δ τ r) s u else 0 := by
      intro τ' u
      unfold auxDef_12545
      by_cases h : τ = τ'
      · subst h
        rw [if_pos rfl, if_pos rfl, h_step_972 s hs]
        rfl
      · rw [if_neg h, if_neg h]
    have h_step_45233 : integralSumDef_3 T (auxDef_12545 η φ τ (expDef_58 ε T Δ r) s) =
        ∫ u in (0 : ℝ)..T, aux_sym_7892 η (auxDef_11451 φ ε T Δ τ r) s u * Real.exp (-u) := by
      unfold integralSumDef_3
      simp_rw [aux_sym_9897]
      rw [Finset.sum_eq_single τ]
      · simp
      · intro τ' _ h
        simp [Ne.symm h]
      · intro h
        exact absurd (Finset.mem_univ τ) h
    have aux_sym_3059 : aux_sym_127 T (auxDef_12545 η φ τ (expDef_58 ε T Δ r) s) =
        ∫ u in (0 : ℝ)..T, aux_sym_7892 η (auxDef_11451 φ ε T Δ τ r) s u := by
      unfold aux_sym_127
      simp_rw [aux_sym_9897]
      rw [Finset.sum_eq_single τ]
      · simp
      · intro τ' _ h
        simp [Ne.symm h]
      · intro h
        exact absurd (Finset.mem_univ τ) h
    rw [h_step_45233, aux_sym_3059]
    have h_step_14607 : 0 ≤ ∫ u in (0 : ℝ)..T, aux_sym_7892 η (auxDef_11451 φ ε T Δ τ r) s u :=
      intervalIntegral.integral_nonneg aux_sym_4786.le (fun u _ => h_step_26051 u)
    have h_step_14966 : 0 ≤ ∫ u in (0 : ℝ)..T, aux_sym_7892 η (auxDef_11451 φ ε T Δ τ r) s u * Real.exp (-u) :=
      intervalIntegral.integral_nonneg aux_sym_4786.le (fun u _ => mul_nonneg (h_step_26051 u) (Real.exp_pos _).le)
    have h_step_17229 : 0 ≤ η * aux_sym_5807 := by positivity
    have aux_sym_2136 : 0 < Real.exp (-((s : ℝ) * η)) := Real.exp_pos _
    have hdiag : (∫ u in (0 : ℝ)..T, aux_sym_7892 η (auxDef_11451 φ ε T Δ τ r) s u * Real.exp (-u)) *
        (∫ u in (0 : ℝ)..T, aux_sym_7892 η (auxDef_11451 φ ε T Δ τ r) s u) ≤
        n ^ 2 * Real.exp (-((s : ℝ) * η)) := by
      calc _ ≤ (Real.exp (-((s : ℝ) * η)) * (η * aux_sym_5807)) * (η * aux_sym_5807) :=
            mul_le_mul h_step_17530 hci h_step_14607 (by positivity)
        _ = Real.exp (-((s : ℝ) * η)) * (η * aux_sym_5807) ^ 2 := by ring
        _ ≤ Real.exp (-((s : ℝ) * η)) * n ^ 2 := by
            gcongr
        _ = _ := by ring
    have h_step_32069 : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
    have h_step_32428 : (∫ u in (0 : ℝ)..T, aux_sym_7892 η (auxDef_11451 φ ε T Δ τ r) s u * Real.exp (-u)) *
        (∫ u in (0 : ℝ)..T, aux_sym_7892 η (auxDef_11451 φ ε T Δ τ r) s u) / Fintype.card G ≤
        n ^ 2 * Real.exp (-((s : ℝ) * η)) :=
      (div_le_self (mul_nonneg h_step_14966 h_step_14607) h_step_32069).trans hdiag
    have h_step_1806 : C1 * Real.log n ≤ |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C1) h_step_46531).trans
        (mul_le_mul_of_nonneg_left aux_sym_5417 (abs_nonneg _))
    have hne2 : 0 ≤ n ^ 2 * Real.exp (-((s : ℝ) * η)) := by positivity
    have := mul_le_mul_of_nonneg_left (show C1 * Real.log n + δ * T ≤
      |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T by linarith) hne2
    have aux_sym_4200 : n ^ 2 * Real.exp (-((s : ℝ) * η)) * X = n ^ 2 * Real.exp (-((s : ℝ) * η)) *
        (|C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T) +
          n ^ 2 * Real.exp (-((s : ℝ) * η)) := by rw [h_step_47152]; ring
    linarith [this, h_step_32428, aux_sym_4200]
  have h_step_13127 : ((finsetDef_172 η β ((r : ℝ) * Δ) Δ).card : ℝ) * Real.exp ((r : ℝ) * Δ / 2) ≤
      ∑ s ∈ finsetDef_172 η β ((r : ℝ) * Δ) Δ, Real.exp ((s : ℝ) * η / 2) := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun s hs =>
      Real.exp_le_exp.2 (by linarith [hsS s hs])
  have hcard : ((finsetDef_172 η β ((r : ℝ) * Δ) Δ).card : ℝ) ≤ Δ / η * Real.exp (Δ / 2) := by
    have h1 := h_step_13127.trans h_step_47082
    rw [show ((r : ℝ) * Δ + Δ) / 2 = (r : ℝ) * Δ / 2 + Δ / 2 by ring, Real.exp_add] at h1
    have h2 : 0 < Real.exp ((r : ℝ) * Δ / 2) := Real.exp_pos _
    have h3 : ((finsetDef_172 η β ((r : ℝ) * Δ) Δ).card : ℝ) * Real.exp ((r : ℝ) * Δ / 2) ≤
        (Δ / η * Real.exp (Δ / 2)) * Real.exp ((r : ℝ) * Δ / 2) := by linarith
    exact le_of_mul_le_mul_right h3 h2
  have h_step_46401 : ∑ s ∈ finsetDef_172 η β ((r : ℝ) * Δ) Δ, Real.exp (-((s : ℝ) * η / 2)) ≤
      Δ / η * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2)) := by
    calc _ ≤ (finsetDef_172 η β ((r : ℝ) * Δ) Δ).card • Real.exp (-((r : ℝ) * Δ / 2)) :=
          Finset.sum_le_card_nsmul _ _ _ fun s hs => Real.exp_le_exp.2 (by linarith [hsS s hs])
      _ = ((finsetDef_172 η β ((r : ℝ) * Δ) Δ).card : ℝ) * Real.exp (-((r : ℝ) * Δ / 2)) :=
          nsmul_eq_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
  have aux_sym_2947 : b * n * Real.exp (-((r : ℝ) * Δ / 2)) ≤
      Real.exp (ε * T) * b ^ 2 / ε + Real.exp (-((r : ℝ) * Δ / 2)) := by
    have h1 : b * n * Real.exp (-((r : ℝ) * Δ / 2)) ≤
        b * (Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) / ε + 1) *
          Real.exp (-((r : ℝ) * Δ / 2)) := by gcongr
    have h2 : Real.exp ((r : ℝ) * Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    have h3 : b * (Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) / ε + 1) *
        Real.exp (-((r : ℝ) * Δ / 2)) = Real.exp (ε * T) * b ^ 2 / ε *
          (Real.exp ((r : ℝ) * Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2))) +
            b * Real.exp (-((r : ℝ) * Δ / 2)) := by ring
    rw [h3, h2, mul_one] at h1
    have h4 : b * Real.exp (-((r : ℝ) * Δ / 2)) ≤ Real.exp (-((r : ℝ) * Δ / 2)) := by
      have := Real.exp_pos (-((r : ℝ) * Δ / 2))
      nlinarith
    linarith
  have h_step_54712 : N * Δ / c1 * (Real.exp (ε * T) * b ^ 2 / ε + Real.exp (-((r : ℝ) * Δ / 2))) =
      N ^ 2 * (40 * Δ ^ 2 / c1 ^ 2) *
        (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) := by
    rw [Real.exp_neg (ε * T), h_step_50861]
    unfold expDef_69
    field_simp
  have h_step_21359 : cc * n ≤ 16 * b * η / c1 := by rw [le_div_iff₀ hc1]; linarith [h_step_50726]
  have h_step_17208 : 0 ≤ N * n * X * (Δ / η) * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2)) := by
    positivity
  have h_step_31723 : cc * N * (n ^ 2 * X) * (Δ / η * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2))) ≤
      N ^ 2 * (730 * Δ ^ 2 / c1 ^ 2 *
        (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * X) := by
    calc cc * N * (n ^ 2 * X) * (Δ / η * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2)))
        = (cc * n) * (N * n * X * (Δ / η) * Real.exp (Δ / 2) *
            Real.exp (-((r : ℝ) * Δ / 2))) := by ring
      _ ≤ (16 * b * η / c1) * (N * n * X * (Δ / η) * Real.exp (Δ / 2) *
            Real.exp (-((r : ℝ) * Δ / 2))) := mul_le_mul_of_nonneg_right h_step_21359 h_step_17208
      _ = 16 * Real.exp (Δ / 2) * X * (N * Δ / c1) * (b * n * Real.exp (-((r : ℝ) * Δ / 2))) := by
          field_simp
      _ ≤ 16 * Real.exp (Δ / 2) * X * (N * Δ / c1) *
            (Real.exp (ε * T) * b ^ 2 / ε + Real.exp (-((r : ℝ) * Δ / 2))) := by
          gcongr
      _ = 16 * Real.exp (Δ / 2) * X * (N * Δ / c1 *
            (Real.exp (ε * T) * b ^ 2 / ε + Real.exp (-((r : ℝ) * Δ / 2)))) := by ring
      _ = 16 * Real.exp (Δ / 2) * X * (N ^ 2 * (40 * Δ ^ 2 / c1 ^ 2) *
            (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2)))) := by rw [h_step_54712]
      _ = (640 * Real.exp (Δ / 2)) * (N ^ 2 * (Δ ^ 2 / c1 ^ 2) *
            (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * X) := by ring
      _ ≤ 730 * (N ^ 2 * (Δ ^ 2 / c1 ^ 2) *
            (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * X) := by
          gcongr
          linarith
      _ = _ := by ring
  calc ∑ s ∈ finsetDef_172 η β ((r : ℝ) * Δ) Δ, cc * N * Real.exp ((s : ℝ) * η / 2) *
        (n ^ 2 * Real.exp (-((s : ℝ) * η)) * (C1 * Real.log n + δ * T) +
          integralSumDef_3 T (auxDef_12545 η φ τ (expDef_58 ε T Δ r) s) *
            aux_sym_127 T (auxDef_12545 η φ τ (expDef_58 ε T Δ r) s) / Fintype.card G)
      ≤ ∑ s ∈ finsetDef_172 η β ((r : ℝ) * Δ) Δ, cc * N * Real.exp ((s : ℝ) * η / 2) *
          (n ^ 2 * Real.exp (-((s : ℝ) * η)) * X) :=
        Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (h_step_12338 s hs) (hw0 s)
    _ = cc * N * (n ^ 2 * X) * ∑ s ∈ finsetDef_172 η β ((r : ℝ) * Δ) Δ, Real.exp (-((s : ℝ) * η / 2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have h : Real.exp ((s : ℝ) * η / 2) * Real.exp (-((s : ℝ) * η)) =
            Real.exp (-((s : ℝ) * η / 2)) := by rw [← Real.exp_add]; ring_nf
        calc _ = cc * N * (n ^ 2 * X) * (Real.exp ((s : ℝ) * η / 2) * Real.exp (-((s : ℝ) * η))) := by
              ring
          _ = _ := by rw [h]
    _ ≤ cc * N * (n ^ 2 * X) * (Δ / η * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2))) :=
        mul_le_mul_of_nonneg_left h_step_46401 (by positivity)
    _ ≤ _ := h_step_31723

end aux_sym_10207.AuxNs1330
