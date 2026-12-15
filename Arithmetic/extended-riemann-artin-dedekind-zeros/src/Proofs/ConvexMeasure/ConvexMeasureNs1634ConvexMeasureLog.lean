module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs30
public import Proofs.ArtinGalois.ArtinGaloisNs994ExpEq72

@[expose] public section

noncomputable section

open MeasureTheory

namespace ArtinDedekindLSeries.ConvexMeasureNs1634

open ArtinGaloisNs994

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem convex_measure_prop_of_log_exp_lem_6 (E : SchemesCurvesNs564 L) {a₀ : ℝ} (ha : 0 < a₀) {g : (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    {c : SchemesCurvesNs564.ArtinGaloisNs950 L} {s : (L ≃ₐ[ℚ] L) → Finset ℝ}
    (hg0 : ∀ σ u, 0 ≤ g σ u) (hgn : ∀ σ u, g σ u ≤ n)
    (hsupp : ∀ σ u, g σ u ≠ 0 →
      E.g.β < a₀ * Real.exp (-u) ∧ a₀ * Real.exp (-u) ≤ E.expDef_24 (E.CoreArithmeticNs2718 - E.m₁))
    (hs : ∀ σ, (s σ).card ≤ J)
    (h_exists_hyp_250 : ∀ σ u u', (∀ v ∈ s σ, v < min u u' ∨ max u u' < v) → g σ u = g σ u')
    (h_step_hyp_58940 : ∀ σ j, j < E.CoreArithmeticNs2718 →
      (∀ v ∈ s σ, v < Real.log (a₀ / (E.expDef_24 j * Real.exp E.artinGaloisDef_610)) ∨ Real.log (a₀ / E.expDef_24 j) < v) →
      ∀ μ ∈ E.artinGaloisDef_566 j, g σ (Real.log (a₀ / μ)) = c σ j)
    {k : ℕ} (hk : 1 ≤ k) (τ : L ≃ₐ[ℚ] L) :
    ∫ μ in Set.Ioi 0, g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g (E.MatrixLinearNs718 ^ k * τ) (Real.log (a₀ / μ)) ≤
      ∑ j ∈ (Finset.range E.CoreArithmeticNs2718).filter (fun j => j + k * E.m₁ < E.CoreArithmeticNs2718),
          E.artinGaloisDef_610 * E.expDef_24 j * (c (E.MatrixLinearNs718 ^ k * τ) j : ℝ) * c τ (j + k * E.m₁) +
        4 * (n : ℝ) ^ 2 * (E.expDef_24 (E.CoreArithmeticNs2718 - E.m₁) / (E.P : ℝ) ^ k) *
          ((J + 1) * E.artinGaloisDef_610 + 1 / ((E.N₁ : ℝ) - 1)) := by
  classical
  set F : L ≃ₐ[ℚ] L := E.MatrixLinearNs718 ^ k * τ with hF
  have hβ : 0 < E.g.β := E.g.val_fld_5168
  have hη : 0 < E.g.η := E.g.val_fld_6058
  have hN2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.prop_fld_1156
  have hN1 : 0 < (E.N₁ : ℝ) - 1 := by linarith
  have h_step_hyp_29356 : (5 : ℝ) ≤ E.P := by exact_mod_cast E.core_arithmetic_le_lem_6742
  have h_mem_hyp_1110 : 0 < (E.P : ℝ) ^ k := pow_pos (by linarith) k
  have hlen : E.g.η ≤ E.artinGaloisDef_610 := by unfold SchemesCurvesNs564.artinGaloisDef_610; nlinarith
  have h_le_hyp_5742 : E.artinGaloisDef_610 ≤ E.N₁ * E.g.η := by unfold SchemesCurvesNs564.artinGaloisDef_610; nlinarith
  have h_eq_hyp_296 : E.artinGaloisDef_610 ≤ 1 := by have := E.prop_fld_1272; linarith
  have hlen0 : 0 < E.artinGaloisDef_610 := lt_of_lt_of_le hη hlen
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := exp_lt_lem_44 E
  set f : ℝ → ℝ := fun μ => g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g F (Real.log (a₀ / μ)) with h_step_hyp_24744
  have matrix_eq_lem_224 : ∀ μ, f μ ≤ (n : ℝ) ^ 2 := fun μ => by
    rw [sq]; exact mul_le_mul (hgn _ _) (hgn _ _) (hg0 _ _) core_arithmetic_le_lem_1142
  have hshift : ∀ μ, 0 < μ →
      Real.log (a₀ / μ) - k * Real.log E.P = Real.log (a₀ / ((E.P : ℝ) ^ k * μ)) := by
    intro μ hμ
    rw [Real.log_div ha.ne' hμ.ne', Real.log_div ha.ne' (mul_pos h_mem_hyp_1110 hμ).ne', Real.log_mul h_mem_hyp_1110.ne' hμ.ne',
      Real.log_pow]
    ring
  have hinv : ∀ x, 0 < x → a₀ * Real.exp (-Real.log (a₀ / x)) = x := by
    intro x hx
    rw [Real.exp_neg, Real.exp_log (div_pos ha hx)]
    field_simp
  have h_ne_zero_hyp_822 : ∀ μ, 0 < μ → f μ ≠ 0 → E.g.β < μ ∧ (E.P : ℝ) ^ k * μ ≤ E.expDef_24 (E.CoreArithmeticNs2718 - E.m₁) := by
    intro μ hμ coeff_ne_zero_of_val_lem
    have h1 : g τ (Real.log (a₀ / μ) - k * Real.log E.P) ≠ 0 := fun h => coeff_ne_zero_of_val_lem (by simp only [h_step_hyp_24744, h, zero_mul])
    have h2 : g F (Real.log (a₀ / μ)) ≠ 0 := fun h => coeff_ne_zero_of_val_lem (by simp only [h_step_hyp_24744, h, mul_zero])
    have s1 := (hsupp τ _ h1).2
    have s2 := (hsupp F _ h2).1
    rw [hshift μ hμ, hinv _ (by positivity)] at s1
    rw [hinv _ hμ] at s2
    exact ⟨s2, s1⟩
  have h_integral_le_hyp_6 : 0 ≤ 4 * (n : ℝ) ^ 2 * (E.expDef_24 (E.CoreArithmeticNs2718 - E.m₁) / (E.P : ℝ) ^ k) *
      ((J + 1) * E.artinGaloisDef_610 + 1 / ((E.N₁ : ℝ) - 1)) :=
    mul_nonneg (mul_nonneg (by positivity) (div_nonneg (polynomial_rings_le_of_mvpoly_poly_lem_152 _).le h_mem_hyp_1110.le))
      (add_nonneg (mul_nonneg (by positivity) hlen0.le) (one_div_nonneg.2 hN1.le))
  have h_sum_le_hyp_72 : 0 ≤ ∑ j ∈ (Finset.range E.CoreArithmeticNs2718).filter (fun j => j + k * E.m₁ < E.CoreArithmeticNs2718),
      E.artinGaloisDef_610 * E.expDef_24 j * (c F j : ℝ) * c τ (j + k * E.m₁) :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg hlen0.le (polynomial_rings_le_of_mvpoly_poly_lem_152 j).le) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have artin_galois_eq_lem_8704 : (k + 1) * E.m₁ = k * E.m₁ + E.m₁ := by ring
  have h_eq_hyp_6050 := E.prop_fld_2270
  by_cases hM : (k + 1) * E.m₁ ≤ E.CoreArithmeticNs2718
  swap
  · have hz : ∀ μ ∈ Set.Ioi (0 : ℝ), f μ = 0 := by
      intro μ hμ
      by_contra coeff_ne_zero_of_val_lem
      obtain ⟨h1, h2⟩ := h_ne_zero_hyp_822 μ hμ coeff_ne_zero_of_val_lem
      have hlt : E.CoreArithmeticNs2718 - E.m₁ < 0 + k * E.m₁ := by
        rw [artin_galois_eq_lem_8704] at hM; rw [zero_add]
        generalize k * E.m₁ = t at hM ⊢
        omega
      have h3 := exp_lt_lem_2 E hlt
      rw [artin_galois_eq_lem_4544, exp_eq_lem_22] at h3
      have := mul_lt_mul_of_pos_left h1 h_mem_hyp_1110
      linarith
    rw [setIntegral_eq_zero_of_forall_eq_zero hz]
    linarith

  set M := E.CoreArithmeticNs2718 - (k + 1) * E.m₁ with h_step_hyp_22732
  have hMk : M + k * E.m₁ = E.CoreArithmeticNs2718 - E.m₁ := by
    have h := hM
    rw [artin_galois_eq_lem_8704] at h
    rw [h_step_hyp_22732, artin_galois_eq_lem_8704]
    generalize k * E.m₁ = t at h ⊢
    omega
  have h_step_hyp_19976 : M ≤ E.CoreArithmeticNs2718 := Nat.sub_le _ _
  set X := E.expDef_24 M with hX
  have h_step_hyp_61424 : 0 < X := polynomial_rings_le_of_mvpoly_poly_lem_152 M
  have h_le_hyp_14620 : (E.P : ℝ) ^ k * X = E.expDef_24 (E.CoreArithmeticNs2718 - E.m₁) := by rw [← hMk, artin_galois_eq_lem_4544]
  have h_step_hyp_33446 : E.expDef_24 (E.CoreArithmeticNs2718 - E.m₁) / (E.P : ℝ) ^ k = X := by rw [← h_le_hyp_14620]; field_simp
  rw [h_step_hyp_33446]
  set h_mem_hyp_3160 : (L ≃ₐ[ℚ] L) → ℕ → Prop := fun σ i => ∀ v ∈ s σ,
    v < Real.log (a₀ / (E.expDef_24 i * Real.exp E.artinGaloisDef_610)) ∨ Real.log (a₀ / E.expDef_24 i) < v with h_step_hyp_59516
  set G := (Finset.range M).filter (fun j => h_mem_hyp_3160 F j ∧ h_mem_hyp_3160 τ (j + k * E.m₁)) with hG
  set AbelianHeightsNs314 := (Finset.range M).filter (fun j => ¬(h_mem_hyp_3160 F j ∧ h_mem_hyp_3160 τ (j + k * E.m₁))) with h_step_hyp_16512
  have h_step_hyp_45132 : ∀ j, j < M → j < E.CoreArithmeticNs2718 ∧ j + k * E.m₁ < E.CoreArithmeticNs2718 := by
    intro j hj
    have := Nat.sub_le E.CoreArithmeticNs2718 E.m₁
    have h2 := hMk
    generalize k * E.m₁ = t at h2 ⊢
    constructor <;> omega
  have h_exp_hyp_176 : 1 < Real.exp E.artinGaloisDef_610 := by linarith [Real.add_one_le_exp E.artinGaloisDef_610]
  have h_card_le_hyp_354 : (AbelianHeightsNs314.card : ℝ) ≤ 2 * J := by
    have hc : AbelianHeightsNs314.card ≤ J + J :=
      (inj_card_zmod_ne_zero_lem E ha (s F) (s τ) (k * E.m₁) M).trans (add_le_add (hs F) (hs τ))
    have : (AbelianHeightsNs314.card : ℝ) ≤ ((J + J : ℕ) : ℝ) := by exact_mod_cast hc
    push_cast at this; linarith
  have polyCoeffSumDef_2 : ∀ j ∈ G, (c F j : ℝ) ≤ n ∧ (c τ (j + k * E.m₁) : ℝ) ≤ n := by
    intro j hj
    obtain ⟨h_step_hyp_31540, constantH, h_mem_hyp_3232⟩ := Finset.mem_filter.1 hj
    obtain ⟨hj1, hj2⟩ := h_step_hyp_45132 j (Finset.mem_range.1 h_step_hyp_31540)
    have hmem : ∀ i, E.expDef_24 i * Real.exp E.artinGaloisDef_610 ∈ E.artinGaloisDef_566 i := fun i => by
      rw [exp_eq_lem_72]
      exact ⟨by have := mul_lt_mul_of_pos_left h_exp_hyp_176 (polynomial_rings_le_of_mvpoly_poly_lem_152 i); linarith, le_rfl⟩
    exact ⟨by rw [← h_step_hyp_58940 F j hj1 constantH _ (hmem j)]; exact hgn _ _,
      by rw [← h_step_hyp_58940 τ _ hj2 h_mem_hyp_3232 _ (hmem _)]; exact hgn _ _⟩

  have hind : ∀ a b C : ℝ, Integrable ((Set.Ioc a b).indicator (fun _ : ℝ => C)) := fun a b C =>
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  have h_step_hyp_16206 : ∀ a b C : ℝ, a ≤ b → ∫ x, (Set.Ioc a b).indicator (fun _ : ℝ => C) x = (b - a) * C :=
    fun a b C hab => by
      rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le hab, smul_eq_mul]
  have hpe : ∀ j, E.expDef_24 j ≤ E.expDef_24 j * Real.exp E.artinGaloisDef_610 := fun j => by
    have := mul_le_mul_of_nonneg_left h_exp_hyp_176.le (polynomial_rings_le_of_mvpoly_poly_lem_152 j).le
    linarith
  have IsSumExistsPred28 : ∀ j, E.expDef_24 j * Real.exp E.artinGaloisDef_610 ≤ E.expDef_24 (j + 1) := fun j => by
    rw [exp_eq_lem_134]
    have h3 : 1 ≤ Real.exp E.g.η := by linarith [Real.add_one_le_exp E.g.η]
    have := mul_le_mul_of_nonneg_left h3 (mul_pos (polynomial_rings_le_of_mvpoly_poly_lem_152 j) (Real.exp_pos E.artinGaloisDef_610)).le
    linarith
  set S1 : ℝ → ℝ := fun μ => ∑ j ∈ G, (Set.Ioc (E.expDef_24 j) (E.expDef_24 j * Real.exp E.artinGaloisDef_610)).indicator
    (fun _ => (c F j : ℝ) * c τ (j + k * E.m₁)) μ with hS1
  set CoreArithmeticNs2740 : ℝ → ℝ := fun μ => ∑ j ∈ AbelianHeightsNs314, (Set.Ioc (E.expDef_24 j) (E.expDef_24 j * Real.exp E.artinGaloisDef_610)).indicator
    (fun _ => (n : ℝ) ^ 2) μ with hS2
  set MatrixLinearNs2454 : ℝ → ℝ := fun μ => ∑ j ∈ Finset.range M,
    (Set.Ioc (E.expDef_24 j * Real.exp E.artinGaloisDef_610) (E.expDef_24 (j + 1))).indicator (fun _ => (n : ℝ) ^ 2) μ with val_fld_3972
  have h_le_hyp_10120 : ∀ μ, 0 ≤ S1 μ := fun μ => Finset.sum_nonneg fun j _ =>
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have h_le_hyp_4048 : ∀ μ, 0 ≤ CoreArithmeticNs2740 μ := fun μ => Finset.sum_nonneg fun j _ =>
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have h_le_hyp_14602 : ∀ μ, 0 ≤ MatrixLinearNs2454 μ := fun μ => Finset.sum_nonneg fun j _ =>
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have h_integrable_hyp_6 : Integrable S1 := integrable_finset_sum _ fun j _ => hind _ _ _
  have h_integrable_hyp_176 : Integrable CoreArithmeticNs2740 := integrable_finset_sum _ fun j _ => hind _ _ _
  have h_integrable_hyp_152 : Integrable MatrixLinearNs2454 := integrable_finset_sum _ fun j _ => hind _ _ _
  have matrix_linear_exists_lem_288 : ∀ μ, 0 < μ → f μ ≤ S1 μ + CoreArithmeticNs2740 μ + MatrixLinearNs2454 μ := by
    intro μ hμ
    by_cases coeff_ne_zero_of_val_lem : f μ = 0
    · rw [coeff_ne_zero_of_val_lem]; linarith [h_le_hyp_10120 μ, h_le_hyp_4048 μ, h_le_hyp_14602 μ]
    obtain ⟨h_lt_hyp_1102, h_step_hyp_32498⟩ := h_ne_zero_hyp_822 μ hμ coeff_ne_zero_of_val_lem
    have h_ne_zero_hyp_1816 : μ ≤ X := by
      rw [← h_le_hyp_14620] at h_step_hyp_32498
      exact le_of_mul_le_mul_left h_step_hyp_32498 h_mem_hyp_1110
    have prop_fld_1538 : M ≠ 0 := by
      intro h0
      have : X = E.g.β := by rw [hX, h0, exp_eq_lem_22]
      linarith
    have hex : ∃ i, μ ≤ E.expDef_24 (i + 1) :=
      ⟨M - 1, by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero prop_fld_1538)]; exact h_ne_zero_hyp_1816⟩
    have hj1 : μ ≤ E.expDef_24 (Nat.find hex + 1) := Nat.find_spec hex
    have hj0 : E.expDef_24 (Nat.find hex) < μ := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
      · rw [h0, exp_eq_lem_22]; exact h_lt_hyp_1102
      · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
        rw [Nat.sub_add_cancel hpos] at this
        exact lt_of_not_ge this
    have h_step_hyp_31540 : Nat.find hex < M := by
      have := Nat.find_min' hex (show μ ≤ E.expDef_24 (M - 1 + 1) by
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero prop_fld_1538)]; exact h_ne_zero_hyp_1816)
      omega
    set j := Nat.find hex with h_step_hyp_56164
    have h_mem_hyp_1290 : j ∈ Finset.range M := Finset.mem_range.2 h_step_hyp_31540
    by_cases core_arithmetic_prop_lem_2620 : μ ≤ E.expDef_24 j * Real.exp E.artinGaloisDef_610
    · have hI : μ ∈ Set.Ioc (E.expDef_24 j) (E.expDef_24 j * Real.exp E.artinGaloisDef_610) := ⟨hj0, core_arithmetic_prop_lem_2620⟩
      by_cases hgd : h_mem_hyp_3160 F j ∧ h_mem_hyp_3160 τ (j + k * E.m₁)
      · have h_le_hyp_6898 : j ∈ G := Finset.mem_filter.2 ⟨h_mem_hyp_1290, hgd⟩
        obtain ⟨h_step_hyp_21210, h_step_hyp_27212⟩ := h_step_hyp_45132 j h_step_hyp_31540
        have e1 : g F (Real.log (a₀ / μ)) = c F j :=
          h_step_hyp_58940 F j h_step_hyp_21210 hgd.1 μ (by rw [exp_eq_lem_72]; exact hI)
        have hI' : (E.P : ℝ) ^ k * μ ∈ E.artinGaloisDef_566 (j + k * E.m₁) := by
          rw [exp_eq_lem_72, artin_galois_eq_lem_4544]
          exact ⟨mul_lt_mul_of_pos_left hj0 h_mem_hyp_1110, by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 h_mem_hyp_1110.le⟩
        have e2 : g τ (Real.log (a₀ / μ) - k * Real.log E.P) = c τ (j + k * E.m₁) := by
          rw [hshift μ hμ]; exact h_step_hyp_58940 τ _ h_step_hyp_27212 hgd.2 _ hI'
        have hfμ : f μ = (c F j : ℝ) * c τ (j + k * E.m₁) := by
          simp only [h_step_hyp_24744, e1, e2]; ring
        have hle : f μ ≤ S1 μ := by
          rw [hfμ, hS1]
          calc (c F j : ℝ) * c τ (j + k * E.m₁)
              = (Set.Ioc (E.expDef_24 j) (E.expDef_24 j * Real.exp E.artinGaloisDef_610)).indicator
                  (fun _ => (c F j : ℝ) * c τ (j + k * E.m₁)) μ := by rw [Set.indicator_of_mem hI]
            _ ≤ _ := Finset.single_le_sum (f := fun i => (Set.Ioc (E.expDef_24 i)
                  (E.expDef_24 i * Real.exp E.artinGaloisDef_610)).indicator (fun _ => (c F i : ℝ) * c τ (i + k * E.m₁)) μ)
                (fun i _ => Set.indicator_nonneg (fun _ _ => by positivity) _) h_le_hyp_6898
        linarith [h_le_hyp_4048 μ, h_le_hyp_14602 μ]
      · have h_val_hyp_168 : j ∈ AbelianHeightsNs314 := Finset.mem_filter.2 ⟨h_mem_hyp_1290, hgd⟩
        have hle : (n : ℝ) ^ 2 ≤ CoreArithmeticNs2740 μ := by
          rw [hS2]
          calc (n : ℝ) ^ 2 = (Set.Ioc (E.expDef_24 j) (E.expDef_24 j * Real.exp E.artinGaloisDef_610)).indicator
                  (fun _ => (n : ℝ) ^ 2) μ := by rw [Set.indicator_of_mem hI]
            _ ≤ _ := Finset.single_le_sum (f := fun i => (Set.Ioc (E.expDef_24 i)
                  (E.expDef_24 i * Real.exp E.artinGaloisDef_610)).indicator (fun _ => (n : ℝ) ^ 2) μ)
                (fun i _ => Set.indicator_nonneg (fun _ _ => by positivity) _) h_val_hyp_168
        linarith [matrix_eq_lem_224 μ, h_le_hyp_10120 μ, h_le_hyp_14602 μ]
    · have h_eq_hyp_2620 : μ ∈ Set.Ioc (E.expDef_24 j * Real.exp E.artinGaloisDef_610) (E.expDef_24 (j + 1)) := ⟨lt_of_not_ge core_arithmetic_prop_lem_2620, hj1⟩
      have hle : (n : ℝ) ^ 2 ≤ MatrixLinearNs2454 μ := by
        rw [val_fld_3972]
        calc (n : ℝ) ^ 2 = (Set.Ioc (E.expDef_24 j * Real.exp E.artinGaloisDef_610) (E.expDef_24 (j + 1))).indicator
                (fun _ => (n : ℝ) ^ 2) μ := by rw [Set.indicator_of_mem h_eq_hyp_2620]
          _ ≤ _ := Finset.single_le_sum (f := fun i => (Set.Ioc (E.expDef_24 i * Real.exp E.artinGaloisDef_610)
                (E.expDef_24 (i + 1))).indicator (fun _ => (n : ℝ) ^ 2) μ)
              (fun i _ => Set.indicator_nonneg (fun _ _ => by positivity) _) h_mem_hyp_1290
      linarith [matrix_eq_lem_224 μ, h_le_hyp_10120 μ, h_le_hyp_4048 μ]

  have core_arithmetic_eq_zero_lem_46 : ∀ μ, 0 ≤ f μ := fun μ => mul_nonneg (hg0 _ _) (hg0 _ _)
  have h_card_hyp_122 : Integrable (fun μ => S1 μ + CoreArithmeticNs2740 μ + MatrixLinearNs2454 μ) := (h_integrable_hyp_6.add h_integrable_hyp_176).add h_integrable_hyp_152
  have core_arithmetic_prop_lem_2390 : ∫ μ in Set.Ioi 0, f μ ≤ ∫ μ in Set.Ioi 0, (S1 μ + CoreArithmeticNs2740 μ + MatrixLinearNs2454 μ) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => core_arithmetic_eq_zero_lem_46 μ) h_card_hyp_122.integrableOn
      (ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ => matrix_linear_exists_lem_288 μ hμ)
  have core_arithmetic_prop_lem_2588 : ∫ μ in Set.Ioi 0, (S1 μ + CoreArithmeticNs2740 μ + MatrixLinearNs2454 μ) ≤ ∫ μ, (S1 μ + CoreArithmeticNs2740 μ + MatrixLinearNs2454 μ) :=
    setIntegral_le_integral h_card_hyp_122
      (Filter.Eventually.of_forall fun μ => by
        show (0 : ℝ) ≤ S1 μ + CoreArithmeticNs2740 μ + MatrixLinearNs2454 μ
        linarith [h_le_hyp_10120 μ, h_le_hyp_4048 μ, h_le_hyp_14602 μ])
  have hsplit : ∫ μ, (S1 μ + CoreArithmeticNs2740 μ + MatrixLinearNs2454 μ) = (∫ μ, S1 μ) + (∫ μ, CoreArithmeticNs2740 μ) + ∫ μ, MatrixLinearNs2454 μ := by
    have e1 := integral_add (h_integrable_hyp_6.add h_integrable_hyp_176) h_integrable_hyp_152
    have e2 := integral_add h_integrable_hyp_6 h_integrable_hyp_176
    simp only [Pi.add_apply] at e1 e2
    rw [e1, e2]
  have hI1 : ∫ μ, S1 μ = ∑ j ∈ G, (E.expDef_24 j * Real.exp E.artinGaloisDef_610 - E.expDef_24 j) *
      ((c F j : ℝ) * c τ (j + k * E.m₁)) := by
    simp only [hS1]
    rw [integral_finset_sum _ fun j _ => hind _ _ _]
    exact Finset.sum_congr rfl fun j _ => h_step_hyp_16206 _ _ _ (hpe j)
  have hI2 : ∫ μ, CoreArithmeticNs2740 μ = ∑ j ∈ AbelianHeightsNs314, (E.expDef_24 j * Real.exp E.artinGaloisDef_610 - E.expDef_24 j) * (n : ℝ) ^ 2 := by
    simp only [hS2]
    rw [integral_finset_sum _ fun j _ => hind _ _ _]
    exact Finset.sum_congr rfl fun j _ => h_step_hyp_16206 _ _ _ (hpe j)
  have has_deriv_eq_lem_70 : ∫ μ, MatrixLinearNs2454 μ = ∑ j ∈ Finset.range M,
      (E.expDef_24 (j + 1) - E.expDef_24 j * Real.exp E.artinGaloisDef_610) * (n : ℝ) ^ 2 := by
    simp only [val_fld_3972]
    rw [integral_finset_sum _ fun j _ => hind _ _ _]
    exact Finset.sum_congr rfl fun j _ => h_step_hyp_16206 _ _ _ (IsSumExistsPred28 j)
  set CoreArithmeticNs3798 := ∑ j ∈ Finset.range M, E.expDef_24 j with h_step_hyp_57186
  have h_sum_le_hyp_90 : 0 ≤ CoreArithmeticNs3798 := Finset.sum_nonneg fun j _ => (polynomial_rings_le_of_mvpoly_poly_lem_152 j).le
  have h_eq_hyp_6910 : (Real.exp E.artinGaloisDef_610 * Real.exp E.g.η - 1) * CoreArithmeticNs3798 = X - E.g.β := exp_sum_mem_lem_8 E M
  have hr : E.N₁ * E.g.η ≤ Real.exp E.artinGaloisDef_610 * Real.exp E.g.η - 1 := by
    rw [← Real.exp_add]
    have e : E.artinGaloisDef_610 + E.g.η = E.N₁ * E.g.η := by unfold SchemesCurvesNs564.artinGaloisDef_610; ring
    have := Real.add_one_le_exp (E.artinGaloisDef_610 + E.g.η)
    linarith
  have h_le_hyp_12420 : (E.N₁ : ℝ) * E.g.η * CoreArithmeticNs3798 ≤ X := by
    have := mul_le_mul_of_nonneg_right hr h_sum_le_hyp_90
    linarith
  have h_mem_hyp_4296 : E.g.η * CoreArithmeticNs3798 ≤ X / ((E.N₁ : ℝ) - 1) := by
    rw [le_div_iff₀ hN1]
    have h0 := mul_nonneg hη.le h_sum_le_hyp_90
    have e : E.g.η * CoreArithmeticNs3798 * ((E.N₁ : ℝ) - 1) = (E.N₁ : ℝ) * E.g.η * CoreArithmeticNs3798 - E.g.η * CoreArithmeticNs3798 := by ring
    rw [e]
    linarith
  have h_integral_mem_hyp : Real.exp E.artinGaloisDef_610 - 1 ≤ E.artinGaloisDef_610 + E.artinGaloisDef_610 ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := E.artinGaloisDef_610) (by rw [abs_of_pos hlen0]; exact h_eq_hyp_296)
    linarith [le_abs_self (Real.exp E.artinGaloisDef_610 - 1 - E.artinGaloisDef_610)]

  have val_fld_5822 : ∑ j ∈ G, (E.expDef_24 j * Real.exp E.artinGaloisDef_610 - E.expDef_24 j) * ((c F j : ℝ) * c τ (j + k * E.m₁)) ≤
      ∑ j ∈ (Finset.range E.CoreArithmeticNs2718).filter (fun j => j + k * E.m₁ < E.CoreArithmeticNs2718),
        E.artinGaloisDef_610 * E.expDef_24 j * (c F j : ℝ) * c τ (j + k * E.m₁) + (n : ℝ) ^ 2 * X * E.artinGaloisDef_610 := by
    have hper : ∀ j ∈ G, (E.expDef_24 j * Real.exp E.artinGaloisDef_610 - E.expDef_24 j) * ((c F j : ℝ) * c τ (j + k * E.m₁)) ≤
        E.artinGaloisDef_610 * E.expDef_24 j * (c F j : ℝ) * c τ (j + k * E.m₁) + E.artinGaloisDef_610 ^ 2 * (n : ℝ) ^ 2 * E.expDef_24 j := by
      intro j hj
      obtain ⟨h1, h2⟩ := polyCoeffSumDef_2 j hj
      have ha' := (polynomial_rings_le_of_mvpoly_poly_lem_152 j).le
      have hcc : (c F j : ℝ) * c τ (j + k * E.m₁) ≤ (n : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul h1 h2 (Nat.cast_nonneg _) core_arithmetic_le_lem_1142
      have h_step_hyp_42596 : 0 ≤ (c F j : ℝ) * c τ (j + k * E.m₁) := by positivity
      have witt_subspace_eq_lem_336 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_integral_mem_hyp ha') h_step_hyp_42596
      have core_arithmetic_exists_lem_182 := mul_le_mul_of_nonneg_left hcc (mul_nonneg (sq_nonneg E.artinGaloisDef_610) ha')
      linarith
    have hsub : G ⊆ (Finset.range E.CoreArithmeticNs2718).filter (fun j => j + k * E.m₁ < E.CoreArithmeticNs2718) := by
      intro j hj
      obtain ⟨h_step_hyp_31540, -⟩ := Finset.mem_filter.1 hj
      obtain ⟨h1, h2⟩ := h_step_hyp_45132 j (Finset.mem_range.1 h_step_hyp_31540)
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 h1, h2⟩
    have hs1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ =>
      mul_nonneg (mul_nonneg (mul_nonneg hlen0.le (polynomial_rings_le_of_mvpoly_poly_lem_152 j).le) (Nat.cast_nonneg (c F j)))
        (Nat.cast_nonneg (c τ (j + k * E.m₁))))
    have det_eq_lem_132 : ∑ j ∈ G, E.expDef_24 j ≤ CoreArithmeticNs3798 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => (polynomial_rings_le_of_mvpoly_poly_lem_152 j).le)
    have h_le_hyp_13608 : E.artinGaloisDef_610 ^ 2 * CoreArithmeticNs3798 ≤ E.artinGaloisDef_610 * X := by
      have a0 := mul_le_mul_of_nonneg_right h_le_hyp_5742 h_sum_le_hyp_90
      have a1 := mul_le_mul_of_nonneg_left a0 hlen0.le
      have a2 := mul_le_mul_of_nonneg_left h_le_hyp_12420 hlen0.le
      linarith
    have mvpoly_poly_eq_lem_1986 := mul_le_mul_of_nonneg_left det_eq_lem_132 (mul_nonneg (sq_nonneg E.artinGaloisDef_610) (sq_nonneg (n : ℝ)))
    have polynomial_rings_eq_lem_4406 := mul_le_mul_of_nonneg_left h_le_hyp_13608 (sq_nonneg (n : ℝ))
    calc _ ≤ ∑ j ∈ G, (E.artinGaloisDef_610 * E.expDef_24 j * (c F j : ℝ) * c τ (j + k * E.m₁) +
            E.artinGaloisDef_610 ^ 2 * (n : ℝ) ^ 2 * E.expDef_24 j) := Finset.sum_le_sum hper
      _ = ∑ j ∈ G, E.artinGaloisDef_610 * E.expDef_24 j * (c F j : ℝ) * c τ (j + k * E.m₁) +
            E.artinGaloisDef_610 ^ 2 * (n : ℝ) ^ 2 * ∑ j ∈ G, E.expDef_24 j := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by linarith
  have val_fld_6406 : ∑ j ∈ AbelianHeightsNs314, (E.expDef_24 j * Real.exp E.artinGaloisDef_610 - E.expDef_24 j) * (n : ℝ) ^ 2 ≤
      2 * J * (2 * E.artinGaloisDef_610 * X * (n : ℝ) ^ 2) := by
    have polynomial_rings_eq_lem_1442 : 0 ≤ 2 * E.artinGaloisDef_610 * X * (n : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlen0.le) h_step_hyp_61424.le) (sq_nonneg _)
    have hper : ∀ j ∈ AbelianHeightsNs314, (E.expDef_24 j * Real.exp E.artinGaloisDef_610 - E.expDef_24 j) * (n : ℝ) ^ 2 ≤
        2 * E.artinGaloisDef_610 * X * (n : ℝ) ^ 2 := by
      intro j hj
      have h_step_hyp_31540 := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
      have h_step_hyp_38690 : E.expDef_24 j ≤ X := abs_le_lem_2056 E h_step_hyp_31540.le
      have witt_subspace_eq_lem_336 := mul_le_mul_of_nonneg_left h_integral_mem_hyp (polynomial_rings_le_of_mvpoly_poly_lem_152 j).le
      have hsq : E.artinGaloisDef_610 ^ 2 ≤ E.artinGaloisDef_610 := by
        have := mul_le_mul_of_nonneg_left h_eq_hyp_296 hlen0.le
        linarith
      have core_arithmetic_exists_lem_182 : E.expDef_24 j * (E.artinGaloisDef_610 + E.artinGaloisDef_610 ^ 2) ≤ X * (2 * E.artinGaloisDef_610) :=
        mul_le_mul h_step_hyp_38690 (by linarith) (add_nonneg hlen0.le (sq_nonneg _)) h_step_hyp_61424.le
      have matrix_linear_ne_zero_lem_334 : E.expDef_24 j * Real.exp E.artinGaloisDef_610 - E.expDef_24 j ≤ 2 * E.artinGaloisDef_610 * X := by linarith
      exact mul_le_mul_of_nonneg_right matrix_linear_ne_zero_lem_334 (sq_nonneg _)
    calc _ ≤ ∑ _j ∈ AbelianHeightsNs314, 2 * E.artinGaloisDef_610 * X * (n : ℝ) ^ 2 := Finset.sum_le_sum hper
      _ = AbelianHeightsNs314.card * (2 * E.artinGaloisDef_610 * X * (n : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right h_card_le_hyp_354 polynomial_rings_eq_lem_1442
  have val_fld_5644 : ∑ j ∈ Finset.range M, (E.expDef_24 (j + 1) - E.expDef_24 j * Real.exp E.artinGaloisDef_610) * (n : ℝ) ^ 2 ≤
      (n : ℝ) ^ 2 * (X / ((E.N₁ : ℝ) - 1) + E.artinGaloisDef_610 * X) := by
    have hper : ∀ j ∈ Finset.range M, (E.expDef_24 (j + 1) - E.expDef_24 j * Real.exp E.artinGaloisDef_610) * (n : ℝ) ^ 2 ≤
        E.g.η * (Real.exp E.artinGaloisDef_610 * Real.exp E.g.η) * (n : ℝ) ^ 2 * E.expDef_24 j := by
      intro j _
      have h4 : 0 < E.expDef_24 j * Real.exp E.artinGaloisDef_610 := mul_pos (polynomial_rings_le_of_mvpoly_poly_lem_152 j) (Real.exp_pos _)
      have q := mul_le_mul_of_nonneg_left (exp_le_lem_534 E.g.η) h4.le
      have q' : E.expDef_24 (j + 1) - E.expDef_24 j * Real.exp E.artinGaloisDef_610 ≤
          E.g.η * (Real.exp E.artinGaloisDef_610 * Real.exp E.g.η) * E.expDef_24 j := by
        rw [exp_eq_lem_134]; linarith
      have := mul_le_mul_of_nonneg_right q' (sq_nonneg (n : ℝ))
      linarith
    have hsum : ∑ j ∈ Finset.range M, E.g.η * (Real.exp E.artinGaloisDef_610 * Real.exp E.g.η) * (n : ℝ) ^ 2 * E.expDef_24 j =
        E.g.η * (Real.exp E.artinGaloisDef_610 * Real.exp E.g.η) * (n : ℝ) ^ 2 * CoreArithmeticNs3798 := by
      rw [h_step_hyp_57186, Finset.mul_sum]
    have hrS : (Real.exp E.artinGaloisDef_610 * Real.exp E.g.η) * CoreArithmeticNs3798 ≤ CoreArithmeticNs3798 + X := by linarith
    have h_step_hyp_46606 : E.g.η * X ≤ E.artinGaloisDef_610 * X := mul_le_mul_of_nonneg_right hlen h_step_hyp_61424.le
    have c1 := mul_le_mul_of_nonneg_left hrS (mul_nonneg hη.le (sq_nonneg (n : ℝ)))
    have c2 := mul_le_mul_of_nonneg_left (add_le_add h_mem_hyp_4296 h_step_hyp_46606) (sq_nonneg (n : ℝ))
    calc _ ≤ _ := Finset.sum_le_sum hper
      _ = _ := hsum
      _ ≤ _ := by linarith
  have polynomial_rings_eq_lem_774 : 0 ≤ (n : ℝ) ^ 2 * X * E.artinGaloisDef_610 := mul_nonneg (mul_nonneg (sq_nonneg _) h_step_hyp_61424.le) hlen0.le
  have norm_le_lem_540 : 0 ≤ (n : ℝ) ^ 2 * (X / ((E.N₁ : ℝ) - 1)) :=
    mul_nonneg (sq_nonneg _) (div_nonneg h_step_hyp_61424.le hN1.le)
  have hq3 : X / ((E.N₁ : ℝ) - 1) = X * (1 / ((E.N₁ : ℝ) - 1)) := by ring
  calc ∫ μ in Set.Ioi 0, f μ ≤ ∫ μ, (S1 μ + CoreArithmeticNs2740 μ + MatrixLinearNs2454 μ) := core_arithmetic_prop_lem_2390.trans core_arithmetic_prop_lem_2588
    _ = _ := by rw [hsplit, hI1, hI2, has_deriv_eq_lem_70]
    _ ≤ _ := by rw [hq3] at val_fld_5644 norm_le_lem_540; linarith

end ArtinDedekindLSeries.ConvexMeasureNs1634
