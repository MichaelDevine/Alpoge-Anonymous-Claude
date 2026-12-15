module

public import Proofs.ConvexMeasure.ConvexMeasureNs374ConvexMeasureLogPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs374ExpEq100
public import Proofs.ConvexMeasure.ConvexMeasureNs374ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs374ConvexMeasureSum
public import Proofs.CoreArithmetic.ConvexMeasureNs374LogExpAbs
public import Proofs.ConvexMeasure.ConvexMeasureNs374ConvexMeasureLe

@[expose] public section

namespace ArtinDedekindLSeries.ConvexMeasureNs374

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem convex_measure_prop_of_log_norm_lem_4 {sh : G → ℕ → ℝ} {K0 : ℕ} {φ : G → ℕ → ℕ → ℕ → ℝ} {η β ε T Δ c1 γ : ℝ} {ψ : G → ℂ} {m R : ℕ}
    (hm : 4 ≤ m) (hΔ : Δ = 1 / (m : ℝ)) (hη : 0 < η) (h_le_hyp_5230 : η ≤ β) (h_step_hyp_7330 : β ≤ 1 / (4 * m))
    (hRT : (R : ℝ) * Δ ≤ T) {C1 δ : ℝ}
    (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) (hε : 0 < ε) (h_step_hyp_14102 : ε < 1 / 8) (hc1 : 0 < c1) (hδ : 0 < δ)
    (hu0 : 1 ≤ 2 * ε * T) (h_log_hyp_348 : 4 * Real.log (1 / ε + 1) ≤ T)
    (h_step_hyp_20040 : ∀ (τ : G) (b n k : ℕ), 0 ≤ φ τ b n k ∧ φ τ b n k ≤ n)
    (h_step_hyp_53272 : ∀ (τ : G) (b n k : ℕ), β < ((k : ℝ) + 1) * η → φ τ b n k = 0)
    (h_measurable_hyp_72 : ∀ (τ : G) (b n : ℕ), Real.exp (ε * T) ≤ n → (n : ℝ) ≤ Real.exp (9 / 10 * T) →
      c1 * n ≤ η * ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), φ τ b n k)
    (hQ : ∀ (ι : Type) [Fintype ι] (convexMeasureDef_462 : ι → G) (num start : ι → ℕ),
      (∀ i, Real.exp (ε * T) ≤ num i ∧ (num i : ℝ) ≤ Real.exp (9 / 10 * T)) →
      (∀ i, (start i : ℝ) * η + β ≤ T) →
      (∀ i j, i ≠ j → convexMeasureDef_462 i = convexMeasureDef_462 j →
        (start i : ℝ) * η + β < start j * η ∨ (start j : ℝ) * η + β < start i * η) →
      IsLogPrimeSumLtPred2 sh K0 T (supp_subset_lem_56 η φ convexMeasureDef_462 num start) ≤
        sumIntegralDef_10 T (supp_subset_lem_56 η φ convexMeasureDef_462 num start) * mass_2 T (supp_subset_lem_56 η φ convexMeasureDef_462 num start) /
            Fintype.card G +
          ∑ i, (num i : ℝ) ^ 2 * Real.exp (-((start i : ℝ) * η)) * (C1 * Real.log (num i) + δ * T) +
          Real.exp (ε * T) * (1 + sumIntegralDef_10 T (supp_subset_lem_56 η φ convexMeasureDef_462 num start)))
    (h_le_hyp_11452 : ∀ τ u, 0 ≤ coreArithmeticDef_326 φ η β ε T Δ γ ψ R τ u ∧ coreArithmeticDef_326 φ η β ε T Δ γ ψ R τ u ≤ 16) :
    IsLogPrimeSumLtPred2 sh K0 T (expDef_22 (coreArithmeticDef_326 φ η β ε T Δ γ ψ R)) ≤
      sumIntegralDef_10 T (expDef_22 (coreArithmeticDef_326 φ η β ε T Δ γ ψ R)) * mass_2 T (expDef_22 (coreArithmeticDef_326 φ η β ε T Δ γ ψ R)) / Fintype.card G +
        7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := by
  classical
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h_le_hyp_3382 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have h_le_hyp_10234 : 0 < Δ := by rw [hΔ]; positivity
  have h_abs_le_hyp_96 : Δ ≤ 1 / 4 := by rw [hΔ, div_le_div_iff₀ hm0 (by norm_num)]; linarith
  have h_le_hyp_8892 : 4 * β ≤ Δ := by
    rw [hΔ]
    have : β ≤ 1 / (4 * m) := h_step_hyp_7330
    rw [le_div_iff₀ (by positivity)] at this
    rw [le_div_iff₀ hm0]
    linarith
  have h_le_hyp_12356 : β ≤ 1 / 16 := by linarith
  have val_fld_2864 : 0 < T := by nlinarith
  have h_card_hyp_100 : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have val_fld_4070 : 0 < expDef_62 ε T Δ c1 := by unfold expDef_62; positivity
  have hrR : ∀ r : Fin R, ((r : ℕ) : ℝ) * Δ + Δ ≤ T := by
    intro r
    have h1 : ((r : ℕ) : ℝ) + 1 ≤ R := by exact_mod_cast r.2
    nlinarith
  have hfl : ∀ r : ℕ, ∀ s ∈ IsConvexMeasureLePred52 η β ((r : ℝ) * Δ) Δ, ⌊(s : ℝ) * η⌋₊ = ⌊(r : ℝ) * Δ⌋₊ := by
    intro r s hs
    unfold IsConvexMeasureLePred52 at hs
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hs
    rw [hΔ] at h1 h2 ⊢
    refine convex_measure_eq_lem_4694 (by omega) h1 ?_
    have : (0 : ℝ) ≤ β := by linarith
    nlinarith
  have hcell := fun (τ : G) (r : Fin R) => convex_measure_prop_of_log_norm_lem_2 (C1 := C1) (δ := δ) (γ := γ) hψ hη h_le_hyp_5230 h_le_hyp_12356 h_le_hyp_8892 h_abs_le_hyp_96 hε h_step_hyp_14102
    hc1 hδ.le hu0 h_log_hyp_348 h_step_hyp_20040 h_step_hyp_53272 h_measurable_hyp_72 (hrR r) τ (hfl r)
  have hsS : ∀ (r : ℕ), ∀ s ∈ IsConvexMeasureLePred52 η β ((r : ℝ) * Δ) Δ,
      (r : ℝ) * Δ ≤ (s : ℝ) * η ∧ (s : ℝ) * η + β + η ≤ (r : ℝ) * Δ + Δ := by
    intro r s hs
    unfold IsConvexMeasureLePred52 at hs
    exact (Finset.mem_filter.1 hs).2
  have h_eq_hyp_7338 := convex_measure_prop_of_sum_lem_42 sh K0 T η φ (fun i : G × Fin R => i.1) (fun i : G × Fin R => expDef_54 ε T Δ i.2) (fun i : G × Fin R => IsConvexMeasureLePred52 η β ((i.2 : ℕ) * Δ) Δ) (fun (i : G × Fin R) (s : ℕ) => coreArithmeticDef_892 φ η β ε T Δ γ ψ i.1 i.2 * expDef_62 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2))
    (fun i => ((i.2 : ℕ) : ℝ) * Δ)
    (fun i s => (expDef_54 ε T Δ i.2 : ℝ) ^ 2 * Real.exp (-((s : ℝ) * η)) *
      (C1 * Real.log (expDef_54 ε T Δ i.2) + δ * T)) (Real.exp (ε * T))
    (fun i s => (hcell i.1 i.2).1 s) (fun i => (hcell i.1 i.2).2.1) (fun τ b n k => (h_step_hyp_20040 τ b n k).1)
    (by
      intro i s hs u hu
      rw [hfl i.2 s hs] at hu
      have h_ne_zero_hyp_1598 : ∀ k, 0 ≤ coreArithmeticDef_2360 φ ε T Δ i.1 i.2 k := fun k => (h_step_hyp_20040 _ _ _ _).1
      have h_lt_hyp_204 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → coreArithmeticDef_2360 φ ε T Δ i.1 i.2 k = 0 :=
        fun k hk => h_step_hyp_53272 _ _ _ _ hk
      obtain ⟨hsup, -⟩ := exp_integral_ne_zero_lem hη (by positivity) h_ne_zero_hyp_1598 h_lt_hyp_204 hs (T := T) (hrR i.2)
      have h := hsup u hu
      have h2 := hsS i.2 s hs
      constructor <;> linarith)
    (by
      intro J st hst
      let e := J.equivFin.symm
      have hcs := convex_measure_eq_lem_3736 e η φ (fun i : J => (i : G × Fin R).1)
        (fun i : J => expDef_54 ε T Δ (i : G × Fin R).2) (fun i : J => st i)
      have hmem : ∀ k, st (e k) ∈ IsConvexMeasureLePred52 η β ((((e k : G × Fin R).2 : ℕ) : ℝ) * Δ) Δ :=
        fun k => hst _ (e k).2
      have h_le_hyp_10838 := hQ (Fin J.card) (fun k => (e k : G × Fin R).1)
        (fun k => expDef_54 ε T Δ (e k : G × Fin R).2) (fun k => st (e k))
        (fun k => by
          obtain ⟨-, -, h1, h2, -⟩ := convex_measure_prop_of_log_exp_lem_2 (φ := φ) (c1 := c1) (r := ((e k : G × Fin R).2 : ℕ)) hη h_le_hyp_5230 h_le_hyp_12356 hε h_step_hyp_14102 hc1 h_le_hyp_10234
            hu0 h_log_hyp_348 h_step_hyp_20040 h_measurable_hyp_72 (by linarith [hrR (e k : G × Fin R).2, h_le_hyp_10234]) (e k : G × Fin R).1
          exact ⟨h1, h2⟩)
        (fun k => by
          have := hsS _ _ (hmem k)
          have := hrR (e k : G × Fin R).2
          linarith [hη])
        (by
          intro k k' hkk' val_fld_5684
          have coeff_ne_zero_of_val_lem : (e k : G × Fin R) ≠ (e k' : G × Fin R) := by
            intro h
            exact hkk' (e.injective (Subtype.ext h))
          have hr : (e k : G × Fin R).2 ≠ (e k' : G × Fin R).2 := by
            intro h
            exact coeff_ne_zero_of_val_lem (Prod.ext val_fld_5684 h)
          have h1 := hsS _ _ (hmem k)
          have h2 := hsS _ _ (hmem k')
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hr) with h | h
          · left
            have h3 : (((e k : G × Fin R).2 : ℕ) : ℝ) + 1 ≤ (((e k' : G × Fin R).2 : ℕ) : ℝ) := by
              exact_mod_cast h
            nlinarith
          · right
            have h3 : (((e k' : G × Fin R).2 : ℕ) : ℝ) + 1 ≤ (((e k : G × Fin R).2 : ℕ) : ℝ) := by
              exact_mod_cast h
            nlinarith)
      rw [hcs] at h_le_hyp_10838
      have hsum : ∑ k : Fin J.card, (expDef_54 ε T Δ (e k : G × Fin R).2 : ℝ) ^ 2 *
            Real.exp (-((st (e k) : ℝ) * η)) *
              (C1 * Real.log (expDef_54 ε T Δ (e k : G × Fin R).2) + δ * T) =
          ∑ i ∈ J, (expDef_54 ε T Δ i.2 : ℝ) ^ 2 * Real.exp (-((st i : ℝ) * η)) *
              (C1 * Real.log (expDef_54 ε T Δ i.2) + δ * T) := by
        rw [← Finset.sum_coe_sort J]
        exact Equiv.sum_comp e (fun i : J => (expDef_54 ε T Δ (i : G × Fin R).2 : ℝ) ^ 2 *
          Real.exp (-((st i : ℝ) * η)) * (C1 * Real.log (expDef_54 ε T Δ (i : G × Fin R).2) + δ * T))
      rw [hsum] at h_le_hyp_10838
      exact h_le_hyp_10838)
  rw [exp_eq_lem_100 hm hΔ hη h_le_hyp_5230 h_step_hyp_7330 hRT, convex_measure_eq_lem_2206, convex_measure_eq_lem_2006,
    matrix_linear_eq_lem_2422] at h_eq_hyp_7338
  set N := expDef_62 ε T Δ c1 with h_step_hyp_57466
  clear_value N
  have h_eq_hyp_1326 : N ^ 2 * IsLogPrimeSumLtPred2 sh K0 T (expDef_22 (coreArithmeticDef_326 φ η β ε T Δ γ ψ R)) ≤
      N * sumIntegralDef_10 T (expDef_22 (coreArithmeticDef_326 φ η β ε T Δ γ ψ R)) * (N * mass_2 T (expDef_22 (coreArithmeticDef_326 φ η β ε T Δ γ ψ R))) / Fintype.card G +
        ∑ i : G × Fin R, N ^ 2 * (730 * Δ ^ 2 / c1 ^ 2 * ((2 * ε * T / (2 * ε * T + (((i.2 : ℕ)) : ℝ) * Δ)) ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((((i.2 : ℕ)) : ℝ) * Δ / 2))) * (|C1| * ((2 * ε * T + (((i.2 : ℕ)) : ℝ) * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1)) +
        Real.exp (ε * T) * (1 + N * sumIntegralDef_10 T (expDef_22 (coreArithmeticDef_326 φ η β ε T Δ γ ψ R))) := by
    refine h_eq_hyp_7338.trans ?_
    gcongr with i
    exact (hcell i.1 i.2).2.2
  have hB := log_exp_abs_le_lem_16 (R := R) (C1 := C1) h_le_hyp_10234 h_abs_le_hyp_96 hε h_step_hyp_14102 hu0 hc1 hδ.le hRT
  have h_sum_mem_hyp_84 : ∑ i : G × Fin R, N ^ 2 * (730 * Δ ^ 2 / c1 ^ 2 * ((2 * ε * T / (2 * ε * T + (((i.2 : ℕ)) : ℝ) * Δ)) ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((((i.2 : ℕ)) : ℝ) * Δ / 2))) * (|C1| * ((2 * ε * T + (((i.2 : ℕ)) : ℝ) * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1)) =
      Fintype.card G * (N ^ 2 * ∑ r ∈ Finset.range R, (730 * Δ ^ 2 / c1 ^ 2 * ((2 * ε * T / (2 * ε * T + (r : ℝ) * Δ)) ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * (|C1| * ((2 * ε * T + (r : ℝ) * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1))) := by
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    congr 2
    exact Fin.sum_univ_eq_sum_range (fun r : ℕ => (730 * Δ ^ 2 / c1 ^ 2 * ((2 * ε * T / (2 * ε * T + (r : ℝ) * Δ)) ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * (|C1| * ((2 * ε * T + (r : ℝ) * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1))) R
  rw [h_sum_mem_hyp_84] at h_eq_hyp_1326
  have h_mem_hyp_2276 : sumIntegralDef_10 T (expDef_22 (coreArithmeticDef_326 φ η β ε T Δ γ ψ R)) ≤ 16 * T * Fintype.card G := by
    unfold sumIntegralDef_10
    calc _ ≤ ∑ τ : G, 16 * T := by
          refine Finset.sum_le_sum fun τ _ => ?_
          refine (le_abs_self _).trans ?_
          rw [← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 16) ?_).trans ?_
          · intro u hu
            rw [Set.uIoc_of_le val_fld_2864.le] at hu
            unfold expDef_22
            rw [Real.norm_eq_abs, abs_of_nonneg (by
              have := (h_le_hyp_11452 τ u).1
              positivity)]
            have h1 : Real.exp (u / 2) * Real.exp (-u) ≤ 1 := by
              rw [← Real.exp_add]
              exact Real.exp_le_one_iff.2 (by linarith [hu.1])
            have h2 := h_le_hyp_11452 τ u
            have h3 : 0 ≤ Real.exp (u / 2) * Real.exp (-u) := by positivity
            calc Real.exp (u / 2) * coreArithmeticDef_326 φ η β ε T Δ γ ψ R τ u * Real.exp (-u)
                = (Real.exp (u / 2) * Real.exp (-u)) * coreArithmeticDef_326 φ η β ε T Δ γ ψ R τ u := by ring
              _ ≤ 1 * 16 := mul_le_mul h1 h2.2 h2.1 zero_le_one
              _ = 16 := one_mul _
          · rw [sub_zero, abs_of_pos val_fld_2864]
      _ = 16 * T * Fintype.card G := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  clear h_eq_hyp_7338 hcell
  have h_log_le_hyp_950 : 0 ≤ Real.log (1 + 1 / (2 * ε)) := Real.log_nonneg (by
    have : 0 < 1 / (2 * ε) := by positivity
    linarith)
  have h_step_hyp_42240 : 0 ≤ (2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) := by
    positivity
  have h_step_hyp_21332 : 2 * ε * T ≤ ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := by
    have h2 : 2 * ε * T ≤ (1 + |C1|) * (2 * ε * T) :=
      le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (abs_nonneg C1))
    linarith
  have val_fld_588 : 1 ≤ ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := le_trans hu0 h_step_hyp_21332
  have h_exp_hyp_186 : Real.exp (ε * T) = N * (40 * Δ * ε) / c1 := by
    rw [h_step_hyp_57466]; unfold expDef_62; field_simp
  have he1 : 1 ≤ Real.exp (ε * T) := Real.one_le_exp (by positivity)
  have schemes_curves_mem_lem_272 : Real.exp (ε * T) ≤ N ^ 2 * (2 / c1 ^ 2) := by
    have h0 : 0 ≤ 40 * Δ * ε := by positivity
    have h_step_hyp_42530 : 40 * Δ * ε ≤ 5 / 4 := by
      calc 40 * Δ * ε ≤ 40 * (1 / 4) * (1 / 8) := by gcongr
        _ = 5 / 4 := by norm_num
    have h_eq_hyp_5498 : (40 * Δ * ε) ^ 2 ≤ 2 := by
      calc (40 * Δ * ε) ^ 2 = (40 * Δ * ε) * (40 * Δ * ε) := sq _
        _ ≤ (5 / 4) * (5 / 4) := mul_le_mul h_step_hyp_42530 h_step_hyp_42530 h0 (by norm_num)
        _ ≤ 2 := by norm_num
    have hN2 : N ^ 2 * (2 / c1 ^ 2) = 2 * Real.exp (ε * T) ^ 2 / (40 * Δ * ε) ^ 2 := by
      rw [h_step_hyp_57466]; unfold expDef_62; field_simp
    rw [hN2, le_div_iff₀ (by positivity)]
    calc Real.exp (ε * T) * (40 * Δ * ε) ^ 2 ≤ Real.exp (ε * T) * 2 :=
          mul_le_mul_of_nonneg_left h_eq_hyp_5498 (Real.exp_pos _).le
      _ ≤ 2 * Real.exp (ε * T) ^ 2 := by
          have := le_self_pow₀ he1 (show (2 : ℕ) ≠ 0 by norm_num)
          linarith
  have core_arithmetic_eq_lem_1694 : Real.exp (ε * T) * (N * sumIntegralDef_10 T (expDef_22 (coreArithmeticDef_326 φ η β ε T Δ γ ψ R))) ≤
      N ^ 2 * (80 * Fintype.card G / c1) * (2 * ε * T) := by
    calc Real.exp (ε * T) * (N * sumIntegralDef_10 T (expDef_22 (coreArithmeticDef_326 φ η β ε T Δ γ ψ R)))
        ≤ Real.exp (ε * T) * (N * (16 * T * Fintype.card G)) := by gcongr
      _ = N ^ 2 * (640 * Δ * ε * T * Fintype.card G / c1) := by rw [h_exp_hyp_186]; ring
      _ ≤ N ^ 2 * (80 * Fintype.card G / c1 * (2 * ε * T)) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg N)
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc1]
          have hX : 0 ≤ ε * T * (Fintype.card G : ℝ) := by positivity
          have := mul_le_mul_of_nonneg_right h_abs_le_hyp_96 hX
          linarith
      _ = _ := by ring
  have h_le_hyp_3308 : Real.exp (ε * T) ≤ N ^ 2 * (2 / c1 ^ 2) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) :=
    le_trans schemes_curves_mem_lem_272 (le_mul_of_one_le_right (by positivity) val_fld_588)
  have h_le_hyp_6212 : Real.exp (ε * T) * (N * sumIntegralDef_10 T (expDef_22 (coreArithmeticDef_326 φ η β ε T Δ γ ψ R))) ≤
      N ^ 2 * (80 * Fintype.card G / c1) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) :=
    core_arithmetic_eq_lem_1694.trans (mul_le_mul_of_nonneg_left h_step_hyp_21332 (by positivity))
  have hB' := mul_le_mul_of_nonneg_left hB (show 0 ≤ (Fintype.card G : ℝ) * N ^ 2 by positivity)
  have hc : (Fintype.card G : ℝ) * (6570 / c1 ^ 2) + 2 / c1 ^ 2 + 80 * Fintype.card G / c1 ≤
      7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1) := by
    have h1 : 0 < 1 / c1 ^ 2 := by positivity
    have h2 : 0 < 1 / c1 := by positivity
    have e1 : (Fintype.card G : ℝ) * (6570 / c1 ^ 2) = 6570 * Fintype.card G * (1 / c1 ^ 2) := by ring
    have e2 : (2 : ℝ) / c1 ^ 2 = 2 * (1 / c1 ^ 2) := by ring
    have matrix_linear_eq_lem_9940 : 80 * (Fintype.card G : ℝ) / c1 = 80 * Fintype.card G * (1 / c1) := by ring
    rw [e1, e2, matrix_linear_eq_lem_9940]
    have h3 : 0 ≤ (Fintype.card G : ℝ) * (1 / c1 ^ 2) := by positivity
    have h4 : 0 ≤ (Fintype.card G : ℝ) * (1 / c1) := by positivity
    have matrix_linear_eq_lem_662 : 7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1) =
        7000 * ((Fintype.card G : ℝ) * (1 / c1 ^ 2)) + 7000 * ((Fintype.card G : ℝ) * (1 / c1)) +
          7000 * (1 / c1 ^ 2) + 7000 * (1 / c1) := by ring
    rw [matrix_linear_eq_lem_662]
    linarith
  have hA : (Fintype.card G : ℝ) * N ^ 2 * (6570 / c1 ^ 2 * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T))) +
      N ^ 2 * (2 / c1 ^ 2) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) + N ^ 2 * (80 * Fintype.card G / c1) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) ≤
      N ^ 2 * (7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T))) := by
    have h_diff_hyp : 0 ≤ ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := by linarith
    have := mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg N) h_diff_hyp)
    calc _ = ((Fintype.card G : ℝ) * (6570 / c1 ^ 2) + 2 / c1 ^ 2 + 80 * Fintype.card G / c1) *
          (N ^ 2 * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T))) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have hsplit : N * sumIntegralDef_10 T (expDef_22 (coreArithmeticDef_326 φ η β ε T Δ γ ψ R)) * (N * mass_2 T (expDef_22 (coreArithmeticDef_326 φ η β ε T Δ γ ψ R))) / Fintype.card G =
      N ^ 2 * (sumIntegralDef_10 T (expDef_22 (coreArithmeticDef_326 φ η β ε T Δ γ ψ R)) * mass_2 T (expDef_22 (coreArithmeticDef_326 φ η β ε T Δ γ ψ R)) / Fintype.card G) := by ring
  have matrix_linear_eq_lem_5150 : Real.exp (ε * T) * (1 + N * sumIntegralDef_10 T (expDef_22 (coreArithmeticDef_326 φ η β ε T Δ γ ψ R))) =
      Real.exp (ε * T) + Real.exp (ε * T) * (N * sumIntegralDef_10 T (expDef_22 (coreArithmeticDef_326 φ η β ε T Δ γ ψ R))) := by ring
  have hmul : (Fintype.card G : ℝ) * (N ^ 2 * ∑ r ∈ Finset.range R, (730 * Δ ^ 2 / c1 ^ 2 * ((2 * ε * T / (2 * ε * T + (r : ℝ) * Δ)) ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * (|C1| * ((2 * ε * T + (r : ℝ) * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1))) =
      (Fintype.card G : ℝ) * N ^ 2 * ∑ r ∈ Finset.range R, (730 * Δ ^ 2 / c1 ^ 2 * ((2 * ε * T / (2 * ε * T + (r : ℝ) * Δ)) ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * (|C1| * ((2 * ε * T + (r : ℝ) * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1)) := by ring
  rw [hsplit, matrix_linear_eq_lem_5150, hmul] at h_eq_hyp_1326
  have h_eq_hyp_322 : N ^ 2 * IsLogPrimeSumLtPred2 sh K0 T (expDef_22 (coreArithmeticDef_326 φ η β ε T Δ γ ψ R)) ≤ N ^ 2 * (sumIntegralDef_10 T (expDef_22 (coreArithmeticDef_326 φ η β ε T Δ γ ψ R)) * mass_2 T (expDef_22 (coreArithmeticDef_326 φ η β ε T Δ γ ψ R)) /
      Fintype.card G + 7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T))) := by
    rw [mul_add]
    linarith
  exact le_of_mul_le_mul_left h_eq_hyp_322 (by positivity)

end ArtinDedekindLSeries.ConvexMeasureNs374
