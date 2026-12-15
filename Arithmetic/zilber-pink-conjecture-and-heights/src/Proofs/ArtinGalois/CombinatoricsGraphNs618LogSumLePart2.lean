module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumEq1818
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardLePart7
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1750
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart12
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart18
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumLe502
public import Proofs.ArtinGalois.CombinatoricsGraphNs618DomCombinatoricsGraphNs12

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370
namespace ArtinGaloisNs1896
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {k : ℕ}

theorem log_sum_le_lem_194 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ}, 1 ≤ k → ∀ (E : h.ArtinGaloisNs1830 k), E.MatrixLinearNs2764 (0, 1) →
    ∀ {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}, h.ArtinGaloisStruct66 E s W → ∀ n : ℤ,
      h.sumDef_304 (polyDef_126 E s n (2 * ∑ v, s v + 1)) +
          ∑ v, ∑ i ∈ Finset.range (s v), h.sumDef_304 ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) -
          c * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) * (ConvexMeasureNs826.matrixLinearDef_900 (W (n - 3)) - ConvexMeasureNs826.matrixLinearDef_900 (W (n + 2))) -
          c * (∑ v, s v : ℕ) * Real.log (24 * (∑ v, s v : ℕ)) ≤
        h.sumDef_304 (polyDef_126 E s (n + 1) (3 * ∑ v, s v + 1)) := by
  obtain ⟨C, val_fld_5610, h_eq_hyp_158⟩ := ArtinGaloisNs2212.matrix_inj_sum_prop_lem (h := h)
  have h_log_eq_hyp_6 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set a : ℝ := Real.log C / Real.log 2 with ha
  set core_arithmetic_lt_lem_528 : ℝ := Real.log (Fintype.card h.D) with h_le_hyp_12744
  have ha0 : 0 ≤ a := div_nonneg (Real.log_natCast_nonneg C) h_log_eq_hyp_6.le
  have hD0 : 0 ≤ core_arithmetic_lt_lem_528 := Real.log_natCast_nonneg _
  refine ⟨4 * (a + 3) + 36 + 36 * core_arithmetic_lt_lem_528, by linarith, ?_⟩
  intro k hk E h₀ s W hW n
  obtain ⟨MatrixLinearNs556, hinj, hN, h_measurable_hyp_90⟩ := h_eq_hyp_158 hk E h₀ hW n (e := 2 * ∑ v, s v + 1) le_rfl
  have h_le_hyp_14300 : 1 ≤ ∑ v, s v :=
    (hW.pos ⟨0, hk⟩).trans (Finset.single_le_sum (fun v _ => Nat.zero_le (s v)) (Finset.mem_univ _))
  have h_le_hyp_1782 : 1 ≤ E.H := E.one_le
  set Z := ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun p : (Σ v, Fin (s v)) => (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)
    with IsConvexMeasureExistsPred82
  have h_eq_hyp_1896 : h.W.ConvexMeasureNs104 Z := ArtinGaloisNs2212.artin_galois_prop_lem_552 fun p => (E.fin p.1).2 _
  have h_sum_eq_hyp_42 := sum_eq_lem_1818 E s n (2 * ∑ v, s v + 1)
  have h_eq_hyp_4264 : h.W.ConvexMeasureNs104 ((polyDef_126 E s n (2 * ∑ v, s v + 1)).convex_measure_eq_lem_4092 Z) := ArtinGaloisNs2212.artin_galois_prop_lem_1750 h_sum_eq_hyp_42 h_eq_hyp_1896
  have h_step_hyp_6682 : h.W.ConvexMeasureNs104 (CoreArithmeticNs170.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) :=
    ArtinGaloisNs2212.artin_galois_prop_lem_1322 (hW.word _)
  have hle := ArtinGaloisNs2212.sum_le_lem_314 E hW n
  rw [show 2 * ∑ v, s v + 1 + ∑ v, s v - 1 = 3 * ∑ v, s v by omega] at hN
  have hN1 : 1 ≤ C * (2 * E.H) ^ (3 * ∑ v, s v) :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
  have hcard : Fintype.card (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) = 2 * ∑ v, s v + 1 + ∑ v, s v := by
    simp [Fintype.card_sum, Fintype.card_sigma]
  have hrel := h.toExt.log_card_le_of_matrix_inj_lem_2 h_eq_hyp_4264 h_step_hyp_6682 hle MatrixLinearNs556 hinj hN1 hN
  rw [h_measurable_hyp_90, ArtinGaloisNs2212.artin_galois_eq_of_matrix_inj_lem (by rw [hcard, Fintype.card_fin]) MatrixLinearNs556 hinj (hW.word _), hcard,
    Fintype.card_fin] at hrel
  have h_step_hyp_30128 : h.sumDef_304 ((polyDef_126 E s n (2 * ∑ v, s v + 1)).convex_measure_eq_lem_4092 Z) =
      h.sumDef_304 (polyDef_126 E s n (2 * ∑ v, s v + 1)) +
        ∑ v, ∑ i ∈ Finset.range (s v), h.sumDef_304 ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) := by
    rw [h.toExt.artin_galois_eq_lem_3012 _ _ h_sum_eq_hyp_42 h_eq_hyp_1896, IsConvexMeasureExistsPred82, h.toExt.sum_eq_lem_1308 (fun p : (Σ v, Fin (s v)) =>
      (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)) fun p => (E.fin p.1).2 _, Fintype.sum_sigma]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    exact Fin.sum_univ_eq_sum_range (fun i => h.sumDef_304 ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ))) (s v)
  have hT : h.sumDef_304 (polyDef_126 E s (n + 1) (2 * ∑ v, s v + 1 + ∑ v, s v)) =
      h.sumDef_304 (polyDef_126 E s (n + 1) (3 * ∑ v, s v + 1)) := by
    rw [show 2 * ∑ v, s v + 1 + ∑ v, s v = 3 * ∑ v, s v + 1 by omega]
  rw [h_step_hyp_30128, hT] at hrel
  have h_le_hyp_10438 := ArtinGaloisNs2212.sum_le_lem_502 hk E hW n
  have h_step_hyp_41742 : ConvexMeasureNs826.matrixLinearDef_900 (CoreArithmeticNs170.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) =
      ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 (W (n + 2)) := by
    rw [ConvexMeasureNs826.card_eq_lem_550, hcard]
  have hΔ : 0 ≤ ConvexMeasureNs826.matrixLinearDef_900 (W (n - 3)) - ConvexMeasureNs826.matrixLinearDef_900 (W (n + 2)) :=
    sub_nonneg.2 (ConvexMeasureNs826.core_arithmetic_le_lem_1328 (hW.anti (by omega)))
  have hc3 : ((3 * ∑ v, s v + 1 : ℕ) : ℝ) = 3 * ((∑ v, s v : ℕ) : ℝ) + 1 := by push_cast; ring
  have norm_le_lem_26 : ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) = 3 * ((∑ v, s v : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hc3] at h_le_hyp_10438
  rw [norm_le_lem_26] at h_step_hyp_41742 hrel
  have h_ne_zero_hyp_174 : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast h_le_hyp_1782
  have hσ : (1 : ℝ) ≤ ((∑ v, s v : ℕ) : ℝ) := by exact_mod_cast h_le_hyp_14300
  have h_step_hyp_5308 : ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) = (C : ℝ) * (2 * (E.H : ℝ)) ^ (3 * ∑ v, s v) := by
    push_cast; ring
  have h_log_le_hyp_632 : Real.log ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) =
      Real.log C + 3 * ((∑ v, s v : ℕ) : ℝ) * Real.log (2 * E.H) := by
    rw [h_step_hyp_5308, Real.log_mul (by exact_mod_cast (show C ≠ 0 by omega)) (pow_ne_zero _ (by linarith)),
      Real.log_pow]
    push_cast
    ring
  have h_ne_zero_hyp_96 : 0 ≤ Real.log ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hM1 : 3 * coreArithmeticDef_2634 (2 * ∑ v, s v + 1 + ∑ v, s v + 2 * (2 * ∑ v, s v + 1 + ∑ v, s v)) ≤
      36 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) := by
    have h1 : coreArithmeticDef_2634 (2 * ∑ v, s v + 1 + ∑ v, s v + 2 * (2 * ∑ v, s v + 1 + ∑ v, s v)) ≤ coreArithmeticDef_2634 (12 * ∑ v, s v) :=
      mono_abs_le_lem_30 (by omega)
    have h2 : coreArithmeticDef_2634 (12 * ∑ v, s v) = 12 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) := by
      unfold coreArithmeticDef_2634
      push_cast
      ring_nf
    linarith
  have h_le_hyp_14632 : 1 ≤ Real.log (24 * ((∑ v, s v : ℕ) : ℝ)) := by
    have he : Real.exp 1 ≤ 24 * ((∑ v, s v : ℕ) : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos 1) he
  set σ : ℝ := ((∑ v, s v : ℕ) : ℝ) with h_step_hyp_62168
  set ℓ : ℝ := Real.log (2 * (E.H : ℝ)) with h_step_hyp_52982
  set Δ : ℝ := ConvexMeasureNs826.matrixLinearDef_900 (W (n - 3)) - ConvexMeasureNs826.matrixLinearDef_900 (W (n + 2)) with h_step_hyp_61278
  set h_log_eq_hyp_12 : ℝ := Real.log (24 * σ) with h_step_hyp_25528
  set idealNormIdealDiscrDef_2 : ℝ := Real.log ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) with h_step_hyp_10778
  have h_le_hyp_12394 : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) (by linarith)
  have h_step_hyp_7750 : 0 ≤ ℓ := h_log_eq_hyp_6.le.trans h_le_hyp_12394
  have h_abs_le_hyp_192 : idealNormIdealDiscrDef_2 ≤ (a + 3) * σ * ℓ := by
    rw [h_log_le_hyp_632]
    have h0 : Real.log C = a * Real.log 2 := by rw [ha, div_mul_cancel₀ _ h_log_eq_hyp_6.ne']
    have h1 : a * Real.log 2 ≤ a * ℓ := mul_le_mul_of_nonneg_left h_le_hyp_12394 ha0
    have h2 : a * ℓ * 1 ≤ a * ℓ * σ := mul_le_mul_of_nonneg_left hσ (mul_nonneg ha0 h_step_hyp_7750)
    nlinarith
  have mvpoly_poly_tot_deg_le_lem_206 : (ConvexMeasureNs826.matrixLinearDef_900 ((polyDef_126 E s n (2 * ∑ v, s v + 1)).convex_measure_eq_lem_4092 Z) -
      ConvexMeasureNs826.matrixLinearDef_900 (CoreArithmeticNs170.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)))) * idealNormIdealDiscrDef_2 ≤
      (4 * (a + 3) + 36 + 36 * core_arithmetic_lt_lem_528) * σ ^ 2 * ℓ * Δ := by
    have hX : ConvexMeasureNs826.matrixLinearDef_900 ((polyDef_126 E s n (2 * ∑ v, s v + 1)).convex_measure_eq_lem_4092 Z) -
        ConvexMeasureNs826.matrixLinearDef_900 (CoreArithmeticNs170.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) ≤ (3 * σ + 1) * Δ := by
      rw [h_step_hyp_41742, h_step_hyp_61278]
      nlinarith
    have hP : 0 ≤ Δ * (a + 3) * σ * ℓ :=
      mul_nonneg (mul_nonneg (mul_nonneg hΔ (by linarith)) (by linarith)) h_step_hyp_7750
    have hQ : 0 ≤ σ ^ 2 * ℓ * Δ := mul_nonneg (mul_nonneg (by positivity) h_step_hyp_7750) hΔ
    have h1 := mul_le_mul_of_nonneg_right hX h_ne_zero_hyp_96
    have h2 : (3 * σ + 1) * Δ * idealNormIdealDiscrDef_2 ≤ (3 * σ + 1) * Δ * ((a + 3) * σ * ℓ) :=
      mul_le_mul_of_nonneg_left h_abs_le_hyp_192 (mul_nonneg (by linarith) hΔ)
    have h3 : (3 * σ + 1) * (Δ * (a + 3) * σ * ℓ) ≤ (4 * σ) * (Δ * (a + 3) * σ * ℓ) :=
      mul_le_mul_of_nonneg_right (by linarith) hP
    have h4 : 0 ≤ (36 + 36 * core_arithmetic_lt_lem_528) * (σ ^ 2 * ℓ * Δ) := mul_nonneg (by linarith) hQ
    linarith [h1, h2, h3, h4]
  have hM2 : 3 * ((3 * σ + 1) + 2 * (3 * σ + 1)) * core_arithmetic_lt_lem_528 ≤ 36 * core_arithmetic_lt_lem_528 * σ * h_log_eq_hyp_12 := by
    have h1 : 0 ≤ core_arithmetic_lt_lem_528 * (σ - 1) := mul_nonneg hD0 (by linarith)
    have h2 : 0 ≤ core_arithmetic_lt_lem_528 * σ * (h_log_eq_hyp_12 - 1) := mul_nonneg (mul_nonneg hD0 (by linarith)) (by linarith)
    linarith only [h1, h2]
  have hA : 0 ≤ 4 * (a + 3) * σ * h_log_eq_hyp_12 := by
    have : 0 ≤ h_log_eq_hyp_12 := by linarith
    positivity
  linarith only [hrel, mvpoly_poly_tot_deg_le_lem_206, hM1, hM2, hA]

end ArtinGaloisNs1896
end AnalyticZeroFree.Field
