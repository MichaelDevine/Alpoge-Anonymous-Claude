module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
public import Proofs.ConvexMeasure.ConvexMeasureNs1592IntegrableEqMeasurable

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ConvexMeasureNs1898
open AnalyticZeroFree

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def det_exists_lem_6 (ε x : ℝ≥0) : ℝ≥0 := ε * (⌊x / ε⌋₊ : ℝ≥0)

theorem abs_le_lem_428 {ε : ℝ≥0} (x : ℝ≥0) : det_exists_lem_6 ε x ≤ x := by
  unfold det_exists_lem_6
  rcases eq_or_ne ε 0 with h | h
  · simp [h]
  · calc ε * (⌊x / ε⌋₊ : ℝ≥0) ≤ ε * (x / ε) := by gcongr; exact Nat.floor_le bot_le
      _ = x := by field_simp

theorem convex_measure_le_lem_3460 {ε : ℝ≥0} (hε : 0 < ε) (x : ℝ≥0) : (x : ℝ) - det_exists_lem_6 ε x ≤ ε := by
  have h1 : x / ε < ⌊x / ε⌋₊ + 1 := Nat.lt_floor_add_one _
  have h2 : x < det_exists_lem_6 ε x + ε := by
    calc x = ε * (x / ε) := by field_simp
      _ < ε * (⌊x / ε⌋₊ + 1) := mul_lt_mul_of_pos_left h1 hε
      _ = det_exists_lem_6 ε x + ε := by unfold det_exists_lem_6; ring
  have : (x : ℝ) < (det_exists_lem_6 ε x : ℝ) + ε := by exact_mod_cast h2
  linarith

theorem mono_eq_zero_lem_6 (ε : ℝ≥0) : Monotone (det_exists_lem_6 ε) := fun x y h => by
  unfold det_exists_lem_6
  gcongr

theorem measurable_eq_zero_lem_16 (ε : ℝ≥0) : det_exists_lem_6 ε 0 = 0 := by simp [det_exists_lem_6]

theorem measurable_eq_lem_138 {f : ℝ → ℝ≥0} (hf : Measurable f) (ε : ℝ≥0) : Measurable fun μ => det_exists_lem_6 ε (f μ) := by
  unfold det_exists_lem_6
  exact measurable_const.mul (measurable_from_nat.comp (hf.div_const ε).nat_floor)

def convexMeasureDef_608 (ε : ℝ≥0) (a : ConvexMeasureNs884 L) : ConvexMeasureNs884 L := fun τ k μ => det_exists_lem_6 ε (a τ k μ)

theorem convex_measure_eq_lem_6052 {g : CoreArithmeticNs2422} {m : ℕ} {a : ConvexMeasureNs884 L} (ε : ℝ≥0) (ha : ConvexMeasureNs884.ArtinGaloisNs2186 g m a) : ConvexMeasureNs884.ArtinGaloisNs2186 g m (convexMeasureDef_608 ε a) := by
  intro τ
  obtain ⟨⟨hm, ⟨B, hB⟩, hanti, hz⟩, ⟨hc, h0⟩, h1⟩ := ha τ
  refine ⟨⟨fun k => measurable_eq_lem_138 (hm k) ε, ⟨B, fun k μ => (abs_le_lem_428 _).trans (hB k μ)⟩,
    fun k μ => mono_eq_zero_lem_6 ε (hanti k μ), fun k hk => ?_⟩, ⟨fun k i hi μ hμ μ' hμ' => ?_, fun k μ hμ => ?_⟩,
    fun k μ => (abs_le_lem_428 _).trans (h1 k μ)⟩
  · funext μ
    simp [convexMeasureDef_608, hz k hk, measurable_eq_zero_lem_16]
  · simp only [convexMeasureDef_608]
    rw [hc k i hi μ hμ μ' hμ']
  · simp only [convexMeasureDef_608]
    rw [h0 k μ hμ, measurable_eq_zero_lem_16]

theorem exp_mem_lem_16 {g : CoreArithmeticNs2422} {i : ℕ} (hi : i < g.K) {μ : ℝ} (h : μ ∈ g.absDef_114 i) :
    μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) := by
  obtain ⟨h1, h2⟩ := h
  have hη := g.val_fld_6058
  refine ⟨?_, h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) g.val_fld_5168.le)⟩
  · have : g.β ≤ g.β * Real.exp (i * g.η) :=
      le_mul_of_one_le_right g.val_fld_5168.le (Real.one_le_exp (by positivity))
    linarith
  · have : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast hi
    nlinarith

def IsConvexMeasureExistsPred2 (g : CoreArithmeticNs2422) (i : ℕ) : ℝ := g.β * Real.exp ((i + 1) * g.η)

theorem artin_galois_mem_lem_414 (g : CoreArithmeticNs2422) (i : ℕ) : IsConvexMeasureExistsPred2 g i ∈ g.absDef_114 i := by
  refine ⟨mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) g.val_fld_5168, le_rfl⟩
  nlinarith [g.val_fld_6058]

def tensorLiouvilleDef_16 (g : CoreArithmeticNs2422) (n N : ℕ) (ε : ℝ≥0) (a : ConvexMeasureNs884 L) : (L ≃ₐ[ℚ] L) → Fin n → Fin g.K → Fin (N + 1) :=
  fun τ k i => ⟨min N ⌊a τ k (IsConvexMeasureExistsPred2 g i) / ε⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem convex_measure_le_lem_2236 {ε : ℝ≥0} {N : ℕ} (hN : ⌊ε⁻¹⌋₊ ≤ N) {x : ℝ≥0} (hx : x ≤ 1) : ⌊x / ε⌋₊ ≤ N := by
  refine (Nat.floor_mono ?_).trans hN
  simpa [one_div] using div_le_div_of_nonneg_right hx (bot_le : (0 : ℝ≥0) ≤ ε)

theorem convex_measure_eq_lem_5166 {g : CoreArithmeticNs2422} {n N : ℕ} {ε : ℝ≥0} (hN : ⌊ε⁻¹⌋₊ ≤ N) {m m' : ℕ} {a b : ConvexMeasureNs884 L}
    (ha : ConvexMeasureNs884.ArtinGaloisNs2186 g m a) (hb : ConvexMeasureNs884.ArtinGaloisNs2186 g m' b) (hm : m ≤ n) (hm' : m' ≤ n)
    (h : tensorLiouvilleDef_16 g n N ε a = tensorLiouvilleDef_16 g n N ε b) : convexMeasureDef_608 ε a = convexMeasureDef_608 ε b := by
  funext τ k μ
  simp only [convexMeasureDef_608]
  by_cases hk : k < n
  · by_cases hμ : ∃ i < g.K, μ ∈ g.absDef_114 i
    · obtain ⟨i, hi, h_step_hyp_31552⟩ := hμ
      have hp := artin_galois_mem_lem_414 g i
      rw [(ha τ).2.1.1 k i hi μ h_step_hyp_31552 _ hp, (hb τ).2.1.1 k i hi μ h_step_hyp_31552 _ hp]
      have hc := congrArg Fin.val (congrFun (congrFun (congrFun h τ) ⟨k, hk⟩) ⟨i, hi⟩)
      simp only [tensorLiouvilleDef_16] at hc
      rw [min_eq_right (convex_measure_le_lem_2236 hN ((ha τ).2.2 k _)),
        min_eq_right (convex_measure_le_lem_2236 hN ((hb τ).2.2 k _))] at hc
      simp only [det_exists_lem_6, hc]
    · push_neg at hμ
      rw [(ha τ).2.1.2 k μ hμ, (hb τ).2.1.2 k μ hμ]
  · push_neg at hk
    rw [(ha τ).1.2.2.2 k (hm.trans hk), (hb τ).1.2.2.2 k (hm'.trans hk)]

theorem card_le_lem_834 {g : CoreArithmeticNs2422} {m : ℕ} {a : ConvexMeasureNs884 L} (ha : ConvexMeasureNs884.ArtinGaloisNs2186 g m a) {ε : ℝ≥0} (hε : 0 < ε) :
    artinGaloisDef_168 m a (convexMeasureDef_608 ε a) ≤ Fintype.card (L ≃ₐ[ℚ] L) * m * (ε : ℝ) ^ 2 * (g.K * g.η) := by
  have key : ∀ τ k, (∫ μ in Set.Ioi (0 : ℝ), (a τ k μ : ℝ) * a τ k μ / μ) +
      (∫ μ in Set.Ioi (0 : ℝ), (convexMeasureDef_608 ε a τ k μ : ℝ) * convexMeasureDef_608 ε a τ k μ / μ) -
      2 * ∫ μ in Set.Ioi (0 : ℝ), (a τ k μ : ℝ) * convexMeasureDef_608 ε a τ k μ / μ ≤ (ε : ℝ) ^ 2 * (g.K * g.η) := by
    intro τ k
    have hsupp : ∀ μ, a τ k μ ≠ 0 → μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) := by
      intro μ hμ
      by_contra hn
      refine hμ ((ha τ).2.1.2 k μ fun i hi hmem => hn (exp_mem_lem_16 hi hmem))
    have diff_on_diff_exists_lem_8 : Real.log (g.β * Real.exp (g.K * g.η) / g.β) = g.K * g.η := by
      rw [mul_div_cancel_left₀ _ g.val_fld_5168.ne', Real.log_exp]
    rw [← diff_on_diff_exists_lem_8]
    refine ConvexMeasureNs1592.log_integral_le_of_measurable_abs_lem ((ha τ).1.1 k) (measurable_eq_lem_138 ((ha τ).1.1 k) ε) ((ha τ).2.2 k)
      (fun μ => (abs_le_lem_428 _).trans ((ha τ).2.2 k μ)) g.val_fld_5168 ?_ hsupp ?_ ?_
    · exact le_mul_of_one_le_right g.val_fld_5168.le (Real.one_le_exp (by have := g.val_fld_6058; positivity))
    · intro μ hμ
      refine hsupp μ fun h0 => hμ ?_
      simp [convexMeasureDef_608, h0, measurable_eq_zero_lem_16]
    · intro μ
      have h1 : ((det_exists_lem_6 ε (a τ k μ) : ℝ≥0) : ℝ) ≤ a τ k μ := by exact_mod_cast abs_le_lem_428 _
      have h2 : 0 ≤ (a τ k μ : ℝ) - (det_exists_lem_6 ε (a τ k μ) : ℝ) := by linarith
      rw [abs_of_nonneg h2]
      exact convex_measure_le_lem_3460 hε _
  unfold artinGaloisDef_168 sumDef_634 sumIntegralDef
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ h_step_hyp_22570 : L ≃ₐ[ℚ] L, ∑ _k ∈ Finset.range m, (ε : ℝ) ^ 2 * (g.K * g.η) := by
        refine Finset.sum_le_sum fun τ _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun k _ => key τ k
    _ = Fintype.card (L ≃ₐ[ℚ] L) * m * (ε : ℝ) ^ 2 * (g.K * g.η) := by
        simp [Finset.sum_const, Finset.card_univ]
        ring

end ArtinDedekindLSeries.ArtinGaloisNs36.ConvexMeasureNs1898
