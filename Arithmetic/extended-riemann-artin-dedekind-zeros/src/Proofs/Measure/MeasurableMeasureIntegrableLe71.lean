module

public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Measure.MeasurableMeasureIntegrableMem4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs3800

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

private theorem exp_indicator_le_of_nnreal_lem {g : aux_sym_6503} {a b : ℕ → ℝ → ℝ≥0} (ht : g.AuxNs4445 a)
    (h1 : ∀ m μ, a m μ ≤ 1) (h_step_48525 : ∀ m μ, b m μ ≤ 1) (m : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    |(a m μ : ℝ) * b m μ / μ| ≤
      (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun μ : ℝ => μ⁻¹) μ := by
  by_cases hI : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [Set.indicator_of_mem hI]
    have h0 : (0 : ℝ) ≤ a m μ := (a m μ).2
    have h_step_51736 : (0 : ℝ) ≤ b m μ := (b m μ).2
    have aux_sym_4153 : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h1 m μ
    have hb1 : (b m μ : ℝ) ≤ 1 := by exact_mod_cast h_step_48525 m μ
    rw [abs_of_nonneg (by positivity), div_eq_mul_inv]
    have : (a m μ : ℝ) * b m μ ≤ 1 := by nlinarith
    have hinv : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ.le
    nlinarith
  · rw [Set.indicator_of_notMem hI, g.eq_zero_of_exp_nnreal_lem ht m hI]
    simp

private theorem integrable_integral_lem_5 (g : aux_sym_6503) :
    IntegrableOn ((Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator fun μ : ℝ => μ⁻¹) (Set.Ioi 0) ∧
      ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun μ : ℝ => μ⁻¹) μ =
        g.K * g.η := by
  set B := g.β * Real.exp (g.K * g.η) with hB
  have hβ := g.fld_2271
  have h_step_47962 : g.β ≤ B := le_mul_of_one_le_right hβ.le (Real.one_le_exp (by have := g.fld_2681; positivity))
  have hon : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc g.β B) := by
    have hcont : ContinuousOn (fun μ : ℝ => μ⁻¹) (Set.Icc g.β B) :=
      continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le hβ hx.1)
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  refine ⟨(hon.integrable_indicator measurableSet_Ioc).integrableOn, ?_⟩
  calc ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc g.β B).indicator (fun μ : ℝ => μ⁻¹) μ
      = ∫ μ in Set.Ioc g.β B, μ⁻¹ := by
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
        congr 1
        rw [Set.inter_eq_left.mpr]
        exact fun x hx => lt_trans hβ hx.1
    _ = Real.log (B / g.β) := by
        rw [← intervalIntegral.integral_of_le h_step_47962, integral_inv_of_pos hβ (lt_of_lt_of_le hβ h_step_47962)]
    _ = g.K * g.η := by
        rw [hB, mul_div_cancel_left₀ _ (ne_of_gt hβ), Real.log_exp]

private theorem integrable_of_measurable_nnreal_lem_13 {g : aux_sym_6503} {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m, Measurable (a m))
    (hb : ∀ m, Measurable (b m)) (ht : g.AuxNs4445 a) (h1 : ∀ m μ, a m μ ≤ 1) (h_step_48525 : ∀ m μ, b m μ ≤ 1)
    (m : ℕ) : IntegrableOn (fun μ : ℝ => (a m μ : ℝ) * b m μ / μ) (Set.Ioi 0) := by
  have hmeas : Measurable fun μ : ℝ => (a m μ : ℝ) * b m μ / μ := by
    have := ha m
    have := hb m
    fun_prop
  refine Integrable.mono' (integrable_integral_lem_5 g).1 hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun μ hμ => ?_)
  rw [Real.norm_eq_abs]
  exact exp_indicator_le_of_nnreal_lem ht h1 h_step_48525 m hμ

private theorem integral_le_of_measurable_nnreal_lem_3 {g : aux_sym_6503} {a a' : ℕ → ℝ → ℝ≥0} (ha : ∀ m, Measurable (a m))
    (ha' : ∀ m, Measurable (a' m)) (ht : g.AuxNs4445 a) (ht' : g.AuxNs4445 a') (h1 : ∀ m μ, a m μ ≤ 1)
    (h_step_48525 : ∀ m μ, a' m μ ≤ 1) {δ : ℝ} (hδ : ∀ m μ, |(a m μ : ℝ) - a' m μ| ≤ δ) (m : ℕ) :
    (∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ) + (∫ μ in Set.Ioi (0 : ℝ), (a' m μ : ℝ) * a' m μ / μ) -
        2 * ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a' m μ / μ ≤ g.K * g.η * δ ^ 2 := by
  set u := (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator fun μ : ℝ => μ⁻¹ with hu
  have aux_sym_7635 := integrable_of_measurable_nnreal_lem_13 ha ha ht h1 h1 m
  have aux_sym_4725 := integrable_of_measurable_nnreal_lem_13 ha' ha' ht' h_step_48525 h_step_48525 m
  have aux_sym_5959 := integrable_of_measurable_nnreal_lem_13 ha ha' ht h1 h_step_48525 m
  obtain ⟨aux_sym_6253, h_step_53755⟩ := integrable_integral_lem_5 g
  have aux_sym_8488 : IntegrableOn (fun μ : ℝ => (a m μ : ℝ) * a m μ / μ + (a' m μ : ℝ) * a' m μ / μ) (Set.Ioi 0) :=
    aux_sym_7635.add aux_sym_4725
  rw [← integral_add aux_sym_7635 aux_sym_4725, ← integral_const_mul, ← integral_sub aux_sym_8488 (aux_sym_5959.const_mul 2)]
  have hbound : ∀ μ ∈ Set.Ioi (0 : ℝ),
      (a m μ : ℝ) * a m μ / μ + (a' m μ : ℝ) * a' m μ / μ - 2 * ((a m μ : ℝ) * a' m μ / μ) ≤ δ ^ 2 * u μ := by
    intro μ hμ
    have hμ0 : (0 : ℝ) < μ := hμ
    have heq : (a m μ : ℝ) * a m μ / μ + (a' m μ : ℝ) * a' m μ / μ - 2 * ((a m μ : ℝ) * a' m μ / μ) =
        ((a m μ : ℝ) - a' m μ) ^ 2 / μ := by
      field_simp
      ring
    rw [heq]
    by_cases hI : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
    · rw [hu, Set.indicator_of_mem hI, ← div_eq_mul_inv]
      have hd := hδ m μ
      have hsq : ((a m μ : ℝ) - a' m μ) ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hd 2
      exact div_le_div_of_nonneg_right hsq hμ0.le
    · rw [hu, Set.indicator_of_notMem hI, g.eq_zero_of_exp_nnreal_lem ht m hI,
        g.eq_zero_of_exp_nnreal_lem ht' m hI]
      simp
  calc ∫ μ in Set.Ioi (0 : ℝ),
        ((a m μ : ℝ) * a m μ / μ + (a' m μ : ℝ) * a' m μ / μ - 2 * ((a m μ : ℝ) * a' m μ / μ))
      ≤ ∫ μ in Set.Ioi (0 : ℝ), δ ^ 2 * u μ :=
        setIntegral_mono_on (aux_sym_8488.sub (aux_sym_5959.const_mul 2)) (aux_sym_6253.const_mul _) measurableSet_Ioi hbound
    _ = g.K * g.η * δ ^ 2 := by
        rw [integral_const_mul, h_step_53755]
        ring

theorem le_of_measurable_nnreal_lem_3 {g : aux_sym_6503} {n : ℕ} {a a' : ℕ → ℝ → ℝ≥0} (ha : ∀ m, Measurable (a m))
    (ha' : ∀ m, Measurable (a' m)) (ht : g.AuxNs4445 a) (ht' : g.AuxNs4445 a') (h1 : ∀ m μ, a m μ ≤ 1)
    (h_step_48525 : ∀ m μ, a' m μ ≤ 1) {δ : ℝ} (hδ : ∀ m μ, |(a m μ : ℝ) - a' m μ| ≤ δ) :
    integralNnrealFinsetDef n a a + integralNnrealFinsetDef n a' a' - 2 * integralNnrealFinsetDef n a a' ≤ n * g.K * g.η * δ ^ 2 := by
  unfold integralNnrealFinsetDef
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  calc ∑ m ∈ Finset.range n, ((∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ) +
          (∫ μ in Set.Ioi (0 : ℝ), (a' m μ : ℝ) * a' m μ / μ) -
          2 * ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a' m μ / μ)
      ≤ ∑ _m ∈ Finset.range n, (g.K * g.η * δ ^ 2 : ℝ) :=
        Finset.sum_le_sum fun m _ => integral_le_of_measurable_nnreal_lem_3 ha ha' ht ht' h1 h_step_48525 hδ m
    _ = n * g.K * g.η * δ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

theorem dist_le_of_zmod_nnreal_lem_14 (w : AuxNs1686) {sc : AuxStruct286} {q : ℕ} [NeZero q] {a a' : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc q a)
    (J' : w.AuxNs3805 sc q a') {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) :
    dist (J.Y X) (J'.Y X) ^ 2 ≤
      integralNnrealFinsetDef sc.n a a + integralNnrealFinsetDef sc.n a' a' - 2 * integralNnrealFinsetDef sc.n a a' + 400 * sc.e * sc.T := by
  rw [aux_sym_10020.dist_lem]
  have h1 := abs_le.1 (J.le_of_nnreal_lem_24 w hX)
  have h2 := abs_le.1 (J'.le_of_nnreal_lem_24 w hX)
  have h3 := abs_le.1 (J.aux_le_lem_3977 w J' hX)
  have he := sc.aux_sym_1729
  have hT := sc.aux_sym_5686
  nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end aux_sym_10207.AuxNs3800

end
