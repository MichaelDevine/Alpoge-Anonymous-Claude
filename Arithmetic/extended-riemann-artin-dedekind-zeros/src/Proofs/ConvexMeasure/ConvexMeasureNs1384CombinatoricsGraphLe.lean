module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure650
public import Proofs.CoreArithmetic.CoreArithmeticNs2200ConvexMeasureNs1330
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureNs1776

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1384

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

theorem combinatorics_graph_le_lem_1604 (sc : CoreArithmeticNs3364) : sc.lo ≤ sc.Y := by
  have coeff_ne_zero_of_val_lem : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have h1 := sc.ω.artin_galois_eq_of_sum_lem_26
    rw [h0, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P, hP⟩ := coeff_ne_zero_of_val_lem
  exact (sc.computable_exists_lem_38 P hP).1.trans (sc.computable_exists_lem_38 P hP).2

theorem log_lt_of_exp_lem_2 {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) {i : ℕ}
    (hμ : μ ∈ Set.Ioc (h * Real.exp (i * η)) (h * Real.exp ((i + 1) * η))) :
    0 < μ ∧ ⌈Real.log (μ / h) / η⌉ - 1 = (i : ℤ) := by
  obtain ⟨h1, h2⟩ := hμ
  have h_lt_hyp_1674 : 0 < μ := lt_trans (by positivity) h1
  refine ⟨h_lt_hyp_1674, ?_⟩
  have hq : 0 < μ / h := div_pos h_lt_hyp_1674 hh
  have l1 : (i : ℝ) * η < Real.log (μ / h) := by
    rw [Real.lt_log_iff_exp_lt hq, lt_div_iff₀ hh]
    linarith [mul_comm h (Real.exp (i * η))]
  have sqrtNormIntegralDef : Real.log (μ / h) ≤ ((i : ℝ) + 1) * η := by
    rw [Real.log_le_iff_le_exp hq, div_le_iff₀ hh]
    linarith [mul_comm h (Real.exp ((i + 1) * η))]
  have a1 : (i : ℝ) < Real.log (μ / h) / η := by rw [lt_div_iff₀ hη]; exact l1
  have a2 : Real.log (μ / h) / η ≤ (i : ℝ) + 1 := by rw [div_le_iff₀ hη]; exact sqrtNormIntegralDef
  have hc : ⌈Real.log (μ / h) / η⌉ = (i : ℤ) + 1 := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  omega

theorem log_exp_mem_lem {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ)
    (hk : 0 ≤ ⌈Real.log (μ / h) / η⌉ - 1) :
    μ ∈ Set.Ioc (h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1).toNat : ℕ) * η))
      (h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1).toNat : ℕ) + 1) * η)) := by
  have hc : (((⌈Real.log (μ / h) / η⌉ - 1).toNat : ℕ) : ℝ) = ((⌈Real.log (μ / h) / η⌉ : ℤ) : ℝ) - 1 := by
    have h1 : (((⌈Real.log (μ / h) / η⌉ - 1).toNat : ℕ) : ℤ) = ⌈Real.log (μ / h) / η⌉ - 1 :=
      Int.toNat_of_nonneg hk
    exact_mod_cast h1
  rw [hc]
  have c1 := Int.ceil_lt_add_one (Real.log (μ / h) / η)
  have c2 := Int.le_ceil (Real.log (μ / h) / η)
  have hq : 0 < μ / h := div_pos hμ hh
  have l1 : ((⌈Real.log (μ / h) / η⌉ : ℝ) - 1) * η < Real.log (μ / h) := by
    have h3 : ((⌈Real.log (μ / h) / η⌉ : ℝ) - 1) < Real.log (μ / h) / η := by linarith
    rwa [lt_div_iff₀ hη] at h3
  have sqrtNormIntegralDef : Real.log (μ / h) ≤ ((⌈Real.log (μ / h) / η⌉ : ℝ) - 1 + 1) * η := by
    have h3 : Real.log (μ / h) / η ≤ ((⌈Real.log (μ / h) / η⌉ : ℝ) - 1 + 1) := by linarith
    rwa [div_le_iff₀ hη] at h3
  constructor
  · have h4 := (Real.lt_log_iff_exp_lt hq).1 l1
    rw [lt_div_iff₀ hh] at h4
    linarith [mul_comm h (Real.exp (((⌈Real.log (μ / h) / η⌉ : ℝ) - 1) * η))]
  · have h4 := (Real.log_le_iff_le_exp hq).1 sqrtNormIntegralDef
    rw [div_le_iff₀ hh] at h4
    linarith [mul_comm h (Real.exp (((⌈Real.log (μ / h) / η⌉ : ℝ) - 1 + 1) * η))]

theorem convex_measure_exists_lem_166 {h η : ℝ} {P : AbelianHeightsNs136} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.ConvexMeasureSitesNs2 m k₀ k₁) (hk₀ : 0 ≤ k₀)
    (g : CoreArithmeticNs2422) (h_lt_hyp_672 : g.β = h) (h_mem_hyp_2110 : g.η = η) {j : ℕ} {μ : ℝ} (coeff_ne_zero_of_val_lem : P.convex_measure_eq_lem_2594 h η j μ ≠ 0) :
    ∃ i ∈ Finset.Ico 0 (0 + k₁.toNat), μ ∈ g.absDef_114 i := by
  have hh : 0 < h := h_lt_hyp_672 ▸ g.val_fld_5168
  have hη : 0 < η := h_mem_hyp_2110 ▸ g.val_fld_6058
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594 at coeff_ne_zero_of_val_lem
  split_ifs at coeff_ne_zero_of_val_lem with hμ
  · obtain ⟨h1, h2⟩ := hP.2.2.2 _ _ coeff_ne_zero_of_val_lem
    refine ⟨(⌈Real.log (μ / h) / η⌉ - 1).toNat, ?_, ?_⟩
    · simp only [Finset.mem_Ico, zero_add]
      omega
    · unfold CoreArithmeticNs2422.absDef_114
      rw [h_lt_hyp_672, h_mem_hyp_2110]
      exact log_exp_mem_lem hh hη hμ (by omega)
  · exact absurd rfl coeff_ne_zero_of_val_lem

theorem convex_measure_prop_lem_36 {h η : ℝ} {P : AbelianHeightsNs136} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.ConvexMeasureSitesNs2 m k₀ k₁) (hk₀ : 0 ≤ k₀)
    (g : CoreArithmeticNs2422) (h_lt_hyp_672 : g.β = h) (h_mem_hyp_2110 : g.η = η) (h_step_hyp_21130 : g.K = k₁.toNat) : g.CoreArithmeticNs2604 (P.convex_measure_eq_lem_2594 h η) := by
  have hh : 0 < h := h_lt_hyp_672 ▸ g.val_fld_5168
  have hη : 0 < η := h_mem_hyp_2110 ▸ g.val_fld_6058
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hoff => ?_⟩
  · unfold CoreArithmeticNs2422.absDef_114 at hμ hμ'
    rw [h_lt_hyp_672, h_mem_hyp_2110] at hμ hμ'
    obtain ⟨p1, e1⟩ := log_lt_of_exp_lem_2 hh hη hμ
    obtain ⟨p2, e2⟩ := log_lt_of_exp_lem_2 hh hη hμ'
    unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
    simp only [p1, p2, ↓reduceIte, e1, e2]
  · by_contra coeff_ne_zero_of_val_lem
    obtain ⟨i, hi, hmem⟩ := convex_measure_exists_lem_166 hP hk₀ g h_lt_hyp_672 h_mem_hyp_2110 coeff_ne_zero_of_val_lem
    simp only [Finset.mem_Ico, zero_add] at hi
    exact hoff i (h_step_hyp_21130 ▸ hi.2) hmem

theorem convex_measure_le_lem_3178 {h η : ℝ} {P : AbelianHeightsNs136} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.ConvexMeasureSitesNs2 m k₀ k₁) :
    ConvexMeasureNs1910 m (P.convex_measure_eq_lem_2594 h η) ∧ ∀ j μ, P.convex_measure_eq_lem_2594 h η j μ ≤ 1 := by
  have hle : ∀ j μ, P.convex_measure_eq_lem_2594 h η j μ ≤ 1 := by
    intro j μ
    unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
    split_ifs
    · exact hP.2.1 _ _
    · exact zero_le_one
  refine ⟨⟨fun j => ?_, ⟨1, hle⟩, fun j μ => ?_, fun j hj => ?_⟩, hle⟩
  · unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact (measurable_of_countable fun z : ℤ => P j (z - 1)).comp
      (((Real.measurable_log.comp (measurable_id.div_const h)).div_const η).ceil)
  · unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
    split_ifs
    · exact hP.1 _ (Nat.le_succ j)
    · exact le_rfl
  · funext μ
    unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
    split_ifs
    · exact hP.2.2.1 _ _ hj
    · rfl

theorem convex_measure_prop_lem_1774 {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {h η : ℝ}
    {A : ℝ≥0} {f : σ → ℤ → ℕ} (hA1 : 1 / 2 ≤ A) (hA2 : A ≤ 1)
    (matrix_linear_eq_lem_8968 : ∀ π j, f (e.lo π) j ≤ f (e.up π) j ∧ f (e.up π) j ≤ f (e.lo π) j + 1) :
    PolynomialRingsNs34.IsConvexMeasureLePred78 e (convexMeasureDef_770 h η (convexMeasureDef_650 A f)) := by
  have h_step_hyp_56554 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hA1
  intro π j μ
  simp only [convexMeasureDef_770, convexMeasureDef_650, convexMeasureDef_692, AbelianHeightsNs136.convex_measure_eq_lem_2594, AbelianHeightsNs136.IsCoreArithmeticLtPred22]
  by_cases h0 : 0 < μ
  · simp only [h0, ↓reduceIte]
    obtain ⟨p1, p2⟩ := matrix_linear_eq_lem_8968 π (⌈Real.log (μ / h) / η⌉ - 1)
    generalize f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) = a at p1 p2 ⊢
    generalize f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1) = b at p1 p2 ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · split_ifs <;> first | omega | simp
    · split_ifs <;> first | omega | simp
    · split_ifs <;> simp [hA2]
    · split_ifs <;> first | omega | (simp; done) | (simp; right; linarith)
  · simp [h0]

end ArtinDedekindLSeries.ConvexMeasureNs1384
