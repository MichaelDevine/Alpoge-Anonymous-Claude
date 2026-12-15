module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticEq
public import Proofs.ArtinGalois.ArtinGaloisNs162MatrixEq1402
public import Proofs.ConvexMeasure.ConvexMeasureNs456LogExp
public import Proofs.ArtinGalois.ArtinGaloisNs146ArtinGaloisLe

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs414

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ConvexMeasureNs1336

theorem measurable_abs_sum_le_lem (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) : Measurable (coreArithmeticDef_2130 η ψ s) := by
  unfold coreArithmeticDef_2130
  refine Measurable.ite (measurableSet_le measurable_const measurable_id) ?_ measurable_const
  exact measurable_from_nat.comp (Nat.measurable_floor.comp ((measurable_id.sub_const _).div_const _))

theorem integrable_exp_eq_of_measurable_lem {f : ℝ → ℝ} (hf : Measurable f) {n : ℝ} (h0 : ∀ u, 0 ≤ f u)
    (hn : ∀ u, f u ≤ n) (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun u => f u ^ k * Real.exp (-u)) MeasureTheory.volume a b := by
  have hc : IntervalIntegrable (fun u => n ^ k * Real.exp (-u)) MeasureTheory.volume a b :=
    (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable a b
  refine hc.mono_fun' ((hf.pow_const k).mul (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun u => ?_
  show ‖f u ^ k * Real.exp (-u)‖ ≤ n ^ k * Real.exp (-u)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (h0 u) k) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 u) (hn u) k) (Real.exp_pos _).le

theorem exp_integral_eq_of_measurable_lem_2 {f : ℝ → ℝ} (hf : Measurable f) {n : ℝ} (h0 : ∀ u, 0 ≤ f u) (hn : ∀ u, f u ≤ n)
    (a₀ r l : ℝ) :
    a₀ * ∫ u in (0 : ℝ)..l, (r * f u - f u ^ 2 / 2) * Real.exp (-u) =
      r * a₀ * (∫ u in (0 : ℝ)..l, f u * Real.exp (-u)) - a₀ / 2 * ∫ u in (0 : ℝ)..l, f u ^ 2 * Real.exp (-u) := by
  have core_arithmetic_le_lem_4728 := integrable_exp_eq_of_measurable_lem hf h0 hn 1 0 l
  have core_arithmetic_le_lem_2850 := integrable_exp_eq_of_measurable_lem hf h0 hn 2 0 l
  simp only [pow_one] at core_arithmetic_le_lem_4728
  have e1 : (fun u => (r * f u - f u ^ 2 / 2) * Real.exp (-u)) =
      fun u => r * (f u * Real.exp (-u)) - (1 / 2) * (f u ^ 2 * Real.exp (-u)) := by
    funext u; ring
  rw [e1, intervalIntegral.integral_sub (core_arithmetic_le_lem_4728.const_mul _) (core_arithmetic_le_lem_2850.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

end ConvexMeasureNs1336

theorem log_sum_integral_prop_lem :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ∀ p ∈ R.artinGaloisDef_78, ∀ ν : Fin ArtinGaloisNs846.N,
      (R.r' * ArtinGaloisNs846.a₀ * sumIntegralDef_10 (Real.log ArtinGaloisNs846.x) (R.S (.inl ν)) -
          ArtinGaloisNs846.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log ArtinGaloisNs846.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) - ArtinGaloisNs846.I * ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x ^ (-8 : ℝ) / (4 * (Fintype.card R.ArtinGaloisNs1844 : ℝ)) ≤
        ∑ τ, ∑ j ∈ Finset.range (R.L' p).CoreArithmeticNs2718, (R.L' p).artinGaloisDef_610 * (R.L' p).expDef_24 j *
          ((R.r' : ℝ) * ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S (.inl ν)) τ j : ℝ) - ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S (.inl ν)) τ j : ℝ) * (((R.L' p).flat ArtinGaloisNs846.a₀ (R.S (.inl ν)) τ j : ℝ) - 1) / 2) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, hF⟩ := ArtinGaloisNs1672.core_arithmetic_eq_lem_24 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, hS⟩ := ArtinGaloisNs162.matrix_eq_lem_1402 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₃, hN⟩ := ArtinGaloisNs1490.combinatorics_graph_le_lem_30 (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ (max c₂ c₃), fun h_le_hyp_6298 h_le_hyp_5986 convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  have h1 : c₁ ≤ h_le_hyp_6298 := le_of_max_le_left h_le_hyp_5986
  have h2 : c₂ ≤ h_le_hyp_6298 := le_of_max_le_left (le_of_max_le_right h_le_hyp_5986)
  have h3 : c₃ ≤ h_le_hyp_6298 := le_of_max_le_right (le_of_max_le_right h_le_hyp_5986)
  obtain ⟨x₁, hF'⟩ := hF h_le_hyp_6298 h1 convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₂, hS'⟩ := hS h_le_hyp_6298 h2 convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₃, hN'⟩ := hN h_le_hyp_6298 h3 convexMeasureDef_830 primitiveElementConstant c B
  refine ⟨max (max x₁ x₂) (max x₃ 1), fun ArtinGaloisNs846 R hx p hp ν => ?_⟩
  have hx₁ : x₁ ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx₂ : x₂ ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx₃ : x₃ ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx1 : (1 : ℝ) ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hfl := (hF' ArtinGaloisNs846 R hx₁).1 p (ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ν)
  have hnr : (ArtinGaloisNs846.sc.n : ℝ) ≤ R.r' := by exact_mod_cast (hS' ArtinGaloisNs846 R hx₂).1
  have hnum := hN' ArtinGaloisNs846 R hx₃ p hp
  have hl : 0 ≤ Real.log ArtinGaloisNs846.x := Real.log_nonneg hx1
  set E := R.L' p
  set k : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ν} := ⟨.inl ν, rfl⟩
  have hmeas : ∀ τ, Measurable (R.S (.inl ν) τ) := fun τ =>
    ConvexMeasureNs1336.measurable_abs_sum_le_lem ArtinGaloisNs846.η (fun j => (ArtinGaloisNs846.ψ ν τ j : ℝ)) (ArtinGaloisNs846.start ν)
  have h0 : ∀ τ u, 0 ≤ R.S (.inl ν) τ u := fun τ u => hfl.nonneg k τ u
  have hle : ∀ τ u, R.S (.inl ν) τ u ≤ ArtinGaloisNs846.sc.n := fun τ u => by
    have hs := hfl.sum_le τ u
    have hk' : R.S (.inl ν) τ u ≤ ∑ k' : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ν}, R.S k'.1 τ u :=
      Finset.single_le_sum (f := fun k' : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ν} => R.S k'.1 τ u)
        (fun k' _ => hfl.nonneg k' τ u) (Finset.mem_univ k)
    linarith
  have hcell : ∀ τ, ArtinGaloisNs846.a₀ * ∫ u in (0 : ℝ)..Real.log ArtinGaloisNs846.x,
        ((R.r' : ℝ) * R.S (.inl ν) τ u - R.S (.inl ν) τ u ^ 2 / 2) * Real.exp (-u) ≤
      ∑ j ∈ Finset.range E.CoreArithmeticNs2718, E.artinGaloisDef_610 * E.expDef_24 j *
          ((R.r' : ℝ) * (E.flat ArtinGaloisNs846.a₀ (R.S (.inl ν)) τ j : ℝ) -
            (E.flat ArtinGaloisNs846.a₀ (R.S (.inl ν)) τ j : ℝ) * ((E.flat ArtinGaloisNs846.a₀ (R.S (.inl ν)) τ j : ℝ) - 1) / 2) +
        R.r' * ArtinGaloisNs846.sc.n * ArtinGaloisNs846.a₀ * (2 * (E.N₁ * E.g.η) * Real.log ArtinGaloisNs846.x + (⌈ArtinGaloisNs846.x ^ (a + 3)⌉₊ : ℝ) * E.artinGaloisDef_610 +
          E.CoreArithmeticNs2718 * E.g.η) := fun τ =>
    ConvexMeasureNs456.convex_measure_le_of_measurable_lem_16 hfl k τ hnr hl (hmeas τ)
  have hsplit : ∀ τ, ArtinGaloisNs846.a₀ * ∫ u in (0 : ℝ)..Real.log ArtinGaloisNs846.x,
        ((R.r' : ℝ) * R.S (.inl ν) τ u - R.S (.inl ν) τ u ^ 2 / 2) * Real.exp (-u) =
      R.r' * ArtinGaloisNs846.a₀ * (∫ u in (0 : ℝ)..Real.log ArtinGaloisNs846.x, R.S (.inl ν) τ u * Real.exp (-u)) -
        ArtinGaloisNs846.a₀ / 2 * ∫ u in (0 : ℝ)..Real.log ArtinGaloisNs846.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u) := fun τ =>
    ConvexMeasureNs1336.exp_integral_eq_of_measurable_lem_2 (hmeas τ) (h0 τ) (hle τ) ArtinGaloisNs846.a₀ R.r' (Real.log ArtinGaloisNs846.x)
  clear hF hS hN hF' hS' hN'
  have hsum := Finset.sum_le_sum fun τ (_ : τ ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L))) => hcell τ
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hlhs : ∑ τ, ArtinGaloisNs846.a₀ * ∫ u in (0 : ℝ)..Real.log ArtinGaloisNs846.x,
        ((R.r' : ℝ) * R.S (.inl ν) τ u - R.S (.inl ν) τ u ^ 2 / 2) * Real.exp (-u) =
      R.r' * ArtinGaloisNs846.a₀ * sumIntegralDef_10 (Real.log ArtinGaloisNs846.x) (R.S (.inl ν)) -
        ArtinGaloisNs846.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log ArtinGaloisNs846.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u) := by
    rw [Finset.sum_congr rfl fun τ _ => hsplit τ, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rfl
  rw [hlhs] at hsum
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs414

end
