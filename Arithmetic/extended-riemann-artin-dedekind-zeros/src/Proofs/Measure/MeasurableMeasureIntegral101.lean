module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Galois.GaloisNumberFieldAlgHomLe21
public import Proofs.Galois.GaloisNumberFieldAlgHomLe17
public import Proofs.Measure.MeasurableMeasureIntegral102
public import Proofs.Galois.GaloisNumberFieldAlgHomLe5

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs1123

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasurableMeasureNs80

theorem measurable_lem_16 (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) : Measurable (aux_sym_7892 η ψ s) := by
  unfold aux_sym_7892
  refine Measurable.ite (measurableSet_le measurable_const measurable_id) ?_ measurable_const
  exact measurable_from_nat.comp (Nat.measurable_floor.comp ((measurable_id.sub_const _).div_const _))

theorem measure_exp_of_measurable_lem_3 {f : ℝ → ℝ} (hf : Measurable f) {n : ℝ} (h0 : ∀ u, 0 ≤ f u)
    (hn : ∀ u, f u ≤ n) (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun u => f u ^ k * Real.exp (-u)) MeasureTheory.volume a b := by
  have hc : IntervalIntegrable (fun u => n ^ k * Real.exp (-u)) MeasureTheory.volume a b :=
    (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable a b
  refine hc.mono_fun' ((hf.pow_const k).mul (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun u => ?_
  show ‖f u ^ k * Real.exp (-u)‖ ≤ n ^ k * Real.exp (-u)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (h0 u) k) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 u) (hn u) k) (Real.exp_pos _).le

theorem integral_exp_of_measurable_lem {f : ℝ → ℝ} (hf : Measurable f) {n : ℝ} (h0 : ∀ u, 0 ≤ f u) (hn : ∀ u, f u ≤ n)
    (a₀ r l : ℝ) :
    a₀ * ∫ u in (0 : ℝ)..l, (r * f u - f u ^ 2 / 2) * Real.exp (-u) =
      r * a₀ * (∫ u in (0 : ℝ)..l, f u * Real.exp (-u)) - a₀ / 2 * ∫ u in (0 : ℝ)..l, f u ^ 2 * Real.exp (-u) := by
  have aux_sym_7635 := measure_exp_of_measurable_lem_3 hf h0 hn 1 0 l
  have aux_sym_4725 := measure_exp_of_measurable_lem_3 hf h0 hn 2 0 l
  simp only [pow_one] at aux_sym_7635
  have e1 : (fun u => (r * f u - f u ^ 2 / 2) * Real.exp (-u)) =
      fun u => r * (f u * Real.exp (-u)) - (1 / 2) * (f u ^ 2 * Real.exp (-u)) := by
    funext u; ring
  rw [e1, intervalIntegral.integral_sub (aux_sym_7635.const_mul _) (aux_sym_4725.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

end MeasurableMeasureNs80

theorem integral_exp_le_lem_6 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ p ∈ R.finsetDef_14, ∀ ν : Fin AuxStruct101.N,
      (R.r' * AuxStruct101.a₀ * integralSumDef_3 (Real.log AuxStruct101.x) (R.S (.inl ν)) -
          AuxStruct101.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log AuxStruct101.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) - AuxStruct101.I * AuxStruct101.a₀ * AuxStruct101.x ^ (-8 : ℝ) / (4 * (Fintype.card R.AuxStruct203 : ℝ)) ≤
        ∑ τ, ∑ j ∈ Finset.range (R.L' p).aux_sym_7328, (R.L' p).auxDef_5233 * (R.L' p).expDef_32 j *
          ((R.r' : ℝ) * ((R.L' p).flat AuxStruct101.a₀ (R.S (.inl ν)) τ j : ℝ) - ((R.L' p).flat AuxStruct101.a₀ (R.S (.inl ν)) τ j : ℝ) * (((R.L' p).flat AuxStruct101.a₀ (R.S (.inl ν)) τ j : ℝ) - 1) / 2) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, hF⟩ := AuxNs3715.aux_lem_53 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, hS⟩ := GaloisNumberFieldNs3.aux_sym_5205 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₃, hN⟩ := GaloisNumberFieldNs66.aux_le_lem_107 (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ (max c₂ c₃), fun h_step_22687 h_step_21470 aux_sym_10075 aux_sym_1105 c B => ?_⟩
  have h1 : c₁ ≤ h_step_22687 := le_of_max_le_left h_step_21470
  have h2 : c₂ ≤ h_step_22687 := le_of_max_le_left (le_of_max_le_right h_step_21470)
  have h3 : c₃ ≤ h_step_22687 := le_of_max_le_right (le_of_max_le_right h_step_21470)
  obtain ⟨x₁, hF'⟩ := hF h_step_22687 h1 aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₂, hS'⟩ := hS h_step_22687 h2 aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₃, hN'⟩ := hN h_step_22687 h3 aux_sym_10075 aux_sym_1105 c B
  refine ⟨max (max x₁ x₂) (max x₃ 1), fun AuxStruct101 R hx p hp ν => ?_⟩
  have hx₁ : x₁ ≤ AuxStruct101.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx₂ : x₂ ≤ AuxStruct101.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx₃ : x₃ ≤ AuxStruct101.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx1 : (1 : ℝ) ≤ AuxStruct101.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hfl := (hF' AuxStruct101 R hx₁).1 p (AuxStruct101.aux_sym_7739 ν)
  have hnr : (AuxStruct101.sc.n : ℝ) ≤ R.r' := by exact_mod_cast (hS' AuxStruct101 R hx₂).1
  have hnum := hN' AuxStruct101 R hx₃ p hp
  have hl : 0 ≤ Real.log AuxStruct101.x := Real.log_nonneg hx1
  set E := R.L' p
  set k : {k : R.AuxStruct203 // R.auxDef_8728 k = AuxStruct101.aux_sym_7739 ν} := ⟨.inl ν, rfl⟩
  have hmeas : ∀ τ, Measurable (R.S (.inl ν) τ) := fun τ =>
    MeasurableMeasureNs80.measurable_lem_16 AuxStruct101.η (fun j => (AuxStruct101.ψ ν τ j : ℝ)) (AuxStruct101.start ν)
  have h0 : ∀ τ u, 0 ≤ R.S (.inl ν) τ u := fun τ u => hfl.nonneg k τ u
  have hle : ∀ τ u, R.S (.inl ν) τ u ≤ AuxStruct101.sc.n := fun τ u => by
    have hs := hfl.sum_le τ u
    have hk' : R.S (.inl ν) τ u ≤ ∑ k' : {k : R.AuxStruct203 // R.auxDef_8728 k = AuxStruct101.aux_sym_7739 ν}, R.S k'.1 τ u :=
      Finset.single_le_sum (f := fun k' : {k : R.AuxStruct203 // R.auxDef_8728 k = AuxStruct101.aux_sym_7739 ν} => R.S k'.1 τ u)
        (fun k' _ => hfl.nonneg k' τ u) (Finset.mem_univ k)
    linarith
  have hcell : ∀ τ, AuxStruct101.a₀ * ∫ u in (0 : ℝ)..Real.log AuxStruct101.x,
        ((R.r' : ℝ) * R.S (.inl ν) τ u - R.S (.inl ν) τ u ^ 2 / 2) * Real.exp (-u) ≤
      ∑ j ∈ Finset.range E.aux_sym_7328, E.auxDef_5233 * E.expDef_32 j *
          ((R.r' : ℝ) * (E.flat AuxStruct101.a₀ (R.S (.inl ν)) τ j : ℝ) -
            (E.flat AuxStruct101.a₀ (R.S (.inl ν)) τ j : ℝ) * ((E.flat AuxStruct101.a₀ (R.S (.inl ν)) τ j : ℝ) - 1) / 2) +
        R.r' * AuxStruct101.sc.n * AuxStruct101.a₀ * (2 * (E.N₁ * E.g.η) * Real.log AuxStruct101.x + (⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℝ) * E.auxDef_5233 +
          E.aux_sym_7328 * E.g.η) := fun τ =>
    MeasurableMeasureNs25.aux_le_lem_5037 hfl k τ hnr hl (hmeas τ)
  have hsplit : ∀ τ, AuxStruct101.a₀ * ∫ u in (0 : ℝ)..Real.log AuxStruct101.x,
        ((R.r' : ℝ) * R.S (.inl ν) τ u - R.S (.inl ν) τ u ^ 2 / 2) * Real.exp (-u) =
      R.r' * AuxStruct101.a₀ * (∫ u in (0 : ℝ)..Real.log AuxStruct101.x, R.S (.inl ν) τ u * Real.exp (-u)) -
        AuxStruct101.a₀ / 2 * ∫ u in (0 : ℝ)..Real.log AuxStruct101.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u) := fun τ =>
    MeasurableMeasureNs80.integral_exp_of_measurable_lem (hmeas τ) (h0 τ) (hle τ) AuxStruct101.a₀ R.r' (Real.log AuxStruct101.x)
  clear hF hS hN hF' hS' hN'
  have hsum := Finset.sum_le_sum fun τ (_ : τ ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L))) => hcell τ
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hlhs : ∑ τ, AuxStruct101.a₀ * ∫ u in (0 : ℝ)..Real.log AuxStruct101.x,
        ((R.r' : ℝ) * R.S (.inl ν) τ u - R.S (.inl ν) τ u ^ 2 / 2) * Real.exp (-u) =
      R.r' * AuxStruct101.a₀ * integralSumDef_3 (Real.log AuxStruct101.x) (R.S (.inl ν)) -
        AuxStruct101.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log AuxStruct101.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u) := by
    rw [Finset.sum_congr rfl fun τ _ => hsplit τ, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rfl
  rw [hlhs] at hsum
  linarith

end aux_sym_10207.AuxNs1123

end
