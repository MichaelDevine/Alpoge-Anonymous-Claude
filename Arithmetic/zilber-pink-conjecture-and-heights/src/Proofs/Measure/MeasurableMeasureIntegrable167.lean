module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs17
public import Proofs.Measure.MeasurableMeasureIntegrableMem9

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1601.MeasurableMeasureNs111

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1601

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] {N : ℕ} [NeZero N]
  {aux_sym_4014 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : aux_sym_360 L}
  (D : AuxStruct29 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C p)

theorem integrable_of_alg_hom_option_lem (i : Option (σ₀ ⊕ Unit) × (L ≃ₐ[ℚ] L)) (m : ℕ) :
    IntegrableOn (fun μ : ℝ => (D.aux_sym_7877.b i m μ : ℝ) / μ) (Set.Ioi 0) := by
  have hβ : 0 < g.β := g.fld_2271
  set K : ℝ := (D.aux_sym_7877.aux_sym_998.toNNReal : ℝ) with hK
  have hK0 : 0 ≤ K := NNReal.coe_nonneg _
  have hg : Integrable ((Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ : ℝ => K / g.β)) :=
    (continuous_const.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hmeas : Measurable fun μ : ℝ => (D.aux_sym_7877.b i m μ : ℝ) / μ :=
    ((measurable_const.mul ((D.aux_sym_7877.aux_sym_3831 i).1 m)).coe_nnreal_real).div measurable_id
  refine (hg.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun μ => ?_)).integrableOn
  have h_step_23268 : (D.aux_sym_7877.b i m μ : ℝ) = K * D.aux_sym_7877.a i m μ := by simp [AuxNs4655.b, hK]
  by_cases hμ : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_div]
    have hμ0 : 0 < μ := lt_trans hβ hμ.1
    rw [abs_of_pos hμ0, abs_of_nonneg (NNReal.coe_nonneg _), div_le_div_iff₀ hμ0 hβ, h_step_23268]
    have aux_sym_4153 : (D.aux_sym_7877.a i m μ : ℝ) ≤ 1 := by exact_mod_cast D.aux_sym_7877.le_one i m μ
    have ha0 : (0 : ℝ) ≤ D.aux_sym_7877.a i m μ := NNReal.coe_nonneg _
    have h1 : (D.aux_sym_7877.a i m μ : ℝ) * g.β ≤ 1 * μ := mul_le_mul aux_sym_4153 hμ.1.le hβ.le zero_le_one
    nlinarith [mul_le_mul_of_nonneg_left h1 hK0]
  · have h0 : D.aux_sym_7877.a i m μ = 0 := g.eq_zero_of_exp_nnreal_lem (D.aux_sym_7877.fld_2634 i) m hμ
    rw [h_step_23268, h0, NNReal.coe_zero, mul_zero, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => div_nonneg hK0 hβ.le) _

theorem eq_of_alg_hom_option_lem_3 (i : Option (σ₀ ⊕ Unit) × (L ≃ₐ[ℚ] L)) :
    integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.b i) = D.aux_sym_7877.aux_sym_998 * integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.a i) := by
  have h_step_47831 : 0 ≤ D.aux_sym_7877.aux_sym_998 := le_trans g.fld_2271.le D.aux_sym_7877.fld_529
  unfold integralNnrealFinsetDef_3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
  simp only [AuxNs4655.b, NNReal.coe_mul, Real.coe_toNNReal _ h_step_47831]
  ring

theorem sum_eq_of_finset_lem_157 (A : Finset (σ₀ ⊕ Unit)) :
    D.aux_sym_7877.aux_decl_973 D.lo A = D.lo * ∑ τ', integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.b (none, τ')) +
      D.lo * ∑ γ ∈ A, ∑ τ', integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.b (some γ, τ')) := by
  classical
  have hd : ∀ m μ, ((D.aux_sym_7877.b (none, D.aux_sym_7877.τ) m μ : ℝ) - D.aux_sym_7877.b (some (.inr D.aux_sym_7877.j), D.aux_sym_7877.τ) m μ) ≠ 0 →
      D.lo ≤ μ := by
    intro m μ h
    refine (D.aux_sym_3054 m μ fun h' => h ?_).1
    simp only [AuxNs4655.b, NNReal.coe_mul]
    rw [← mul_sub, h', mul_zero]
  have h_step_26491 : ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((D.aux_sym_7877.b (none, D.aux_sym_7877.τ) m μ : ℝ) - D.aux_sym_7877.b (some (.inr D.aux_sym_7877.j), D.aux_sym_7877.τ) m μ) * min D.lo μ / μ) =
      D.lo * (integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.b (none, D.aux_sym_7877.τ)) - integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.b (some (.inr D.aux_sym_7877.j), D.aux_sym_7877.τ))) := by
    unfold integralNnrealFinsetDef_3
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← integral_sub (integrable_of_alg_hom_option_lem D _ m) (integrable_of_alg_hom_option_lem D _ m), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
    rw [← sub_div]
    by_cases h : ((D.aux_sym_7877.b (none, D.aux_sym_7877.τ) m μ : ℝ) - D.aux_sym_7877.b (some (.inr D.aux_sym_7877.j), D.aux_sym_7877.τ) m μ) = 0
    · simp only [h, zero_mul, zero_div, mul_zero]
    · rw [min_eq_left (hd m μ h)]
      ring
  have hb : ∀ τ', τ' ≠ D.aux_sym_7877.τ → D.aux_sym_7877.b (none, τ') = D.aux_sym_7877.b (some (.inr D.aux_sym_7877.j), τ') := fun τ' h => by
    funext m μ
    show D.aux_sym_7877.aux_sym_998.toNNReal * D.aux_sym_7877.a (none, τ') m μ = D.aux_sym_7877.aux_sym_998.toNNReal * D.aux_sym_7877.a (some (.inr D.aux_sym_7877.j), τ') m μ
    rw [D.aux_sym_7877.eq τ' h]
  have h_step_39589 : ∑ τ', integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.b (none, τ')) = integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.b (none, D.aux_sym_7877.τ)) +
      ∑ τ' ∈ Finset.univ.erase D.aux_sym_7877.τ, integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.b (some (.inr D.aux_sym_7877.j), τ')) := by
    rw [← Finset.add_sum_erase Finset.univ (fun τ' => integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.b (none, τ')))
      (Finset.mem_univ D.aux_sym_7877.τ)]
    congr 1
    exact Finset.sum_congr rfl fun τ' hτ' => by rw [hb τ' (Finset.ne_of_mem_erase hτ')]
  have h_step_38246 : ∑ τ', integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.b (some (.inr D.aux_sym_7877.j), τ')) =
      integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.b (some (.inr D.aux_sym_7877.j), D.aux_sym_7877.τ)) +
        ∑ τ' ∈ Finset.univ.erase D.aux_sym_7877.τ, integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.b (some (.inr D.aux_sym_7877.j), τ')) :=
    (Finset.add_sum_erase Finset.univ (fun τ' => integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.b (some (.inr D.aux_sym_7877.j), τ')))
      (Finset.mem_univ D.aux_sym_7877.τ)).symm
  unfold AuxNs4655.aux_decl_973
  rw [h_step_26491]
  linear_combination D.lo * h_step_38246 - D.lo * h_step_39589

theorem finset_eq_lem_164 : D.aux_sym_7877.aux_decl_973 D.lo (Finset.univ.map Function.Embedding.inl) = D.lo * D.aux_sym_7877.aux_sym_998 * D.aux_sym_1718 := by
  rw [sum_eq_of_finset_lem_157, Finset.sum_map]
  simp only [Function.Embedding.inl_apply, eq_of_alg_hom_option_lem_3, ← Finset.mul_sum]
  unfold AuxStruct29.aux_sym_1718 AuxStruct29.sumDef_92
  ring

theorem aux_eq_lem_12014 : D.aux_sym_7877.aux_decl_973 D.lo ∅ = D.lo * D.aux_sym_7877.aux_sym_998 * D.sumDef_92 := by
  rw [sum_eq_of_finset_lem_157]
  simp only [Finset.sum_empty, mul_zero, add_zero, eq_of_alg_hom_option_lem_3, ← Finset.mul_sum]
  unfold AuxStruct29.sumDef_92
  ring

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1601.MeasurableMeasureNs111
