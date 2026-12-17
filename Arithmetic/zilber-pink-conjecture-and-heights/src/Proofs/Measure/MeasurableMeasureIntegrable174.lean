module
public import Proofs.Measure.MeasureIntegralGalois24
public import Proofs.Matrix.MatrixDetIdealLe5
public import Proofs.Measure.MeasurableMeasureIntegrableMem9

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs795
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasurableMeasureNs50

theorem integrable_of_alg_hom_option_lem {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
    {N : ℕ} [NeZero N] {aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] (aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014)
    (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) (m : ℕ) :
    IntegrableOn (fun μ : ℝ => (aux_sym_7877.b i m μ : ℝ) / μ) (Set.Ioi 0) := by
  have hβ : 0 < g.β := g.fld_2271
  set C : ℝ := (aux_sym_7877.aux_sym_998.toNNReal : ℝ) with hC
  have aux_sym_9176 : 0 ≤ C := NNReal.coe_nonneg _
  have hg : Integrable ((Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ : ℝ => C / g.β)) :=
    (continuous_const.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hmeas : Measurable fun μ : ℝ => (aux_sym_7877.b i m μ : ℝ) / μ :=
    ((measurable_const.mul ((aux_sym_7877.aux_sym_3831 i).1 m)).coe_nnreal_real).div measurable_id
  refine (hg.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun μ => ?_)).integrableOn
  have h_step_23268 : (aux_sym_7877.b i m μ : ℝ) = C * aux_sym_7877.a i m μ := by simp [AuxNs4655.b, hC]
  by_cases hμ : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_div]
    have hμ0 : 0 < μ := lt_trans hβ hμ.1
    rw [abs_of_pos hμ0, abs_of_nonneg (NNReal.coe_nonneg _), div_le_div_iff₀ hμ0 hβ, h_step_23268]
    have aux_sym_4153 : (aux_sym_7877.a i m μ : ℝ) ≤ 1 := by exact_mod_cast aux_sym_7877.le_one i m μ
    have ha0 : (0 : ℝ) ≤ aux_sym_7877.a i m μ := NNReal.coe_nonneg _
    have h1 : (aux_sym_7877.a i m μ : ℝ) * g.β ≤ 1 * μ := mul_le_mul aux_sym_4153 hμ.1.le hβ.le zero_le_one
    nlinarith [mul_le_mul_of_nonneg_left h1 aux_sym_9176]
  · have h0 : aux_sym_7877.a i m μ = 0 := g.eq_zero_of_exp_nnreal_lem (aux_sym_7877.fld_2634 i) m hμ
    rw [h_step_23268, h0, NNReal.coe_zero, mul_zero, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => div_nonneg aux_sym_9176 hβ.le) _

end MeasurableMeasureNs50

theorem finset_le_lem_11 {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
    {N : ℕ} [NeZero N] {aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] (aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014)
    (h_step_5902 : 0 < aux_sym_7877.aux_sym_998) {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi) (h_step_3053 : aux_sym_7877.AuxNs6111 lo hi) :
    hi * nnrealSumDef_11 sc.n aux_sym_7877.b ≤
      aux_sym_7877.aux_decl_973 hi ((Finset.univ.erase aux_sym_7877.j).map Function.Embedding.inr) - aux_sym_7877.D₁ +
        hi / lo * aux_sym_7877.aux_decl_973 lo (Finset.univ.map Function.Embedding.inl) := by
  classical
  have h_step_25814 : ∀ i m μ, (aux_sym_7877.b i m μ : ℝ) = (aux_sym_7877.aux_sym_998.toNNReal : ℝ) * aux_sym_7877.a i m μ := fun i m μ => by
    simp [AuxNs4655.b]
  have hd : ∀ m μ, ((aux_sym_7877.b (none, aux_sym_7877.τ) m μ : ℝ) - aux_sym_7877.b (some (.inr aux_sym_7877.j), aux_sym_7877.τ) m μ) ≠ 0 →
      lo ≤ μ ∧ μ ≤ hi := by
    intro m μ h
    refine h_step_3053 m μ fun h' => h ?_
    rw [h_step_25814, h_step_25814, ← mul_sub, h', mul_zero]
  have hint := fun i m => MeasurableMeasureNs50.integrable_of_alg_hom_option_lem aux_sym_7877 i m
  have h_step_17959 : ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((aux_sym_7877.b (none, aux_sym_7877.τ) m μ : ℝ) - aux_sym_7877.b (some (.inr aux_sym_7877.j), aux_sym_7877.τ) m μ) * min hi μ / μ) = aux_sym_7877.D₁ := by
    unfold AuxNs4655.D₁ integralNnrealFinsetDef_2
    refine Finset.sum_congr rfl fun m _ => ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    have hμ0 : (0 : ℝ) < μ := hμ
    by_cases h : ((aux_sym_7877.b (none, aux_sym_7877.τ) m μ : ℝ) - aux_sym_7877.b (some (.inr aux_sym_7877.j), aux_sym_7877.τ) m μ) = 0
    · simp only [h, zero_mul, zero_div]
    · rw [min_eq_right (hd m μ h).2, mul_div_assoc, div_self hμ0.ne', mul_one]
  have h_step_2243 : ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((aux_sym_7877.b (none, aux_sym_7877.τ) m μ : ℝ) - aux_sym_7877.b (some (.inr aux_sym_7877.j), aux_sym_7877.τ) m μ) * min lo μ / μ) =
      lo * (integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b (none, aux_sym_7877.τ)) - integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b (some (.inr aux_sym_7877.j), aux_sym_7877.τ))) := by
    unfold integralNnrealFinsetDef_3
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← integral_sub (hint _ m) (hint _ m), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    rw [← sub_div]
    by_cases h : ((aux_sym_7877.b (none, aux_sym_7877.τ) m μ : ℝ) - aux_sym_7877.b (some (.inr aux_sym_7877.j), aux_sym_7877.τ) m μ) = 0
    · simp only [h, zero_mul, zero_div, mul_zero]
    · rw [min_eq_left (hd m μ h).1]
      ring
  have h_step_48528 : aux_sym_7877.aux_decl_973 hi ((Finset.univ.erase aux_sym_7877.j).map Function.Embedding.inr) - aux_sym_7877.D₁ =
      hi * ∑ τ', integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b (some (.inr aux_sym_7877.j), τ')) +
        hi * ∑ b' ∈ Finset.univ.erase aux_sym_7877.j, ∑ τ', integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b (some (.inr b'), τ')) := by
    unfold AuxNs4655.aux_decl_973
    rw [h_step_17959, Finset.sum_map]
    simp only [Function.Embedding.inr_apply]
    ring
  have hq : hi / lo * lo = hi := div_mul_cancel₀ hi hlo.ne'
  have h_step_46622 : hi / lo * aux_sym_7877.aux_decl_973 lo (Finset.univ.map Function.Embedding.inl) =
      hi * ∑ τ', integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b (some (.inr aux_sym_7877.j), τ')) +
        hi * (integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b (none, aux_sym_7877.τ)) - integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b (some (.inr aux_sym_7877.j), aux_sym_7877.τ))) +
        hi * ∑ a', ∑ τ', integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b (some (.inl a'), τ')) := by
    unfold AuxNs4655.aux_decl_973
    rw [h_step_2243, Finset.sum_map]
    simp only [Function.Embedding.inl_apply]
    linear_combination (∑ τ', integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b (some (.inr aux_sym_7877.j), τ')) +
        (integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b (none, aux_sym_7877.τ)) - integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b (some (.inr aux_sym_7877.j), aux_sym_7877.τ))) +
        ∑ a', ∑ τ', integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b (some (.inl a'), τ'))) * hq
  have hsplit : ∑ b', ∑ τ', integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b (some (.inr b'), τ')) =
      ∑ τ', integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b (some (.inr aux_sym_7877.j), τ')) +
        ∑ b' ∈ Finset.univ.erase aux_sym_7877.j, ∑ τ', integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b (some (.inr b'), τ')) :=
    (Finset.add_sum_erase Finset.univ (fun b' => ∑ τ', integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b (some (.inr b'), τ')))
      (Finset.mem_univ aux_sym_7877.j)).symm
  have h_step_42243 : nnrealSumDef_11 sc.n aux_sym_7877.b =
      ∑ τ', integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b (none, τ')) + ∑ a', ∑ τ', integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b (some (.inl a'), τ')) +
        (∑ τ', integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b (some (.inr aux_sym_7877.j), τ')) +
          ∑ b' ∈ Finset.univ.erase aux_sym_7877.j, ∑ τ', integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b (some (.inr b'), τ'))) := by
    unfold nnrealSumDef_11
    simp only [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type]
    linarith [hsplit]
  have h_step_39589 : ∑ τ', integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b (none, τ')) = integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b (none, aux_sym_7877.τ)) +
      ∑ τ' ∈ Finset.univ.erase aux_sym_7877.τ, integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b (some (.inr aux_sym_7877.j), τ')) := by
    rw [← Finset.add_sum_erase Finset.univ (fun τ' => integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b (none, τ')))
      (Finset.mem_univ aux_sym_7877.τ)]
    congr 1
    refine Finset.sum_congr rfl fun τ' hτ' => ?_
    have h := aux_sym_7877.eq τ' (Finset.ne_of_mem_erase hτ')
    have hb : aux_sym_7877.b (none, τ') = aux_sym_7877.b (some (.inr aux_sym_7877.j), τ') := by
      funext m μ
      show aux_sym_7877.aux_sym_998.toNNReal * aux_sym_7877.a (none, τ') m μ = aux_sym_7877.aux_sym_998.toNNReal * aux_sym_7877.a (some (.inr aux_sym_7877.j), τ') m μ
      rw [h]
    exact congrArg (integralNnrealFinsetDef_3 sc.n) hb
  have h_step_38246 : ∑ τ', integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b (some (.inr aux_sym_7877.j), τ')) =
      integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b (some (.inr aux_sym_7877.j), aux_sym_7877.τ)) +
        ∑ τ' ∈ Finset.univ.erase aux_sym_7877.τ, integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b (some (.inr aux_sym_7877.j), τ')) :=
    (Finset.add_sum_erase Finset.univ (fun τ' => integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b (some (.inr aux_sym_7877.j), τ')))
      (Finset.mem_univ aux_sym_7877.τ)).symm
  refine le_of_eq ?_
  linear_combination hi * h_step_42243 - h_step_48528 - h_step_46622 + hi * h_step_39589 - hi * h_step_38246

end aux_sym_9833.Field.AuxNs305.AuxNs795
