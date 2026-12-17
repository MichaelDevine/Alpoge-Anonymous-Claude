module
public import Proofs.Measure.MeasureGaloisNumberFieldEq17
public import Proofs.Measure.MeasurableMeasureIntegrableEq32

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2255.MeasureGaloisNs37
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : AuxNs3964 L}

theorem eq_of_alg_hom_lem_286 (x : (L ≃ₐ[ℚ] L) × ℕ) : E.auxDef_12773 (E.auxDef_12773 x) = E.auxDef_12773 x := by
  have hm : 0 < E.m₁ := E.fld_423
  have hq : (E.aux_sym_7328 - 1 - (E.auxDef_12773 x).2) / E.m₁ = 0 := by
    show (E.aux_sym_7328 - 1 - (x.2 + (E.aux_sym_7328 - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁ = 0
    rw [← Nat.sub_sub]
    generalize E.aux_sym_7328 - 1 - x.2 = a
    apply Nat.div_eq_of_lt
    have h1 := Nat.div_add_mod a E.m₁
    have h2 := Nat.mod_lt a hm
    rw [mul_comm] at h1
    generalize a / E.m₁ * E.m₁ = t at h1 ⊢
    omega
  rw [show E.auxDef_12773 (E.auxDef_12773 x) = (E.aux_sym_2504⁻¹ ^ ((E.aux_sym_7328 - 1 - (E.auxDef_12773 x).2) / E.m₁) * (E.auxDef_12773 x).1,
    (E.auxDef_12773 x).2 + (E.aux_sym_7328 - 1 - (E.auxDef_12773 x).2) / E.m₁ * E.m₁) from rfl, hq]
  simp

theorem le_of_alg_hom_lem_17 (F : E.AuxNs6642) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.algHomDef_224 F.σ F.r F.V τ j k ≤ 1 := by
  unfold AuxNs3964.algHomDef_224
  split_ifs
  · have h1 : F.σ k / (E.A : ℝ) ≤ 1 := div_le_one_of_le₀ (F.fld_1136 k) E.A.coe_nonneg
    exact (Real.toNNReal_le_toNNReal h1).trans_eq Real.toNNReal_one
  · exact zero_le_one

theorem aux_le_lem_6811 (F : E.AuxNs6642) : ∀ τ k μ, F.y τ k μ ≤ F.s τ k μ := by
  intro τ k μ
  simp only [AuxNs6642.y, AuxNs6642.s, AuxNs3964.aux_sym_205, Pi.add_apply]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso
    omega
  · exact zero_le
  · exact le_rfl

theorem aux_le_lem_8178 (F : E.AuxNs6642) : ∀ τ k μ, F.aux_sym_5344 τ k μ ≤ F.s τ k μ := by
  intro τ k μ
  simp only [AuxNs6642.aux_sym_5344, AuxNs6642.s, AuxNs3964.aux_sym_8338, AuxNs3964.aux_sym_205]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hc : (τ, j) = F.V ∧ k < F.r
  · have h_step_20869 := hc.2
    have hV : aux_sym_7240 F.V.1 F.V.2 F.r τ j = F.r := by
      unfold aux_sym_7240
      rw [if_pos ⟨congrArg Prod.fst hc.1, congrArg Prod.snd hc.1⟩]
    have h1 := le_of_alg_hom_lem_17 F τ j k
    split_ifs with hk
    · calc E.algHomDef_224 F.σ F.r F.V τ j k * (E.aux_sym_3794 j).indicator 1 μ
          ≤ 1 * (E.aux_sym_3794 j).indicator 1 μ := mul_le_mul_of_nonneg_right h1 (zero_le)
        _ = _ := one_mul _
    · exfalso
      apply hk
      simp only [Pi.add_apply, hV]
      omega
  · have h0 : E.algHomDef_224 F.σ F.r F.V τ j k = 0 := by
      unfold AuxNs3964.algHomDef_224
      rw [if_neg hc]
    rw [h0, zero_mul]
    exact zero_le

theorem aux_sym_8268 (F : E.AuxNs6642) : F.aux_decl_54 = F.aux_sym_5344 + F.c := by
  funext τ k μ
  simp only [AuxNs6642.aux_decl_54, AuxNs6642.aux_sym_5344, AuxNs6642.c, AuxNs3964.aux_sym_8338, Pi.add_apply,
    ← Finset.sum_add_distrib, ← add_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  congr 1
  by_cases h : (τ, j) = F.V
  · have hj' := Finset.mem_range.mp hj
    have hV : E.auxDef_12773 (τ, j) = (τ, j) := by
      rw [h]
      exact eq_of_alg_hom_lem_286 (F.τ, F.i)
    rw [if_pos h, add_zero, AuxNs5495.MeasurableMeasureNs74.lt_of_alg_hom_lem_14]
    simp only [AuxNs3964.algHomDef_224]
    by_cases hk : k < F.r
    · rw [if_pos ⟨hj', hV, hk⟩, if_pos ⟨h, hk⟩]
    · rw [if_neg (fun hc => hk hc.2.2), if_neg (fun hc => hk hc.2)]
  · have h0 : E.algHomDef_224 F.σ F.r F.V τ j k = 0 := by
      simp only [AuxNs3964.algHomDef_224]
      rw [if_neg (fun hc => h hc.1)]
    rw [if_neg h, h0, zero_add]

theorem order (F : E.AuxNs6642) :
    (∀ τ j μ, F.y τ j μ ≤ F.s τ j μ) ∧ (∀ τ j μ, F.aux_sym_5344 τ j μ ≤ F.s τ j μ) ∧ F.aux_decl_54 = F.aux_sym_5344 + F.c :=
  ⟨aux_le_lem_6811 F, aux_le_lem_8178 F, aux_sym_8268 F⟩

end aux_sym_10207.AuxNs3964.AuxNs2255.MeasureGaloisNs37

end
