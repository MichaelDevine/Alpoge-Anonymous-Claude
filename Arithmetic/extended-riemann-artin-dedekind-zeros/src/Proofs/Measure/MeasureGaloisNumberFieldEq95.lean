module

public import Proofs.Measure.MeasureGaloisNumberField221
public import Proofs.Measure.MeasurableMeasureIntegrableEq32
public import Proofs.Measure.MeasurableMeasureGalois3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs3204.AuxNs6324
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

theorem aux_lt_lem_622 (F : E.AuxNs6642) : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.fld_423
  have hq : 0 < (E.aux_sym_7328 - 1 - F.i) / E.m₁ := Nat.div_pos (by have := F.aux_sym_5094; omega) hm
  show F.i < F.i + (E.aux_sym_7328 - 1 - F.i) / E.m₁ * E.m₁
  have h := Nat.mul_pos hq hm
  generalize (E.aux_sym_7328 - 1 - F.i) / E.m₁ * E.m₁ = t at h ⊢
  omega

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

theorem aux_lem_6557 (F : E.AuxNs6642) : aux_sym_4209.aux_sym_7508 E.g F.m F.aux_sym_5344 := by
  unfold AuxNs6642.aux_sym_5344
  refine AuxNs5495.MeasurableMeasureNs74.aux_lem_32151 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · simp only [AuxNs3964.algHomDef_224]
    split_ifs
    · exact (Real.toNNReal_le_toNNReal (div_le_one_of_le₀ (F.fld_1136 k) E.A.coe_nonneg)).trans_eq
        Real.toNNReal_one
    · exact zero_le_one
  · simp only [AuxNs3964.algHomDef_224]
    by_cases hc : (τ, j) = F.V ∧ k + 1 < F.r
    · rw [if_pos hc, if_pos ⟨hc.1, by have := hc.2; omega⟩]
      exact Real.toNNReal_le_toNNReal
        (div_le_div_of_nonneg_right (F.fld_670 (Nat.le_succ k)) E.A.coe_nonneg)
    · rw [if_neg hc]
      exact zero_le
  · simp only [AuxNs3964.algHomDef_224]
    rw [if_neg]
    rintro ⟨_, h⟩
    have := F.r_le
    omega

theorem aux_lem_12328 (F : E.AuxNs6642) : aux_sym_4209.aux_sym_7508 E.g F.m F.c := by
  unfold AuxNs6642.c
  refine AuxNs5495.MeasurableMeasureNs74.aux_lem_32151 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · split_ifs
    · exact zero_le_one
    · exact AuxNs5495.MeasurableMeasureNs74.le_of_alg_hom_lem_36 E F.r (fun _ _ k => F.fld_1136 k) τ j k
  · split_ifs
    · exact le_rfl
    · exact AuxNs5495.MeasurableMeasureNs74.le_of_alg_hom_lem_27 E F.r (fun _ _ => F.fld_670) τ j k
  · split_ifs
    · rfl
    · exact AuxNs5495.MeasurableMeasureNs74.eq_zero_of_alg_hom_lem_14 E _ (F.r_le.trans hk) τ j

theorem aux_sym_2173 (F : E.AuxNs6642) : aux_sym_4209.aux_sym_7508 E.g F.m F.y := by
  refine AuxNs3630.aux_sym_7704 E (fun τ j => ?_)
  simp only [aux_sym_7240]
  split_ifs
  · exact F.aux_sym_1246.trans F.r_le
  · exact Nat.zero_le _

theorem aux_lem_33306 (F : E.AuxNs6642) : aux_sym_4209.aux_sym_7508 E.g F.m F.s := by
  refine AuxNs3630.aux_sym_7704 E (fun τ j => ?_)
  have hV := aux_lt_lem_622 F
  have hf := F.aux_sym_1246
  have hr := F.r_le
  simp only [Pi.add_apply, aux_sym_7240]
  split_ifs with h1 h2 <;> omega

end aux_sym_10207.AuxNs3964.AuxNs3204.AuxNs6324

end
