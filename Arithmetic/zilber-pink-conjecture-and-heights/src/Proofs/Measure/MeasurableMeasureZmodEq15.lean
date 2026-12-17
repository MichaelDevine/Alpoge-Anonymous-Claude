module
public import Proofs.Measure.MeasurableMeasureZmod64
public import Proofs.Measure.MeasureZmodPrimeLe83
public import Proofs.Measure.MeasurableMeasurePrimeEq8
public import Proofs.Topology.FilterContinuousDistEqZero2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs4630
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {U : Set ℝ} {N : Finset (OnePoint (ZMod p))}

theorem nnreal_card_eq_lem_4 (hk : 3 ≤ N.card) : (N.card : ℝ≥0)⁻¹ * N.card = 1 :=
  inv_mul_cancel₀ (by exact_mod_cast (show N.card ≠ 0 by omega))

theorem aux_le_lem_5225 (hk : 3 ≤ N.card) : (N.card : ℝ≥0)⁻¹ ≤ 1 := by
  have h1 : (1 : ℝ≥0) ≤ N.card := by exact_mod_cast (show 1 ≤ N.card by omega)
  calc (N.card : ℝ≥0)⁻¹ = (N.card : ℝ≥0)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (N.card : ℝ≥0)⁻¹ * N.card := by gcongr
    _ = 1 := nnreal_card_eq_lem_4 hk

theorem nnreal_card_le_lem_2 (hk : 3 ≤ N.card) : (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := by
  have h3 : (3 : ℝ≥0) ≤ N.card := by exact_mod_cast hk
  have h : (N.card : ℝ≥0)⁻¹ * 3 ≤ 1 := by
    calc (N.card : ℝ≥0)⁻¹ * 3 ≤ (N.card : ℝ≥0)⁻¹ * N.card := by gcongr
      _ = 1 := nnreal_card_eq_lem_4 hk
  apply le_tsub_of_add_le_right
  calc (N.card : ℝ≥0)⁻¹ + (N.card : ℝ≥0)⁻¹ ≤ (N.card : ℝ≥0)⁻¹ * 3 := by
        rw [mul_comm, show (3 : ℝ≥0) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
        exact le_add_of_nonneg_right zero_le'
    _ ≤ 1 := h

theorem aux_le_lem_8513 {m : ℕ} {f g : ℕ → ℝ → ℝ≥0} {x₀ x₁ y₀ y₁ : ℝ≥0}
    (hf : ∀ i, f i = (if i < m then x₀ else if i = m then x₁ else 0 : ℝ≥0) • aux_sym_9676 U)
    (hg : ∀ i, g i = (if i < m then y₀ else if i = m then y₁ else 0 : ℝ≥0) • aux_sym_9676 U) (h₀ : x₀ ≤ y₀) (h₁ : x₁ ≤ y₁) :
    ∀ i μ, f i μ ≤ g i μ := by
  intro i μ
  rw [hf, hg, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  split_ifs
  · exact h₀
  · exact h₁
  · exact le_rfl

variable {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n m : ℕ} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

theorem nnreal_card_of_measurable_lem_2 (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (v : OnePoint (ZMod p)) :
    aux_sym_6129 (zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v)
             (zmodNnrealDef_14 S n (nnrealDef_63 U m (N.card : ℝ≥0)⁻¹) (nnrealDef_76 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v) =
      (2 * m + 1 - (N.card : ℝ)⁻¹) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) := by
  have aux_sym_3785 := aux_le_lem_5225 hk
  have hb := of_measurable_nnreal_lem hU hUI hm 1 le_rfl (nnreal_lt_lem_24 (U := U) m)
  have he := of_measurable_nnreal_lem hU hUI hm 0 (zero_le') (nnreal_lt_lem_15 (U := U) m)
  have hB := of_measurable_nnreal_lem hU hUI hm (1 - (N.card : ℝ≥0)⁻¹) tsub_le_self (nnreal_lt_lem_26 (U := U) m _)
  have h_step_42058 := of_measurable_nnreal_lem hU hUI hm (N.card : ℝ≥0)⁻¹ aux_sym_3785 (nnreal_lt_lem_20 (U := U) m _)
  have h1 := aux_le_lem_8513 (nnreal_lt_lem_15 (U := U) m) (nnreal_lt_lem_24 (U := U) m) le_rfl (zero_le')
  have h2 := aux_le_lem_8513 (nnreal_lt_lem_20 (U := U) m (N.card : ℝ≥0)⁻¹) (nnreal_lt_lem_26 (U := U) m _) le_rfl (nnreal_card_le_lem_2 hk)
  rw [eq_of_zmod_lem_341 S hb hB he h_step_42058 (fun i μ _ => h1 i μ) (fun i μ _ => h2 i μ) hE,
    finset_sum_of_nnreal_lem hUI n _ _ (nnreal_lt_lem_24 m) (nnreal_lt_lem_26 m _), finset_sum_of_nnreal_lem hUI n _ _ (nnreal_lt_lem_15 m) (nnreal_lt_lem_20 m _),
    nnreal_finset_lt_lem hm, nnreal_finset_lt_lem hm, NNReal.coe_sub aux_sym_3785]
  push_cast
  ring

theorem nnreal_card_of_measurable_lem_4 (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (s : OnePoint (ZMod p)) :
    aux_sym_2804 (zmodNnrealDef_14 S n (nnrealDef_63 U m (N.card : ℝ≥0)⁻¹) (nnrealDef_76 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) ^ 2 =
      (2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) := by
  have aux_sym_3785 := aux_le_lem_5225 hk
  have hB := of_measurable_nnreal_lem hU hUI hm (1 - (N.card : ℝ≥0)⁻¹) tsub_le_self (nnreal_lt_lem_26 (U := U) m _)
  have h_step_42058 := of_measurable_nnreal_lem hU hUI hm (N.card : ℝ≥0)⁻¹ aux_sym_3785 (nnreal_lt_lem_20 (U := U) m _)
  have h2 := aux_le_lem_8513 (nnreal_lt_lem_20 (U := U) m (N.card : ℝ≥0)⁻¹) (nnreal_lt_lem_26 (U := U) m _) le_rfl (nnreal_card_le_lem_2 hk)
  rw [← aux_sym_2604, eq_of_zmod_lem_341 S hB hB h_step_42058 h_step_42058 (fun i μ _ => h2 i μ) (fun i μ _ => h2 i μ) hE,
    finset_sum_of_nnreal_lem hUI n _ _ (nnreal_lt_lem_26 m _) (nnreal_lt_lem_26 m _), finset_sum_of_nnreal_lem hUI n _ _ (nnreal_lt_lem_20 m _) (nnreal_lt_lem_20 m _),
    nnreal_finset_lt_lem hm, nnreal_finset_lt_lem hm, NNReal.coe_sub aux_sym_3785]
  push_cast
  ring

theorem nnreal_card_eq_of_measurable_lem (hW : auxDef_5356) (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (v : OnePoint (ZMod p)) :
    (aux_sym_8794 N fun v => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v).aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p v) = (N.card : ℝ≥0) • zmodNnrealDef_14 S n (nnrealDef_63 U m (N.card : ℝ≥0)⁻¹) (nnrealDef_76 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v := by
  rw [eq_of_zmod_lem_134, nnreal_card_of_measurable_lem S hW hU hUI hm hk hE v]

theorem card_eq_of_measurable_lem (hW : auxDef_5356) (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) :
    aux_sym_2804 (aux_sym_8794 N fun v => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v) ^ 2 = (N.card : ℝ) ^ 2 *
      ((2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)) := by
  rw [← AuxNs4528.aux_eq_lem_8989 _ (aux_sym_138 (K := aux_sym_7932 p) p ((0 : ZMod p) : OnePoint (ZMod p))), nnreal_card_eq_of_measurable_lem S hW hU hUI hm hk hE,
    aux_eq_lem_14871, mul_pow, nnreal_card_of_measurable_lem_4 S hU hUI hm hk hE]
  push_cast
  ring

theorem card_le_of_measurable_zmod_lem_6 (hW : auxDef_5356) (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (v : OnePoint (ZMod p)) :
    AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v) (aux_sym_8794 N fun v => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v) ≤
      (N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)) := by
  refine (AuxNs4528.aux_le_lem_9326 _ _ _).trans (le_of_eq ?_)
  rw [nnreal_card_eq_of_measurable_lem S hW hU hUI hm hk hE, eq_of_nnreal_lem_359, nnreal_card_of_measurable_lem_2 S hU hUI hm hk hE]
  push_cast
  ring

theorem sum_eq_lem_498 :
    (aux_sym_8794 N fun v => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v).aux_sym_92 = ∑ v ∈ N, AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v) (aux_sym_8794 N fun v => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v) - aux_sym_2804 (aux_sym_8794 N fun v => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v) ^ 2 := by
  have h := (of_zmod_lem_193 N fun v => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v).eq
  unfold AuxNs4528.AuxNs6552 at h
  rw [Finset.sum_map] at h
  simp only [AuxNs5099.eq_of_zmod_lem_284] at h
  linarith

end aux_sym_9833.Cone.AuxNs4630
