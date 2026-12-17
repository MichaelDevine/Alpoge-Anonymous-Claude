module
public import Proofs.Measure.MeasurableMeasureIntegrable159

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace aux_sym_9833

open aux_sym_9833.AuxNs38

section
variable {κ : ℕ} {ω : AuxNs26} {g : aux_sym_6503} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA aux_sym_6470 : ℕ → ℕ}

theorem aux_le_lem_8896 (A α : ℕ) (x : ℝ) : 0 ≤ aux_decl_55 A α x ∧ aux_decl_55 A α x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩

theorem aux_eq_zero_lem_1078 (A α : ℕ) : aux_decl_55 A α 0 = 0 := by
  unfold aux_decl_55
  have : (A : ℝ) * 0 - α ≤ 0 := by simp
  rw [max_eq_right this, min_eq_right zero_le_one]

theorem aux_lt_lem_740 (g : aux_sym_6503) (L : ℕ) : 0 < g.auxDef_4211 L := by
  unfold aux_sym_6503.auxDef_4211 aux_sym_6503.expDef_36
  exact mul_pos g.fld_2271 (Real.exp_pos _)

theorem integral_exp_le_lem_22 (hR : AuxNs2226 κ ω g L m h k Y ℓ S G wd)
    (hT : ExpStruct4 g L m (2 ^ h) k wd r iA aux_sym_6470) (hE : integralExpFinsetDef g L m h ℓ wd iA aux_sym_6470)
    (α a : Fin (2 ^ h)) :
    integralDef_7 hT ℓ α a 0 ≤ ∫ μ in Set.Ioi (g.auxDef_4211 L),
      (aux_decl_55 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (auxDef_11423 g L m ℓ wd μ) -
        if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ := by
  have hj := aux_lt_lem_740 g L
  set Q : ℝ → ℝ := fun μ => (aux_decl_55 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (auxDef_11423 g L m ℓ wd μ) -
      if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ with hQ
  set F : ℝ → ℝ := fun μ =>
    ((nnrealDef_15 m (2 ^ h) k wd (r α) (auxDef_11423 g L m ℓ wd) (auxDef_5223 hT α a α.isLt) α a 0 μ : ℝ) -
      ((auxDef_5223 hT α a α.isLt).nnrealFinsetIndicatorDef (iA α) 0 μ : ℝ)) ^ 2 / μ with hF
  have aux_sym_3668 : 2 ≤ m := by
    have aux_sym_10106 := hR.m_ge
    have : (2 : ℝ) ≤ m := le_trans (by norm_num) aux_sym_10106
    exact_mod_cast this
  have hℓ : 1 ≤ ℓ := le_trans (by norm_num) hR.fld_1188
  have h_step_40688 : 0 < wd := hT.aux_sym_6118
  have aux_sym_8976 : ∫ μ in Set.Ioi (0 : ℝ), F μ = ∫ μ in Set.Ioi (g.auxDef_4211 L), F μ := by
    have e1 : ∫ μ in Set.Ioi (0 : ℝ), F μ = ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioi (g.auxDef_4211 L)).indicator F μ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro μ hμ
      by_cases h_step_14393 : g.auxDef_4211 L < μ
      · rw [Set.indicator_of_mem (Set.mem_Ioi.2 h_step_14393)]
      · rw [Set.indicator_of_notMem (fun h' => h_step_14393 (Set.mem_Ioi.1 h'))]
        simp only [hF]
        rw [aux_lem_14367 hR hT hE α a 0 hμ (not_lt.1 h_step_14393)]
        simp
    rw [e1, setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.2 (Set.Ioi_subset_Ioi hj.le)]
  set R : ℝ := max (2 * ((m : ℝ) * wd)) (g.β * Real.exp (iA α * g.η)) with hR'
  have h_step_55344 : ∀ μ, R < μ → Q μ = 0 := by
    intro μ hμ
    have h1 : 2 * ((m : ℝ) * wd) < μ := lt_of_le_of_lt (le_max_left _ _) hμ
    have h2 : ¬ μ ≤ g.β * Real.exp (iA α * g.η) := not_le.2 (lt_of_le_of_lt (le_max_right _ _) hμ)
    simp only [hQ, aux_eq_zero_lem_1109 aux_sym_3668 hℓ h_step_40688 h1, aux_eq_zero_lem_1078, if_neg h2]
    simp
  have h_step_5309 : Measurable Q := by
    have hφ := measurable_lem_21 g L m ℓ wd
    have h_step_38439 : Measurable fun μ => aux_decl_55 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (auxDef_11423 g L m ℓ wd μ) := by
      unfold aux_decl_55
      fun_prop
    have hind : Measurable fun μ : ℝ => if μ ≤ g.β * Real.exp (iA α * g.η) then (1 : ℝ) else 0 :=
      Measurable.ite measurableSet_Iic measurable_const measurable_const
    exact ((h_step_38439.sub hind).pow_const 2).div measurable_id
  have h_step_8600 : IntegrableOn Q (Set.Ioi (g.auxDef_4211 L)) := by
    have h_step_21433 : g.auxDef_4211 L ≤ R := by
      have e1 : g.auxDef_4211 L ≤ 2 * ((m : ℝ) * wd) := by
        have hw := hR.fld_1878
        have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
        have hp : (1 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) := one_le_pow₀ hm1
        have e0 : g.auxDef_4211 L ≤ wd := le_trans (le_mul_of_one_le_right hj.le hp) hw
        nlinarith
      exact le_trans e1 (le_max_left _ _)
    rw [← Set.Ioc_union_Ioi_eq_Ioi h_step_21433]
    refine IntegrableOn.union ?_ ?_
    · refine Measure.integrableOn_of_bounded (M := (g.auxDef_4211 L)⁻¹) ?_ h_step_5309.aestronglyMeasurable ?_
      · rw [Real.volume_Ioc]
        exact ENNReal.ofReal_ne_top
      · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
        have hμ0 : 0 < μ := lt_trans hj hμ.1
        have hl := aux_le_lem_8896 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (auxDef_11423 g L m ℓ wd μ)
        have hsq : (aux_decl_55 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (auxDef_11423 g L m ℓ wd μ) -
            if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 ≤ 1 := by
          split_ifs <;> nlinarith [hl.1, hl.2]
        have h_step_22423 : 0 ≤ Q μ := div_nonneg (sq_nonneg _) hμ0.le
        rw [Real.norm_eq_abs, abs_of_nonneg h_step_22423]
        calc Q μ ≤ 1 / μ := div_le_div_of_nonneg_right hsq hμ0.le
          _ ≤ (g.auxDef_4211 L)⁻¹ := by
            rw [one_div]
            exact inv_anti₀ hj hμ.1.le
    · refine (integrableOn_zero).congr_fun (fun μ hμ => (h_step_55344 μ hμ).symm) measurableSet_Ioi
  rw [show integralDef_7 hT ℓ α a 0 = ∫ μ in Set.Ioi (0 : ℝ), F μ from rfl, aux_sym_8976]
  refine integral_mono_of_nonneg ?_ h_step_8600 ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    exact div_nonneg (sq_nonneg _) (lt_trans hj hμ).le
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : 0 < μ := lt_trans hj hμ
    exact div_le_div_of_nonneg_right (exp_le_lem_86 hR hT hE α a hμ) hμ0.le

theorem log_le_lem_683 (hR : AuxNs2226 κ ω g L m h k Y ℓ S G wd) :
    (2 : ℝ) ^ h * (2 + 2 * (2 : ℝ) ^ h * g.η) +
        (2 : ℝ) ^ h * (m * (Real.log ((m : ℝ) * wd / g.auxDef_4211 L) + 1) +
          (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3)) ≤
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hm
  have hA : (m : ℝ) ^ 6 ≤ 2 ^ h := hR.aux_sym_10029
  have hA2 : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := hR.aux_sym_4136
  have hη : g.η ≤ ((m : ℝ) ^ 40)⁻¹ := hR.fld_1681
  have h_step_25833 : 0 < g.η := g.fld_2681
  have hX : Real.log ((m : ℝ) * wd / g.auxDef_4211 L) ≤ (m : ℝ) / 24 := hR.log_le_lem_255
  have aux_sym_4030 : (2 : ℝ) ≤ (m : ℝ) ^ 34 :=
    le_trans (le_trans (by norm_num) hm) (le_self_pow₀ (by linarith) (by norm_num))
  have aux_sym_5406 : 2 * (m : ℝ) ^ 6 * ((m : ℝ) ^ 40)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    have e : (m : ℝ) ^ 40 = (m : ℝ) ^ 34 * (m : ℝ) ^ 6 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right aux_sym_4030 (by positivity)
  have aux_sym_3668 : (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ h * ((m : ℝ) ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc (m : ℝ) ^ 2 * (m : ℝ) ^ 4 = (m : ℝ) ^ 6 := by ring
      _ ≤ 2 ^ h := hA
  generalize (2 : ℝ) ^ h = A at *
  generalize Real.log ((m : ℝ) * wd / g.auxDef_4211 L) = X at *
  have h_step_51935 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have h_step_15350 : A * g.η ≤ 1 :=
    le_trans (mul_le_mul hA2 hη h_step_25833.le (by positivity)) aux_sym_5406
  have h_step_28948 : 0 ≤ A * g.η := by positivity
  have h1 : A * g.η * ((m : ℝ) / 8 + 3) ≤ (m : ℝ) / 8 + 3 := by
    have : 0 ≤ (m : ℝ) / 8 + 3 := by positivity
    nlinarith
  have hXm : (m : ℝ) * (X + 1) ≤ m * ((m : ℝ) / 24 + 1) := mul_le_mul_of_nonneg_left (by linarith) hm0.le
  have aux_sym_7472 : 2 + 2 * A * g.η + ((m : ℝ) * (X + 1) + A * g.η * ((m : ℝ) / 8 + 3)) ≤ (m : ℝ) ^ 2 / 2 := by
    nlinarith
  calc A * (2 + 2 * A * g.η) + A * (m * (X + 1) + A * g.η * ((m : ℝ) / 8 + 3))
      = A * (2 + 2 * A * g.η + ((m : ℝ) * (X + 1) + A * g.η * ((m : ℝ) / 8 + 3))) := by ring
    _ ≤ A * ((m : ℝ) ^ 2 / 2) := mul_le_mul_of_nonneg_left aux_sym_7472 h_step_51935.le
    _ ≤ A * (A * ((m : ℝ) ^ 4)⁻¹ / 2) := by
        apply mul_le_mul_of_nonneg_left _ h_step_51935.le
        linarith
    _ = A ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by ring

theorem integral_finset_le_lem_2 (hR : AuxNs2226 κ ω g L m h k Y ℓ S G wd)
    (hT : ExpStruct4 g L m (2 ^ h) k wd r iA aux_sym_6470) (hE : integralExpFinsetDef g L m h ℓ wd iA aux_sym_6470) :
    ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.range (2 * m),
        ∫ μ in Set.Ioi (0 : ℝ),
          ((nnrealDef_15 m (2 ^ h) k wd (r α) (auxDef_11423 g L m ℓ wd) (auxDef_5223 hT α a α.isLt) α a d μ : ℝ) -
            ((auxDef_5223 hT α a α.isLt).nnrealFinsetIndicatorDef (iA α) d μ : ℝ)) ^ 2 / μ ≤
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
  change ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.range (2 * m), integralDef_7 hT ℓ α a d ≤ _
  have hm : 0 < 2 * m := by
    have aux_sym_10106 := hR.m_ge
    have : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) aux_sym_10106
    exact Nat.mul_pos (by norm_num) (by exact_mod_cast this)
  have hsplit : ∀ α a, ∑ d ∈ Finset.range (2 * m), integralDef_7 hT ℓ α a d =
      integralDef_7 hT ℓ α a 0 + ∑ d ∈ Finset.Ico 1 (2 * m), integralDef_7 hT ℓ α a d := by
    intro α a
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h0 : ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), integralDef_7 hT ℓ α a 0 ≤
      (2 : ℝ) ^ h * (2 + 2 * (2 : ℝ) ^ h * g.η) := by
    have h_step_5968 := hE.2.2.2.1
    push_cast at h_step_5968
    calc ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), integralDef_7 hT ℓ α a 0
        ≤ ∑ α : Fin (2 ^ h), ∑ _a : Fin (2 ^ h), ∫ μ in Set.Ioi (g.auxDef_4211 L),
            (aux_decl_55 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (auxDef_11423 g L m ℓ wd μ) -
              if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ :=
          Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun a _ => integral_exp_le_lem_22 hR hT hE α a
      _ = (2 : ℝ) ^ h * ∑ α ∈ Finset.range (2 ^ h), ∫ μ in Set.Ioi (g.auxDef_4211 L),
            (aux_decl_55 (2 ^ h) (2 ^ h - 1 - α) (auxDef_11423 g L m ℓ wd μ) -
              if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← Finset.mul_sum]
          push_cast
          congr 1
          exact Fin.sum_univ_eq_sum_range (fun α => ∫ μ in Set.Ioi (g.auxDef_4211 L),
            (aux_decl_55 (2 ^ h) (2 ^ h - 1 - α) (auxDef_11423 g L m ℓ wd μ) -
              if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ) (2 ^ h)
      _ ≤ (2 : ℝ) ^ h * (2 + 2 * (2 : ℝ) ^ h * g.η) :=
          mul_le_mul_of_nonneg_left h_step_5968 (by positivity)
  have h1 : ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), integralDef_7 hT ℓ α a d ≤
      (2 : ℝ) ^ h * (m * (Real.log ((m : ℝ) * wd / g.auxDef_4211 L) + 1) +
        (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3)) := by
    calc _ ≤ ∑ _α : Fin (2 ^ h), (m * (Real.log ((m : ℝ) * wd / g.auxDef_4211 L) + 1) +
          (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3)) :=
          Finset.sum_le_sum fun α _ => log_finset_le_lem_8 hR hT hE α
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  exact (add_le_add h0 h1).trans (log_le_lem_683 hR)

end

end aux_sym_9833
