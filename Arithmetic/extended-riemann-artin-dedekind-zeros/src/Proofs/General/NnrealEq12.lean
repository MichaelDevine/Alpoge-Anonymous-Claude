module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Finset.ExpLogNnreal10

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.AuxNs259.aux_sym_6797.aux_sym_3153

theorem aux_sym_7372 (P : aux_sym_2427) (θ : ℝ≥0) (h η : ℝ) :
    (nnrealDef_27 P θ).aux_sym_3831 h η = fun j μ => min (P.aux_sym_3831 h η j μ) θ := by
  funext j μ
  simp only [aux_sym_2427.aux_sym_3831, nnrealDef_27]
  split_ifs <;> simp

theorem eq_of_nnreal_lem_312 (P : aux_sym_2427) (θ : ℝ≥0) (h η : ℝ) :
    (nnrealDef_143 P θ).aux_sym_3831 h η = fun j μ => P.aux_sym_3831 h η j μ - θ := by
  funext j μ
  simp only [aux_sym_2427.aux_sym_3831, nnrealDef_143]
  split_ifs <;> simp

theorem eq_of_nnreal_lem_497 (c : ℝ≥0) (P : aux_sym_2427) (h η : ℝ) : (nnrealDef_111 c P).aux_sym_3831 h η = c • P.aux_sym_3831 h η := by
  funext j μ
  simp only [aux_sym_2427.aux_sym_3831, nnrealDef_111, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem nnreal_lem_54 (P P' : aux_sym_2427) (h η : ℝ) :
    (nnrealDef_111 (1 / 2) (P + P')).aux_sym_3831 h η = (1 / 2 : ℝ≥0) • (P.aux_sym_3831 h η + P'.aux_sym_3831 h η) := by
  funext j μ
  simp only [aux_sym_2427.aux_sym_3831, nnrealDef_111, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs <;> simp

theorem nnreal_lem_45 (P : aux_sym_2427) (θ : ℝ≥0) (h η : ℝ) :
    (nnrealDef_111 (1 / 2) (P + nnrealDef_27 P θ)).aux_sym_3831 h η =
      (1 / 2 : ℝ≥0) • (P.aux_sym_3831 h η + fun j μ => min (P.aux_sym_3831 h η j μ) θ) := by
  rw [nnreal_lem_54, aux_sym_7372]

theorem nnreal_lem_21 (P : aux_sym_2427) (θ : ℝ≥0) (h η : ℝ) :
    (nnrealDef_111 (1 / 2) (P + nnrealDef_143 P θ)).aux_sym_3831 h η =
      (1 / 2 : ℝ≥0) • (P.aux_sym_3831 h η + fun j μ => P.aux_sym_3831 h η j μ - θ) := by
  rw [nnreal_lem_54, eq_of_nnreal_lem_312]

variable {P P' : aux_sym_2427} {m : ℕ} {k₀ k₁ : ℤ}

theorem aux_sym_2432 (hP : P.AuxNs149 m k₀ k₁) (θ : ℝ≥0) : (nnrealDef_27 P θ).AuxNs149 m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k aux_sym_8036 => ?_⟩
  · simp only [nnrealDef_27]
    exact min_le_min (h1 k hjj') le_rfl
  · exact (min_le_left _ _).trans (h2 j k)
  · simp [nnrealDef_27, h3 j k hj]
  · refine h4 j k fun h0 => aux_sym_8036 ?_
    simp [nnrealDef_27, h0]

theorem of_nnreal_lem_394 (hP : P.AuxNs149 m k₀ k₁) (θ : ℝ≥0) : (nnrealDef_143 P θ).AuxNs149 m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k aux_sym_8036 => ?_⟩
  · simp only [nnrealDef_143]
    exact tsub_le_tsub_right (h1 k hjj') θ
  · exact tsub_le_self.trans (h2 j k)
  · simp [nnrealDef_143, h3 j k hj]
  · refine h4 j k fun h0 => aux_sym_8036 ?_
    simp [nnrealDef_143, h0]

theorem aux_sym_9189 (hP : P.AuxNs149 m k₀ k₁) {c : ℝ≥0} (hc : c ≤ 1) : (nnrealDef_111 c P).AuxNs149 m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k aux_sym_8036 => ?_⟩
  · simp only [nnrealDef_111]
    exact mul_le_mul' le_rfl (h1 k hjj')
  · simp only [nnrealDef_111]
    calc c * P j k ≤ 1 * 1 := mul_le_mul' hc (h2 j k)
      _ = 1 := one_mul 1
  · simp [nnrealDef_111, h3 j k hj]
  · refine h4 j k fun h0 => aux_sym_8036 ?_
    simp [nnrealDef_111, h0]

theorem aux_sym_5584 (hP : P.AuxNs149 m k₀ k₁) (hP' : P'.AuxNs149 m k₀ k₁) : (nnrealDef_111 (1 / 2) (P + P')).AuxNs149 m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  obtain ⟨h_step_48525, h2', h_step_54981, h_step_6129⟩ := hP'
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k aux_sym_8036 => ?_⟩
  · simp only [nnrealDef_111, Pi.add_apply]
    exact mul_le_mul' le_rfl (add_le_add (h1 k hjj') (h_step_48525 k hjj'))
  · have a1 := h2 j k
    have a2 := h2' j k
    simp only [nnrealDef_111, Pi.add_apply]
    rw [← NNReal.coe_le_coe] at a1 a2 ⊢
    push_cast at a1 a2 ⊢
    linarith
  · simp [nnrealDef_111, h3 j k hj, h_step_54981 j k hj]
  · by_cases h0 : P j k = 0
    · refine h_step_6129 j k fun h_step_51736 => aux_sym_8036 ?_
      simp [nnrealDef_111, h0, h_step_51736]
    · exact h4 j k h0

end aux_sym_10207.AuxNs259.aux_sym_6797.aux_sym_3153
