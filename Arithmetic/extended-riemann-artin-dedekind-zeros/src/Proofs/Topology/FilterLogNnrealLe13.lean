module

public import Proofs.Topology.ZmodFilterLog6
public import Proofs.Finset.LogNnrealFinset7
public import Proofs.Measure.MeasureZmodFilter25
public import Proofs.Measure.MeasureMatrixZmodEq17
public import Proofs.Measure.MeasureZmodFilter11
public import Proofs.Measure.MeasureDistNnreal2
public import Proofs.Measure.MeasureFilterNnreal11
public import Proofs.Topology.FilterLogNnrealEq2
public import Proofs.Topology.FilterLogNnrealLe12
public import Proofs.Topology.FilterLogSqrtLe
public import Proofs.General.AuxLeLemmas184

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.AuxNs1530

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.Filter aux_sym_10207.AuxNs77 aux_sym_10207.AuxNs259

theorem log_nnreal_le_lem_51 (hH : aux_sym_9833.expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∀ aux_sym_8737 : ℕ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c : ℕ,
    ∀ (B x : ℝ) (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (h η ε Θ : ℝ) (m κ kl aux_sym_2565 N R : ℕ) [NeZero N],
    ∀ hS : AuxNs3334 ce C c B x sc h η ε Θ m κ kl aux_sym_2565 N R,
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ (a : Fin κ → ℕ → ℝ → ℝ≥0), (∀ φ, aux_sym_9833.integralNnrealFinsetDef sc.n (a φ) (a φ) ≤ sc.T) →
    ∀ J₀ : ∀ φ, w.AuxNs3805 sc q (a φ),
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), finsetDef_284 aux_sym_8737 𝓔 N →
      (N : ℝ) * (aux_sym_8737 : ℝ) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737 * sc.T ^ 4 ≤ 2 ^ e →
      Le (zmodFinsetDef_27 𝓔 N (2 ^ e)) (nnrealDef_221 (nnrealDef_219 h) (κ * ⌈(nnrealDef_219 h : ℝ) * sc.G ^ 2⌉₊) fun v =>
          aux_sym_86.aux_sym_201 (fun _ : AuxStruct196 κ m => 2 ^ e) v 0 (aux_sym_86.zmodNnrealDef_29 (Q := fun _ : AuxStruct196 κ m => q) 0 fun α => J₀ α.1))
        (aux_sym_10576 (w := w) 𝓔 N (nnrealDef_219 h) R) (aux_sym_7357.aux_decl_302 sc 6) := by
  obtain ⟨h_step_6882, hA⟩ := AuxNs1762.aux_le_lem_10671 hH
  obtain ⟨h_step_40905, hB⟩ := AuxNs1762.log_le_lem_348 hH
  obtain ⟨h_step_17228, hF⟩ := AuxNs1762.log_nnreal_le_lem_16 hH
  refine ⟨max h_step_6882 (max h_step_40905 h_step_17228), fun ce hce aux_sym_8737 => ?_⟩
  obtain ⟨CA, hA⟩ := hA ce (le_trans (le_max_left _ _) hce) aux_sym_8737
  obtain ⟨aux_sym_5273, hB⟩ := hB ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce) aux_sym_8737
  obtain ⟨aux_sym_10302, hF⟩ := hF ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce) aux_sym_8737
  refine ⟨max CA (max aux_sym_5273 aux_sym_10302), fun C hC => ?_⟩
  obtain ⟨aux_sym_10311, hA⟩ := hA C (le_trans (le_max_left _ _) hC)
  obtain ⟨aux_sym_519, hB⟩ := hB C (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC)
  obtain ⟨cF, hF⟩ := hF C (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC)
  refine ⟨max 2 (max aux_sym_10311 (max aux_sym_519 cF)), ?_⟩
  intro B x w sc h η ε Θ m κ kl aux_sym_2565 N R _ hS e q _ he aux_sym_7719 hq hq' a ha J₀ 𝓔 hE hN
  have h_step_54585 : aux_sym_10311 ≤ max 2 (max aux_sym_10311 (max aux_sym_519 cF)) := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_step_30259 : aux_sym_519 ≤ max 2 (max aux_sym_10311 (max aux_sym_519 cF)) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hcF : cF ≤ max 2 (max aux_sym_10311 (max aux_sym_519 cF)) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have aux_sym_514 : 2 ≤ max 2 (max aux_sym_10311 (max aux_sym_519 cF)) := le_max_left _ _
  have aux_sym_10268 := fun v aux_sym_6589 => hA _ h_step_54585 B x w sc h η ε Θ m κ kl aux_sym_2565 N R hS e q he aux_sym_7719 hq hq' a ha J₀ 𝓔 hE hN v aux_sym_6589
  have h_step_1308 := fun v aux_sym_6589 => hB _ h_step_30259 B x w sc h η ε Θ m κ kl aux_sym_2565 N R hS e q he aux_sym_7719 hq hq' a ha J₀ 𝓔 hE hN v aux_sym_6589
  have h_step_17465 := fun v aux_sym_6589 => hF _ hcF B x w sc h η ε Θ m κ kl aux_sym_2565 N R hS e q he aux_sym_7719 hq hq' a ha J₀ 𝓔 hE hN v aux_sym_6589
  have h_step_34090 : ∀ i : Fin 3, aux_sym_1160 i = some (-1) ∨ aux_sym_1160 i = some (-2) ∨ aux_sym_1160 i = none := by
    intro i
    fin_cases i <;> simp [aux_sym_1160]
  have aux_sym_8602 : 0 < h := hS.hh
  have hϖ : 0 < nnrealDef_219 h := Real.toNNReal_pos.mpr (by positivity)
  have aux_sym_2202 : auxDef_4804 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by simp, fun v => by simp⟩
  have h_step_49552 : (100 : ℝ) ≤ sc.T :=
    le_trans (by calc (100 : ℝ) = 10 ^ 2 := by norm_num
                    _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)) hS.aux_sym_4140.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_step_49552
  have aux_sym_4786 : (0 : ℝ) ≤ sc.T := le_trans zero_le_one aux_sym_9572
  have h_step_6216 : sc.T ^ 2 ≤ h := le_trans (pow_le_pow_right₀ aux_sym_9572 aux_sym_514) hS.aux_sym_4392.fld_2143
  have hbase : ((nnrealDef_219 h : ℝ≥0) : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by positivity)
  have h_step_24165 : sc.T ≤ ((nnrealDef_219 h : ℝ≥0) : ℝ) := by
    rw [hbase]
    nlinarith [mul_le_mul_of_nonneg_left h_step_49552 aux_sym_4786]
  have hnum := AuxNs1762.aux_le_lem_3163 sc hS.aux_sym_4140 _ h_step_24165
  unfold aux_sym_10576 nnrealDef_221
  refine aux_sym_10207.AuxNs207.aux_lem_29511 (aux_sym_10207.AuxNs207.aux_lem_6993 (aux_sym_10207.AuxNs207.of_nnreal_lem_162 aux_sym_11033 aux_sym_2202 (by norm_num) hϖ
    (fun i => aux_sym_10268 (aux_sym_1160 i) (h_step_34090 i)) (fun i => h_step_1308 (aux_sym_1160 i) (h_step_34090 i))
    (fun i => h_step_17465 (aux_sym_1160 i) (h_step_34090 i))) 3) ?_
  push_cast
  linarith

end aux_sym_10207.Base.AuxNs1530
