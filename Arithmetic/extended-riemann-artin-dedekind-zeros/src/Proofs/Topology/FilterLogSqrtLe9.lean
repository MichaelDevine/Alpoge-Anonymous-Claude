module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Measure.MeasureDistNnreal2
public import Proofs.Measure.MeasureFilterNnreal11
public import Proofs.Topology.FilterLogSqrtLe4
public import Proofs.Topology.FilterLogSqrt
public import Proofs.Topology.FilterLogSqrtLe3
public import Proofs.Topology.FilterLogSqrtLe5

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs2130

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.Filter

open Classical

theorem log_sqrt_le_lem_93 (hH : expNnrealDef_4) (hT : aux_sym_10207.AuxNs77.zmodExpLogDef_2) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ C₀ : ℝ,
    ∀ C : ℝ, C₀ ≤ C → ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (aux_sym_491 : ℕ) (D R o ε U δ : ℝ),
    AuxNs4777.LogStruct9 ce c B x sc h → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → expDef_21 η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ aux_sym_491 →
    (aux_sym_491 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    aux_sym_7357.auxDef_12108 sc →
    ∀ S : AuxStruct309 w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ (Q₀ Q₁ : ℕ) [NeZero Q₀] [NeZero Q₁], (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → (q : ℝ) * sc.T ^ 10 ≤ Q₁ →
      (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₁ → Real.log Q₁ ≤ U →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ J : ∀ a : σ₀, w.AuxNs3805 sc Q₁ ((aux_sym_2427.aux_decl_583 (g a)).aux_sym_3831 h η),
    ∀ R' : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
      Le (zmodDef_292 (Q := fun _ : σ₀ × Fin (r + 1) => Q₀) (q := fun _ => q'))
        (nnrealDef_221 (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R') fun v =>
      aux_sym_86.aux_sym_201 (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0 (nnrealDef_57 r (AuxStruct302.aux_decl_151 fun a => (J a).toAuxStruct96.toAuxStruct302)))
        (nnrealDef_221 (Real.toNNReal (2 / 5 * h)) aux_sym_491 fun v =>
      aux_sym_86.aux_sym_201 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (nnrealDef_57 r S.st.y))
        ((C * r * δ + C * r ^ 2 * o + Θ ^ (-A)) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨e1, hA⟩ := AuxNs6768.aux_le_lem_10671 hH hT
  obtain ⟨e2, hB⟩ := AuxNs6768.log_sqrt_le_lem_73 hH hT
  obtain ⟨aux_sym_7858, hF⟩ := AuxNs6768.log_sqrt_le_lem_82 hH hT
  obtain ⟨aux_sym_755, hG⟩ := AuxNs6768.aux_decl_754 hH hT
  refine ⟨max e1 (max e2 (max aux_sym_7858 aux_sym_755)), fun ce hce => ?_⟩
  obtain ⟨C1, hA⟩ := hA ce (by omega)
  obtain ⟨aux_sym_2246, hB⟩ := hB ce (by omega)
  obtain ⟨aux_sym_6164, hF⟩ := hF ce (by omega)
  obtain ⟨aux_sym_8862, hG⟩ := hG ce (by omega)
  refine ⟨max C1 (max aux_sym_2246 (max aux_sym_6164 aux_sym_8862)), fun C hC A => ?_⟩
  obtain ⟨c1, hA⟩ := hA C (le_trans (le_max_left _ _) hC) A
  obtain ⟨c2, hB⟩ := hB C (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC) A
  obtain ⟨aux_sym_10146, hF⟩ := hF C (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hC) A
  obtain ⟨aux_sym_10046, hG⟩ := hG C (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hC) A
  refine ⟨max c1 (max c2 (max aux_sym_10146 aux_sym_10046)), fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ aux_sym_491 D R o ε U δ h_step_55044 h_step_49494 hr1 hrm hmn h_step_29959 hη aux_sym_600 hq h_step_42165 hq' h_step_32113 h_step_23884 hε0 aux_sym_3785 hD0 hD1 hR1 aux_sym_8036 h_step_6475 h_step_6791 aux_sym_6035 aux_sym_8118 aux_sym_3777 h_step_15874 S Q₀ Q₁ _ _ h_step_17208 h_step_8187 h_step_44558 h_step_45168 h_step_43006 h_step_2828 J R' h_step_17547 h_step_3500
  have aux_sym_10268 := fun v aux_sym_6589 => hA c (by omega) Θ B x w sc h η m r σ₀ g q q' aux_sym_491 D R o ε U δ h_step_55044 h_step_49494 hr1 hrm hmn h_step_29959 hη aux_sym_600 hq h_step_42165 hq' h_step_32113 h_step_23884 hε0 aux_sym_3785 hD0 hD1 hR1 aux_sym_8036 h_step_6475 h_step_6791 aux_sym_6035 aux_sym_8118 aux_sym_3777 h_step_15874 S Q₀ Q₁ h_step_17208 h_step_8187 h_step_44558 h_step_45168 h_step_43006 h_step_2828 J R' h_step_17547 h_step_3500 v aux_sym_6589
  have h_step_30888 := fun v aux_sym_6589 => hB c (by omega) Θ B x w sc h η m r σ₀ g q q' aux_sym_491 D R o ε U δ h_step_55044 h_step_49494 hr1 hrm hmn h_step_29959 hη aux_sym_600 hq h_step_42165 hq' h_step_32113 h_step_23884 hε0 aux_sym_3785 hD0 hD1 hR1 aux_sym_8036 h_step_6475 h_step_6791 aux_sym_6035 aux_sym_8118 aux_sym_3777 h_step_15874 S Q₀ Q₁ h_step_17208 h_step_8187 h_step_44558 h_step_45168 h_step_43006 h_step_2828 J R' h_step_17547 h_step_3500 v aux_sym_6589
  have h_step_48060 := fun v aux_sym_6589 => hF c (by omega) Θ B x w sc h η m r σ₀ g q q' aux_sym_491 D R o ε U δ h_step_55044 h_step_49494 hr1 hrm hmn h_step_29959 hη aux_sym_600 hq h_step_42165 hq' h_step_32113 h_step_23884 hε0 aux_sym_3785 hD0 hD1 hR1 aux_sym_8036 h_step_6475 h_step_6791 aux_sym_6035 aux_sym_8118 aux_sym_3777 h_step_15874 S Q₀ Q₁ h_step_17208 h_step_8187 h_step_44558 h_step_45168 h_step_43006 h_step_2828 J R' h_step_17547 h_step_3500 v aux_sym_6589
  have h_step_36525 := hG c (by omega) Θ B x w sc h η m r σ₀ g q q' aux_sym_491 D R o ε U δ h_step_55044 h_step_49494 hr1 hrm hmn h_step_29959 hη aux_sym_600 hq h_step_42165 hq' h_step_32113 h_step_23884 hε0 aux_sym_3785 hD0 hD1 hR1 aux_sym_8036 h_step_6475 h_step_6791 aux_sym_6035 aux_sym_8118 aux_sym_3777 h_step_15874 S Q₀ Q₁ h_step_17208 h_step_8187 h_step_44558 h_step_45168 h_step_43006 h_step_2828 J R' h_step_17547 h_step_3500
  have h_step_34090 : ∀ i : Fin 3, aux_sym_1160 i = some (-1) ∨ aux_sym_1160 i = some (-2) ∨ aux_sym_1160 i = none := by
    intro i
    fin_cases i <;> simp [aux_sym_1160]
  have h_step_41466 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) h_step_15874.1
  have aux_sym_8602 : 0 < h := lt_of_lt_of_le (pow_pos h_step_41466 c) h_step_55044.fld_2143
  have hϖ : 0 < Real.toNNReal (2 / 5 * h) := Real.toNNReal_pos.mpr (by positivity)
  have aux_sym_2202 : auxDef_4804 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by simp, fun v => by simp⟩
  unfold nnrealDef_221
  refine aux_sym_10207.AuxNs207.aux_lem_29511 (aux_sym_10207.AuxNs207.aux_lem_6993 (aux_sym_10207.AuxNs207.of_nnreal_lem_162 aux_sym_11033 aux_sym_2202 (by norm_num) hϖ
    (fun i => aux_sym_10268 (aux_sym_1160 i) (h_step_34090 i)) (fun i => h_step_30888 (aux_sym_1160 i) (h_step_34090 i))
    (fun i => h_step_48060 (aux_sym_1160 i) (h_step_34090 i))) 3) ?_
  have h3 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  rw [h3, add_mul]
  linarith

end aux_sym_10207.AuxNs259.AuxNs2130
