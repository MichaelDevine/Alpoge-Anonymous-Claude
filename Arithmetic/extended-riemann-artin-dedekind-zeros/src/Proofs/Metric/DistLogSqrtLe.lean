module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Topology.FilterLogNnreal3
public import Proofs.Topology.FilterLogSqrtLe9
public import Proofs.Topology.FilterDistLog

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs3392

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

open Classical

theorem aux_sym_6813 {r : ℕ} {C δ o Θ A s : ℝ} (h1r : 1 ≤ r) (aux_sym_9176 : 1 ≤ C) (aux_sym_6035 : 0 ≤ δ) (h_step_6475 : 0 ≤ o)
    (h_step_16016 : 100 ≤ Θ) (hs : 0 ≤ s) :
    (10 * r : ℝ)⁻¹ * ((C * r * δ + C * r ^ 2 * o + Θ ^ (-(A + 1))) * s + 2 * (Θ ^ (-(A + 1)) * s)) + 2 * 0 ≤
      (C * δ + C * r ^ 2 * o + Θ ^ (-A)) * s := by
  have h_step_23845 : (0 : ℝ) < Θ := lt_of_lt_of_le (by norm_num) h_step_16016
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast h1r
  have hA : Θ ^ (-(A + 1)) ≤ Θ ^ (-A) / 100 := by
    rw [show -(A + 1) = -A + -1 by ring, Real.rpow_add h_step_23845, Real.rpow_neg_one, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) h_step_16016) (Real.rpow_pos_of_pos h_step_23845 _).le
  have h_step_35244 : 0 ≤ Θ ^ (-(A + 1)) := (Real.rpow_pos_of_pos h_step_23845 _).le
  have hp : 0 ≤ Θ ^ (-A) := (Real.rpow_pos_of_pos h_step_23845 _).le
  have h_step_21220 : 0 ≤ (10 * r : ℝ)⁻¹ := by positivity
  have h_step_35362 : (10 * r : ℝ)⁻¹ ≤ 1 / 10 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
  have aux_sym_6793 : (10 * r : ℝ)⁻¹ * (C * r * δ) ≤ C * δ := by
    have : (10 * r : ℝ)⁻¹ * (C * r * δ) = C * δ / 10 := by field_simp
    rw [this]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ C) aux_sym_6035]
  have aux_sym_4295 : (10 * r : ℝ)⁻¹ * (C * r ^ 2 * o) ≤ C * r ^ 2 * o := by
    have hp2 : 0 ≤ C * r ^ 2 * o := by positivity
    nlinarith
  have h_step_3251 : (10 * r : ℝ)⁻¹ * (3 * Θ ^ (-(A + 1))) ≤ Θ ^ (-A) := by nlinarith
  have e1 : (10 * r : ℝ)⁻¹ * ((C * r * δ + C * r ^ 2 * o + Θ ^ (-(A + 1))) * s + 2 * (Θ ^ (-(A + 1)) * s)) +
      2 * 0 = ((10 * r : ℝ)⁻¹ * (C * r * δ) + (10 * r : ℝ)⁻¹ * (C * r ^ 2 * o) +
        (10 * r : ℝ)⁻¹ * (3 * Θ ^ (-(A + 1)))) * s := by ring
  rw [e1]
  exact mul_le_mul_of_nonneg_right (by linarith) hs

theorem log_sqrt_le_lem_67 (hH : expNnrealDef_4) (hT : aux_sym_10207.AuxNs77.zmodExpLogDef_2) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ C₀ : ℝ,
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
    ∀ (Q₀ : ℕ) [NeZero Q₀], (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₀ →
      Real.log Q₀ ≤ U - C * sc.n - c * Real.log sc.T + 5 * Real.log sc.T →
    ∀ J₀ : ∀ α : σ₀ × Fin (r + 1), w.AuxNs3805 sc Q₀ ((nnrealDef_104 r (g α.1) α.2).aux_sym_3831 h η),
      Le (zmodDef_292 (Q := fun _ : σ₀ × Fin (r + 1) => Q₀) (q := fun _ => q'))
        (AuxStruct302.aux_decl_151 fun α => (J₀ α).toAuxStruct96.toAuxStruct302)
        (nnrealDef_174 r S.st.y q' (Real.toNNReal (2 / 5 * h)) aux_sym_491)
        ((C * δ + C * r ^ 2 * o + Θ ^ (-A)) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨h_step_10781, hP0⟩ := AuxNs2130.log_card_le_lem_117 hH
  obtain ⟨h_step_41612, h_step_28935⟩ := AuxNs2130.log_sqrt_le_lem_93 hH hT
  obtain ⟨h_step_35639, hId⟩ := AuxNs2130.log_sqrt_le_lem_12 hH hT
  refine ⟨max h_step_10781 (max h_step_41612 h_step_35639), fun ce hce => ?_⟩
  have h_step_550 : h_step_10781 ≤ ce := le_trans (le_max_left _ _) hce
  have h_step_26055 : h_step_41612 ≤ ce := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hce
  have h_step_30916 : h_step_35639 ≤ ce := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hce
  obtain ⟨C1, hP0⟩ := hP0 ce h_step_550
  obtain ⟨aux_sym_2246, h_step_28935⟩ := h_step_28935 ce h_step_26055
  refine ⟨max C1 (max aux_sym_2246 1), fun C hC A => ?_⟩
  have aux_sym_9197 : C1 ≤ C := le_trans (le_max_left _ _) hC
  have aux_sym_2752 : aux_sym_2246 ≤ C := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hC
  have aux_sym_9176 : (1 : ℝ) ≤ C := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hC
  obtain ⟨c1, hP0⟩ := hP0 C aux_sym_9197
  obtain ⟨c2, h_step_28935⟩ := h_step_28935 C aux_sym_2752 (A + 1)
  obtain ⟨aux_sym_10146, hId⟩ := hId ce h_step_30916 (A + 1)
  refine ⟨max c1 (max c2 (max aux_sym_10146 3000)), fun c hc => ?_⟩
  have hc1 : c1 ≤ c := le_trans (le_max_left _ _) hc
  have aux_sym_514 : c2 ≤ c := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hc
  have hc3 : aux_sym_10146 ≤ c := le_trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hc
  have h_step_8279 : 3000 ≤ c := le_trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hc
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ aux_sym_491 D R o ε U δ h_step_55044 h_step_49494 h1r hrm hmn h_step_29959 h_step_25833 h_step_21851 h_step_40849 hlq hq'
    h_step_32113 h_step_23884 hε0 aux_sym_3785 hD0 hD1 hR1 aux_sym_8036 h_step_6475 h_step_6791 aux_sym_6035 aux_sym_8118 aux_sym_3777 h_step_50137 S Q₀ _ h_step_38679 h_step_17983 h_step_31880 J₀
  obtain ⟨Q₁, h_step_23327, h_step_11851, h_step_28100, h_step_39705, h_step_44903, h_step_24400, ⟨J⟩⟩ := hP0 c hc1 Θ B x w sc h η m r σ₀ g q q' U h_step_55044
    h_step_49494 h1r hrm hmn h_step_29959 hlq hq' aux_sym_8118 aux_sym_3777 h_step_50137 Q₀ h_step_38679 h_step_17983 h_step_31880
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.aux_sym_5686
  have h_step_23650 : sc.T ≤ h := le_trans (le_self_pow₀ aux_sym_9572 (by omega)) h_step_55044.fld_2143
  have aux_sym_8602 : 0 < h := lt_of_lt_of_le aux_sym_4786 h_step_23650
  have aux_sym_4939 : h ≤ sc.G := by
    have h_step_36435 : (1 : ℝ) ≤ h * sc.T := by nlinarith
    calc h ≤ h * sc.T := le_mul_of_one_le_right aux_sym_8602.le aux_sym_9572
      _ ≤ (h * sc.T) ^ c := le_self_pow₀ h_step_36435 (by omega)
      _ ≤ sc.G := h_step_55044.fld_2759
  have h_step_41509 : 0 < sc.G := lt_of_lt_of_le aux_sym_8602 aux_sym_4939
  set R' : ℕ := ⌈2 / 5 * h * sc.G ^ 2⌉₊ with h_step_37750
  have h_step_17547 : 2 / 5 * h * sc.G ^ 2 ≤ R' := Nat.le_ceil _
  have h_step_3500 : (R' : ℝ) ≤ sc.G ^ 4 := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 / 5 * h * sc.G ^ 2 by positivity)
    have h_step_298 : (100 : ℝ) ≤ sc.G := le_trans sc.aux_sym_5686 (h_step_23650.trans aux_sym_4939)
    have h2 : h * sc.G ^ 2 ≤ sc.G ^ 3 := by
      calc h * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 := mul_le_mul_of_nonneg_right aux_sym_4939 (by positivity)
        _ = sc.G ^ 3 := by ring
    have h3 : 2 * sc.G ^ 3 ≤ sc.G ^ 4 := by
      calc 2 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = sc.G ^ 4 := by ring
    have h4 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have h_step_55088 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ :=
    hq'.trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ aux_sym_9572)) h_step_38679)
  have hle := h_step_28935 c aux_sym_514 Θ B x w sc h η m r σ₀ g q q' aux_sym_491 D R o ε U δ h_step_55044 h_step_49494 h1r hrm hmn h_step_29959 h_step_25833 h_step_21851 h_step_40849 hlq
    hq' h_step_32113 h_step_23884 hε0 aux_sym_3785 hD0 hD1 hR1 aux_sym_8036 h_step_6475 h_step_6791 aux_sym_6035 aux_sym_8118 aux_sym_3777 h_step_50137 S Q₀ Q₁ h_step_38679 h_step_11851 h_step_28100 h_step_39705 h_step_44903
    h_step_24400 J R' h_step_17547 h_step_3500
  have h_step_42453 := hId c hc3 Θ B x w sc h η m r σ₀ g h_step_55044 h_step_49494 h1r hrm hmn h_step_29959 h_step_50137 aux_sym_8036 Q₁ Q₀ h_step_28100 h_step_24400
    h_step_55088 J J₀ R' h_step_17547 h_step_3500
  have h1 := aux_lem_9056 hle h_step_42453
  have h2 := aux_lem_6993 h1 (10 * r : ℝ≥0)⁻¹
  have hr0 : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast h1r
    positivity
  have h3 : aux_sym_7087 (((AuxStruct302.aux_decl_151 fun α => (J₀ α).toAuxStruct96.toAuxStruct302).smul (10 * r : ℝ≥0)).smul (10 * r : ℝ≥0)⁻¹)
      (AuxStruct302.aux_decl_151 fun α => (J₀ α).toAuxStruct96.toAuxStruct302) 0 := by
    intro X hX
    show dist ((10 * r : ℝ≥0)⁻¹ • ((10 * r : ℝ≥0) • _)) _ ≤ 0
    rw [smul_smul, inv_mul_cancel₀ hr0, one_smul, dist_self]
  have h4 := aux_lem_9056 h2 h3
  refine aux_lem_29511 h4 ?_
  have hinv : (((10 * r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (10 * r : ℝ)⁻¹ := by push_cast; ring
  rw [hinv]
  exact aux_sym_6813 h1r aux_sym_9176 aux_sym_6035 h_step_6475 h_step_49494.ge (Real.sqrt_nonneg _)

end aux_sym_10207.AuxNs259.AuxNs3392
