module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Topology.FilterDistLog
public import Proofs.Topology.FilterExpLogLe4
public import Proofs.Finset.ExpLogNnrealLe7
public import Proofs.Measure.MeasureZmodDistEq
public import Proofs.Measure.MeasureZmodDist61
public import Proofs.Measure.MeasureDistNnreal16
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureZmodFilter46
public import Proofs.Measure.MeasureFilterNnrealEq6
public import Proofs.Finset.LogFinsetCardNonempty
public import Proofs.Finset.ExpLogSqrtEq2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs6577

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs77.MeasureFilterNs11

open Classical

set_option maxHeartbeats 800000 in
theorem log_sqrt_le_lem_84 (hH : expNnrealDef_4) (hT : aux_sym_10207.AuxNs77.zmodExpLogDef_2) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C →
    ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (aux_sym_491 : ℕ) (D R o ε U δ : ℝ),
    AuxNs4777.LogStruct9 ce c B x sc h → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → expDef_21 η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ aux_sym_491 →
    (aux_sym_491 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ S : AuxStruct309 w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
      ∃ ζ : ∀ α : σ₀ × Fin (r + 1), ZmodDistLogStruct2 w sc q' ((nnrealDef_104 r (g α.1) α.2).aux_sym_3831 h η),
        (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) ∧
        aux_sym_7087 (nnrealDef_174 r S.st.y q' (Real.toNNReal (2 / 5 * h)) aux_sym_491) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)
          ((C * ε + C * r ^ 2 * o + Θ ^ (-A)) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨h_step_19366, hI⟩ := AuxNs2130.log_sqrt_le_lem_12 hH hT
  obtain ⟨h_step_17228, hF⟩ := aux_sym_6797.ExpLogNs2.log_le_lem_740 hH
  obtain ⟨C₄, h_step_30400, hK⟩ := AuxNs6601.log_le_lem_348
  refine ⟨max (max h_step_19366 h_step_17228) 20, fun ce hce => ?_⟩
  have h_step_12304 : 20 ≤ ce := by omega
  obtain ⟨cF, hF⟩ := hF ce (by omega)
  refine ⟨2 * C₄, fun C hC A => ?_⟩
  obtain ⟨aux_sym_2016, hI⟩ := hI ce (by omega) (A + 1)
  obtain ⟨aux_sym_1123, hK⟩ := hK C (by linarith) ce
  refine ⟨max (max aux_sym_2016 cF) (max aux_sym_1123 (⌈C⌉₊ + ⌈2 * |A|⌉₊ + 6000)), fun c hc => ?_⟩
  have h_step_51065 : aux_sym_2016 ≤ c := by omega
  have hcF : cF ≤ c := by omega
  have h_step_55273 : aux_sym_1123 ≤ c := by omega
  have h_step_30259 : ⌈C⌉₊ + ⌈2 * |A|⌉₊ + 6000 ≤ c := by omega
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ aux_sym_491 D R o ε U δ hS hSt hr1 hrm hmn h_step_29959 h_step_25833 h_step_21851 h_step_55426 hlq hq'
    h_step_32113 h_step_23884 hε0 aux_sym_3785 hD0 hD1 hR1 aux_sym_8036 h_step_6475 h_step_6791 hδ aux_sym_8118 aux_sym_3777 S
  have h_step_10688 : C ≤ c := by
    have h1 : C ≤ ⌈C⌉₊ := Nat.le_ceil C
    have h2 : ((⌈C⌉₊ : ℕ) : ℝ) ≤ c := by exact_mod_cast (show ⌈C⌉₊ ≤ c by omega)
    linarith
  have h_step_30459 : 2 * A + 2 ≤ c := by
    have h1 : 2 * |A| ≤ ⌈2 * |A|⌉₊ := Nat.le_ceil _
    have h2 : ((⌈2 * |A|⌉₊ : ℕ) : ℝ) + 6000 ≤ c := by
      exact_mod_cast (show ⌈2 * |A|⌉₊ + 6000 ≤ c by omega)
    have h3 : A ≤ |A| := le_abs_self A
    linarith
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have h_step_16016 : (100 : ℝ) ≤ Θ := hSt.ge
  have h_step_23845 : 0 < Θ := by linarith
  have h_step_36657 : 1 ≤ Θ := by linarith
  have aux_sym_7601 : ∀ y : ℝ, y ≤ c → Θ ^ y ≤ sc.T := fun y hy =>
    (Real.rpow_le_rpow_of_exponent_le h_step_36657 hy).trans (by rw [Real.rpow_natCast]; exact hSt.pow_le)
  have hS2 : Θ ^ (3 : ℕ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h1 : Θ ^ ((c : ℝ) * (1 / 2000)) ≤ sc.T ^ (1 / 2000 : ℝ) := by
      rw [Real.rpow_mul h_step_23845.le, Real.rpow_natCast]
      exact Real.rpow_le_rpow (by positivity) hSt.pow_le (by norm_num)
    have h2 : (6000 : ℝ) ≤ c := by exact_mod_cast (show 6000 ≤ c by omega)
    calc Θ ^ (3 : ℕ) = Θ ^ (3 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
      _ ≤ Θ ^ ((c : ℝ) * (1 / 2000)) := Real.rpow_le_rpow_of_exponent_le h_step_36657 (by linarith)
      _ ≤ _ := h1
  have hL : sc.T ^ (1 / 1000 : ℝ) = (sc.T ^ (1 / 2000 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  generalize h_step_28179 : sc.T ^ (1 / 2000 : ℝ) = aux_sym_7370 at hS2 hL
  have h_step_7507 : (10 : ℝ) ^ 6 ≤ Θ ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) h_step_16016 3
  have h_step_5409 : (10 : ℝ) ^ 6 ≤ aux_sym_7370 := h_step_7507.trans hS2
  have h_step_47936 : Θ ≤ aux_sym_7370 := (le_self_pow₀ h_step_36657 (by norm_num)).trans hS2
  have h_step_34255 : (10 : ℝ) ^ 6 * aux_sym_7370 ≤ aux_sym_7370 ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right h_step_5409 (by linarith)
  have h_step_17536 : 2 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hL]
    linarith
  have h_step_23698 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_step_17309 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_step_50137 : aux_sym_7357.auxDef_12108 sc := by
    refine ⟨?_, ?_, ?_⟩
    · calc (10 : ℝ) ^ 5000 = 100 ^ 2500 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
        _ ≤ 100 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ Θ ^ c := pow_le_pow_left₀ (by norm_num) h_step_16016 c
        _ ≤ sc.T := hSt.pow_le
    · linarith [hSt.aux_sym_4386]
    · rw [hS.aux_sym_3761, Real.rpow_neg aux_sym_4786.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 h_step_12304)

  have h_step_10059 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 (by omega)
  have aux_sym_8602 : 0 < h := lt_of_lt_of_le (by positivity) (h_step_10059.trans hS.fld_2143)
  have aux_sym_10464 : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h_step_49552 aux_sym_4786.le
  have h_step_6216 : 100 * sc.T ≤ h := by linarith [hS.fld_2143]
  have hϖ : ((Real.toNNReal (2 / 5 * h) : ℝ≥0) : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by positivity)
  have h_step_2318 : 0 < Real.toNNReal (2 / 5 * h) := Real.toNNReal_pos.mpr (by positivity)
  have h_step_17128 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le (by linarith) aux_sym_9572
  have h_step_11548 : 1 ≤ sc.lo := le_trans (one_le_pow₀ h_step_17128) hS.aux_sym_4805
  have h_step_40752 : 1 ≤ sc.Y := h_step_11548.trans sc.aux_le_lem_5434
  have h_step_39069 : sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q' :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_step_40752 (by omega)) (by positivity)) hq'
  have h_step_27720 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have h_step_27044 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_step_22689 : (q' : ℝ) ≤ q := by
    have h1 : (1 : ℝ) ≤ 3 ^ r * (r + 1) * sc.T ^ 10 := by
      have h3 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
      have h4 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h3 h4) (one_le_pow₀ aux_sym_9572)
    calc (q' : ℝ) = q' * 1 := by ring
      _ ≤ q' * (3 ^ r * (r + 1) * sc.T ^ 10) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = q' * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ q := h_step_55426
  have h_step_52689 : Real.log q' ≤ Real.log q := Real.log_le_log (by linarith) h_step_22689
  have h_step_17082 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := hlq.trans h_step_17309
  have h_step_34484 : Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_52689.trans h_step_17082
  have h_step_49549 : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_step_5451 : Real.log q ≤ sc.T := h_step_17082.trans h_step_23698
  have h_step_29097 : Real.log q' ≤ sc.T := h_step_34484.trans h_step_23698
  obtain ⟨Q, h_step_49587⟩ : ∃ Q : ℕ, Q = q * ⌈sc.T⌉₊ ^ 10 := ⟨_, rfl⟩
  have h_step_15233 : 0 < ⌈sc.T⌉₊ := Nat.ceil_pos.mpr aux_sym_4786
  haveI : NeZero Q := ⟨by rw [h_step_49587]; exact mul_ne_zero (NeZero.ne q) (pow_ne_zero _ h_step_15233.ne')⟩
  have hc0 : (0 : ℝ) < ⌈sc.T⌉₊ := by exact_mod_cast h_step_15233
  have h_step_23256 : (Q : ℝ) = q * (⌈sc.T⌉₊ : ℝ) ^ 10 := by rw [h_step_49587]; push_cast; ring
  have h_step_1655 : sc.T ≤ (⌈sc.T⌉₊ : ℝ) := Nat.le_ceil _
  have h_step_23514 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by
    have := Nat.ceil_lt_add_one aux_sym_4786.le
    linarith
  have hQ : (q : ℝ) * sc.T ^ 10 ≤ Q := by
    rw [h_step_23256]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ aux_sym_4786.le h_step_1655 10) (by linarith)
  have h_step_46539 : (q' : ℝ) ≤ Q := by
    have : (q : ℝ) ≤ q * sc.T ^ 10 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ aux_sym_9572)
    linarith
  have h_step_19930 : 2 * sc.T ≤ sc.T ^ 2 := by linarith
  have h_step_47768 : Real.log (⌈sc.T⌉₊ : ℝ) ≤ 4000 * aux_sym_7370 := by
    have h1 := Real.log_le_rpow_div hc0.le (by norm_num : (0 : ℝ) < 1 / 4000)
    have h2 : (⌈sc.T⌉₊ : ℝ) ^ (1 / 4000 : ℝ) ≤ (sc.T ^ 2) ^ (1 / 4000 : ℝ) :=
      Real.rpow_le_rpow hc0.le (by linarith) (by norm_num)
    have h3 : (sc.T ^ 2) ^ (1 / 4000 : ℝ) = aux_sym_7370 := by
      rw [← h_step_28179, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
      norm_num
    rw [h3] at h2
    have h4 : (⌈sc.T⌉₊ : ℝ) ^ (1 / 4000 : ℝ) / (1 / 4000) = 4000 * (⌈sc.T⌉₊ : ℝ) ^ (1 / 4000 : ℝ) := by ring
    linarith
  have h_step_6634 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_step_23256, Real.log_mul (by positivity) (by positivity), Real.log_pow, hL]
    push_cast
    linarith [h_step_34255, hlq, h_step_47936, h_step_47768, h_step_5409]
  have h_step_32459 : Real.log Q ≤ sc.T := h_step_6634.trans h_step_23698
  have aux_sym_4939 : 100 ≤ sc.G := by linarith [sc.aux_sym_10381]
  have h_step_41708 : h ≤ sc.G := by
    have h1 : h ≤ h * sc.T := le_mul_of_one_le_right aux_sym_8602.le aux_sym_9572
    have h2 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ h_step_17128 (by omega)
    linarith [hS.fld_2759]
  obtain ⟨R₀, h_step_12208⟩ : ∃ R₀ : ℕ, R₀ = ⌈2 / 5 * h * sc.G ^ 2⌉₊ := ⟨_, rfl⟩
  have h_step_27509 : 2 / 5 * h * sc.G ^ 2 ≤ R₀ := by rw [h_step_12208]; exact Nat.le_ceil _
  have h_step_1575 : (R₀ : ℝ) ≤ sc.G ^ 4 := by
    have h1 : (R₀ : ℝ) < 2 / 5 * h * sc.G ^ 2 + 1 := by
      rw [h_step_12208]
      exact Nat.ceil_lt_add_one (by positivity)
    have h2 : h * sc.G ^ 2 ≤ sc.G ^ 3 := by
      calc h * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 := mul_le_mul_of_nonneg_right h_step_41708 (sq_nonneg _)
        _ = sc.G ^ 3 := by ring
    have h3 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
    have h4 : 2 * sc.G ^ 3 ≤ sc.G ^ 4 := by
      calc 2 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = sc.G ^ 4 := by ring
    linarith
  have h_step_32069 : 1 ≤ Fintype.card σ₀ := Fintype.card_pos_iff.mpr aux_sym_8036
  have h_step_10213 : aux_sym_491 ≤ Fintype.card σ₀ * R₀ := by
    have h1 : Θ ^ C ≤ sc.G ^ 2 := by
      have h4 := aux_sym_7601 C h_step_10688
      have h5 : sc.G ≤ sc.G ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
      linarith [sc.aux_sym_10381]
    have h2 : (aux_sym_491 : ℝ) ≤ R₀ := by
      calc (aux_sym_491 : ℝ) ≤ 2 / 5 * h * Θ ^ C := h_step_23884
        _ ≤ 2 / 5 * h * sc.G ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ R₀ := h_step_27509
    have h3 : aux_sym_491 ≤ R₀ := by exact_mod_cast h2
    exact h3.trans (Nat.le_mul_of_pos_left R₀ h_step_32069)
  have h_step_21596 : ∀ a, (aux_sym_2427.aux_decl_583 (g a)).AuxNs149 m 0 (logDef_54 η) := fun a =>
    ExpLogNs22.aux_lem_24601 h_step_25833 (fun k => h_step_29959.1 a k) (fun k => h_step_29959.2 a k)
  have h_step_51776 : ∀ α : σ₀ × Fin (r + 1), (nnrealDef_104 r (g α.1) α.2).AuxNs149 m 0 (logDef_54 η) := fun α =>
    ExpLogNs22.aux_lem_24343 h_step_25833 hr1 (fun k => h_step_29959.1 α.1 k) (fun k => h_step_29959.2 α.1 k) α.2
  have hFc := hF c hcF Θ B x w sc h η (Fintype.card (σ₀ × Fin (r + 1))) m q' hS hSt hmn h_step_39069
  have J : ∀ a, w.AuxNs3805 sc q ((aux_sym_2427.aux_decl_583 (g a)).aux_sym_3831 h η) := fun a =>
    Classical.choice ((hFc _ (h_step_21596 a)).2 q h_step_22689 h_step_5451)
  have h_step_42608 : ∀ a, w.AuxNs3805 sc Q ((aux_sym_2427.aux_decl_583 (g a)).aux_sym_3831 h η) := fun a =>
    Classical.choice ((hFc _ (h_step_21596 a)).2 Q h_step_46539 h_step_32459)
  have J₀ : ∀ α : σ₀ × Fin (r + 1), w.AuxNs3805 sc q' ((nnrealDef_104 r (g α.1) α.2).aux_sym_3831 h η) := fun α =>
    Classical.choice ((hFc _ (h_step_51776 α)).2 q' le_rfl h_step_29097)
  have aux_sym_8526 := ExpLogNs22.sqrt_card_of_log_lem_10 S.st h_step_50137 h_step_17082 hQ h_step_6634 h_step_42608 J
  obtain ⟨aux_sym_8859, heI⟩ : ∃ e : ℝ, e = ε * Real.sqrt (Fintype.card σ₀) + 2 / sc.T * Real.sqrt (Fintype.card σ₀) :=
    ⟨_, rfl⟩
  rw [← heI] at aux_sym_8526
  have h_step_26311 : 0 ≤ aux_sym_8859 := by
    rw [heI]
    exact add_nonneg (mul_nonneg hε0 (Real.sqrt_nonneg _))
      (mul_nonneg (div_nonneg (by norm_num) aux_sym_4786.le) (Real.sqrt_nonneg _))
  have hrows := ExpLogNs22.sqrt_lem r h_step_26311 aux_sym_8526
  have h_step_19795 : ∀ v : Option ℤ, ((aux_sym_10207.Filter.aux_sym_4323 v : ℝ≥0) : ℝ) ≤ 4 := by
    intro v
    rcases v with _ | u <;> simp [aux_sym_10207.Filter.aux_sym_4323] <;> norm_num
  have h_step_49403 : 0 ≤ (r : ℝ) * Real.sqrt (r + 1) * aux_sym_8859 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg r) (Real.sqrt_nonneg _)) h_step_26311
  have aux_sym_9320 : ∀ i : Fin 3, aux_sym_7087 (AuxStruct302.smul (aux_sym_10207.Filter.aux_sym_4323 (aux_sym_10207.Filter.aux_sym_1160 i))
        (aux_sym_86.aux_sym_201 (fun _ : σ₀ × Fin (r + 1) => q') (aux_sym_10207.Filter.aux_sym_1160 i) 0 (nnrealDef_57 r S.st.y)))
      (AuxStruct302.smul (aux_sym_10207.Filter.aux_sym_4323 (aux_sym_10207.Filter.aux_sym_1160 i))
        (aux_sym_86.aux_sym_201 (fun _ : σ₀ × Fin (r + 1) => q') (aux_sym_10207.Filter.aux_sym_1160 i) 0
          (nnrealDef_57 r (AuxStruct302.aux_decl_151 fun a => (J a).toAuxStruct96.toAuxStruct302))))
      (4 * (r * Real.sqrt (r + 1) * aux_sym_8859)) := fun i =>
    aux_lem_22123 (aux_sym_7087.smul _ (aux_sym_86.of_zmod_nnreal_lem_5 (q' := fun _ : σ₀ × Fin (r + 1) => q') _ 0 hrows))
      (mul_le_mul_of_nonneg_right (h_step_19795 _) h_step_49403)
  have aux_sym_2202 : auxDef_4804 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have h_step_47652 : U ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := Real.rpow_nonneg aux_sym_4786.le (1 / 1000 : ℝ)
    linarith
  have h_step_2299 := fun v => hK c h_step_55273 Θ B x w sc h η m r σ₀ g q q' aux_sym_491 D R o ε U δ hS hSt hr1 hrm hmn h_step_29959 h_step_55426 hlq
    h_step_32113 h_step_23884 hD0 hD1 hR1 aux_sym_8036 h_step_6475 h_step_6791 hδ h_step_47652 S v
  have h1 : aux_sym_7087 (aux_sym_10207.Filter.nnrealDef_221 (Real.toNNReal (2 / 5 * h)) aux_sym_491 fun v =>
        aux_sym_86.aux_sym_201 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (nnrealDef_57 r S.st.y))
      (aux_sym_10207.Filter.nnrealDef_221 (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R₀) fun v =>
        aux_sym_86.aux_sym_201 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (nnrealDef_57 r S.st.y))
      (3 * (4 * (C₄ * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) + 4 / (2 / 5 * h))) := by
    have h0 := aux_sym_7087.smul 3 (of_nnreal_lem_19 aux_sym_10207.Filter.aux_sym_11033 aux_sym_2202 (by norm_num) h_step_2318 h_step_10213
      (fun i => AuxStruct302.smul (aux_sym_10207.Filter.aux_sym_4323 (aux_sym_10207.Filter.aux_sym_1160 i))
        (aux_sym_86.aux_sym_201 (fun _ : σ₀ × Fin (r + 1) => q') (aux_sym_10207.Filter.aux_sym_1160 i) 0 (nnrealDef_57 r S.st.y)))
      (fun i => by rw [hϖ]; exact h_step_2299 (aux_sym_10207.Filter.aux_sym_1160 i)))
    refine aux_lem_22123 h0 (le_of_eq ?_)
    rw [hϖ]
    norm_num
  have h2 : aux_sym_7087 (aux_sym_10207.Filter.nnrealDef_221 (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R₀) fun v =>
        aux_sym_86.aux_sym_201 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (nnrealDef_57 r S.st.y))
      (aux_sym_10207.Filter.nnrealDef_221 (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R₀) fun v =>
        aux_sym_86.aux_sym_201 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (nnrealDef_57 r (AuxStruct302.aux_decl_151 fun a => (J a).toAuxStruct96.toAuxStruct302)))
      (3 * (4 * (r * Real.sqrt (r + 1) * aux_sym_8859) + 2 / (2 / 5 * h))) := by
    have h0 := aux_sym_7087.smul 3 (aux_sym_7087.aux_sym_5632 aux_sym_10207.Filter.aux_sym_11033 aux_sym_2202 (by norm_num) h_step_2318 (Fintype.card σ₀ * R₀) aux_sym_9320)
    refine aux_lem_22123 h0 (le_of_eq ?_)
    rw [hϖ]
    norm_num
  have h3 := hI c h_step_51065 Θ B x w sc h η m r σ₀ g hS hSt hr1 hrm hmn h_step_29959 h_step_50137 aux_sym_8036 q q' h_step_55426 h_step_49549 hq' J J₀ R₀
    h_step_27509 h_step_1575
  have hch := aux_lem_17280 h1 (aux_lem_17280 h2 h3)
  have hr0 : (10 * (r : ℝ≥0)) ≠ 0 := by
    have : (0 : ℝ≥0) < r := by exact_mod_cast hr1
    positivity
  have aux_sym_4595 := aux_sym_7087.smul (10 * r : ℝ≥0)⁻¹ hch
  rw [ExpLogNs22.eq_of_nnreal_lem_338, inv_mul_cancel₀ hr0, ExpLogNs22.aux_eq_lem_9893] at aux_sym_4595
  have hζ : ∀ α : σ₀ × Fin (r + 1), ∃ ζ : ZmodDistLogStruct2 w sc q' ((nnrealDef_104 r (g α.1) α.2).aux_sym_3831 h η),
      ζ.toAuxStruct302 = (J₀ α).toAuxStruct96.toAuxStruct302 ∧ aux_sym_7357.ZmodNnrealStruct ζ := fun α => aux_sym_7357.eq_of_log_nnreal_lem_2 h_step_50137 h_step_34484 (J₀ α)
  choose ζ h_step_37493 h_step_9702 using hζ
  refine ⟨ζ, h_step_9702, ?_⟩
  have hpi : (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) = AuxStruct302.aux_decl_151 fun α => (J₀ α).toAuxStruct96.toAuxStruct302 := by
    congr 1
    funext α
    exact h_step_37493 α
  rw [hpi]
  refine aux_lem_22123 aux_sym_4595 ?_
  have hM : Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) =
      Real.sqrt (Fintype.card σ₀) * Real.sqrt ((r : ℝ) + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    exact Real.sqrt_mul (Nat.cast_nonneg _) _
  have hs1 : 1 ≤ Real.sqrt (Fintype.card σ₀ : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast h_step_32069)
  have aux_sym_799 : 1 ≤ Real.sqrt ((r : ℝ) + 1) := Real.one_le_sqrt.mpr (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
  have h_step_39528 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hu : sc.T ^ (-(9 / 10 : ℝ)) ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_41579 : 1 / sc.T ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_18337 : 1 / h ≤ sc.T ^ (-(1 / 2 : ℝ)) :=
    le_trans (one_div_le_one_div_of_le aux_sym_4786 (by linarith)) h_step_41579
  have h_step_20429 : 0 < Θ ^ A := Real.rpow_pos_of_pos h_step_23845 A
  have hA2 : Θ ^ (A + 1) ≤ sc.T ^ (1 / 2 : ℝ) := by
    have h5 := Real.rpow_le_rpow (by positivity) (aux_sym_7601 _ h_step_30459) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.rpow_mul h_step_23845.le, show (2 * A + 2) * (1 / 2 : ℝ) = A + 1 by ring] at h5
  have aux_sym_5044 : Θ ^ (A + 1) = Θ ^ A * Θ := by rw [Real.rpow_add h_step_23845, Real.rpow_one]
  have aux_sym_9466 : 100 * Θ ^ A ≤ sc.T ^ (1 / 2 : ℝ) := by
    have h5 : 100 * Θ ^ A ≤ Θ ^ A * Θ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left h_step_16016 h_step_20429.le
    linarith
  have hτ : 100 * sc.T ^ (-(1 / 2 : ℝ)) ≤ Θ ^ (-A) := by
    rw [Real.rpow_neg aux_sym_4786.le, Real.rpow_neg h_step_23845.le]
    have aux_sym_8951 : 0 < sc.T ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos aux_sym_4786 _
    calc 100 * (sc.T ^ (1 / 2 : ℝ))⁻¹ = 100 / sc.T ^ (1 / 2 : ℝ) := by ring
      _ ≤ 100 / (100 * Θ ^ A) := div_le_div_of_nonneg_left (by norm_num) (by positivity) aux_sym_9466
      _ = (Θ ^ A)⁻¹ := by field_simp
  have hv₁ : 100 * Θ ^ (-(A + 1)) ≤ Θ ^ (-A) := by
    rw [show -(A + 1) = -A + (-1) by ring, Real.rpow_add h_step_23845, Real.rpow_neg_one]
    have h5 : Θ⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h_step_16016
    have aux_sym_10106 : 0 < Θ ^ (-A) := Real.rpow_pos_of_pos h_step_23845 _
    have h7 : Θ ^ (-A) * Θ⁻¹ ≤ Θ ^ (-A) * (100 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h5 aux_sym_10106.le
    linarith
  have h_step_23888 : 0 ≤ Θ ^ (-(A + 1)) := (Real.rpow_pos_of_pos h_step_23845 _).le
  have key := ExpLogNs22.aux_lem_19674 (r := (r : ℝ)) (C := C) (C₄ := C₄) (ε := ε) (o := o) (h := h) (T := sc.T)
    (s := Real.sqrt (Fintype.card σ₀)) (t := Real.sqrt ((r : ℝ) + 1)) (u := sc.T ^ (-(9 / 10 : ℝ)))
    (v := Θ ^ (-A)) (v₁ := Θ ^ (-(A + 1))) (τ := sc.T ^ (-(1 / 2 : ℝ))) h_step_39528 h_step_30400 (by linarith) hε0 h_step_6475 hs1 aux_sym_799
    aux_sym_4786 aux_sym_8602 hu h_step_41579 h_step_18337 hτ hv₁ h_step_23888
  have hcoe : (((10 * (r : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) = (10 * (r : ℝ))⁻¹ := by push_cast; ring
  rw [hcoe, hM, heI]
  refine le_trans (le_of_eq ?_) key
  ring

end aux_sym_10207.AuxNs259.AuxNs6577
