module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Measure.MeasureZmodFilter46
import Proofs.Topology.FilterDistLogEq
import Proofs.General.LogSqrt
import Proofs.Metric.DistNnrealLe8
import Proofs.Measure.MeasureDistExp
import Proofs.Measure.MeasureZmodDistDefs

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs6601

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.Filter aux_sym_10207.AuxNs77 aux_sym_10207.AuxNs829

open Classical

namespace FilterExpNs2

theorem aux_le_lem_46 {aux_sym_4323 aux_sym_3410 aux_sym_8995 ϖ aux_sym_491 t : ℝ} (h_step_19795 : aux_sym_4323 ≤ 4) (h_step_52087 : 0 ≤ aux_sym_3410) (h_step_23859 : 0 ≤ aux_sym_8995) (hϖ : 1 ≤ ϖ) (ht : t ≤ 1)
    (hc : ϖ * (4 * aux_sym_3410 + 4 * aux_sym_8995 + 2) + 4 ≤ aux_sym_491) : aux_sym_4323 * aux_sym_3410 + t ≤ aux_sym_491 / ϖ := by
  rw [le_div_iff₀ (by linarith)]
  have h1 : aux_sym_4323 * aux_sym_3410 ≤ 4 * aux_sym_3410 := mul_le_mul_of_nonneg_right h_step_19795 h_step_52087
  have h2 : aux_sym_4323 * aux_sym_3410 + t ≤ 4 * aux_sym_3410 + 4 * aux_sym_8995 + 2 := by linarith
  have h3 : (aux_sym_4323 * aux_sym_3410 + t) * ϖ ≤ (4 * aux_sym_3410 + 4 * aux_sym_8995 + 2) * ϖ := mul_le_mul_of_nonneg_right h2 (by linarith)
  nlinarith

theorem aux_sym_6813 {aux_sym_4323 o r T : ℝ} (h_step_19795 : aux_sym_4323 ≤ 4) (ho : 0 ≤ o) (hr : 1 ≤ r) (hT : 1 ≤ T)
    (h_step_16153 : 17 * (r + 1) ^ 2 ≤ T ^ (1 / 10 : ℝ)) :
    aux_sym_4323 * ((r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹) + T⁻¹ ≤ 1000 * r ^ 2 * o + T ^ (-(9 / 10 : ℝ)) := by
  have aux_sym_4786 : 0 < T := by linarith
  have ha : 0 < T⁻¹ := inv_pos.2 aux_sym_4786
  have e : T ^ (-(9 / 10 : ℝ)) = T ^ (1 / 10 : ℝ) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add aux_sym_4786]
    norm_num
  have hX : 0 ≤ (r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹ := by positivity
  have h1 : aux_sym_4323 * ((r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹) ≤
      4 * ((r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹) := mul_le_mul_of_nonneg_right h_step_19795 hX
  have h2 : 4 * (r + 1) ^ 2 * o ≤ 1000 * r ^ 2 * o :=
    mul_le_mul_of_nonneg_right (by nlinarith) ho
  have h3 : (4 * (r + 1) ^ 2 + 4 * (2 * r + r + 3) + 1) * T⁻¹ ≤ 17 * (r + 1) ^ 2 * T⁻¹ :=
    mul_le_mul_of_nonneg_right (by nlinarith) ha.le
  have h4 : 17 * (r + 1) ^ 2 * T⁻¹ ≤ T ^ (1 / 10 : ℝ) * T⁻¹ := mul_le_mul_of_nonneg_right h_step_16153 ha.le
  rw [e]
  nlinarith [h1, h2, h3, h4]

end FilterExpNs2

theorem log_le_lem_348 : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∀ ce : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (aux_sym_491 : ℕ) (D R o ε U δ : ℝ),
    AuxNs4777.LogStruct9 ce c B x sc h → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → expDef_21 η m g → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ aux_sym_491 →
    (aux_sym_491 : ℝ) ≤ 2 / 5 * h * Θ ^ C → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o →
    o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ S : AuxStruct309 w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ, ∀ v : AuxNs269,
      AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (aux_sym_86.aux_sym_201 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (nnrealDef_57 r S.st.y)))
        (aux_sym_491 / (2 / 5 * h)) (C₀ * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) := by
  refine ⟨1000, by norm_num, fun C hC ce => ⟨10000 * (⌈1000 * (C / 1000)⌉₊ + 1), fun c hc => ?_⟩⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ aux_sym_491 D R o ε U δ h_step_55044 h_step_49494 hr1 hrm hmn h_step_29959 hq hlq h_step_32113 h_step_23884
    hD0 hD1 hR1 aux_sym_8036 h_step_6475 h_step_6791 hδ hU S v
  have h_step_8670 : 1 ≤ C / 1000 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have h_step_36867 : 1000 * (C / 1000) = C := by ring
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith [h_step_49494.ge]
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_7601 : Θ ^ (10000 * (⌈1000 * (C / 1000)⌉₊ + 1)) ≤ sc.T :=
    (pow_le_pow_right₀ h_step_36657 hc).trans h_step_49494.pow_le
  have h_step_6216 : sc.T ^ (10000 * (⌈1000 * (C / 1000)⌉₊ + 1)) ≤ h :=
    (pow_le_pow_right₀ aux_sym_9572 hc).trans h_step_55044.fld_2143
  have h_step_23650 : 1 ≤ h := le_trans (one_le_pow₀ aux_sym_9572) h_step_55044.fld_2143
  have h_step_17128 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
  have hΛ : (h * sc.T) ^ (10000 * (⌈1000 * (C / 1000)⌉₊ + 1)) ≤ sc.ω.Λ :=
    (pow_le_pow_right₀ h_step_17128 hc).trans h_step_55044.fld_1990
  have h_step_36334 : (1 : ℝ) ≤ Fintype.card σ₀ := by exact_mod_cast Fintype.card_pos
  have hrM : (r : ℝ) + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; nlinarith
  have h_step_38262 : sc.T ^ 10 ≤ (q : ℝ) := by
    refine le_trans ?_ hq
    have h1 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
    have h2 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ r + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have h4 : (0 : ℝ) ≤ sc.T ^ 10 := by positivity
    calc sc.T ^ 10 = 1 * 1 * 1 * sc.T ^ 10 := by ring
      _ ≤ (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by gcongr
  have aux_sym_9303 : 1 ≤ Real.log q := by
    have h_step_50869 : sc.T ≤ sc.T ^ 10 := le_self_pow₀ (by linarith [sc.aux_sym_5686]) (by norm_num)
    have hq3 : Real.exp 1 ≤ (q : ℝ) := by linarith [Real.exp_one_lt_d9, sc.aux_sym_5686]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log q := Real.log_le_log (Real.exp_pos 1) hq3
  have h_step_12390 : 0 ≤ aux_sym_1607 S.st.y := by
    unfold aux_sym_1607; split_ifs
    exacts [dist_nonneg, le_rfl]
  have h_step_31800 := AuxNs5984.aux_le_lem_6835 (by linarith) h_step_6475 S.st.rat
  have hch : (((r + 1).choose 2 : ℕ) : ℝ) ≤ ((r : ℝ) + 1) ^ 2 := by
    have h1 : (((r + 1).choose 2 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) :=
      Nat.choose_le_pow_div 2 (r + 1)
    have h2 : ((r + 1 : ℕ) : ℝ) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 :=
      div_le_self (by positivity) (by norm_num [Nat.factorial])
    push_cast at h1 h2
    linarith
  have N := AuxNs5643.aux_sym_5639 (C / 1000) sc.T h Θ sc.ω.Λ r (Fintype.card (σ₀ × Fin (r + 1))) (Real.log q) R D o aux_sym_491
    (aux_sym_1607 S.st.y) (((r + 1).choose 2 : ℕ) : ℝ) h_step_8670 sc.aux_sym_5686 h_step_49494.ge aux_sym_7601 h_step_6216 hΛ h_step_49494.hT
    (by exact_mod_cast hr1) hrM h_step_49494.names aux_sym_9303 hlq (by rw [h_step_36867]; exact h_step_32113) (by rw [h_step_36867]; exact h_step_23884)
    hD0 hD1 hR1 h_step_6475 h_step_6791 h_step_12390 h_step_31800 (by positivity) hch
  dsimp only at N
  obtain ⟨⟨aux_sym_8602, h_step_4953, h_step_5649, hTS, h_step_44833, hδ1, hδ2, hwit⟩, ⟨h_step_25227, h_step_37703⟩, ⟨h_step_36354, hσ1, h_step_52940, h_step_13608, heR, h_step_21329⟩,
      ⟨h_step_44170, h_step_14626, h_step_37858, h_step_18596, hc1, -, -⟩, -, -, ⟨-, h_step_19773, -, -⟩⟩ := N
  have h_step_4520 : AuxStruct74 ((h * sc.T) ^ 3) sc.T sc.T⁻¹ := ⟨h_step_4953, h_step_5649, hTS, h_step_44833, hδ1, hδ2, ⟨sc.ω, hwit⟩⟩
  have hrows := FilterDistNs3.log_lem_54 h_step_4520 hr1 (y := S.st.y) (by linarith) hD0 h_step_6475 h_step_25227 h_step_37703 S.st.rat
  have h_step_47210 : Real.log (∏ _α : σ₀ × Fin (r + 1), (q : ℝ)) ≤
      (Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) + 1) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]; exact h_step_13608
  have h_step_1308 := aux_sym_10207.aux_sym_86.log_lem_4 (q := fun _ : σ₀ × Fin (r + 1) => q) (q' := fun _ : σ₀ × Fin (r + 1) => q')
    h_step_4520 v 0 (by rw [NNReal.coe_zero, add_zero]; exact h_step_36354) hσ1 h_step_52940 h_step_47210
    (by rw [NNReal.coe_zero, add_zero]; exact heR) h_step_21329 hrows
  simp only [NNReal.coe_zero, add_zero] at h_step_1308
  have h_step_19795 : ((aux_sym_10207.Filter.aux_sym_4323 v : ℝ≥0) : ℝ) ≤ 4 := by
    cases v <;> simp [aux_sym_10207.Filter.aux_sym_4323] <;> norm_num
  have aux_sym_4595 := aux_lem_31831 h_step_4520 (aux_sym_10207.Filter.aux_sym_4323 v) (by linarith) heR h_step_21329 h_step_1308
  have h_step_12380 : (17 : ℝ) ^ (1000 : ℕ) ≤ sc.T := by
    have h_step_29575 : 1000 ≤ c := by
      have : 10000 ≤ 10000 * (⌈1000 * (C / 1000)⌉₊ + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
    calc (17 : ℝ) ^ (1000 : ℕ) ≤ 100 ^ (1000 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ Θ ^ (1000 : ℕ) := pow_le_pow_left₀ (by norm_num) h_step_49494.ge _
      _ ≤ Θ ^ c := pow_le_pow_right₀ h_step_36657 h_step_29575
      _ ≤ sc.T := h_step_49494.pow_le
  have h_step_16774 : (17 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    calc (17 : ℝ) = ((17 : ℝ) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h_step_12380 (by norm_num)
  have aux_sym_7333 : (0 : ℝ) ≤ Fintype.card (σ₀ × Fin (r + 1)) := Nat.cast_nonneg _
  have hr' : (r : ℝ) + 1 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    hrM.trans ((le_mul_of_one_le_right aux_sym_7333 aux_sym_9303).trans h_step_19773)
  have hp : sc.T ^ (1 / 1000 : ℝ) * (sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ)) ≤ sc.T ^ (1 / 10 : ℝ) := by
    have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
    rw [← Real.rpow_add aux_sym_4786, ← Real.rpow_add aux_sym_4786]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_16153 : 17 * ((r : ℝ) + 1) ^ 2 ≤ sc.T ^ (1 / 10 : ℝ) := by
    have hr0 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
    calc 17 * ((r : ℝ) + 1) ^ 2 = 17 * (((r : ℝ) + 1) * ((r : ℝ) + 1)) := by ring
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * (sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ)) := by gcongr
      _ ≤ _ := hp
  refine aux_lem_11380 (aux_lem_32701 aux_sym_4595 ?_ le_rfl ?_)
  · exact FilterExpNs2.aux_le_lem_46 h_step_19795 h_step_14626 h_step_37858 h_step_44170 hδ2 hc1
  · exact FilterExpNs2.aux_sym_6813 h_step_19795 h_step_6475 (by exact_mod_cast hr1) aux_sym_9572 h_step_16153

end aux_sym_10207.AuxNs259.AuxNs6601
