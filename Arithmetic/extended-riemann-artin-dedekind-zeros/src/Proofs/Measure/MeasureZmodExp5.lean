module
public import Proofs.Measure.MeasureExpLog11
public import Proofs.Finset.ExpLogNnreal7
public import Proofs.General.LogNnrealLe3
public import Proofs.Measure.MeasureZmodLogLe11
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureZmodExp8
public import Proofs.Measure.MeasureExpLogEq4
public import Proofs.Measure.MeasurePrimeExpLe2
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodLogLe10
public import Proofs.General.NnrealLe4
public import Proofs.General.AuxLeLemmas168
public import Proofs.General.ExpLogSqrtLe20
public import Proofs.General.LogSqrtLe9

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs5531

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs200.AuxNs1625

open Classical

namespace AuxNs1747

theorem aux_lem_22355 {P : aux_sym_2427} {m : ℕ} {η : ℝ} (hη : 0 < η) {k₀ : ℤ} (hk₀ : k₀ ≤ 0)
    (h : P.AuxNs149 m 0 (AuxNs5455.logDef_54 η)) : P.AuxNs149 m k₀ (logDef_79 η) := by
  unfold aux_sym_2427.AuxNs149 at h ⊢
  refine ⟨h.1, h.2.1, h.2.2.1, fun j k aux_sym_8036 => ?_⟩
  obtain ⟨h0, h1⟩ := h.2.2.2 j k aux_sym_8036
  refine ⟨hk₀.trans h0, lt_of_lt_of_le h1 ?_⟩
  unfold AuxNs5455.logDef_54 logDef_79
  apply Int.ceil_mono
  apply div_le_div_of_nonneg_right _ hη.le
  exact Real.log_le_log (by norm_num) (by norm_num)

end AuxNs1747

set_option maxHeartbeats 800000 in
theorem exp_log_le_lem_107 (hH : expNnrealDef_4) : ∃ (h_step_15061 C₀ : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c : ℕ,
    ∀ {B x h_step_41925 Θ : ℝ} {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ]
      {h_step_51540 : Φ × Fin (sc.n + 1) → aux_sym_2427} {k₀ : ℤ} {eq eq₁ e'' : ℕ} {D R o ν h_step_441 U δ δ₁ : ℝ},
    1 ≤ x → AuxNs3481 ce c C₀ B x h_step_41925 Θ sc h η (Fintype.card (Φ × Fin (sc.n + 1))) →
    aux_sym_25 h η (1 / 20) sc.n k₀ → Real.exp (-(k₀ * η)) ≤ h_step_41925 →
    AuxNs259.AuxNs5245 w sc h η (1 / 20) sc.n Φ (2 ^ eq) (2 ^ eq₁) h_step_51540 k₀ D R o ν (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))) →
    sc.T ^ (1 / 1000 : ℝ) / 16 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(3 / 5 : ℝ)) →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 →
    0 ≤ ν → ν ^ 2 ≤ Fintype.card (Φ × Fin (sc.n + 1)) * h_step_441 → h_step_441 ≤ Θ →
    (eq : ℝ) * Real.log 2 ≤ h_step_41925 → eq₁ ≤ eq → e'' + 3 * aux_sym_637 (1 / 20) sc.n + 6 * sc.n ≤ eq₁ →
    sc.n * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ e'' * Real.log 2 →
    ∃ s : AuxStruct23 w sc h η (auxDef_13411 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) (fun _ => 2 ^ e'')
        ((aux_sym_637 (1 / 20) sc.n + 1) * D +
          C * h * Fintype.card (aux_sym_4585 Φ (1 / 20) sc.n) * aux_sym_3513 (1 / 20) sc.n * (h_step_441 + 1))
        (Θ ^ 40) (Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ))) (Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η))),
      aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (auxDef_13411 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η)) s.y (3 * sc.n * Real.log sc.Y)
        (U - Θ ^ 20) (δ + 2 * Real.sqrt η) := by
  obtain ⟨h_step_47002, h_step_4230, C₁, hC₁, hrc⟩ := exp_log_le_lem_101 hH
  obtain ⟨aux_sym_10311, hA⟩ := aux_sym_10207.AuxNs200.zmod_log_le_lem_10
  obtain ⟨h_step_53793, aux_sym_9274⟩ := aux_le_lem_7664 (h_step_4230 + aux_sym_10311 + 8)
  obtain ⟨h_step_40920, hsup⟩ := aux_sym_10207.aux_sym_5838.aux_sym_8401 hH
  refine ⟨max h_step_47002 (max h_step_53793 h_step_40920), h_step_4230 + aux_sym_10311 + 8, C₁ + 1, by linarith, ?_⟩
  intro ce hce
  obtain ⟨c₁, h_step_7709⟩ := hrc ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, hsf'⟩ := aux_sym_9274 ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨cS, h_step_17314⟩ := hsup ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  clear hrc aux_sym_9274 hsup
  refine ⟨2 * (c₁ + c₂ + cS + aux_sym_10311 + ⌈C₁⌉₊ + 100), ?_⟩
  intro B x h_step_41925 Θ w sc h η Φ _ _ _ h_step_51540 k₀ eq eq₁ e'' D R o ν h_step_441 U δ δ₁ hx hS hN hX h_step_26491 aux_sym_8118 aux_sym_3777 h_step_12408 h_step_11209 hD0
    h_step_39816 h_step_6475 h_step_52891 aux_sym_6035 hδ1 h_step_10635 h_step_21177 h_step_12390 h_step_31467 h_step_33375 heq h_step_12373 he'' h_step_28991
  set c₀ : ℕ := c₁ + c₂ + cS + aux_sym_10311 + ⌈C₁⌉₊ + 100 with hc₀
  obtain ⟨h_step_50137, he, h_step_6216, h_step_51151, h_step_40926, -, h_step_10213, h_step_52756, aux_sym_7601, h_step_32167⟩ :=
    hsf' hx (AuxNs3481.mono hx (by omega) le_rfl le_rfl hS)
  clear hsf'
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_step_50137.1
  have h_step_41466 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_8625 : (5000 : ℝ) ≤ Real.log sc.T := ExpLogNs14.log_le_lem_203 h_step_50137.1
  have h_step_31917 : (0 : ℝ) ≤ Real.log sc.T := le_trans (by norm_num) h_step_8625
  have hΘ : (100 : ℝ) ≤ Θ := hS.step.ge
  have h_step_23845 : (0 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have h_step_36657 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have h_step_44881 : (100 : ℝ) ≤ h_step_41925 := hS.fld_1884
  have h_step_5602 : h_step_41925 ≤ Θ := hS.fld_583
  have hn2 : 2 ≤ sc.n := hS.step.fld_2754
  have aux_sym_1930 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hY : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log h_step_41466 (h_step_6216.trans (h_step_51151.trans h_step_40926))
  have h_step_40752 : (1 : ℝ) ≤ Real.log sc.Y := le_trans (by norm_num) (h_step_8625.trans hY)
  have h_step_4250 : (sc.n : ℝ) * 5000 ≤ h_step_41925 :=
    (mul_le_mul_of_nonneg_left (h_step_8625.trans hY) aux_sym_1930).trans hS.aux_sym_4386
  have h_step_50666 : (sc.n : ℝ) ≤ Θ := le_trans (le_mul_of_one_le_right aux_sym_1930 (by norm_num)) (h_step_4250.trans h_step_5602)
  have h_step_23650 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ aux_sym_9572) h_step_32167
  have h_step_7459 : (0 : ℝ) < h := lt_of_lt_of_le one_pos h_step_23650
  have h_step_36435 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log h_step_41466 h_step_6216
  have h_step_48325 : Real.log sc.T ≤ Θ := h_step_36435.trans (hS.hT.trans h_step_5602)
  have h_step_14040 : ∀ a : ℕ, a ≤ 2 * c₀ → (a : ℝ) * Real.log sc.T ≤ sc.n := fun a ha =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) h_step_31917).trans
      ((mul_le_mul_of_nonneg_left h_step_36435 (Nat.cast_nonneg _)).trans hS.log_fld_44)
  have h_step_17555 : ∀ a N : ℕ, 2 * a ≤ 2 * c₀ → sc.n ≤ N → sc.T ^ a ≤ (2 : ℝ) ^ N := fun a N ha hN' =>
    ExpLogNs14.aux_le_lem_523 h_step_41466 h_step_31917 (h_step_14040 (2 * a) ha) hN'
  have h_step_14624 : (aux_sym_637 (1 / 20) sc.n : ℝ) + 1 ≤ h_step_41925 := ExpLogNs14.aux_le_lem_4891 h_step_4250 h_step_44881
  have h_step_4301 : (aux_sym_637 (1 / 20) sc.n : ℝ) ≤ h_step_41925 := le_trans (le_add_of_nonneg_right zero_le_one) h_step_14624
  have h_step_36235 := ExpLogNs14.card_le_lem_365 hS.step.names (h_step_14624.trans h_step_5602)
  have h_step_41701 : 1 / (1 / 20 : ℝ) ≤ h_step_41925 := le_trans (by norm_num) h_step_44881
  have h_step_54183 : Θ ≤ Θ ^ 2 := le_self_pow₀ h_step_36657 (by norm_num)
  have h_step_8675 : 100 * Θ ≤ Θ ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hΘ h_step_23845
  have h_step_17318 : ∀ a : ℕ, a ≤ 2 * c₀ → Θ ^ a ≤ sc.T := fun a ha =>
    (pow_le_pow_right₀ h_step_36657 ha).trans hS.step.pow_le
  have h_step_13744 : Θ ^ 2 ≤ sc.T := h_step_17318 2 (by omega)
  have aux_sym_9449 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
  have h_step_24167 : Θ ^ 8 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (pow_le_pow_right₀ h_step_36657 (by omega)).trans (aux_sym_7601.trans (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)))
  have htT : (sc.T ^ (1 / 1000 : ℝ)) ^ 2 ≤ sc.T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h_step_41466.le]
    calc sc.T ^ ((1 / 1000 : ℝ) * ((2 : ℕ) : ℝ)) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_step_2671 : 10 ^ 6 * Θ ^ 2 ≤ Θ ^ 8 := by
    have h4 : (10 : ℝ) ^ 6 ≤ Θ ^ 6 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hΘ 6)
    calc 10 ^ 6 * Θ ^ 2 ≤ Θ ^ 6 * Θ ^ 2 := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = Θ ^ 8 := by ring
  have h_step_3410 : 100 * Θ ≤ Θ ^ 8 := h_step_8675.trans (le_trans (le_mul_of_one_le_left (by positivity) (by norm_num)) h_step_2671)
  have h_step_52051 : 100 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_3410.trans h_step_24167
  have h_step_55542 : Θ ^ 8 / 16 ≤ U := le_trans (div_le_div_of_nonneg_right h_step_24167 (by norm_num)) aux_sym_8118
  have hS2 : AuxNs3481 ce c₁ h_step_4230 B x h_step_41925 (Θ ^ 2) sc h η (Fintype.card (aux_sym_4585 Φ (1 / 20) sc.n)) := by
    have h2 : AuxNs3481 ce (c₀ * 2) (h_step_4230 + aux_sym_10311 + 8) B x h_step_41925 Θ sc h η (Fintype.card (Φ × Fin (sc.n + 1))) := by
      rw [mul_comm]; exact hS
    exact AuxNs3481.mono hx (by omega) (by omega) le_rfl (AuxNs3481.pow hx (by norm_num) h_step_36235 h2)
  obtain ⟨u, -⟩ := h_step_7709 (e' := e'' + 4 * sc.n) (e₂ := e'' + 2 * sc.n) hx hS2 hN h_step_4301 h_step_41701 hX h_step_26491
    (le_trans (div_le_div_of_nonneg_left aux_sym_9449 (by norm_num) (by norm_num)) aux_sym_8118) aux_sym_3777 h_step_12408 (h_step_11209.trans h_step_54183) hD0
    (h_step_39816.trans (mul_le_mul_of_nonneg_left h_step_54183 h_step_7459.le)) h_step_6475
    (h_step_52891.trans (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num))) le_rfl heq aux_sym_6035 hδ1 h_step_10635 h_step_21177 h_step_12390 h_step_31467
    (h_step_33375.trans h_step_54183) (by omega) (by omega) (by omega)
    (h_step_28991.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Real.log_nonneg (by norm_num))))
  clear h_step_7709
  have hX1 : (1 : ℝ) ≤ Real.exp (-(k₀ * η)) := by
    apply Real.one_le_exp
    have hk : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hN.fld_2185
    exact neg_nonneg.mpr (mul_nonpos_iff.mpr (Or.inr ⟨hk, hN.fld_2681.le⟩))
  obtain ⟨q₀, h_step_13674, h_step_1242, h_step_20304⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈3 * Real.exp (-(k₀ * η))⌉₊
    (by positivity)
  obtain ⟨h_step_40725, h_step_7313⟩ := ExpLogNs14.aux_le_lem_6290 hX1 h_step_1242 h_step_20304
  clear h_step_1242 h_step_20304
  have h_step_1663 : Real.exp (-(k₀ * η)) ≤ Θ := hX.trans h_step_5602
  have h_step_50583 : 8 * Θ ≤ sc.T := le_trans (le_trans (mul_le_mul_of_nonneg_right (by norm_num) h_step_23845) h_step_8675) h_step_13744
  have h_step_26731 : (q₀ : ℝ) ≤ sc.T := h_step_7313.trans ((mul_le_mul_of_nonneg_left h_step_1663 (by norm_num)).trans h_step_50583)
  have h_step_53901 : (10 : ℝ) ≤ sc.T := le_trans (by linarith) h_step_50583
  have h_step_1605 := h_step_17314 (2 * c₀) (by omega) B x w sc h η sc.n k₀ (logDef_79 η) q₀ (3 * sc.n * Real.log sc.Y)
    (U - 3 * Θ ^ 2 + 30 * Real.log sc.T) hS.aux_sym_4392 h_step_50137 hN.fld_2681 (le_trans hS.step.aux_sym_6187 (by norm_num))
    (hN.fld_2185.trans (Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hN.fld_2681.le))) h_step_13674 h_step_26731
    (ExpLogNs14.exp_le_lem_115 hN.fld_2681 hS.step.aux_sym_6187 h_step_40725 h_step_53901)
    (h_step_1663.trans (h_step_54183.trans h_step_13744))
    (ExpLogNs14.exp_le_lem_112 h_step_7459 hS.aux_sym_4392.fld_2550 (h_step_1663.trans (h_step_54183.trans h_step_13744)))
    ((ExpLogNs14.exp_le_lem_12 hN.fld_2681 hS.step.aux_sym_6187).trans (le_trans (by norm_num) h_step_53901))
    (ExpLogNs14.le_of_exp_lem_15 hN.fld_2681 hS.step.eta hN.fld_2185 h_step_1663 (le_trans (by norm_num) hΘ) (h_step_17318 3 (by omega)))
    le_rfl
    (ExpLogNs14.aux_le_lem_469 (h_step_14040 cS (by omega)) (by exact_mod_cast hn2) h_step_40752)
    (ExpLogNs14.log_le_lem_152 aux_sym_3777 htT (le_trans (by linarith) h_step_52051) (h_step_48325.trans (le_trans (by linarith) h_step_52051)) h_step_23845)
  have h_step_7959 : Real.log ((2 ^ (e'' + 4 * sc.n) : ℕ) : ℝ) ≤ Θ := by
    rw [ExpLogNs14.log_eq_lem_40]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Real.log_nonneg (by norm_num))).trans
      (heq.trans h_step_5602)
  have h_step_2772 : 3 * (sc.n : ℝ) * Real.log sc.Y ≤ 3 * Θ := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hS.aux_sym_4386.trans h_step_5602) (by norm_num)
  obtain ⟨aux_sym_2117, h_step_17208, hQq, h_step_18382, h_step_7095⟩ := ExpLogNs14.log_le_lem_165
    (A := ((2 ^ (e'' + 4 * sc.n) : ℕ) : ℝ) * sc.T ^ 10) (lo := 3 * sc.n * Real.log sc.Y)
    (U := U - 3 * Θ ^ 2 - 20 * Real.log sc.T)
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_two_pow) (one_le_pow₀ aux_sym_9572))
    (by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
      have := ExpLogNs14.aux_le_lem_1904 (a := Real.log ((2 ^ (e'' + 4 * sc.n) : ℕ) : ℝ) + 10 * Real.log sc.T +
        1 + 20 * Real.log sc.T) (U := U) (Θ := Θ) (by linarith) h_step_55542 h_step_2671 h_step_8675
      linarith)
    (by
      have := ExpLogNs14.aux_le_lem_1904 (a := 3 * sc.n * Real.log sc.Y + 1 + 20 * Real.log sc.T) (U := U) (Θ := Θ)
        (by linarith) h_step_55542 h_step_2671 h_step_8675
      linarith)
  have : NeZero aux_sym_2117 := ⟨h_step_17208.ne'⟩
  obtain ⟨hs1, h_step_6837, h_step_20191⟩ := ExpLogNs14.aux_le_lem_6101 (W := Fintype.card (aux_sym_4585 Φ (1 / 20) sc.n))
    (E := e'' + 4 * sc.n) h_step_36235
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Real.log_nonneg (by norm_num))).trans
      (heq.trans h_step_5602)) hΘ
  have h_step_37396 : ((auxDef_7852 (1 / 20) sc.n).toNNReal : ℝ) ≤ 1 := by
    rw [Real.coe_toNNReal _ (le_trans (by norm_num) (aux_le_lem_2926 hN).1)]; exact (aux_le_lem_2926 hN).2
  have h_step_54337 : (0 : ℝ) ≤ ((auxDef_7852 (1 / 20) sc.n).toNNReal : ℝ) := NNReal.coe_nonneg _
  have hrange := ExpLogNs14.aux_le_lem_46 h_step_54337 h_step_37396 hs1 h_step_6837 aux_sym_9572 h_step_48325 hΘ
  have h_step_30396 : Θ ^ 13 ≤ sc.T := h_step_17318 13 (by omega)
  have h_step_52387 : (0 : ℝ) ≤ ∑ l, (nnrealDef_89 (1 / 20) sc.n l : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have h_step_25290 : ∑ l, (nnrealDef_89 (1 / 20) sc.n l : ℝ) ≤ (aux_sym_637 (1 / 20) sc.n : ℝ) + 1 := sum_le_lem_372 hN
  have hρ : (aux_sym_3513 (1 / 20) sc.n : ℝ) ≤ 2 * Θ := by
    unfold aux_sym_3513; push_cast
    have : (2 : ℝ) * sc.n ≤ h_step_41925 := le_trans (mul_le_mul_of_nonneg_right (by norm_num) aux_sym_1930 |>.trans_eq (mul_comm _ _))
      h_step_4250
    linarith
  have h_step_4308 : 0 ≤ h_step_441 := ExpLogNs14.aux_le_lem_9376 (by exact_mod_cast Fintype.card_pos) h_step_31467
  have h_step_29265 : sc.T ^ 8 ≤ h := (pow_le_pow_right₀ aux_sym_9572 (by omega)).trans h_step_32167
  have h_step_11388 : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
    rw [show h * sc.T ^ 2 = (h * sc.T) * sc.T by ring, Real.log_mul (by positivity) h_step_41466.ne']
    have := hS.hT
    linarith
  have h_step_4520 := LogSqrtNs8.log_le_lem_595 (K := ⌈C₁⌉₊) h_step_52387 (h_step_25290.trans (h_step_14624.trans h_step_5602)) hD0 h_step_39816
    (le_trans (by norm_num) hC₁) (ExpLogNs14.aux_le_lem_2577 (le_trans (by norm_num) hΘ)) (Nat.cast_nonneg _) h_step_36235
    (Nat.cast_nonneg _) hρ h_step_4308 h_step_33375 hΘ (h_step_17318 _ (by omega)) h_step_29265 h_step_11388
  have aux_sym_2979 : (0 : ℝ) ≤ sc.T ^ 6 * Real.log (h * sc.T ^ 2) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by nlinarith))
  obtain ⟨st, -, h_step_40959⟩ := hA (m := sc.n) (k₀ := k₀) (k₁ := logDef_79 η) (q := fun _ => 2 ^ (e'' + 4 * sc.n))
    (q₂ := fun _ => 2 ^ (e'' + 2 * sc.n)) (q₃ := fun _ => 2 ^ (e'' + sc.n)) (q'' := fun _ => 2 ^ e'')
    (Q := fun _ => aux_sym_2117) (K := auxDef_6766 (β := 1 / 20) h η h_step_51540) (P' := auxDef_1082 (β := 1 / 20) h η k₀)
    (P := auxDef_13411 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) (aux_sym_2733 := Real.sqrt sc.n)
    (s := (Fintype.card (aux_sym_4585 Φ (1 / 20) sc.n) : ℝ) * ((e'' + 4 * sc.n : ℕ) : ℝ) + 1)
    (auxDef_7852 (1 / 20) sc.n).toNNReal u.u h_step_50137 (ExpLogNs14.aux_sym_2272 he (by omega) aux_sym_9572) h_step_1605
    (fun α => AuxNs1747.aux_lem_22355 hN.fld_2681 hN.fld_2185
      (aux_sym_10207.AuxNs200.AuxNs1625.aux_lem_30289 hN (fun β => aux_lem_20993 hN h_step_26491 β) α))
    (fun α => aux_lem_30944 hN.h_pos hN.fld_2681 hN.fld_2271 hN.fld_1526 hN.fld_2639 hN.fld_2185 α)
    (fun α => AuxNs1747.aux_lem_22355 hN.fld_2681 hN.fld_2185 (aux_lem_15050 hN α)) h_step_37396
    (fun α j k => aux_eq_lem_14264 hN h_step_26491 α j k) (fun α j k => aux_lem_7832 hN α j k)
    (h_step_36235.trans ((pow_le_pow_right₀ h_step_36657 (by norm_num)).trans h_step_24167))
    (Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ sc.n)))
    (ExpLogNs14.aux_sym_1836 (by exact_mod_cast (by omega : 1 ≤ sc.n))
      (h_step_50666.trans (le_trans (le_mul_of_one_le_left h_step_23845 (by norm_num)) h_step_52051)))
    (fun α => (aux_sym_10207.AuxNs259.MeasureZmodNs34.aux_le_lem_9049 hN.h_pos hN.fld_2681 (le_trans hS.step.aux_sym_6187 (by norm_num))
      le_rfl (aux_lem_15050 hN α)).trans (Real.sq_sqrt aux_sym_1930).ge)
    (ExpLogNs14.log_le_lem_354 aux_sym_3777 h_step_48325 (le_trans (by linarith) h_step_52051) h_step_23845)
    (fun _ => ExpLogNs14.aux_le_lem_1904 (by linarith) h_step_55542 h_step_2671 h_step_8675)
    (ExpLogNs14.aux_sym_4154 (Real.log_le_log (by exact_mod_cast h_step_13674.pos) (h_step_26731.trans (h_step_6216.trans (h_step_51151.trans h_step_40926))))
      (h_step_14040 cS (by omega)) h_step_40752)
    (by
      have hb : ((aux_sym_10311 : ℝ) + 60) * Real.log sc.T ≤ 3 * Θ := by
        have := h_step_14040 (aux_sym_10311 + 60) (by omega)
        push_cast at this
        linarith
      exact ExpLogNs14.aux_le_lem_5242 h_step_2772 hb h_step_55542 h_step_2671 h_step_8675)
    (fun _ => ExpLogNs14.aux_le_lem_2844 (h_step_17555 4 (2 * sc.n) (by omega) (by omega)) rfl)
    (fun _ => ExpLogNs14.aux_le_lem_2844 (h_step_17555 4 (2 * sc.n) (by omega) (by omega)) (by omega))
    (fun _ => pow_dvd_pow 2 (by omega))
    (fun _ => ExpLogNs14.aux_le_lem_2844 (h_step_17555 aux_sym_10311 sc.n (by omega) le_rfl) (by omega))
    (fun _ => ExpLogNs14.log_le_lem_308 h_step_13674.pos h_step_7313 (h_step_14040 cS (by omega)) h_step_28991 (by omega))
    (fun _ => ExpLogNs14.log_le_lem_308 h_step_13674.pos h_step_7313 (h_step_14040 cS (by omega)) h_step_28991 le_rfl)
    (fun _ => hQq) (fun _ => ⟨h_step_18382, h_step_7095⟩) u.rat u.abv
    (fun X hX' => by
      have hcard : Real.log (Fintype.card (Box fun _ : aux_sym_4585 Φ (1 / 20) sc.n => 2 ^ (e'' + 4 * sc.n))) ≤
          ((Fintype.card (aux_sym_4585 Φ (1 / 20) sc.n) : ℝ) * ((e'' + 4 * sc.n : ℕ) : ℝ) + 1) ^ 2 := by
        rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, ZMod.card, Nat.cast_pow, Real.log_pow,
          ExpLogNs14.log_eq_lem_40]
        exact h_step_20191
      have h_step_42106 : (Θ ^ 2) ^ 6 ≤ sc.T := by rw [← pow_mul]; exact h_step_17318 12 (by omega)
      have h_step_6782 := ExpLogNs14.log_le_lem_247 h_step_54337 h_step_37396 hs1 h_step_6837 aux_sym_9572 h_step_48325 hΘ
      have aux_sym_8683 := log_of_nnreal_card_lem_2 h_step_10213 (auxDef_7852 (1 / 20) sc.n).toNNReal (h_step_37396.trans aux_sym_9572) hs1 (h_step_6837.trans (h_step_17318 4 (by omega)))
        hcard h_step_42106 (h_step_6782.trans h_step_30396) ((le_add_of_nonneg_right aux_sym_2979).trans h_step_4520) u.rat
      refine (aux_le_lem_10439 aux_sym_8683 X hX').trans ?_
      have h_step_6791 : o ≤ 1 := h_step_52891.trans (Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num))
      have h_step_33508 : sc.T ^ (-(9 / 10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num)
      exact ExpLogNs14.log_le_lem_281 le_rfl
        (add_le_add ((mul_le_mul_of_nonneg_left h_step_6791 (by positivity)).trans_eq (mul_one _)) h_step_33508)
        h_step_54337 h_step_37396 hs1 h_step_6837 aux_sym_9572 h_step_48325 hΘ (h_step_17318 28 (by omega)))
    u.upper u.mod h_step_10213 hs1 (h_step_6837.trans (h_step_17318 4 (by omega)))
    (by
      rw [Finset.prod_const, Finset.card_univ, Real.log_pow, ExpLogNs14.log_eq_lem_40]
      linarith)
    (by linarith)
    (by linarith)
  have h_step_50534 : Real.sqrt η ≤ 1 := Real.sqrt_le_one.mpr (le_trans hS.step.aux_sym_6187 (by norm_num))
  have hP : (160000 : ℝ) ≤ Θ ^ (h_step_4230 + aux_sym_10311 + 8) :=
    le_trans (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hΘ 3)) (pow_le_pow_right₀ h_step_36657 (by omega))
  obtain ⟨h_step_46308, h_step_3586, h_step_37241, h_step_53708⟩ := LogSqrtNs8.aux_le_lem_6633 aux_sym_9572 hN.fld_2681 (le_trans hS.step.aux_sym_6187 (by norm_num)) hP h_step_52756
  have hM1 : (1 : ℝ) ≤ Fintype.card (aux_sym_4585 Φ (1 / 20) sc.n) := by exact_mod_cast Fintype.card_pos
  have aux_sym_799 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow aux_sym_9572 (by norm_num)
  have h_step_6817 : (10 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_trans (by norm_num : (10 : ℝ) ≤ 100 * 100) (mul_le_mul_of_nonneg_left hΘ (by norm_num))) h_step_52051
  have h_step_23382 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ aux_sym_799 (by norm_num)) htT
  have hκ := LogSqrtNs8.aux_le_lem_2080 (M := (Fintype.card (aux_sym_4585 Φ (1 / 20) sc.n) : ℝ)) (S := sc.T ^ (1 / 1000 : ℝ))
    aux_sym_9572 (by positivity) (h_step_36235.trans h_step_13744) aux_sym_9449 h_step_23382 (by positivity) h_step_53708
  have h_step_41509 : (0 : ℝ) ≤ ∑ α, integralNnrealFinsetDef sc.n (aux_sym_9581 h η (auxDef_13411 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α)
      (aux_sym_9581 h η (auxDef_13411 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α) := by
    apply Finset.sum_nonneg
    intro α _
    unfold integralNnrealFinsetDef
    exact Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
      div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
  have hG : ∑ α, integralNnrealFinsetDef sc.n (aux_sym_9581 h η (auxDef_13411 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α)
      (aux_sym_9581 h η (auxDef_13411 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α) ≤
        (Fintype.card (aux_sym_4585 Φ (1 / 20) sc.n) : ℝ) * Real.sqrt sc.n ^ 2 := by
    calc _ ≤ ∑ _α : aux_sym_4585 Φ (1 / 20) sc.n, Real.sqrt sc.n ^ 2 := Finset.sum_le_sum fun α _ =>
          (aux_sym_10207.AuxNs259.MeasureZmodNs34.aux_le_lem_9049 hN.h_pos hN.fld_2681 (le_trans hS.step.aux_sym_6187 (by norm_num))
            le_rfl (aux_lem_15050 hN α)).trans (Real.sq_sqrt aux_sym_1930).ge
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_43695 : (1 : ℝ) ≤ Real.sqrt sc.n := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ sc.n))
  have h_step_7424 : Real.sqrt sc.n ≤ sc.n := ExpLogNs14.aux_sym_1836 (by exact_mod_cast (by omega : 1 ≤ sc.n)) le_rfl
  have h_step_51153 : (0 : ℝ) ≤ aux_sym_7357.aux_decl_302 sc 4 := by unfold aux_sym_7357.aux_decl_302; positivity
  have hce : (0 : ℝ) ≤ aux_sym_7357.auxDef_10536 sc := by unfold aux_sym_7357.auxDef_10536 aux_sym_7357.aux_decl_302; positivity
  have h_step_18868 : (0 : ℝ) ≤ aux_sym_406 ((Fintype.card (aux_sym_4585 Φ (1 / 20) sc.n) : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) := by
    unfold aux_sym_406; exact Real.sqrt_nonneg _
  have hε : Real.sqrt (sqrtDef_4 sc (∑ α, integralNnrealFinsetDef sc.n (aux_sym_9581 h η (auxDef_13411 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α)
        (aux_sym_9581 h η (auxDef_13411 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α)) (Fintype.card (aux_sym_4585 Φ (1 / 20) sc.n))
        (Real.sqrt sc.n) (δ + Real.sqrt η + 3 * aux_sym_7357.aux_decl_302 sc 4) (8 * δ₁ + Real.sqrt η + 4 * aux_sym_7357.aux_decl_302 sc 4) sc.T⁻¹ 2
        (sc.T ^ (1 / 1000 : ℝ)) / Fintype.card (aux_sym_4585 Φ (1 / 20) sc.n)) ≤
      Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) := by
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ (by linarith), mul_comm _ (Fintype.card (aux_sym_4585 Φ (1 / 20) sc.n) : ℝ)]
    unfold sqrtDef_4
    refine (LogSqrtNs8.sqrt_le_lem_17 hM1 h_step_41509 hG h_step_43695 (by positivity) (by positivity) hce (by positivity)
      (by positivity) (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_left (LogSqrtNs8.aux_le_lem_8644 (Real.sqrt_nonneg _) h_step_7424 aux_sym_6035 h_step_10635 hN.fld_2681.le
      h_step_46308 h_step_3586 h_step_37241 hκ) (by linarith)
  have h_step_36804 : (1 : ℝ) ≤ aux_sym_3513 (1 / 20) sc.n := by
    exact_mod_cast (show 1 ≤ aux_sym_3513 (1 / 20) sc.n by unfold aux_sym_3513; omega)
  obtain ⟨st', hst'⟩ := AuxStruct23.mono
    (LogSqrtNs8.log_le_lem_267 h_step_25290 hD0 (le_trans (by norm_num) hC₁) hM1 h_step_36804 h_step_4308 hΘ h_step_13744 h_step_29265 h_step_11388)
    (hrange.trans (pow_le_pow_right₀ h_step_36657 (by norm_num : 13 ≤ 40)))
    (LogSqrtNs8.aux_le_lem_10240 h_step_37396 aux_sym_9572 h_step_6817) hε st
  refine ⟨st', ?_⟩
  rw [hst']
  exact of_nnreal_lem_6 (LogSqrtNs8.aux_le_lem_5093 h_step_48325 hΘ) (by linarith) h_step_40959

end aux_sym_10207.AuxNs200.AuxNs5531

end
