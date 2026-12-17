module
public import Proofs.General.LogSqrtNnrealLe
public import Proofs.Measure.MeasurePrimeExpLe2
public import Proofs.Measure.MeasureLogSqrt22
public import Proofs.General.ExpLogSqrtLe9
public import Proofs.General.LogNnrealLe12
public import Proofs.General.AuxLemmas1411
public import Proofs.General.ExpLogSqrt11
public import Proofs.General.ExpLogLe26
public import Proofs.General.ExpLogSqrtLe24
public import Proofs.General.ExpLogSqrtLe6
public import Proofs.Finset.ExpNnrealFinsetIff

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs5531

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs4777

open Classical

theorem aux_lem_31591 (hH : aux_sym_9833.expNnrealDef_4) (hT : aux_sym_10207.AuxNs77.zmodExpLogDef_2) : aux_sym_10207.AuxNs4777.logDef_142 := by
  obtain ⟨h_step_40905, hB⟩ := aux_sym_10207.Base.aux_decl_824 hH hT
  obtain ⟨h_step_33860, h_step_24717, K, hK1, hW⟩ := exp_log_le_lem_122 hH
  refine ⟨max h_step_40905 h_step_33860, 1 / 500, by norm_num, ?_⟩
  intro ce hce C₁ C₂ cg hC₂
  obtain ⟨aux_sym_3954, hW⟩ := hW ce (le_trans (le_max_right _ _) hce)
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = 8 * |C₁| + 28 := ⟨_, rfl⟩
  have h_step_17718 : 0 < C₀ := by rw [hC₀]; positivity
  obtain ⟨h_step_18415, h_step_10439, hB⟩ := hB ce (le_trans (le_max_left _ _) hce) C₀ (1 / 20) h_step_17718 (by norm_num) le_rfl
  obtain ⟨C, C', h_step_4739, hC', hB⟩ := hB (C₂ + 4)
  have aux_sym_9176 : 0 ≤ C := by linarith
  refine ⟨max 6 (K * (2 * C' + 1)), ?_⟩
  intro ϑ A aux_sym_4395
  obtain ⟨Ab, h_step_51502⟩ : ∃ Ab : ℝ, Ab = |A| + 8 * |C₁| + 28 := ⟨_, rfl⟩
  have h_step_40481 : 28 ≤ Ab := by rw [h_step_51502]; linarith [abs_nonneg A, abs_nonneg C₁]
  have h_step_24645 : C₀ ≤ Ab := by rw [h_step_51502, hC₀]; linarith [abs_nonneg A]
  obtain ⟨hb, h_step_28942, hB⟩ := hB ϑ Ab aux_sym_4395
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = ⌈2 * |C₁|⌉₊ + 3 := ⟨_, rfl⟩
  have hP1 : 2 * |C₁| + 3 ≤ (P : ℝ) := by
    rw [hP]; push_cast; linarith [Nat.le_ceil (2 * |C₁|)]
  have hP2 : (P : ℝ) ≤ 2 * |C₁| + 4 := by
    rw [hP]; push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * |C₁| by positivity)]
  have h_step_9506 : 1 ≤ P := by omega
  obtain ⟨h_step_44695, h_step_47860⟩ : ∃ h_step_44695 : ℕ, h_step_44695 = max h_step_24717 1 := ⟨_, rfl⟩
  have h_step_11901 : 1 ≤ h_step_44695 := by rw [h_step_47860]; exact le_max_right _ _
  have h_step_16099 : h_step_24717 ≤ h_step_44695 := by rw [h_step_47860]; exact le_max_left _ _
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℝ, b₀ = h_step_18415 + 2 * |C₁| + 8 := ⟨_, rfl⟩
  refine ⟨max hb (max (h_step_44695 * b₀) (2 * Ab)), lt_max_of_lt_left h_step_28942, ?_⟩
  intro a
  obtain ⟨h_step_4672, aux_sym_519, hB⟩ := hB a
  obtain ⟨b, aux_sym_7917⟩ : ∃ b : ℝ, b = b₀ + |a| + |h_step_4672| + 2 * h_step_18415 + 6 := ⟨_, rfl⟩
  obtain ⟨cS, h_step_13127⟩ : ∃ cS : ℕ, cS = aux_sym_3954 + 3000000 + cg + 1 := ⟨_, rfl⟩
  refine ⟨1000 * b + 2 * h_step_18415 + |h_step_4672| + 2 * |C₁| + 20, max aux_sym_519 (cS * ⌈b⌉₊), ?_⟩
  intro B
  obtain ⟨h_step_31217, hB⟩ := hB B
  obtain ⟨h_step_18804, -, hS⟩ := aux_sym_10207.AuxNs200.AuxNs1625.log_le_lem_201 h_step_44695 cS ϑ (10 ^ 6 * (C + P + 2)) B aux_sym_4395 h_step_11901 (by omega)
  obtain ⟨h_step_53337, hN⟩ := AuxNs5961.aux_le_lem_4143 aux_sym_4395 (max (max (10 ^ 4) (Real.exp 1)) (max C' (max C (4 * K))))
    (max (max (Real.exp 700) (10 ^ 5)) (10 * K))
  refine ⟨max h_step_31217 (max h_step_18804 h_step_53337), ?_⟩
  intro x hx η h_step_20214 h_step_42295 n hn1 hn2
  have h_step_14239 : h_step_53337 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨h_step_51427, h_step_20570⟩ := hN x h_step_14239
  have h_step_28230 : (10 : ℝ) ^ 4 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_step_51427
  have h_step_44650 : C' ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h_step_51427
  have h_step_37224 : C ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) h_step_51427
  have hKx : 4 * K ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) h_step_51427
  have hx3 : (3 : ℝ) ≤ x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hnx : (n : ℝ) ≤ x :=
    hn2.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (0.95 : ℝ) ≤ 1)).trans_eq (Real.rpow_one x))
  have h_step_55190 : max (max (Real.exp 700) (10 ^ 5)) (10 * K) ≤ (n : ℝ) := h_step_20570.trans hn1
  have h_step_42187 : (10 : ℝ) ^ 5 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h_step_55190
  have h_step_53006 : 10 * K ≤ (n : ℝ) := le_trans (le_max_right _ _) h_step_55190
  have aux_sym_6924 : 700 ≤ Real.log n := by
    have h1 : Real.exp 700 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_step_55190
    have := Real.log_le_log (Real.exp_pos 700) h1
    rwa [Real.log_exp] at this
  have h_step_23607 : 2 ≤ n := by
    have : (2 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have h_step_14462 : 1 ≤ n := by omega
  have h_step_15828 : (1 : ℝ) ≤ n := by exact_mod_cast h_step_14462
  have h_step_14704 : 0 ≤ Real.log (n : ℝ) := by linarith
  have h_step_29774 : η ≤ x ^ (-(2 * Ab)) :=
    h_step_42295.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_trans (le_max_right _ _) (le_max_right _ _))))
  have h_step_20871 : η ≤ x ^ (-hb) := h_step_42295.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left _ _)))
  have h_step_55228 : η ≤ x ^ (-((h_step_44695 : ℝ) * b₀)) :=
    h_step_42295.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_trans (le_max_left _ _) (le_max_right _ _))))
  have h_step_25833 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) h_step_20214
  have h_step_49168 : η ≤ x⁻¹ := by
    refine h_step_29774.trans ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_step_52513 : η ≤ 1 / 10 ^ 4 := h_step_49168.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) h_step_28230)
  have h_step_21851 : η ≤ 1 := by linarith
  obtain ⟨aux_sym_2733, eq, eq₁, h_step_43695, h_step_51370, heq, h_step_12373, heq2, hB⟩ :=
    hB x (le_trans (le_max_left _ _) hx) η h_step_20214 h_step_20871 n hn1 hn2
  obtain ⟨h_step_9480, h_step_38926⟩ := AuxNs5961.aux_le_lem_3998 (n := n) h_step_14462 h_step_10439.le
  obtain ⟨h_step_30231, h2b⟩ := AuxNs5961.log_le_lem_813 h_step_23607 h_step_9506
  obtain ⟨aux_sym_6142, hX⟩ := AuxNs5961.exp_log_le_lem_118 (n := n) h_step_14462 h_step_10439.le h_step_25833 h_step_21851
  have h_step_13339 : h_step_18415 + 2 * |C₁| + 8 ≤ b₀ := le_of_eq hb₀.symm
  have aux_sym_989 : 0 ≤ b := by rw [aux_sym_7917, hb₀]; positivity
  have aux_sym_9715 : 2 * h_step_18415 + |h_step_4672| + 14 ≤ b := by rw [aux_sym_7917, hb₀]; linarith [abs_nonneg C₁, abs_nonneg a]
  have h_step_21075 : 2 ≤ b₀ := by rw [hb₀]; linarith [abs_nonneg C₁]
  have h_step_36403 : b₀ ≤ b := by rw [aux_sym_7917]; linarith [abs_nonneg a, abs_nonneg h_step_4672]
  have hab : a ≤ b := by rw [aux_sym_7917, hb₀]; linarith [abs_nonneg C₁, abs_nonneg h_step_4672, le_abs_self a]
  have h_step_16329 : 1 ≤ ⌈(x ^ b) ^ 1000⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (pow_pos (Real.rpow_pos_of_pos hx0 b) 1000)).ne'
  have h2h : (10 : ℝ) ^ 5 ≤ 2 ^ Nat.clog 2 (n ^ P) :=
    h_step_42187.trans ((le_self_pow₀ h_step_15828 (by omega)).trans h_step_30231)
  have aux_sym_2965 := AuxNs5961.exp_log_le_lem_54 hx3 h_step_14462 hnx h_step_10439.le aux_sym_9176 h_step_37224 hP2 h2b h_step_13339
  have hnm := AuxNs5961.aux_le_lem_10623 (κ := ⌈((n : ℝ) ^ (-h_step_18415))⁻¹ ^ 2⌉₊) (N := aux_sym_2733) (by linarith) h_step_14462 hnx h_step_10439.le h_step_38926
    h_step_51370 hC' h_step_44650 aux_sym_9715
  have hG : (⌈C₂ * Real.log n⌉₊ : ℝ) + 1 ≤ C₂ * Real.log n + 2 := by
    linarith [Nat.ceil_lt_add_one (mul_nonneg hC₂ h_step_14704)]
  have h_step_1592 : Nonempty (auxDef_12306 (1 / 20) n (Nat.clog 2 (n ^ P))) := aux_nonempty_lem_7 h2h
  refine ⟨n, Fin ⌈(x ^ b) ^ 1000⌉₊ × auxDef_13603 (Fin ⌈((n : ℝ) ^ (-h_step_18415))⁻¹ ^ 2⌉₊ × Fin aux_sym_2733) (1 / 20) n
      (Nat.clog 2 (n ^ P)), inferInstance, inferInstance,
    ⟨(⟨0, h_step_16329⟩, ((⟨0, h_step_9480⟩, ⟨0, h_step_43695⟩), Classical.choice h_step_1592))⟩,
    fun α => auxDef_9186 η (1 / 20) n (Nat.clog 2 (n ^ P)) α.2, ⌈C₂ * Real.log n⌉₊, 6 * n,
    by linarith, le_rfl, ?_, ?_, fun ℓ k => aux_le_lem_5636 _ _ _ _ ℓ.2 k, ?_, Nat.le_ceil _, ?_, ?_, ?_⟩
  · intro ℓ k hk
    exact aux_lem_31004 h_step_25833 (by norm_num) (by norm_num) ℓ.2 k hk
  · have hp := aux_lem_13090 (Φ := Fin ⌈((n : ℝ) ^ (-h_step_18415))⁻¹ ^ 2⌉₊ × Fin aux_sym_2733) (h₀ := Nat.clog 2 (n ^ P)) h_step_25833 h_step_52513 h_step_14462
    exact ⟨fun ℓ k h1 h2 => hp.1 ℓ.2 k h1 h2, fun ℓ k hk => hp.2 ℓ.2 k hk⟩
  · exact AuxNs5961.aux_lem_451 (by linarith) h_step_14462 hnx h_step_10439.le aux_sym_989 h_step_38926 h_step_51370 hP2 h2b
      (Nat.ceil_lt_add_one (pow_nonneg (Real.rpow_nonneg hx0.le b) 1000)).le
  · linarith [hG, mul_nonneg hC₂ h_step_14704]
  · exact (AuxNs5961.aux_sym_33 hK1 hC' h_step_14462 (by linarith)).2
  intro w sc h hs aux_sym_9897
  subst aux_sym_9897
  have hsB : LogStruct9 ce aux_sym_519 B x sc h := aux_sym_10207.AuxNs200.AuxStruct21.aux_lem_30996 hx1 (le_max_left _ _) hs
  have hsS : LogStruct9 ce (cS * ⌈b⌉₊) B x sc h := aux_sym_10207.AuxNs200.AuxStruct21.aux_lem_30996 hx1 (le_max_right _ _) hs
  obtain ⟨hSt, hKs⟩ := hS (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx) hsS hn1 hn2 h_step_21075 h_step_36403 hab
    h_step_20214 h_step_55228 hnm.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have h_step_23650 : (1 : ℝ) ≤ h := (one_le_pow₀ aux_sym_9572).trans hsS.fld_2143
  have aux_sym_8602 : (0 : ℝ) ≤ h := by linarith
  have h_step_36435 : 1 ≤ Real.log (h * sc.T) := by
    have h1 : Real.exp 1 ≤ h * sc.T := by
      have := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ sc.T) h_step_23650
      linarith [Real.exp_one_lt_d9, sc.aux_sym_5686]
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have h_step_7005 := aux_sym_10207.AuxNs200.AuxNs1625.AuxNs3481.mono hx1 (show aux_sym_3954 ≤ cS by omega) h_step_16099 le_rfl hSt
  have aux_sym_9449 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
  obtain ⟨ci⟩ := hB w sc h (2 / 5 * sc.T ^ (1 / 1000 : ℝ)) hsB le_rfl (by omega) (by linarith) le_rfl
  have hcop := AuxNs5961.sqrt_le_lem_46 hSt.step.ge (show 3000000 ≤ cS by omega) hSt.step.pow_le
  have aux_sym_3024 := AuxNs5961.log_le_of_exp_lem_25 (G := ⌈C₂ * Real.log sc.n⌉₊) hC₂ h_step_10439.le aux_sym_6924 h_step_12373 (Real.exp_pos _) hX hG
  have h_step_42453 := AuxNs5961.aux_le_lem_3082 hx1 h_step_14462 hnx hK1 h_step_53006 hP1 hP2 h_step_30231 h2b hC₀.ge h_step_24645 h_step_25833 h_step_29774
  have aux_sym_8976 := AuxNs5961.aux_le_lem_403 hx1 (by linarith) hKx hnx h2b hP2 h_step_51502.ge h_step_25833 h_step_29774
  haveI : Nonempty (Fin ⌈((sc.n : ℝ) ^ (-h_step_18415))⁻¹ ^ 2⌉₊ × Fin aux_sym_2733) := ⟨(⟨0, h_step_9480⟩, ⟨0, h_step_43695⟩)⟩
  refine ⟨AuxNs5961.log_le_lem_2 aux_sym_9572 h_step_23650 (show cg + 1 ≤ cS by omega) hSt.log_fld_44 h_step_23607, ?_⟩
  refine AuxNs5961.aux_lem_8738 aux_sym_8602 (AuxNs5961.aux_sym_33 hK1 hC' h_step_14462 (by linarith)).1 le_rfl hcop.2.1
    (h_step_42453.trans (Real.rpow_le_rpow_of_exponent_le h_step_15828 (neg_le_neg (le_abs_self C₁)))) hcop.2.2
    (aux_sym_8976.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_abs_self A))))
    (hW (x := x) (h_step_41925 := x ^ b₀) (Θ := x ^ b) (h₀ := Nat.clog 2 (sc.n ^ P)) (N := ⌈(x ^ b) ^ 1000⌉₊)
      (G := ⌈C₂ * Real.log sc.n⌉₊) (eq := eq) (eq₁ := eq₁) (e'' := eq₁ - 3 * (1200 * sc.n) - 6 * sc.n)
      (aux_sym_8165 := C' * (sc.n : ℝ) ^ 2 * Real.log sc.n) (h_step_441 := C' * sc.n * Real.log sc.n)
      hx1 h_step_7005 ⟨by linarith, by norm_num, by norm_num, h_step_25833, by linarith, h_step_14462, aux_sym_6142⟩ aux_sym_6142 (hX.trans aux_sym_2965.2.2) ci
      (by linarith) (by linarith) (by positivity) hnm.2.1 ?d0 ?aux_sym_3391 ?e0 (le_of_eq (by ring))
      (Real.rpow_nonneg (by linarith) _) (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num))
      (Real.sqrt_nonneg _) ?v0 ?aux_sym_7866 hnm.2.2.2 (Real.rpow_nonneg hx0.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)) (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_le_one_of_one_le_of_nonpos h_step_15828 (by linarith)) (heq2.trans aux_sym_2965.1) heq (aux_sym_3024.2.2.2.trans heq)
      (by rw [aux_eq_lem_8249]; exact aux_sym_3024.1) aux_sym_3024.2.1 aux_sym_3024.2.2.1
      (AuxNs5961.aux_le_lem_3608 hx3 hnx h_step_14462 aux_sym_9176 heq2 h_step_23650 aux_sym_9572 (by linarith [(Nat.cast_nonneg P : (0 : ℝ) ≤ P)]) hKs) (Nat.le_ceil _) hcop.1 h2h aux_sym_2965.2.1
      (AuxNs5961.aux_le_lem_4182 hx3 hnx h_step_14462 h2b h_step_36435 (by linarith [(Nat.cast_nonneg P : (0 : ℝ) ≤ P)]) hKs)
      (h_step_42453.trans (Real.rpow_le_one_of_one_le_of_nonpos h_step_15828 (neg_nonpos.mpr (abs_nonneg _))))
      (aux_sym_8976.trans (Real.rpow_le_one_of_one_le_of_nonpos hx1 (neg_nonpos.mpr (abs_nonneg _)))))
  case d0 => exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC'.le aux_sym_8602) (Nat.cast_nonneg _)) (sq_nonneg _)) h_step_14704
  case aux_sym_3391 =>
    calc _ = h * (C' * (Fintype.card ((Fin ⌈((sc.n : ℝ) ^ (-h_step_18415))⁻¹ ^ 2⌉₊ × Fin aux_sym_2733) × Fin (sc.n + 1)) : ℝ) *
          (sc.n : ℝ) ^ 2 * Real.log sc.n) := by ring
      _ ≤ h * x ^ b := mul_le_mul_of_nonneg_left hnm.2.2.1 aux_sym_8602
  case e0 => exact mul_nonneg (mul_nonneg hC'.le (sq_nonneg _)) h_step_14704
  case v0 => exact mul_nonneg (mul_nonneg hC'.le (Nat.cast_nonneg _)) h_step_14704
  case aux_sym_7866 =>
    rw [Real.sq_sqrt (mul_nonneg (mul_nonneg (mul_nonneg hC'.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) h_step_14704)]
    exact le_of_eq (by ring)

end aux_sym_10207.AuxNs200.AuxNs5531
