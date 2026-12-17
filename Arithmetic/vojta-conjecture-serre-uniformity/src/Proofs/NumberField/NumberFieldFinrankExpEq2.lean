import Proofs.General.AuxLemmas597

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

open NumberField Module

private theorem aux_eq_lem_5406 {J : ℝ} (aux_sym_5952 : 0 ≤ J) (k : ℕ) :
    J ^ ((k : ℝ) / 20) = (J ^ (1 / 20 : ℝ)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_5952]
  congr 1
  ring

private theorem le_of_number_field_lem_108 (F : Type) [Field F] [NumberField F] (Ω : aux_decl_392 F) :
    Ω.r ≤ aux_decl_193 F := by
  have h1 : finrank ℚ F ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ Ω.r ≤ 2 ^ (Nat.clog 2 (finrank ℚ F) + 2) := by
    calc 2 ^ Ω.r ≤ 4 * finrank ℚ F := Ω.card
      _ ≤ 4 * 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.mul_le_mul_left 4 h1
      _ = 2 ^ (Nat.clog 2 (finrank ℚ F) + 2) := by ring
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h2

theorem aux_lem_17646 : auxDef_12605 := by
  intro A n S₀ S b C Q V U p j₀ J t G Ω h
  obtain ⟨hc₀, -, -, aux_sym_6910, -, h_step_51115, h_step_48837, hη⟩ := h.above.eq
  have hb : 20 ≤ b := h.aux_sym_7269.fld_723
  have aux_sym_1982 : 11 * (n : ℝ) + 20 ≤ t := h.aux_sym_7269.fld_360.2.1
  have h_step_32704 : (20 : ℝ) ≤ t := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have aux_sym_799 : (1 : ℝ) ≤ t := by linarith
  have h_step_51051 : (20 : ℝ) ≤ J := h.aux_sym_7269.aux_sym_1946
  have h_step_35628 : (0 : ℝ) < J := by linarith
  have hp : t ^ (10 * (b + 30)) ≤ J := h.aux_sym_7269.fld_24
  have h_step_49895 : (S.lam : ℝ) = (S₀.lam : ℝ) := by rw [aux_sym_6910]
  have aux_sym_2961 : t ^ b ≤ (S.lam : ℝ) := by rw [h_step_49895, h.num.lam]; exact Nat.le_ceil _
  have aux_sym_7560 : (S.lam : ℝ) ≤ t ^ (b + 1) := by
    have hc : (S.lam : ℝ) < t ^ b + 1 := by
      rw [h_step_49895, h.num.lam]; exact Nat.ceil_lt_add_one (by positivity)
    have hm : t ^ b * 2 ≤ t ^ b * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : t ^ (b + 1) = t ^ b * t := pow_succ t b
    nlinarith [one_le_pow₀ (n := b) aux_sym_799]
  set c : ℝ := J ^ (1 / 20 : ℝ)
  have hc0 : 0 ≤ c := by positivity
  have aux_sym_5406 (k : ℕ) (e : ℝ) (he : e = (k : ℝ) / 20) : J ^ e = c ^ k := by
    rw [he, aux_eq_lem_5406 h_step_35628.le]
  have h_step_21458 : J = c ^ 20 := by
    rw [← aux_sym_5406 20 1 (by norm_num), Real.rpow_one]
  have hx : t ^ (b + 30) ≤ c ^ 2 := by
    have h1 : (t ^ (b + 30)) ^ 10 ≤ (c ^ 2) ^ 10 :=
      calc (t ^ (b + 30)) ^ 10 = t ^ (10 * (b + 30)) := by ring
        _ ≤ J := hp
        _ = (c ^ 2) ^ 10 := by rw [h_step_21458]; ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
  have aux_sym_514 : 4000 ≤ c ^ 2 := by
    have h3 : (20 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) h_step_32704 3
    have h4 : t ^ 3 ≤ t ^ (b + 30) := pow_le_pow_right₀ aux_sym_799 (by omega)
    linarith
  have hc1 : 2 ≤ c := by nlinarith
  have h_step_6120 : (S.aux_sym_4644 : ℝ) ≤ c ^ 5 := by
    rw [h_step_51115, h.num.aux_sym_4644, ← aux_sym_5406 5 (1 / 4) (by norm_num)]
    exact Nat.floor_le (by positivity)
  have h_step_23116 : c ^ 4 ≤ (S.aux_sym_4644 : ℝ) := by
    have hf := Nat.lt_floor_add_one (c ^ 5)
    rw [← aux_sym_5406 5 (1 / 4) (by norm_num), ← h.num.aux_sym_4644, ← h_step_51115, aux_sym_5406 5 (1 / 4) (by norm_num)] at hf
    have h4 : 1 ≤ c ^ 4 := one_le_pow₀ (by linarith)
    have e : c ^ 5 = c ^ 4 * c := pow_succ c 4
    nlinarith
  have aux_sym_6613 : S.aux_sym_9945 ≤ c ^ 12 := by
    have hsq : (S.aux_sym_4644 : ℝ) ^ 2 ≤ (c ^ 5) ^ 2 := pow_le_pow_left₀ (by positivity) h_step_6120 2
    have e : c ^ 12 = (c ^ 5) ^ 2 * c ^ 2 := by ring
    rw [AuxNs218.aux_sym_9945, hc₀, e]
    nlinarith [mul_le_mul_of_nonneg_left aux_sym_514 (by positivity : (0 : ℝ) ≤ (c ^ 5) ^ 2)]
  have h_step_2539 : 0 ≤ S.aux_sym_9945 := by rw [AuxNs218.aux_sym_9945, hc₀]; positivity
  have h_step_40320 : S.aux_sym_9945 ≤ J ^ 3 := by
    rw [h_step_21458, ← pow_mul]
    exact aux_sym_6613.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have h_step_2108 : (S.aux_sym_4644 : ℝ) ≤ J := by
    rw [h_step_21458]; exact h_step_6120.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hn : 0 < n := h.par.fld_374.2.1
  have h_step_40890 (r : ℕ) (hr : r ≤ 40 * n * aux_decl_193 A.F) : Q ^ 100 * V * (r + 1) ≤ U := by
    have h1 : 1 ≤ (p + 1) ^ n := Nat.one_le_pow n (p + 1) (Nat.succ_pos p)
    have h2 : r + 1 ≤ (r + 1) ^ n := Nat.le_self_pow hn.ne' _
    calc Q ^ 100 * V * (r + 1) = Q ^ 100 * V * (1 * (r + 1)) := by ring
      _ ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      _ ≤ U := h.par.count r hr
  have h_step_37018 : 1 ≤ Q ^ 100 * V :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (by have := h.par.fld_374.1; omega))
      (by have := h.par.fld_374.2.2.2.1; omega))
  refine ⟨(pow_le_pow_right₀ aux_sym_799 hb).trans aux_sym_2961, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    aux_sym_1982⟩
  ·
    rw [aux_sym_5406 2 (1 / 10) (by norm_num)]
    have hm : (S.lam : ℝ) * t ^ 29 ≤ t ^ (b + 1) * t ^ 29 :=
      mul_le_mul_of_nonneg_right aux_sym_7560 (by positivity)
    have e : t ^ (b + 1) * t ^ 29 = t ^ (b + 30) := by ring
    linarith
  ·
    have hle : J ≤ Real.exp t :=
      calc J = Real.exp (Real.log J) := (Real.exp_log h_step_35628).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 h.aux_sym_7269.aux_sym_1586
    rw [Real.exp_neg]
    exact inv_anti₀ h_step_35628 hle
  ·
    simpa using h_step_40890 0 (Nat.zero_le _)
  ·
    calc G.r + 1 ≤ Q ^ 100 * V * (G.r + 1) := Nat.le_mul_of_pos_left _ h_step_37018
      _ ≤ U := h_step_40890 G.r G.r_le
  ·
    exact (le_of_number_field_lem_108 A.F Ω).trans h.par.degree.1
  ·
    rw [aux_sym_5406 12 (3 / 5) (by norm_num)]
    exact aux_sym_6613
  ·
    rw [AuxNs218.aux_sym_5341, h_step_48837, hη, h.num.aux_sym_9049, h.num.η]
    positivity
  ·
    rw [AuxNs218.aux_sym_5341, h_step_48837, hη, h.num.aux_sym_9049, h.num.η, inv_pow, div_inv_eq_mul]
    have e : 24 * J ^ 5 = 12 * (J ^ 3 + J ^ 3) * J ^ 2 := by ring
    rw [e]
    gcongr
  ·
    rw [AuxNs218.aux_sym_79, hη, h.num.η]
    have aux_sym_393 : 8 * t ^ 2 ≤ J := by
      have h3 : t ^ 3 ≤ J := (pow_le_pow_right₀ aux_sym_799 (by omega)).trans hp
      have e : t ^ 3 = t ^ 2 * t := pow_succ t 2
      nlinarith [mul_le_mul_of_nonneg_left h_step_32704 (by positivity : (0 : ℝ) ≤ t ^ 2)]
    have h' : 8 * (S.aux_sym_4644 : ℝ) * J⁻¹ ^ 2 ≤ (1 / t) ^ 2 :=
      calc 8 * (S.aux_sym_4644 : ℝ) * J⁻¹ ^ 2 ≤ 8 * J * J⁻¹ ^ 2 := by gcongr
        _ = 8 / J := by field_simp
        _ ≤ (1 / t) ^ 2 := by
          rw [div_pow, one_pow, div_le_div_iff₀ h_step_35628 (by positivity)]
          linarith
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / t)]
    exact Real.sqrt_le_sqrt h'
  ·
    have h1 := h.above.card
    have h2 := h.num.card
    have h3 : numberFieldFinrankLogDef_102 A.F ≤ J := by
      obtain ⟨hdiff, hfl, hsum⟩ := h.par.size.2
      have h_step_24349 : 0 ≤ numberFieldDef_55 A.F n := by unfold numberFieldDef_55; positivity
      have hQ : (1 : ℝ) ≤ (Q : ℝ) ^ 100 :=
        one_le_pow₀ (by exact_mod_cast (by have := h.par.fld_374.1; omega : 1 ≤ Q))
      by_cases hs : 0 ≤ logDef_110 A.F + aux_sym_9469 A.F + numberFieldDef_55 A.F n
      · nlinarith
      · linarith
    have h_step_666 : J ≤ J ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
    have e : J ^ 9 = J ^ 8 * J := pow_succ J 8
    nlinarith [mul_le_mul_of_nonneg_left h_step_51051 (by positivity : (0 : ℝ) ≤ J ^ 8)]
  ·
    rw [aux_sym_5406 4 (1 / 5) (by norm_num)]
    exact h_step_23116
  ·
    rw [aux_sym_5406 5 (1 / 4) (by norm_num)]
    exact h_step_6120

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
