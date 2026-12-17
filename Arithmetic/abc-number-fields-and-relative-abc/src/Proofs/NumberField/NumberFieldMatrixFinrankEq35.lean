import Proofs.General.AuxLemmas1399
import Proofs.General.AuxLemmas309
import Proofs.General.AuxLemmas511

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

end

section

open NumberField

namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

private theorem aux_le_lem_3703 (F : Type) [Field F] [NumberField F] : 0 ≤ numberFieldFinrankLogDef_102 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem aux_le_lem_100 {n Q V a b : ℕ} (hn : 0 < n) (h_step_16473 : n ≤ Q) (hQ : 100 ≤ Q) (hV : 1 ≤ V)
    (ha : 1 ≤ a) : 100 * n ^ 2 * (6 * n * a + 1) * b ≤ Q ^ 100 * V * (a * b) := by
  have h1 : n ^ 2 ≤ n ^ 3 * a := by
    calc n ^ 2 = n ^ 2 * 1 * 1 := by ring
      _ ≤ n ^ 2 * n * a := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) ha
      _ = n ^ 3 * a := by ring
  have h2 : 700 * n ^ 3 ≤ Q ^ 100 * V := by
    calc 700 * n ^ 3 ≤ Q ^ 2 * Q ^ 3 := Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left h_step_16473 3)
      _ = Q ^ 5 := by ring
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ hV
  calc 100 * n ^ 2 * (6 * n * a + 1) * b ≤ 700 * n ^ 3 * a * b := by
        apply Nat.mul_le_mul_right
        nlinarith
    _ ≤ Q ^ 100 * V * a * b := by
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul_right _ h2
    _ = Q ^ 100 * V * (a * b) := by ring

theorem aux_lem_4260 : auxDef_13634 := by
  intro aux_sym_7519 h_step_26641 h_step_39148 hInt A n S₀ S b C Q V U p j₀ J t G Ω h
  obtain ⟨-, -, -, ⟨h_step_12560, h_step_11437, -⟩, -⟩ := aux_sym_7519 h
  obtain ⟨⟨hQ, hn, h_step_16473, hV, htU⟩, ⟨-, hpU, -⟩, h_step_40890, -, ⟨hH, hds, h_step_29554, hJX⟩, ⟨-, htJ, -⟩⟩ := h.par
  have hc := h_step_40890 G.r G.r_le
  have h_step_45713 : 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n ≤ U :=
    (aux_le_lem_100 hn h_step_16473 hQ (by omega) (Nat.one_le_pow _ _ (Nat.succ_pos p))).trans hc
  have hc₀ : 6 * n * (p + 1) ^ n ≤ U := by
    refine le_trans ?_ h_step_45713
    calc 6 * n * (p + 1) ^ n ≤ 6 * n * (p + 1) ^ n + 1 := Nat.le_succ _
      _ ≤ 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n :=
        Nat.le_mul_of_pos_right _ (by positivity)
  have aux_sym_8118 : (1 : ℝ) ≤ U := by
    have : 1 ≤ Q ^ 100 * V := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast this.trans h_step_12560
  have h_step_655 : (100 : ℝ) ≤ U := by
    have : 100 ≤ Q ^ 100 * V :=
      calc 100 ≤ Q := hQ
        _ ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) _
        _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ (by omega)
    exact_mod_cast this.trans h_step_12560
  have h_step_34556 : (U : ℝ) ^ 4 ≤ t := (pow_le_pow_right₀ aux_sym_8118 (by norm_num)).trans htU
  have hUt : (U : ℝ) ≤ t := (le_self_pow₀ aux_sym_8118 (by norm_num)).trans h_step_34556
  have ht : (100 : ℝ) ≤ t := h_step_655.trans hUt
  have hK : 4 ≤ E.AuxNs6720.auxDef_154 n * 530 := by
    unfold E.AuxNs6720.auxDef_154
    omega
  have h_step_17006 : t ^ 4 ≤ J := (pow_le_pow_right₀ (by linarith) hK).trans htJ
  have h_step_36399 : 0 ≤ aux_sym_9469 A.F := (aux_le_lem_3703 A.F).trans h_step_29554
  have aux_sym_4786 : 0 ≤ numberFieldDef_55 A.F n := by unfold numberFieldDef_55; positivity
  have h_step_8187 : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have h_step_7537 : (8 : ℝ) ≤ V := by exact_mod_cast hV
  have h_step_35628 : 0 ≤ J := (by positivity : (0 : ℝ) ≤ t ^ 4).trans h_step_17006
  have h_step_40106 : 0 ≤ (V : ℝ) * J := by positivity
  refine ⟨⟨hH, aux_sym_4786, ?_, hds⟩, ⟨?_, h_step_45713⟩, h_step_39148 h _ ?_, fun i hi => ?_⟩
  ·
    have h_step_42187 : (n : ℝ) ^ 5 ≤ (Q : ℝ) ^ 5 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h_step_16473) 5
    have h_step_30660 : 2 * (Q : ℝ) ^ 5 ≤ (Q : ℝ) ^ 100 := by
      have h1 : (Q : ℝ) ^ 5 * 2 ≤ (Q : ℝ) ^ 5 * (Q : ℝ) ^ 95 := by
        gcongr
        calc (2 : ℝ) ≤ 100 := by norm_num
          _ ≤ (Q : ℝ) := by exact_mod_cast hQ
          _ ≤ (Q : ℝ) ^ 95 := le_self_pow₀ h_step_8187 (by norm_num)
      calc 2 * (Q : ℝ) ^ 5 = (Q : ℝ) ^ 5 * 2 := by ring
        _ ≤ (Q : ℝ) ^ 5 * (Q : ℝ) ^ 95 := h1
        _ = (Q : ℝ) ^ 100 := by ring
    have h_step_15055 : (1 : ℝ) ≤ (Q : ℝ) ^ 5 := one_le_pow₀ h_step_8187
    have hX : 0 ≤ logDef_110 A.F + aux_sym_9469 A.F + numberFieldDef_55 A.F n := by positivity
    have h1 : (n : ℝ) ^ 5 * logDef_110 A.F + aux_sym_9469 A.F + 2 * numberFieldDef_55 A.F n ≤
        2 * (Q : ℝ) ^ 5 * (logDef_110 A.F + aux_sym_9469 A.F + numberFieldDef_55 A.F n) := by
      nlinarith [mul_le_mul_of_nonneg_right h_step_42187 hds]
    have h2 : 2 * (Q : ℝ) ^ 5 * (logDef_110 A.F + aux_sym_9469 A.F + numberFieldDef_55 A.F n) ≤ J :=
      (mul_le_mul_of_nonneg_right h_step_30660 hX).trans hJX
    change 4 * ((n : ℝ) ^ 5 * logDef_110 A.F + aux_sym_9469 A.F + 2 * numberFieldDef_55 A.F n) ≤ (V : ℝ) * J
    nlinarith
  ·
    change 2 * 2 ^ G.r + 2 ≤ 2 ^ (U + 2)
    have h1 : 2 ^ (G.r + 1) ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) h_step_11437
    have h2 : 1 ≤ 2 ^ U := Nat.one_le_two_pow
    rw [pow_succ] at h1
    rw [pow_add]
    omega
  ·
    unfold finsetIUnionDef_4
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  ·
    have hℓ := G.weight
    have hir : (i : ℝ) ≤ G.r := by exact_mod_cast hi
    have h_step_29456 : (G.r : ℝ) + 1 ≤ U := by exact_mod_cast h_step_11437
    have hp : (2 : ℝ) ^ p ≤ 8 * (U : ℝ) ^ 4 := by exact_mod_cast hpU
    have aux_sym_8999 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have h_step_2691 : G.ℓ * i ≤ G.ℓ * G.r := mul_le_mul_of_nonneg_left hir hℓ.1
    have aux_sym_4050 : 0 ≤ t ^ 2 := by positivity
    have hti : t ^ 2 * i ≤ t ^ 2 * t := mul_le_mul_of_nonneg_left (by linarith) aux_sym_4050
    have aux_sym_2202 : (2 : ℝ) ^ p * (10 * t ^ 2) ≤ 80 * t ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_right (hp.trans (by linarith : 8 * (U : ℝ) ^ 4 ≤ 8 * t)) aux_sym_4050]
    have aux_sym_393 : 100 * t ^ 3 ≤ t ^ 4 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ t) 3]
    have h_step_16585 : 8 * J ≤ (V : ℝ) * J := mul_le_mul_of_nonneg_right h_step_7537 h_step_35628
    have aux_sym_8200 : 0 ≤ (G.ℓ + 4 * t ^ 2) * i :=
      mul_nonneg (by linarith [hℓ.1]) aux_sym_8999
    refine hInt (expDef_7 S V U J t) (h_step_26641 h) p _ ?_ hc₀ ?_ ?_ fun z' hz' => h_step_39148 h z' ?_
    · change 2 ≤ 2 ^ (U + 2)
      have : 1 ≤ 2 ^ U := Nat.one_le_two_pow
      rw [pow_add]
      omega
    · change (2 : ℝ) ^ p * (10 * t ^ 2) ≤ (V : ℝ) * J - (G.ℓ + 4 * t ^ 2) * i
      nlinarith
    · change (V : ℝ) * J - (G.ℓ + 4 * t ^ 2) * i ≤ 2 * ((V : ℝ) * J)
      linarith
    · unfold finsetIUnionDef_4
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), hz'⟩))

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField

private theorem sum_le_of_nnreal_lem_12 {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    AuxNs1028.aux_sym_127 n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  unfold AuxNs1028.aux_sym_127
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]

private theorem card_le_of_finset_lem_68 (h_step_14264 : AuxNs2340) {A : AuxStruct6} (W : Finset A.aux_sym_7730)
    (B : Finset Nat.Primes) : ((W.filter fun P => P.1 ∈ B).card : ℝ) ≤ B.card * A.dim := by
  classical
  have key : (W.filter fun P => P.1 ∈ B).card ≤ B.card * Module.finrank ℚ A.F := by
    have hmaps : ((W.filter fun P => P.1 ∈ B : Finset A.aux_sym_7730) : Set A.aux_sym_7730).MapsTo Sigma.fst B :=
      fun P hP => (Finset.mem_filter.1 (Finset.mem_coe.1 hP)).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ q ∈ B, ((W.filter fun P => P.1 ∈ B).filter fun P => P.1 = q).card
        ≤ ∑ _q ∈ B, Module.finrank ℚ A.F := Finset.sum_le_sum fun q _ => ?_
      _ = B.card * Module.finrank ℚ A.F := by rw [Finset.sum_const, smul_eq_mul]
    have hinj : Function.Injective (Sigma.mk q : _ → A.aux_sym_7730) := sigma_mk_injective
    refine le_trans (Finset.card_le_card (t := (W.preimage (Sigma.mk q)
      (hinj.injOn)).map ⟨Sigma.mk q, hinj⟩) ?_) ?_
    · rintro ⟨q', τ⟩ hx
      simp only [Finset.mem_filter] at hx
      obtain ⟨⟨hW, -⟩, rfl⟩ := hx
      exact Finset.mem_map_of_mem _ (Finset.mem_preimage.2 hW)
    · rw [Finset.card_map]
      exact (h_step_14264 A.F).1 q _
  unfold AuxStruct6.dim
  exact_mod_cast key

private theorem exp_le_lem_101 {t J : ℝ} (aux_sym_5952 : 100 ≤ J) (aux_sym_4200 : Real.exp (-t) ≤ J⁻¹) :
    100 * Real.exp (-10 * t) ≤ J ^ (-1 / 3 : ℝ) := by
  have h_step_15765 : 0 < J := by linarith
  have h_step_2769 : 0 ≤ J⁻¹ := inv_nonneg.2 h_step_15765.le
  have hJi : J⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) aux_sym_5952
  have e1 : Real.exp (-10 * t) = Real.exp (-t) ^ 10 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e2 : Real.exp (-t) ^ 10 ≤ J⁻¹ ^ 10 := pow_le_pow_left₀ (Real.exp_pos _).le aux_sym_4200 10
  have aux_sym_7858 : 100 * J⁻¹ ^ 10 ≤ J⁻¹ :=
    calc 100 * J⁻¹ ^ 10 = 100 * (J⁻¹ * J⁻¹ ^ 9) := by ring
      _ ≤ 100 * (J⁻¹ * (1 / 100) ^ 9) := by gcongr
      _ ≤ J⁻¹ := by linarith
  have aux_sym_755 : J⁻¹ ≤ J ^ (-1 / 3 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [e1]
  linarith

private theorem aux_le_lem_8229 {J : ℝ} (aux_sym_5952 : 4 ≤ J) : J ^ 5 ≤ J ^ (11 / 2 : ℝ) / 2 := by
  have h_step_15765 : 0 < J := by linarith
  have h_step_19081 : 2 ≤ √J := (Real.le_sqrt (by norm_num) h_step_15765.le).2 (by linarith)
  have e : J ^ (11 / 2 : ℝ) = J ^ 5 * √J := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add h_step_15765]
    congr 1
    norm_num
  rw [e]
  nlinarith [pow_pos h_step_15765 5]

private theorem aux_le_lem_2929 {t U n : ℝ} (hU : 100 ≤ U) (h_step_29614 : 10 * n ≤ U) (hUt : U ^ 60 ≤ t) :
    4 / t ^ 3 + 2 / t ^ 4 + √(2 * n) / t ^ 2 ≤ 1 / (2 * U ^ 5) := by
  have h_step_17515 : 0 < U := by linarith
  have aux_sym_8118 : 1 ≤ U := by linarith
  have aux_sym_799 : 1 ≤ t := (one_le_pow₀ aux_sym_8118).trans hUt
  have h_step_12154 : 0 < t := by linarith
  have hsq : √(2 * n) ≤ U :=
    Real.sqrt_le_iff.2
      ⟨h_step_17515.le, (show 2 * n ≤ U by linarith).trans (le_self_pow₀ aux_sym_8118 (by norm_num))⟩
  have e1 : 4 / t ^ 3 ≤ 4 / t :=
    div_le_div_of_nonneg_left (by norm_num) h_step_12154 (le_self_pow₀ aux_sym_799 (by norm_num))
  have e2 : 2 / t ^ 4 ≤ 2 / t :=
    div_le_div_of_nonneg_left (by norm_num) h_step_12154 (le_self_pow₀ aux_sym_799 (by norm_num))
  have aux_sym_7858 : √(2 * n) / t ^ 2 ≤ U / t :=
    div_le_div₀ h_step_17515.le hsq h_step_12154 (le_self_pow₀ aux_sym_799 (by norm_num))
  have h_step_11637 : (4 : ℝ) ≤ U ^ 54 := by linarith [le_self_pow₀ aux_sym_8118 (by norm_num : 54 ≠ 0)]
  have h5 : 0 < U ^ 5 := pow_pos h_step_17515 5
  have f1 : (6 + U) * (2 * U ^ 5) ≤ 4 * U ^ 6 := by
    have e : U ^ 6 = U * U ^ 5 := by ring
    rw [e]
    nlinarith
  have f2 : 4 * U ^ 6 ≤ U ^ 60 :=
    calc 4 * U ^ 6 ≤ U ^ 54 * U ^ 6 := mul_le_mul_of_nonneg_right h_step_11637 (by positivity)
      _ = U ^ 60 := by ring
  have aux_sym_755 : (6 + U) / t ≤ 1 / (2 * U ^ 5) := by
    rw [div_le_div_iff₀ h_step_12154 (by positivity)]
    linarith
  have aux_sym_6595 : 4 / t + 2 / t + U / t = (6 + U) / t := by ring
  linarith

private theorem aux_sym_33 {t U n κ l J V z M : ℝ} (hU : 100 ≤ U) (h_step_29614 : 10 * n ≤ U) (hUt : U ≤ t)
    (h_step_18868 : 0 ≤ κ) (hκ : κ ≤ 2 / 5 * l ^ 2) (aux_sym_5952 : 0 ≤ J) (hV : 1 ≤ V) (h_step_18726 : 0 ≤ z)
    (h_step_25586 : z ≤ V * J / U ^ 4) (hM : M ≤ n * κ * z) :
    (1 + 3 / √t) * M + l ^ 2 * J / t ^ 13 ≤ l ^ 2 * (V * J) / U ^ 3 / 2 := by
  have h_step_17515 : 0 < U := by linarith
  have aux_sym_799 : 1 ≤ t := by linarith
  have h_step_12154 : 0 < t := by linarith
  have h_step_16585 : l ^ 2 * J / t ^ 13 ≤ l ^ 2 * (V * J) / t ^ 13 := by
    gcongr
    nlinarith
  suffices h : (1 + 3 / √t) * M + l ^ 2 * (V * J) / t ^ 13 ≤ l ^ 2 * (V * J) / U ^ 3 / 2 by linarith
  have aux_sym_5952 : 0 ≤ V * J := by positivity
  set X : ℝ := l ^ 2 * (V * J) with hX
  have h_step_54353 : 0 ≤ X := by positivity
  have h_step_33655 : 0 ≤ X / U ^ 3 := by positivity
  have h_step_54948 : 3 ≤ √t := (Real.le_sqrt (by norm_num) h_step_12154.le).2 (by linarith)
  have h_step_41598 : 0 ≤ 1 + 3 / √t := by positivity
  have hfac : 1 + 3 / √t ≤ 2 := by
    have : 3 / √t ≤ 1 := (div_le_one (by linarith)).2 h_step_54948
    linarith
  have h_step_27497 : n * κ * z ≤ 1 / 25 * (X / U ^ 3) :=
    calc n * κ * z ≤ (U / 10 * (2 / 5 * l ^ 2)) * (V * J / U ^ 4) :=
          mul_le_mul (mul_le_mul (by linarith) hκ h_step_18868 (by positivity)) h_step_25586 h_step_18726 (by positivity)
      _ = 1 / 25 * (X / U ^ 3) := by rw [hX]; field_simp; ring
  have h_step_28278 : 50 * U ^ 3 ≤ t ^ 13 :=
    calc 50 * U ^ 3 ≤ U * U ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = U ^ 4 := by ring
      _ ≤ t ^ 4 := pow_le_pow_left₀ h_step_17515.le hUt 4
      _ ≤ t ^ 13 := pow_le_pow_right₀ aux_sym_799 (by norm_num)
  have h_step_22814 : X / t ^ 13 ≤ 1 / 50 * (X / U ^ 3) :=
    calc X / t ^ 13 ≤ X / (50 * U ^ 3) := div_le_div_of_nonneg_left h_step_54353 (by positivity) h_step_28278
      _ = 1 / 50 * (X / U ^ 3) := by ring
  have h1 : (1 + 3 / √t) * M ≤ (1 + 3 / √t) * (1 / 25 * (X / U ^ 3)) :=
    mul_le_mul_of_nonneg_left (hM.trans h_step_27497) h_step_41598
  have h2 : (1 + 3 / √t) * (1 / 25 * (X / U ^ 3)) ≤ 2 * (1 / 25 * (X / U ^ 3)) :=
    mul_le_mul_of_nonneg_right hfac (by positivity)
  linarith

theorem aux_lem_29135 : auxDef_13671 := by
  classical
  intro h_step_14264 h_step_55733 aux_sym_7519 A n S₀ S b C Q V U p j₀ J t G Ω hpre z hz j Z aux_sym_5944
  dsimp only [expDef_7, aux_sym_1884.h, aux_sym_1884.ε]
  obtain ⟨-, -, aux_sym_4200, ⟨h_step_12560, -, -⟩, -, -, -, -, -, -, -, -⟩ := aux_sym_7519 hpre
  obtain ⟨hzt, -, h_step_25586⟩ := (h_step_55733 A.F n Q V U p j₀ J t G hpre.par).1 z hz
  obtain ⟨h_step_53575, -, h_step_16473, h_step_7537, hUt⟩ := hpre.par.fld_374
  have h_step_7095 : Q ^ 100 ≤ U := (Nat.le_mul_of_pos_right _ (by omega)).trans h_step_12560
  have h_step_29614 : 10 * n ≤ U :=
    calc 10 * n ≤ Q * Q := Nat.mul_le_mul (by omega) h_step_16473
      _ = Q ^ 2 := (sq Q).symm
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ U := h_step_7095
  have h_step_12739 : Q ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) Q
  have h_step_655 : (100 : ℝ) ≤ U := by exact_mod_cast (show 100 ≤ U by omega)
  have aux_sym_8118 : (1 : ℝ) ≤ U := by linarith
  have h_step_44389 : 10 * (n : ℝ) ≤ U := by exact_mod_cast h_step_29614
  have h_step_37790 : (U : ℝ) ≤ t := (le_self_pow₀ aux_sym_8118 (by norm_num)).trans hUt
  have aux_sym_799 : (1 : ℝ) ≤ t := by linarith
  have hKW : E.AuxNs6720.auxDef_154 n * 530 ≠ 0 := by unfold E.AuxNs6720.auxDef_154; omega
  have htJ : t ≤ J := (le_self_pow₀ aux_sym_799 hKW).trans hpre.par.level.2.1
  have h_step_28298 : (100 : ℝ) ≤ J := by linarith
  have h_step_15765 : (0 : ℝ) < J := by linarith
  set a : Unit × Fin n → ℝ≥0 := Pi.single ((), j) 1 with ha
  have hsum : ∑ x, (a x : ℝ) = 1 := by
    rw [← NNReal.coe_sum, ha, Finset.sum_pi_single']
    simp
  have aux_sym_7077 : (Fintype.card Unit : ℝ) * n ≤ t ^ 7 := by
    rw [Fintype.card_unit, Nat.cast_one, one_mul]
    exact (show (n : ℝ) ≤ t by linarith).trans (le_self_pow₀ aux_sym_799 (by norm_num))
  have hst : ∑ x, (a x : ℝ) ≤ t ^ 3 := by rw [hsum]; exact one_le_pow₀ aux_sym_799
  have h_step_4744 : z ∈ S₀.sizes := by rw [hpre.sizes]; exact hz
  obtain ⟨y₀, aux_sym_7634, h_step_23094, -, hD, h_step_10557⟩ := E.aux_sym_96.aux_sym_8335.2 S₀ b C J t Z (fun _ => z) 0 a hpre.num
    hpre.aux_sym_7269 (fun _ => ⟨h_step_4744, E.aux_lem_24737.2.1 Z _ 0 aux_sym_5944 ()⟩) (Real.rpow_nonneg h_step_15765.le _) aux_sym_7077 hst
  obtain ⟨h_step_53463, h_step_3612, hD'⟩ := S.aux_sym_8186.box.ext y₀ _ aux_sym_7634 h_step_23094
  have aux_sym_6910 : S.lam = S₀.lam := hpre.above.eq.2.2.2.1
  refine ⟨A.B.auxDef_3681 y₀, _, ⟨h_step_53463, h_step_3612, hD'.trans ?_⟩, ?_⟩
  · rw [aux_sym_6910]
    have h_step_18726 : 0 ≤ z := (sq_nonneg t).trans hzt
    have h_step_42243 : ∑ α : Unit, AuxNs1028.aux_sym_127 n S₀.κ (fun j' => a (α, j')) * z ≤ n * S₀.κ * z := by
      rw [Fintype.sum_unique]
      have h1 : ∑ j', (a ((default : Unit), j') : ℝ) = 1 := by
        rw [← hsum, Fintype.sum_prod_type, Fintype.sum_unique fun x : Unit => ∑ y, (a (x, y) : ℝ)]
      have h2 := sum_le_of_nnreal_lem_12 S₀.fld_2906 (fun j' => a ((default : Unit), j'))
      rw [h1, mul_one] at h2
      exact mul_le_mul_of_nonneg_right h2 h_step_18726
    have hV1 : (1 : ℝ) ≤ V := by exact_mod_cast (show 1 ≤ V by omega)
    exact hD.trans (aux_sym_33 h_step_655 h_step_44389 h_step_37790 S₀.fld_2906
      (hpre.num.aux_sym_10288.2.1.trans hpre.num.aux_sym_10288.2.2.2) h_step_15765.le hV1 h_step_18726 h_step_25586 h_step_42243)
  · obtain ⟨B, h_step_17621, hB⟩ := h_step_10557
    refine ⟨S.W.filter fun P => P.1 ∈ B, ?_, fun P hP h_step_55255 => ⟨?_, fun H hH => ?_⟩⟩
    · have hdim : (0 : ℝ) ≤ A.dim := zero_le_one.trans A.aux_sym_10455
      calc ((S.W.filter fun P => P.1 ∈ B).card : ℝ) ≤ B.card * A.dim :=
            card_le_of_finset_lem_68 h_step_14264 S.W B
        _ ≤ J ^ 5 * A.dim := mul_le_mul_of_nonneg_right h_step_17621 hdim
        _ ≤ J ^ (11 / 2 : ℝ) / 2 * A.dim :=
            mul_le_mul_of_nonneg_right (aux_le_lem_8229 (by linarith)) hdim
    · unfold AuxNs6901 AuxNs564
      rw [linearIndependent_unique_iff]
      intro h
      have h1 := congrFun h ()
      simp at h1
    · have hP₀ : P.1 ∈ S₀.W := hpre.above.mem P hP
      have h_step_28961 : P.1 ∉ B := fun h => h_step_55255 (Finset.mem_filter.2 ⟨hP, h⟩)
      have h_step_6779 : E.zmodDef_125 ((P.1 : ℕ) ^ n) Z H (J ^ (-1 / 3 : ℝ)) :=
        ⟨hH.1, hH.2.trans (exp_le_lem_101 h_step_28298 aux_sym_4200)⟩
      have h1 : dist (A.A₀.auxDef_6224 P.1 y₀) (S₀.ζ P.1 H a) ≤
          S₀.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4) :=
        hB P.1 hP₀ h_step_28961 H h_step_6779
      have h2 : dist (S₀.ζ' P.1 H a) (S₀.ζ P.1 H a) ≤ S₀.aux_sym_4936 * ∑ x, (a x : ℝ) :=
        S₀.aux_sym_3679 P.1 hP₀ H a hH.1
      have aux_sym_2202 : S.aux_sym_283 (fun _ _ => (1 : A.AuxStruct4)) a P H = S₀.ζ' P.1 H a := by
        have h_step_47478 : (Matrix.of fun (_ : Unit) (_ : Unit) => P.2 (1 : A.AuxStruct4)) = 1 := by
          ext
          simp
        rw [AuxNs218.aux_sym_283, h_step_47478, (S.cont P hP).aux_sym_5969.base H a hH.1, hpre.above.zeta]
      rw [AuxStruct6.aux_eq_lem_5384, aux_sym_2202, aux_sym_6910]
      have h_step_48525 : dist (A.A₀.auxDef_6224 P.1 y₀) (S₀.ζ P.1 H a) ≤ S₀.lam * (4 / t ^ 3 + 2 / t ^ 4) :=
        h1.trans_eq (by rw [← Finset.sum_div, hsum]; ring)
      rw [hsum, mul_one] at h2
      have hX : S₀.aux_sym_4936 ≤ √(2 * n) * S₀.lam / t ^ 2 := hpre.num.aux_sym_4936.2
      have h_step_14704 : (0 : ℝ) ≤ S₀.lam := S₀.lam.2
      have key := mul_le_mul_of_nonneg_left (aux_le_lem_2929 h_step_655 h_step_44389 hUt) h_step_14704
      have e : (S₀.lam : ℝ) * (4 / t ^ 3 + 2 / t ^ 4 + √(2 * (n : ℝ)) / t ^ 2) =
          S₀.lam * (4 / t ^ 3 + 2 / t ^ 4) + √(2 * n) * S₀.lam / t ^ 2 := by ring
      have e' : (S₀.lam : ℝ) * (1 / (2 * (U : ℝ) ^ 5)) = S₀.lam / (U : ℝ) ^ 5 / 2 := by ring
      have h3 := dist_triangle (A.A₀.auxDef_6224 P.1 y₀) (S₀.ζ P.1 H a) (S₀.ζ' P.1 H a)
      rw [dist_comm (S₀.ζ P.1 H a)] at h3
      linarith only [h_step_48525, h2, hX, key, e, e', h3]

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end
