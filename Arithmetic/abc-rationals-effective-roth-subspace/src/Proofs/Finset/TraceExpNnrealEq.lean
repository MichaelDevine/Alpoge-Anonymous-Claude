import Proofs.General.TraceCardEq

open scoped NNReal
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

namespace AuxNs940
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {S : AuxNs2854 d n} {b C : ℕ} {J t : ℝ} {Q : ℕ}

private theorem aux_eq_lem_776 {J : ℝ} (aux_sym_5952 : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast aux_sym_5952]
  ring_nf

private theorem aux_le_lem_8236 {q t : ℝ} {a : ℕ} (hq : 1 ≤ q) (ha : a ≤ 200)
    (ht : q ^ 200 ≤ t) : q ^ a ≤ t :=
  (pow_le_pow_right₀ hq ha).trans ht

private theorem aux_le_lem_9925 {c q t : ℝ} {a : ℕ} (hc : c ≤ q) (hq : 1 ≤ q) (ha : a < 200)
    (ht : q ^ 200 ≤ t) : c * q ^ a ≤ t :=
  calc c * q ^ a ≤ q * q ^ a := by gcongr
    _ = q ^ (a + 1) := (pow_succ' q a).symm
    _ ≤ t := aux_le_lem_8236 hq (by         omega) ht

private theorem aux_le_lem_2260 {n q : ℝ} (hn : n ≤ q) (hq : 1 ≤ q) :
    2 * n ≤ (2 * q) ^ 2 := by
  nlinarith

private theorem aux_le_lem_6395 {t : ℝ} (ht : 20 ≤ t) : -t ^ 2 ≤ 20 * -t := by nlinarith

private theorem aux_le_lem_558 {n t : ℝ} (h : 11 * n + 20 ≤ t) (ht : 0 ≤ t) :
    n * (11 * t) - t ^ 2 ≤ 20 * -t := by
  nlinarith

private theorem aux_le_lem_509 {t : ℝ} (ht : 4000 ≤ t) : t ^ 2 + 11 * t ≤ t ^ 3 := by nlinarith

private theorem aux_lt_lem_206 {J : ℝ} (h : 20 ≤ J) : 2 < J ^ 2 := by nlinarith

theorem aux_sym_5639 (h : AuxNs940 S b C J t Q) :
    4000 ≤ t ∧ t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧
      t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) ∧ Real.exp (-t) ≤ J⁻¹ := by
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast h.fld_374
  have h_step_32445 : (4000 : ℝ) ≤ t :=
    calc (4000 : ℝ) ≤ 100 ^ 2 := by norm_num
      _ ≤ (Q : ℝ) ^ 2 := by gcongr
      _ ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ t := h.fld_360
  have aux_sym_799 : (1 : ℝ) ≤ t := by linarith
  have hb : 20 ≤ b := h.aux_sym_7269.fld_1177
  have aux_sym_6910 : t ^ b ≤ (S.lam : ℝ) := by rw [h.num.lam]; exact Nat.le_ceil _
  have h_step_4369 : (S.lam : ℝ) ≤ t ^ (b + 1) := by
    have hc : (S.lam : ℝ) < t ^ b + 1 := by
      rw [h.num.lam]; exact Nat.ceil_lt_add_one (by positivity)
    have : t ^ b * 2 ≤ t ^ b * t := by gcongr; linarith
    rw [pow_succ]
    linarith [one_le_pow₀ (n := b) aux_sym_799]
  have aux_sym_5102 : t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) := by
    have hp : (t ^ (b + 30)) ^ 10 ≤ J := by rw [← pow_mul, Nat.mul_comm]; exact h.aux_sym_7269.fld_2533
    calc t ^ (b + 30) = ((t ^ (b + 30)) ^ 10) ^ ((10 : ℕ) : ℝ)⁻¹ :=
          (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
      _ ≤ J ^ ((10 : ℕ) : ℝ)⁻¹ := by gcongr
      _ = J ^ (1 / 10 : ℝ) := by norm_num
  have aux_sym_5952 : 0 < J := by linarith [h.aux_sym_7269.fld_979]
  refine ⟨h_step_32445, (pow_le_pow_right₀ aux_sym_799 hb).trans aux_sym_6910, ?_, aux_sym_5102, ?_⟩
  · calc (S.lam : ℝ) * t ^ 29 ≤ t ^ (b + 1) * t ^ 29 := by gcongr
      _ = t ^ (b + 30) := by ring
      _ ≤ J ^ (1 / 10 : ℝ) := aux_sym_5102
  · rw [Real.exp_neg]
    exact inv_anti₀ aux_sym_5952 ((Real.exp_log aux_sym_5952).symm.le.trans (Real.exp_le_exp.2 h.aux_sym_7269.aux_sym_1586))

theorem aux_sym_3841 (h : AuxNs940 S b C J t Q) : (auxDef_13504 S b J t Q).AuxNs6394 := by
  obtain ⟨h_step_32445, aux_sym_6910, h_step_46527, h_step_28389, aux_sym_4200⟩ := h.aux_sym_5639
  have h_step_51051 : (20 : ℝ) ≤ J := h.aux_sym_7269.fld_979
  have h_step_35628 : 0 ≤ J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hu : J ^ (1 / 10 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 2 := by
    rw [aux_eq_lem_776 h_step_35628]; norm_num
  have aux_sym_6589 : J ^ (1 / 4 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 5 := by
    rw [aux_eq_lem_776 h_step_35628]; norm_num
  have hD : J ^ (5 / 4 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 25 := by
    rw [aux_eq_lem_776 h_step_35628]; norm_num
  have hpi : J ^ (-1 / 2 : ℝ) = ((J ^ (1 / 20 : ℝ)) ^ 10)⁻¹ := by
    rw [aux_eq_lem_776 h_step_35628, ← Real.rpow_neg h_step_35628]; norm_num
  have h_step_34225 : J = (J ^ (1 / 20 : ℝ)) ^ 20 := by rw [aux_eq_lem_776 h_step_35628]; norm_num
  have hw0 : 0 ≤ J ^ (1 / 20 : ℝ) := Real.rpow_nonneg h_step_35628 _
  have h_step_51115 : (S.aux_sym_1745 : ℝ) ≤ J ^ (1 / 4 : ℝ) := by
    rw [h.num.aux_sym_1745]; exact Nat.floor_le (Real.rpow_nonneg h_step_35628 _)
  rw [hu] at h_step_28389 h_step_46527
  rw [aux_sym_6589] at h_step_51115
  generalize J ^ (1 / 20 : ℝ) = w at hu aux_sym_6589 hD hpi h_step_34225 hw0 h_step_51115 h_step_28389 h_step_46527
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast h.fld_374
  have aux_sym_1386 : (1 : ℝ) ≤ Q := by linarith
  have ht : (Q : ℝ) ^ 200 ≤ t := h.fld_360
  have aux_sym_799 : 1 ≤ t := by linarith
  have aux_sym_9449 : 0 ≤ t := by linarith
  have hb : 20 ≤ b := h.aux_sym_7269.fld_1177
  have h_step_47353 : t ^ 50 ≤ w ^ 2 := (pow_le_pow_right₀ aux_sym_799 (by omega)).trans h_step_28389
  have h_step_50472 : t ≤ w := by
    have h2 : t ^ 2 ≤ w ^ 2 := (pow_le_pow_right₀ aux_sym_799 (by norm_num)).trans h_step_47353
    exact (pow_le_pow_iff_left₀ aux_sym_9449 hw0 (by norm_num)).1 h2
  have hw1 : 1 ≤ w := aux_sym_799.trans h_step_50472
  have hwk : ∀ {k : ℕ}, k ≠ 0 → t ≤ w ^ k := fun hk => h_step_50472.trans (le_self_pow₀ hw1 hk)
  have h_step_41741 : (0 : ℝ) ≤ S.lam := S.lam.2
  have h_step_41368 : (S.lam : ℝ) ≤ w ^ 2 := (le_mul_of_one_le_right h_step_41741 (one_le_pow₀ aux_sym_799)).trans h_step_46527
  have h_step_43330 : (Q : ℝ) ^ 60 ≤ J := by
    rw [h_step_34225]; exact (aux_le_lem_8236 aux_sym_1386 (by norm_num) ht).trans (hwk (by norm_num))
  have hc₀ : S.aux_sym_9884 ≤ t ^ 2 := h.num.aux_sym_9884
  have hη : S.η = (J ^ 2)⁻¹ := by rw [h.num.η, inv_pow]
  have h_step_3986 : (J ^ 2)⁻¹ * J ^ 6 = J ^ 4 := by field_simp
  have aux_sym_4785 : t ^ 4 ≤ J := by
    rw [h_step_34225]
    exact (pow_le_pow_left₀ aux_sym_9449 h_step_50472 4).trans (pow_le_pow_right₀ hw1 (by norm_num))
  refine
    { fld_374 := h.fld_374
      aux_sym_974 := h.aux_sym_974
      aux_sym_9024 := h.aux_sym_9024
      aux_sym_1946 := h_step_43330
      fld_682 := ((aux_le_lem_8236 aux_sym_1386 (by norm_num) ht).trans
        (le_self_pow₀ aux_sym_799 (by norm_num))).trans aux_sym_6910
      aux_sym_406 := ?_
      fld_1806 := ?_
      trace := ?_
      aux_sym_2476 := ?_
      low := ?_
      aux_sym_5341 := ?_
      aux_sym_7415 := ?_
      aux_sym_10912 := ?_
      aux_sym_2227 := ?_
      aux_sym_10105 := ?_
      aux_sym_6851 := ?_
      nodes := ?_ }
  · obtain ⟨aux_sym_5336, aux_sym_5555, -, aux_sym_9236⟩ := h.num.aux_sym_406
    exact ⟨aux_sym_5336, aux_sym_5555, aux_sym_9236⟩
  ·
    change 0 ≤ S.aux_sym_2535 ∧ S.aux_sym_2535 * (Q : ℝ) ^ 2 ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60
    obtain ⟨e0, e1⟩ := h.num.aux_sym_2535
    refine ⟨e0, ?_⟩
    have hn : (n : ℝ) ≤ Q := by exact_mod_cast h.aux_sym_9024
    have hs : √(2 * (n : ℝ)) ≤ 2 * Q :=
      Real.sqrt_le_iff.2 ⟨by positivity, aux_le_lem_2260 hn aux_sym_1386⟩
    have h_step_50463 : 2 * (Q : ℝ) ^ 63 ≤ t ^ 2 :=
      (aux_le_lem_9925 (by linarith) aux_sym_1386 (by norm_num) ht).trans (le_self_pow₀ aux_sym_799 two_ne_zero)
    calc S.aux_sym_2535 * (Q : ℝ) ^ 2 ≤ (2 * Q * S.lam / t ^ 2) * (Q : ℝ) ^ 2 := by
          gcongr; exact e1.trans (by gcongr)
      _ ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        calc 2 * (Q : ℝ) * S.lam * (Q : ℝ) ^ 2 * (Q : ℝ) ^ 60 = S.lam * (2 * (Q : ℝ) ^ 63) := by
              ring
          _ ≤ S.lam * t ^ 2 := by gcongr
  ·
    change S.auxDef_9810 ≤ 1 / (Q : ℝ) ^ 60 ∧ S.η ≤ 1 / (Q : ℝ) ^ 60
    refine ⟨?_, ?_⟩
    · unfold AuxNs2854.auxDef_9810
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h120 : 8 * (Q : ℝ) ^ 120 ≤ w ^ 35 :=
        (aux_le_lem_9925 (by linarith) aux_sym_1386 (by norm_num) ht).trans (hwk (by norm_num))
      calc 8 * (S.aux_sym_1745 : ℝ) * S.η ≤ 8 * w ^ 5 * (J ^ 2)⁻¹ := by rw [hη]; gcongr
        _ = 8 * w ^ 5 / (w ^ 20) ^ 2 := by rw [h_step_34225, div_eq_mul_inv]
        _ ≤ (1 / (Q : ℝ) ^ 60) ^ 2 := by
          rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          calc 8 * w ^ 5 * ((Q : ℝ) ^ 60) ^ 2 = w ^ 5 * (8 * (Q : ℝ) ^ 120) := by ring
            _ ≤ w ^ 5 * w ^ 35 := by gcongr
            _ = 1 * (w ^ 20) ^ 2 := by ring
    · rw [hη, one_div]
      exact inv_anti₀ (by positivity) (h_step_43330.trans (le_self_pow₀ hJ1 two_ne_zero))
  ·
    change 2 * S.aux_sym_9884 * (S.aux_sym_1745 : ℝ) ^ 2 ≤ J / (Q : ℝ) ^ 60
    rw [le_div_iff₀ (by positivity)]
    have h_step_19826 : 2 * (Q : ℝ) ^ 60 ≤ t := aux_le_lem_9925 (by linarith) aux_sym_1386 (by norm_num) ht
    calc 2 * S.aux_sym_9884 * (S.aux_sym_1745 : ℝ) ^ 2 * (Q : ℝ) ^ 60 = S.aux_sym_9884 *
        (S.aux_sym_1745 : ℝ) ^ 2 * (2 * (Q : ℝ) ^ 60) := by
          ring
      _ ≤ t ^ 2 * (w ^ 5) ^ 2 * t := by gcongr
      _ = t ^ 3 * w ^ 10 := by ring
      _ ≤ w ^ 10 * w ^ 10 := by
        gcongr
        exact (pow_le_pow_left₀ aux_sym_9449 h_step_50472 3).trans (pow_le_pow_right₀ hw1 (by norm_num))
      _ = J := by rw [h_step_34225]; ring
  ·
    change Q ^ 60 * ⌊J ^ (1 / 10 : ℝ)⌋₊ ≤ S.aux_sym_1745 ∧
      (Q : ℝ) ^ 60 * (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) * J ^ 2 ≤ S.aux_sym_8016 ∧ J ≤ J ^ 2 ∧
      (S.lam : ℝ) ≤ (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ)
    rw [hu]
    refine ⟨?_, ?_, le_self_pow₀ hJ1 two_ne_zero, ?_⟩
    · rw [h.num.aux_sym_1745, aux_sym_6589]
      apply Nat.le_floor
      push_cast
      calc (Q : ℝ) ^ 60 * (⌊w ^ 2⌋₊ : ℝ) ≤ w ^ 3 * w ^ 2 := by
            gcongr
            · exact (aux_le_lem_8236 aux_sym_1386 (by norm_num) ht).trans (hwk (by norm_num))
            · exact Nat.floor_le (by positivity)
        _ = w ^ 5 := by ring
    · rw [h.num.aux_sym_8016]
      calc (Q : ℝ) ^ 60 * (⌊w ^ 2⌋₊ : ℕ) * J ^ 2 ≤ (w ^ 18 * w ^ 2) * J ^ 2 := by
            gcongr
            · exact (aux_le_lem_8236 aux_sym_1386 (by norm_num) ht).trans (hwk (by norm_num))
            · exact Nat.floor_le (by positivity)
        _ = J ^ 3 := by rw [h_step_34225]; ring
    · have hc : ((⌈t ^ b⌉₊ : ℕ) : ℝ) ≤ w ^ 2 := h.num.lam ▸ h_step_41368
      rw [h.num.lam]
      exact_mod_cast Nat.le_floor hc
  ·
    change 0 ≤ S.auxDef_1307 ∧ S.auxDef_1307 ≤ J ^ 6 ∧ (Q : ℝ) ^ 20 * J ^ 2 ≤ S.η * J ^ 6
    have hcR : S.aux_sym_9884 * (S.aux_sym_1745 : ℝ) ^ 2 ≤ J ^ 3 :=
      calc S.aux_sym_9884 * (S.aux_sym_1745 : ℝ) ^ 2 ≤ t ^ 2 * (w ^ 5) ^ 2 := by gcongr
        _ ≤ w ^ 10 * (w ^ 5) ^ 2 := by
          gcongr
          exact (pow_le_pow_left₀ aux_sym_9449 h_step_50472 2).trans (pow_le_pow_right₀ hw1 (by norm_num))
        _ = J := by rw [h_step_34225]; ring
        _ ≤ J ^ 3 := le_self_pow₀ hJ1 (by norm_num)
    have h_step_15434 : S.auxDef_1307 = 4 * (J ^ 3 + S.aux_sym_9884 * (S.aux_sym_1745 : ℝ) ^ 2) / (J ^
        2)⁻¹ := by
      unfold AuxNs2854.auxDef_1307; rw [h.num.aux_sym_8016, hη]
    rw [h_step_15434, hη, h_step_3986]
    have h_step_36896 : 0 ≤ S.aux_sym_9884 := S.aux_sym_9712.nonneg
    refine ⟨div_nonneg (by positivity) (by positivity), ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity), mul_comm (J ^ 6), h_step_3986]
      calc 4 * (J ^ 3 + S.aux_sym_9884 * (S.aux_sym_1745 : ℝ) ^ 2) ≤ 8 * J ^ 3 := by linarith
        _ ≤ J * J ^ 3 := by gcongr; linarith
        _ = J ^ 4 := by ring
    · calc (Q : ℝ) ^ 20 * J ^ 2 ≤ J ^ 2 * J ^ 2 := by
            gcongr
            exact ((pow_le_pow_right₀ aux_sym_1386 (by norm_num)).trans h_step_43330).trans
              (le_self_pow₀ hJ1 two_ne_zero)
        _ = J ^ 4 := by ring
  ·
    change (Q : ℝ) ^ 60 * J ^ 6 < S.aux_sym_5528.card
    have hcard : J ^ 9 / 2 ≤ S.aux_sym_5528.card := h.num.card_fld_5
    calc (Q : ℝ) ^ 60 * J ^ 6 ≤ J * J ^ 6 := by gcongr
      _ = J ^ 7 := by ring
      _ < J ^ 9 / 2 := by
        have : 2 * J ^ 7 < J ^ 2 * J ^ 7 := by gcongr; exact aux_lt_lem_206 h_step_51051
        linarith [show J ^ 2 * J ^ 7 = J ^ 9 by ring]
      _ ≤ S.aux_sym_5528.card := hcard
  ·
    change 0 < J ^ (-1 / 2 : ℝ) ∧ (Q : ℝ) ^ 60 * Real.exp (-t ^ 2) ≤ J ^ (-1 / 2 : ℝ) ∧
      (Q : ℝ) ^ 60 * Real.exp (n * S.fld_2324 - t ^ 2) ≤ J ^ (-1 / 2 : ℝ)
    have h_step_45574 : Real.exp (20 * -t) ≤ (w ^ 20)⁻¹ ^ 20 := by
      rw [← h_step_34225, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
      gcongr
    have hfin : (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ J ^ (-1 / 2 : ℝ) := by
      have h_step_47512 : (Q : ℝ) ^ 60 ≤ w ^ 390 :=
        (aux_le_lem_8236 aux_sym_1386 (by norm_num) ht).trans (hwk (by norm_num))
      calc (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ w ^ 390 * (w ^ 20)⁻¹ ^ 20 := by gcongr
        _ = J ^ (-1 / 2 : ℝ) := by rw [hpi]; field_simp
    refine ⟨Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < J) _, ?_, ?_⟩
    · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) hfin
      exact aux_le_lem_6395 (by linarith)
    · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) hfin
      rw [h.num.fld_2324]
      exact aux_le_lem_558 h.aux_sym_7269.fld_2889.2.1 aux_sym_9449
  ·
    change 0 ≤ t ^ 2 ∧ 0 ≤ S.fld_2324 ∧ t ^ 2 + S.fld_2324 ≤ J / (Q : ℝ) ^ 60 ∧
      J / (Q : ℝ) ^ 12 + 2 * t ^ 2 ≤ auxDef_3556 J t Q ∧
        auxDef_3556 J t Q ≤ 2 * (J / (Q : ℝ) ^ 12)
    have aux_sym_393 : t ^ 2 + 11 * t ≤ t ^ 3 := aux_le_lem_509 h_step_32445
    refine ⟨sq_nonneg t, by rw [h.num.fld_2324]; linarith, ?_, le_rfl, ?_⟩
    · rw [h.num.fld_2324, le_div_iff₀ (by positivity)]
      calc (t ^ 2 + 11 * t) * (Q : ℝ) ^ 60 ≤ t ^ 3 * t := by
            gcongr; exact aux_le_lem_8236 aux_sym_1386 (by norm_num) ht
        _ = t ^ 4 := by ring
        _ ≤ J := aux_sym_4785
    · have h2t : 2 * t ^ 2 ≤ J / (Q : ℝ) ^ 12 := by
        rw [le_div_iff₀ (by positivity)]
        have h12 : 2 * (Q : ℝ) ^ 12 ≤ t := aux_le_lem_9925 (by linarith) aux_sym_1386 (by norm_num) ht
        calc 2 * t ^ 2 * (Q : ℝ) ^ 12 = t ^ 2 * (2 * (Q : ℝ) ^ 12) := by ring
          _ ≤ t ^ 2 * t ^ 2 := by gcongr; exact h12.trans (le_self_pow₀ aux_sym_799 two_ne_zero)
          _ = t ^ 4 := by ring
          _ ≤ J := aux_sym_4785
      unfold auxDef_3556
      linarith
  ·
    change t ^ 2 ∈ S.sizes ∧ ∀ i : ℕ, i ≤ Q ^ 13 + 1 →
      auxDef_3556 J t Q + i * (J / (Q : ℝ) ^ 13) ∈ S.sizes
    rw [h.sizes]
    refine ⟨Finset.mem_insert_self _ _, fun i hi => Finset.mem_insert_of_mem ?_⟩
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩
  ·
    intro P h_step_42658
    obtain ⟨p1, p2⟩ := h.num.fld_348 P h_step_42658
    refine ⟨?_, p2⟩
    change (S.lam : ℝ) ^ 3 ≤ ((P : ℕ) : ℝ)
    have h_step_17263 : (S.lam : ℝ) ≤ J := by
      rw [h_step_34225]; exact h_step_41368.trans (pow_le_pow_right₀ hw1 (by norm_num))
    calc (S.lam : ℝ) ^ 3 ≤ J ^ 3 := by gcongr
      _ ≤ J ^ 10 := pow_le_pow_right₀ hJ1 (by norm_num)
      _ ≤ _ := p1
  ·
    change 2 ≤ Q ^ 122 ∧ Q ^ 122 * ⌊t ^ (b + 16)⌋₊ ≤ ⌊J ^ (1 / 10 : ℝ)⌋₊ ∧
      ((Q ^ 122 : ℕ) : ℝ) * J ^ (5 / 4 : ℝ) ≤ J ^ 2
    rw [hu]
    have h_step_10748 : (Q : ℝ) ^ 122 ≤ t := aux_le_lem_8236 aux_sym_1386 (by norm_num) ht
    refine ⟨(show 2 ≤ Q by have := h.fld_374; omega).trans (Nat.le_self_pow (by norm_num) Q), ?_, ?_⟩
    · apply Nat.le_floor
      push_cast
      calc (Q : ℝ) ^ 122 * (⌊t ^ (b + 16)⌋₊ : ℝ) ≤ t * t ^ (b + 16) := by
            gcongr
            exact Nat.floor_le (by positivity)
        _ = t ^ (b + 17) := by ring
        _ ≤ t ^ (b + 30) := pow_le_pow_right₀ aux_sym_799 (by omega)
        _ ≤ w ^ 2 := h_step_28389
    · push_cast
      rw [hD, h_step_34225]
      calc (Q : ℝ) ^ 122 * w ^ 25 ≤ w ^ 15 * w ^ 25 := by
            gcongr; exact h_step_10748.trans (hwk (by norm_num))
        _ = (w ^ 20) ^ 2 := by ring

end AuxNs940

end aux_sym_4781.AuxStruct286
