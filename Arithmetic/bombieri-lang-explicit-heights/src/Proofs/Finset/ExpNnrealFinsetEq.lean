import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6

open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249

theorem aux_eq_lem_776 {J : ℝ} (aux_sym_5952 : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast aux_sym_5952]
  congr 1
  ring

theorem aux_le_lem_856 {c q t w : ℝ} {a k : ℕ} (hc : c ≤ q) (hq : 1 ≤ q) (ha : a < 200)
    (ht : q ^ 200 ≤ t) (h_step_50472 : t ≤ w) (hw : 1 ≤ w) (hk : k ≠ 0) : c * q ^ a ≤ w ^ k :=
  calc c * q ^ a ≤ q * q ^ a := mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith) a)
    _ = q ^ (a + 1) := by ring
    _ ≤ q ^ 200 := pow_le_pow_right₀ hq (by omega)
    _ ≤ t := ht
    _ ≤ w := h_step_50472
    _ ≤ w ^ k := le_self_pow₀ hw hk

theorem aux_le_lem_5539 {q t w : ℝ} {a k : ℕ} (hq : 1 ≤ q) (ha : a ≤ 200)
    (ht : q ^ 200 ≤ t) (h_step_50472 : t ≤ w) (hw : 1 ≤ w) (hk : k ≠ 0) : q ^ a ≤ w ^ k :=
  calc q ^ a ≤ q ^ 200 := pow_le_pow_right₀ hq ha
    _ ≤ t := ht
    _ ≤ w := h_step_50472
    _ ≤ w ^ k := le_self_pow₀ hw hk

theorem aux_le_lem_2260 {n q : ℝ} (hn : n ≤ q) (hq : 1 ≤ q) : 2 * n ≤ (2 * q) ^ 2 := by nlinarith

theorem aux_le_lem_6395 {t : ℝ} (ht : 20 ≤ t) : -t ^ 2 ≤ 20 * -t := by nlinarith

theorem aux_le_lem_558 {n t : ℝ} (h : 11 * n + 20 ≤ t) (ht : 0 ≤ t) :
    n * (11 * t) - t ^ 2 ≤ 20 * -t := by nlinarith

theorem aux_le_lem_509 {t : ℝ} (ht : 4000 ≤ t) : t ^ 2 + 11 * t ≤ t ^ 3 := by nlinarith

theorem aux_lt_lem_206 {J : ℝ} (h : 20 ≤ J) : 2 < J ^ 2 := by nlinarith

theorem aux_lem_17436 : auxDef_13751 := by
  intro _ pb A d n S b C J t Q hP
  obtain ⟨h_step_32445, aux_sym_6910, h_step_46527, h_step_28389, aux_sym_4200⟩ := pb S b C J t Q hP
  have h_step_51051 : (20 : ℝ) ≤ J := hP.aux_sym_7269.aux_sym_1946
  have h_step_35628 : 0 ≤ J := by linarith
  have h_step_15765 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hu : J ^ (1 / 10 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 2 := by rw [aux_eq_lem_776 h_step_35628]; norm_num
  have aux_sym_6589 : J ^ (1 / 4 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 5 := by rw [aux_eq_lem_776 h_step_35628]; norm_num
  have hD : J ^ (5 / 4 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 25 := by rw [aux_eq_lem_776 h_step_35628]; norm_num
  have hpi : J ^ (-1 / 2 : ℝ) = ((J ^ (1 / 20 : ℝ)) ^ 10)⁻¹ := by
    rw [aux_eq_lem_776 h_step_35628, ← Real.rpow_neg h_step_35628]; norm_num
  have h_step_34225 : J = (J ^ (1 / 20 : ℝ)) ^ 20 := by rw [aux_eq_lem_776 h_step_35628]; norm_num
  have hw0 : 0 ≤ J ^ (1 / 20 : ℝ) := Real.rpow_nonneg h_step_35628 _
  have hρ : (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℝ) ≤ J ^ (1 / 10 : ℝ) := Nat.floor_le (Real.rpow_nonneg h_step_35628 _)
  have h_step_51115 : (S.aux_sym_4644 : ℝ) ≤ J ^ (1 / 4 : ℝ) := by rw [hP.num.aux_sym_4644]; exact Nat.floor_le (Real.rpow_nonneg h_step_35628 _)
  rw [hu] at hρ h_step_28389 h_step_46527
  rw [aux_sym_6589] at h_step_51115
  generalize J ^ (1 / 20 : ℝ) = w at hu aux_sym_6589 hD hpi h_step_34225 hw0 hρ h_step_51115 h_step_28389 h_step_46527
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast hP.fld_374
  have aux_sym_1386 : (1 : ℝ) ≤ Q := by linarith
  have aux_sym_2439 : (0 : ℝ) < Q := by linarith
  have ht : (Q : ℝ) ^ 200 ≤ t := hP.fld_360
  have aux_sym_799 : 1 ≤ t := by linarith
  have aux_sym_9449 : 0 ≤ t := by linarith
  have hb : 20 ≤ b := hP.aux_sym_7269.fld_723
  have h_step_47353 : t ^ 50 ≤ w ^ 2 := (pow_le_pow_right₀ aux_sym_799 (by omega)).trans h_step_28389
  have h_step_50472 : t ≤ w := by
    have h2 : t ^ 2 ≤ w ^ 2 := (pow_le_pow_right₀ aux_sym_799 (by norm_num)).trans h_step_47353
    exact (pow_le_pow_iff_left₀ aux_sym_9449 hw0 (by norm_num)).1 h2
  have hw1 : 1 ≤ w := aux_sym_799.trans h_step_50472
  have h_step_22472 : 0 < w := by linarith
  have h_step_41741 : (0 : ℝ) ≤ S.lam := S.lam.2
  have h_step_41368 : (S.lam : ℝ) ≤ w ^ 2 :=
    (le_mul_of_one_le_right h_step_41741 (one_le_pow₀ aux_sym_799)).trans h_step_46527
  have h_step_43330 : (Q : ℝ) ^ 200 ≤ J := by
    rw [h_step_34225]; exact aux_le_lem_5539 aux_sym_1386 le_rfl ht h_step_50472 hw1 (by norm_num)
  have hc₀ : S.c₀ ≤ t ^ 2 := hP.num.c₀
  have h_step_36896 : 0 ≤ S.c₀ := S.hA.nonneg
  have hcR : S.c₀ * (S.aux_sym_4644 : ℝ) ^ 2 ≤ J := by
    have h1 : t ^ 2 ≤ w ^ 10 := (pow_le_pow_left₀ aux_sym_9449 h_step_50472 2).trans (pow_le_pow_right₀ hw1 (by norm_num))
    calc S.c₀ * (S.aux_sym_4644 : ℝ) ^ 2 ≤ t ^ 2 * (w ^ 5) ^ 2 := by gcongr
      _ ≤ w ^ 10 * (w ^ 5) ^ 2 := by gcongr
      _ = J := by rw [h_step_34225]; ring
  have hη : S.η = (J ^ 2)⁻¹ := by rw [hP.num.η, inv_pow]
  have h_step_3986 : (J ^ 2)⁻¹ * J ^ 6 = J ^ 4 := by
    rw [inv_mul_eq_div, div_eq_iff (by positivity)]; ring
  have h_step_45574 : Real.exp (20 * -t) ≤ (J⁻¹) ^ 20 := by
    rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le aux_sym_4200 20
  refine
    { fld_374 := hP.fld_374
      aux_sym_974 := hP.aux_sym_974
      aux_sym_9024 := hP.aux_sym_9024
      aux_sym_1946 := ?_
      aux_sym_6560 := ?_
      aux_sym_10288 := ?_
      aux_sym_4936 := ?_
      tr := ?_
      aux_sym_9945 := ?_
      low := ?_
      aux_sym_5341 := ?_
      aux_sym_7415 := ?_
      aux_sym_10912 := ?_
      aux_sym_9445 := ?_
      sizes := ?_
      aux_sym_3054 := ?_
      nodes := ?_ }
  ·
    show (Q : ℝ) ^ 60 ≤ J
    exact (pow_le_pow_right₀ aux_sym_1386 (by norm_num)).trans h_step_43330
  ·
    show (Q : ℝ) ^ 60 ≤ (S.lam : ℝ)
    calc (Q : ℝ) ^ 60 ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ aux_sym_1386 (by norm_num)
      _ ≤ t := ht
      _ ≤ t ^ 20 := le_self_pow₀ aux_sym_799 (by norm_num)
      _ ≤ S.lam := aux_sym_6910
  · obtain ⟨aux_sym_5336, aux_sym_5555, -, aux_sym_9236⟩ := hP.num.aux_sym_10288
    exact ⟨aux_sym_5336, aux_sym_5555, aux_sym_9236⟩
  ·
    show 0 ≤ S.aux_sym_4936 ∧ S.aux_sym_4936 * (Q : ℝ) ^ 2 ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60
    obtain ⟨e0, e1⟩ := hP.num.aux_sym_4936
    refine ⟨e0, ?_⟩
    have hn : (n : ℝ) ≤ Q := by exact_mod_cast hP.aux_sym_9024
    have hs : √(2 * (n : ℝ)) ≤ 2 * Q := Real.sqrt_le_iff.2 ⟨by positivity, aux_le_lem_2260 hn aux_sym_1386⟩
    have h_step_50463 : 2 * (Q : ℝ) ^ 63 ≤ t ^ 2 :=
      aux_le_lem_856 (by linarith) aux_sym_1386 (by norm_num) ht le_rfl aux_sym_799 (by norm_num)
    calc S.aux_sym_4936 * (Q : ℝ) ^ 2 ≤ (√(2 * (n : ℝ)) * S.lam / t ^ 2) * (Q : ℝ) ^ 2 := by gcongr
      _ ≤ (2 * Q * S.lam / t ^ 2) * (Q : ℝ) ^ 2 := by gcongr
      _ ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        calc 2 * (Q : ℝ) * S.lam * (Q : ℝ) ^ 2 * (Q : ℝ) ^ 60 = S.lam * (2 * (Q : ℝ)     ^ 63) := by ring
          _ ≤ S.lam * t ^ 2 := mul_le_mul_of_nonneg_left h_step_50463 h_step_41741
  ·
    show S.aux_sym_79 ≤ 1 / (Q : ℝ) ^ 60 ∧ S.η ≤ 1 / (Q : ℝ) ^ 60
    have h_step_26907 : (Q : ℝ) ^ 60 ≤ J ^ 2 :=
      ((pow_le_pow_right₀ aux_sym_1386 (by norm_num)).trans h_step_43330).trans (le_self_pow₀ hJ1 (by norm_num))
    refine ⟨?_, ?_⟩
    · unfold AuxNs1460.aux_sym_79
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h120 : 8 * (Q : ℝ) ^ 120 ≤ w ^ 35 :=
        aux_le_lem_856 (by linarith) aux_sym_1386 (by norm_num) ht h_step_50472 hw1 (by norm_num)
      calc 8 * (S.aux_sym_4644 : ℝ) * S.η ≤ 8 * w ^ 5 * (J ^ 2)⁻¹ := by rw [hη]; gcongr
        _ = 8 * w ^ 5 / (w ^ 20) ^ 2 := by rw [h_step_34225, div_eq_mul_inv]
        _ ≤ (1 / (Q : ℝ) ^ 60) ^ 2 := by
          rw [div_pow, one_pow, div_le_div_iff₀ (by positivity)     (by positivity)]
          calc 8 * w ^ 5 * ((Q : ℝ) ^ 60) ^ 2 = w ^ 5 * (8 * (Q     : ℝ) ^ 120) := by ring
            _ ≤ w ^ 5 * w ^ 35 := by gcongr
            _ = 1 * (w ^ 20) ^ 2 := by ring
    · rw [hη, one_div]
      exact inv_anti₀ (by positivity) h_step_26907
  ·
    show 2 * S.c₀ * (S.aux_sym_4644 : ℝ) ^ 2 ≤ J / (Q : ℝ) ^ 60
    rw [le_div_iff₀ (by positivity)]
    have h_step_19826 : 2 * (Q : ℝ) ^ 60 ≤ t ^ 1 :=
      aux_le_lem_856 (by linarith) aux_sym_1386 (by norm_num) ht le_rfl aux_sym_799 (by norm_num)
    calc 2 * S.c₀ * (S.aux_sym_4644 : ℝ) ^ 2 * (Q : ℝ) ^ 60 = S.c₀ * (S.aux_sym_4644 : ℝ) ^ 2 * (2 * (Q : ℝ) ^ 60) := by ring
      _ ≤ t ^ 2 * (w ^ 5) ^ 2 * t ^ 1 := by gcongr
      _ = w ^ 10 * t ^ 3 := by ring
      _ ≤ w ^ 10 * w ^ 10 := by
        gcongr
        exact (pow_le_pow_left₀ aux_sym_9449 h_step_50472 3).trans (pow_le_pow_right₀ hw1 (by norm_num))
      _ = J := by rw [h_step_34225]; ring
  ·
    show Q ^ 60 * ⌊J ^ (1 / 10 : ℝ)⌋₊ ≤ S.aux_sym_4644 ∧ (Q : ℝ) ^ 60 * (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) * J ^ 2 ≤ S.aux_sym_9049 ∧
      J ≤ J ^ 2 ∧ (S.lam : ℝ) ≤ (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ)
    rw [hu]
    have h3 : (Q : ℝ) ^ 60 ≤ w ^ 3 := aux_le_lem_5539 aux_sym_1386 (by norm_num) ht h_step_50472 hw1 (by norm_num)
    have h_step_36220 : (Q : ℝ) ^ 60 ≤ w ^ 18 := aux_le_lem_5539 aux_sym_1386 (by norm_num) ht h_step_50472 hw1 (by norm_num)
    refine ⟨?_, ?_, le_self_pow₀ hJ1 (by norm_num), ?_⟩
    · rw [hP.num.aux_sym_4644]
      apply Nat.le_floor
      push_cast
      rw [aux_sym_6589]
      calc (Q : ℝ) ^ 60 * (⌊w ^ 2⌋₊ : ℝ) ≤ w ^ 3 * w ^ 2 := by gcongr
        _ = w ^ 5 := by ring
    · rw [hP.num.aux_sym_9049]
      calc (Q : ℝ) ^ 60 * (⌊w ^ 2⌋₊ : ℕ) * J ^ 2 ≤ (w ^ 18 * w ^ 2) * J ^ 2 := by gcongr
        _ = J * J ^ 2 := by rw [h_step_34225]; ring
        _ = J ^ 3 := by ring
    · rw [hP.num.lam]
      have hc : ((⌈t ^ b⌉₊ : ℕ) : ℝ) ≤ w ^ 2 := hP.num.lam ▸ h_step_41368
      exact_mod_cast Nat.le_floor hc
  ·
    show 0 ≤ S.aux_sym_5341 ∧ S.aux_sym_5341 ≤ J ^ 6 ∧ (Q : ℝ) ^ 20 * J ^ 2 ≤ S.η * J ^ 6
    have h_step_15434 : S.aux_sym_5341 = 4 * (J ^ 3 + S.c₀ * (S.aux_sym_4644 : ℝ) ^ 2) / (J ^ 2)⁻¹ := by
      unfold AuxNs1460.aux_sym_5341; rw [hP.num.aux_sym_9049, hη]
    refine ⟨?_, ?_, ?_⟩
    · rw [h_step_15434]
      exact div_nonneg (mul_nonneg (by norm_num) (add_nonneg (by positivity)
        (mul_nonneg h_step_36896 (sq_nonneg _)))) (by positivity)
    · rw [h_step_15434, div_le_iff₀ (by positivity), mul_comm (J ^ 6), h_step_3986]
      have aux_sym_9446 : J ≤ J ^ 3 := le_self_pow₀ hJ1 (by norm_num)
      calc 4 * (J ^ 3 + S.c₀ * (S.aux_sym_4644 : ℝ) ^ 2) ≤ 4 * (J ^ 3 + J ^ 3) := by gcongr; exact hcR.trans aux_sym_9446
        _ = 8 * J ^ 3 := by ring
        _ ≤ J * J ^ 3 := by gcongr; linarith
        _ = J ^ 4 := by ring
    · rw [hη, h_step_3986]
      have h_step_41701 : (Q : ℝ) ^ 20 ≤ J ^ 2 :=
        ((pow_le_pow_right₀ aux_sym_1386 (by norm_num)).trans h_step_43330).trans (le_self_pow₀ hJ1 (by norm_num))
      calc (Q : ℝ) ^ 20 * J ^ 2 ≤ J ^ 2 * J ^ 2 := by gcongr
        _ = J ^ 4 := by ring
  ·
    show (Q : ℝ) ^ 60 * J ^ 6 < S.W.card
    have hcard : J ^ 9 / 2 ≤ S.W.card := hP.num.card
    have h_step_14821 : (Q : ℝ) ^ 60 ≤ J := (pow_le_pow_right₀ aux_sym_1386 (by norm_num)).trans h_step_43330
    have h2 : 2 * J ^ 7 < J ^ 9 := by
      have hJ2 : (2 : ℝ) < J ^ 2 := aux_lt_lem_206 h_step_51051
      calc 2 * J ^ 7 < J ^ 2 * J ^ 7 := mul_lt_mul_of_pos_right hJ2 (by positivity)
        _ = J ^ 9 := by ring
    calc (Q : ℝ) ^ 60 * J ^ 6 ≤ J * J ^ 6 := by gcongr
      _ = J ^ 7 := by ring
      _ < J ^ 9 / 2 := by linarith
      _ ≤ S.W.card := hcard
  ·
    show 0 < J ^ (-1 / 2 : ℝ) ∧ (Q : ℝ) ^ 60 * Real.exp (-t ^ 2) ≤ J ^ (-1 / 2 : ℝ) ∧
      (Q : ℝ) ^ 60 * Real.exp (n * S.aux_sym_8911 - t ^ 2) ≤ J ^ (-1 / 2 : ℝ)
    have hfin : (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ J ^ (-1 / 2 : ℝ) := by
      have h_step_47512 : (Q : ℝ) ^ 60 ≤ w ^ 390 := aux_le_lem_5539 aux_sym_1386 (by norm_num) ht h_step_50472 hw1 (by norm_num)
      have h_step_15790 : w ≠ 0 := h_step_22472.ne'
      calc (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ w ^ 390 * ((w ^ 20)⁻¹) ^ 20 := by
            gcongr
            rw [← h_step_34225]; exact h_step_45574
        _ = J ^ (-1 / 2 : ℝ) := by rw [hpi]; field_simp <;> ring
    refine ⟨Real.rpow_pos_of_pos h_step_15765 _, ?_, ?_⟩
    · refine le_trans ?_ hfin
      gcongr
      exact aux_le_lem_6395 (by linarith)
    · refine le_trans ?_ hfin
      gcongr
      rw [hP.num.aux_sym_8911]
      exact aux_le_lem_558 hP.aux_sym_7269.fld_360.2.1 aux_sym_9449
  ·
    show 0 ≤ t ^ 2 ∧ 0 ≤ S.aux_sym_8911 ∧ t ^ 2 + S.aux_sym_8911 ≤ J / (Q : ℝ) ^ 60 ∧
      J / (Q : ℝ) ^ 12 + 2 * t ^ 2 ≤ auxDef_3739 J t Q ∧ auxDef_3739 J t Q ≤ 2 * (J / (Q : ℝ) ^ 12)
    have h4 : t ^ 4 ≤ J := by
      rw [h_step_34225]
      exact (pow_le_pow_left₀ aux_sym_9449 h_step_50472 4).trans (pow_le_pow_right₀ hw1 (by norm_num))
    have aux_sym_393 : t ^ 2 + 11 * t ≤ t ^ 3 := aux_le_lem_509 h_step_32445
    refine ⟨sq_nonneg t, by rw [hP.num.aux_sym_8911]; linarith, ?_, le_rfl, ?_⟩
    · rw [hP.num.aux_sym_8911, le_div_iff₀ (by positivity)]
      have h_step_14821 : (Q : ℝ) ^ 60 ≤ t := (pow_le_pow_right₀ aux_sym_1386 (by norm_num)).trans ht
      calc (t ^ 2 + 11 * t) * (Q : ℝ) ^ 60 ≤ t ^ 3 * t := by gcongr
        _ = t ^ 4 := by ring
        _ ≤ J := h4
    · unfold auxDef_3739
      have h12 : 2 * (Q : ℝ) ^ 12 ≤ t ^ 1 :=
        aux_le_lem_856 (by linarith) aux_sym_1386 (by norm_num) ht le_rfl aux_sym_799 (by norm_num)
      have h2t : 2 * t ^ 2 ≤ J / (Q : ℝ) ^ 12 := by
        rw [le_div_iff₀ (by positivity)]
        calc 2 * t ^ 2 * (Q : ℝ) ^ 12 = t ^ 2 * (2 * (Q : ℝ) ^ 12) := by ring
          _ ≤ t ^ 2 * t ^ 1 := by gcongr
          _ = t ^ 3 := by ring
          _ ≤ t ^ 4 := pow_le_pow_right₀ aux_sym_799 (by norm_num)
          _ ≤ J := h4
      linarith
  ·
    show t ^ 2 ∈ S.sizes ∧ ∀ i : ℕ, i ≤ Q ^ 13 + 1 → auxDef_3739 J t Q + i * (J / (Q : ℝ) ^ 13) ∈ S.sizes
    rw [hP.sizes]
    refine ⟨Finset.mem_insert_self _ _, fun i hi => Finset.mem_insert_of_mem ?_⟩
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩
  ·
    intro P h_step_42658
    obtain ⟨p1, p2⟩ := hP.num.aux_sym_3054 P h_step_42658
    refine ⟨?_, p2⟩
    show (S.lam : ℝ) ^ 3 ≤ ((P : ℕ) : ℝ)
    have h_step_17263 : (S.lam : ℝ) ≤ J := by
      rw [h_step_34225]; exact h_step_41368.trans (pow_le_pow_right₀ hw1 (by norm_num))
    calc (S.lam : ℝ) ^ 3 ≤ J ^ 3 := pow_le_pow_left₀ h_step_41741 h_step_17263 3
      _ ≤ J ^ 10 := pow_le_pow_right₀ hJ1 (by norm_num)
      _ ≤ _ := p1
  ·
    show 2 ≤ Q ^ 122 ∧ Q ^ 122 * ⌊t ^ (b + 16)⌋₊ ≤ ⌊J ^ (1 / 10 : ℝ)⌋₊ ∧
      ((Q ^ 122 : ℕ) : ℝ) * J ^ (5 / 4 : ℝ) ≤ J ^ 2
    rw [hu]
    refine ⟨?_, ?_, ?_⟩
    · have hQ : 100 ≤ Q := hP.fld_374
      calc 2 ≤ Q := by omega
        _ ≤ Q ^ 122 := Nat.le_self_pow (by norm_num) Q
    · apply Nat.le_floor
      push_cast
      have h_step_10748 : (Q : ℝ) ^ 122 ≤ t := (pow_le_pow_right₀ aux_sym_1386 (by norm_num)).trans ht
      calc (Q : ℝ) ^ 122 * (⌊t ^ (b + 16)⌋₊ : ℝ) ≤ t * t ^ (b + 16) := by
            gcongr
            exact Nat.floor_le (by positivity)
        _ = t ^ (b + 17) := by ring
        _ ≤ t ^ (b + 30) := pow_le_pow_right₀ aux_sym_799 (by omega)
        _ ≤ w ^ 2 := h_step_28389
    · push_cast
      rw [hD, h_step_34225]
      have h_step_8262 : (Q : ℝ) ^ 122 ≤ w ^ 15 := aux_le_lem_5539 aux_sym_1386 (by norm_num) ht h_step_50472 hw1 (by norm_num)
      calc (Q : ℝ) ^ 122 * w ^ 25 ≤ w ^ 15 * w ^ 25 := by gcongr
        _ = (w ^ 20) ^ 2 := by ring

end aux_sym_5167.E.AuxStruct286
