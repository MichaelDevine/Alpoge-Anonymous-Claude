import Proofs.General.AuxLemmas1399

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 NumberField aux_sym_349

namespace AuxNs3043

private theorem aux_eq_lem_776 {J : ℝ} (aux_sym_5952 : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast aux_sym_5952]
  congr 1
  ring

private theorem aux_le_lem_3756 {J : ℝ} (aux_sym_5952 : 0 ≤ J) :
    ∃ v : ℝ, 0 ≤ v ∧ J = v ^ 20 ∧ J ^ (1 / 10 : ℝ) = v ^ 2 ∧ J ^ (1 / 5 : ℝ) = v ^ 4 ∧
      J ^ (3 / 5 : ℝ) = v ^ 12 ∧ J ^ (5 / 4 : ℝ) = v ^ 25 := by
  refine ⟨J ^ (1 / 20 : ℝ), Real.rpow_nonneg aux_sym_5952 _, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [aux_eq_lem_776 aux_sym_5952] <;> norm_num

end AuxNs3043

set_option maxHeartbeats 400000 in
theorem aux_lem_12855 : auxDef_323 := by
  intro hf pb A n S₀ S b C Q V U p j₀ J t G Ω hP
  obtain ⟨aux_sym_3877, hlt, -, ⟨h_step_12560, -, h_step_17616⟩, aux_sym_6613, h_step_55353, h_step_15434, aux_sym_6778, hcard, h_step_51115, -, hnt⟩ := pb hP
  obtain ⟨h_step_53575, aux_sym_1930, h_step_16473, h_step_7537, hUt⟩ := hP.par.fld_374
  obtain ⟨hc₀, h_step_15087, h_step_26212, aux_sym_6910, hκ, -, h_step_48837, hη⟩ := hP.above.eq
  obtain ⟨-, -, -, h_step_19785⟩ := hP.par.size
  have h_step_51051 : (20 : ℝ) ≤ J := hP.aux_sym_7269.aux_sym_1946
  have h_step_35628 : 0 ≤ J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  obtain ⟨v, aux_sym_10642, h_step_19878, h_step_42554, h5, h_step_18467, h_step_37546⟩ := AuxNs3043.aux_le_lem_3756 h_step_35628
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast h_step_53575
  have aux_sym_1386 : (1 : ℝ) ≤ Q := by linarith
  have aux_sym_2439 : (0 : ℝ) < Q := by linarith
  have h_step_22354 : (Q : ℝ) ^ 100 ≤ U := by
    have h_step_7095 : Q ^ 100 ≤ U := (Nat.le_mul_of_pos_right _ (by omega)).trans h_step_12560
    exact_mod_cast h_step_7095
  have hu : (100 : ℝ) ≤ U := hq.trans ((le_self_pow₀ aux_sym_1386 (by norm_num)).trans h_step_22354)
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have hut : ∀ k ≤ 60, (U : ℝ) ^ k ≤ t := fun k hk => (pow_le_pow_right₀ hu1 hk).trans hUt
  have aux_sym_799 : 1 ≤ t := (one_le_pow₀ hu1).trans hUt
  have aux_sym_9449 : 0 ≤ t := by linarith
  have hqt : ∀ k ≤ 300, (Q : ℝ) ^ k ≤ t := fun k hk =>
    calc (Q : ℝ) ^ k ≤ (Q : ℝ) ^ 300 := pow_le_pow_right₀ aux_sym_1386 hk
      _ = ((Q : ℝ) ^ 100) ^ 3 := by ring
      _ ≤ (U : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h_step_22354 3
      _ ≤ t := hut 3 (by norm_num)
  rw [h_step_42554] at hlt
  have h_step_41741 : (0 : ℝ) ≤ S.lam := S.lam.2
  have h_step_32984 : (1 : ℝ) ≤ S.lam := (one_le_pow₀ aux_sym_799).trans aux_sym_3877
  have h_step_19990 : ∀ k ≤ 49, t ^ k ≤ v ^ 2 := fun k hk =>
    calc t ^ k ≤ t ^ 49 := pow_le_pow_right₀ aux_sym_799 hk
      _ = t ^ 20 * t ^ 29 := by ring
      _ ≤ S.lam * t ^ 29 := by gcongr
      _ ≤ v ^ 2 := hlt
  have h_step_77 : (S.lam : ℝ) ≤ v ^ 2 := (le_mul_of_one_le_right h_step_41741 (one_le_pow₀ aux_sym_799)).trans hlt
  have htv : t ≤ v := by
    have h2 : t ^ 2 ≤ v ^ 2 := h_step_19990 2 (by norm_num)
    exact (pow_le_pow_iff_left₀ aux_sym_9449 aux_sym_10642 (by norm_num)).1 h2
  have hv1 : 1 ≤ v := aux_sym_799.trans htv
  have h_step_51869 : ∀ {a c : ℕ}, a ≤ c → v ^ a ≤ v ^ c := fun h => pow_le_pow_right₀ hv1 h
  have hqv : ∀ k ≤ 300, ∀ m ≠ 0, (Q : ℝ) ^ k ≤ v ^ m := fun k hk m hm =>
    ((hqt k hk).trans htv).trans (le_self_pow₀ hv1 hm)
  have h_step_34423 : t ≤ v ^ 2 := by simpa using h_step_19990 1 (by norm_num)
  have h_step_34465 : v ^ 2 ≤ J := h_step_19878 ▸ h_step_51869 (by norm_num)
  have htJ : t ≤ J := h_step_34423.trans h_step_34465
  have h_step_7242 : (S.lam : ℝ) ≤ J := h_step_77.trans h_step_34465
  have h_step_43330 : ∀ k ≤ 300, (Q : ℝ) ^ k ≤ J := fun k hk => (hqt k hk).trans htJ
  have hρ : (⌊v ^ 2⌋₊ : ℝ) ≤ v ^ 2 := Nat.floor_le (by positivity)
  have h_step_22640 : (0 : ℝ) ≤ ⌊v ^ 2⌋₊ := Nat.cast_nonneg _
  have h_step_26210 : 1 ≤ (U : ℝ) ^ 9 * S.lam := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu1) h_step_32984
  have h_step_33061 : ((expDef_7 S V U J t).ρ : ℝ) ≤ 2 * (U : ℝ) ^ 9 * S.lam := by
    have := Nat.ceil_lt_add_one (R := ℝ) (a := (U : ℝ) ^ 9 * S.lam) (by linarith)
    change ((⌈(U : ℝ) ^ 9 * S.lam⌉₊ : ℕ) : ℝ) ≤ _
    linarith
  have h_step_20881 : 1 ≤ (expDef_7 S V U J t).ρ := Nat.ceil_pos.2 (lt_of_lt_of_le one_pos h_step_26210)
  have h_step_34656 : (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((expDef_7 S V U J t).ρ : ℝ)) ≤ v ^ 2 :=
    calc (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((expDef_7 S V U J t).ρ : ℝ))
          ≤ (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * (2 * (U : ℝ) ^ 9 * S.lam)) := by gcongr
      _ = S.lam * ((Q : ℝ) ^ 167 * (2 * (U : ℝ) ^ 9)) := by ring
      _ ≤ S.lam * (t * t) := by
          gcongr
          · exact hqt 167 (by norm_num)
          · calc 2 * (U : ℝ) ^ 9 ≤ U * (U : ℝ) ^ 9 := by gcongr; linarith
              _ = (U : ℝ) ^ 10 := by ring
              _ ≤ t := hut 10 (by norm_num)
      _ ≤ S.lam * t ^ 29 := by
          rw [← sq]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_799 (by norm_num)) h_step_41741
      _ ≤ v ^ 2 := hlt
  have h_step_54887 : (Ω.r : ℝ) ≤ U := by exact_mod_cast h_step_17616
  obtain ⟨-, -, -, -, -, -, -, h_step_5161, -⟩ := hf (0 : 𝓞 A.F) 0
  have h_step_28079 : 0 ≤ numberFieldDef_55 A.F n := by unfold numberFieldDef_55; positivity
  have h_step_38562 : 0 ≤ logDef_110 A.F := hP.par.size.2.1
  have h_step_34410 : (Q : ℝ) * aux_sym_9469 A.F ≤ J :=
    calc (Q : ℝ) * aux_sym_9469 A.F ≤ (Q : ℝ) ^ 100 * aux_sym_9469 A.F := by
          gcongr; exact le_self_pow₀ aux_sym_1386 (by norm_num)
      _ ≤ (Q : ℝ) ^ 100 * (logDef_110 A.F + aux_sym_9469 A.F + numberFieldDef_55 A.F n) := by
          gcongr; linarith
      _ ≤ J := h_step_19785
  have h_step_23186 : aux_sym_9469 A.F ≤ J / Q := by
    rw [le_div_iff₀ aux_sym_2439, mul_comm]; exact h_step_34410
  refine
    { fld_374 := h_step_53575
      aux_sym_974 := aux_sym_1930
      aux_sym_9024 := h_step_16473
      aux_sym_1946 := h_step_43330 60 (by norm_num)
      aux_sym_6560 := ?_
      aux_sym_10288 := ?_
      tr := ?_
      aux_sym_9945 := ?_
      low := ?_
      aux_sym_5341 := ?_
      aux_sym_7415 := ?_
      aux_sym_10912 := ?_
      aux_sym_9445 := ?_
      aux_sym_3054 := ?_
      nodes := ?_
      aux_sym_5339 := ?_
      field := ?_
      depth := hP.par.depth.2.2 }
  ·
    change (Q : ℝ) ^ 60 ≤ (S.lam : ℝ)
    exact (hqt 60 (by norm_num)).trans ((le_self_pow₀ aux_sym_799 (by norm_num)).trans aux_sym_3877)
  ·
    change (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ 2 / 5 * (S.lam : ℝ) ^ 2
    rw [hκ, aux_sym_6910]
    obtain ⟨aux_sym_5336, aux_sym_5555, -, aux_sym_9236⟩ := hP.num.aux_sym_10288
    exact ⟨aux_sym_5336.trans aux_sym_5555, aux_sym_9236⟩
  ·
    change S.aux_sym_79 ≤ 1 / (Q : ℝ) ^ 60 ∧ S.η ≤ 1 / (Q : ℝ) ^ 60
    refine ⟨aux_sym_6778.trans (one_div_le_one_div_of_le (by positivity) (hqt 60 (by norm_num))), ?_⟩
    rw [hη, hP.num.η, inv_pow, one_div]
    exact inv_anti₀ (by positivity) ((h_step_43330 60 (by norm_num)).trans (le_self_pow₀ hJ1 (by norm_num)))
  ·
    change S.aux_sym_9945 ≤ J / (Q : ℝ) ^ 60
    rw [h_step_18467] at aux_sym_6613
    rw [le_div_iff₀ (by positivity)]
    have h_step_21241 : (Q : ℝ) ^ 60 ≤ v ^ 8 := hqv 60 (by norm_num) 8 (by norm_num)
    calc S.aux_sym_9945 * (Q : ℝ) ^ 60 ≤ v ^ 12 * v ^ 8 := mul_le_mul aux_sym_6613 h_step_21241 (by positivity) (by positivity)
      _ = J := by rw [h_step_19878]; ring
  ·
    change Q ^ 200 * ⌊J ^ (1 / 10 : ℝ)⌋₊ ≤ S.aux_sym_4644 ∧
      (Q : ℝ) ^ 200 * ((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) * J ^ 2 ≤ S.aux_sym_9049 ∧ J ≤ J ^ 2 ∧
        (S.lam : ℝ) ≤ ((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ)
    rw [h_step_42554]
    have h_step_36251 : (Q : ℝ) ^ 200 ≤ v ^ 2 := (hqt 200 (by norm_num)).trans h_step_34423
    have h4 : (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) ≤ v ^ 4 :=
      calc (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) ≤ v ^ 2 * v ^ 2 := mul_le_mul h_step_36251 hρ h_step_22640 (by positivity)
        _ = v ^ 4 := by ring
    refine ⟨?_, ?_, le_self_pow₀ hJ1 (by norm_num), ?_⟩
    · have : (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) ≤ S.aux_sym_4644 := h4.trans (h5 ▸ h_step_51115)
      exact_mod_cast this
    · rw [h_step_48837, hP.num.aux_sym_9049]
      calc (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) * J ^ 2 ≤ v ^ 4 * J ^ 2 := by gcongr
        _ ≤ J * J ^ 2 := by gcongr; exact h_step_19878 ▸ h_step_51869 (by norm_num)
        _ = J ^ 3 := by ring
    · have hN : (S.lam : ℝ) = ((⌈t ^ b⌉₊ : ℕ) : ℝ) := by rw [aux_sym_6910]; exact hP.num.lam
      rw [hN]
      exact_mod_cast Nat.le_floor (hN ▸ h_step_77)
  ·
    change 0 ≤ S.aux_sym_5341 ∧ (Q : ℝ) ^ 20 * S.aux_sym_5341 ≤ J ^ 6 ∧
      (Q : ℝ) ^ 20 * (((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) * J ^ 2) ≤ S.η * J ^ 6
    rw [h_step_42554, hη, hP.num.η]
    have h21 : 24 * (Q : ℝ) ^ 20 ≤ J :=
      calc 24 * (Q : ℝ) ^ 20 ≤ Q * (Q : ℝ) ^ 20 := by gcongr; linarith
        _ = (Q : ℝ) ^ 21 := by ring
        _ ≤ J := h_step_43330 21 (by norm_num)
    have h_step_41701 : (Q : ℝ) ^ 20 ≤ v ^ 2 :=
      (hqt 20 (by norm_num)).trans h_step_34423
    refine ⟨h_step_55353, ?_, ?_⟩
    · calc (Q : ℝ) ^ 20 * S.aux_sym_5341 ≤ (Q : ℝ) ^ 20 * (24 * J ^ 5) := by gcongr
        _ = (24 * (Q : ℝ) ^ 20) * J ^ 5 := by ring
        _ ≤ J * J ^ 5 := by gcongr
        _ = J ^ 6 := by ring
    · have aux_sym_10873 : J⁻¹ ^ 2 * J ^ 6 = J ^ 4 := by
        have : J ≠ 0 := by linarith
        field_simp
      rw [aux_sym_10873]
      calc (Q : ℝ) ^ 20 * ((⌊v ^ 2⌋₊ : ℝ) * J ^ 2) ≤ v ^ 2 * (v ^ 2 * J ^ 2) := by gcongr
        _ = v ^ 4 * J ^ 2 := by ring
        _ ≤ J ^ 2 * J ^ 2 := by
            gcongr; rw [h_step_19878, ← pow_mul]; exact h_step_51869 (by norm_num)
        _ = J ^ 4 := by ring
  ·
    change (Q : ℝ) ^ 60 * J ^ 6 < S.card
    calc (Q : ℝ) ^ 60 * J ^ 6 ≤ J * J ^ 6 := by gcongr; exact h_step_43330 60 (by norm_num)
      _ = J ^ 7 := by ring
      _ < J ^ 8 := pow_lt_pow_right₀ (by linarith) (by norm_num)
      _ ≤ S.card := hcard
  ·
    change 0 < Real.exp (-10 * t) ∧
      (Q : ℝ) ^ 80 * 2 ^ Ω.r * Real.exp (n * S.aux_sym_8911 - t ^ 2) ≤ Real.exp (-10 * t)
    rw [h_step_26212, hP.num.aux_sym_8911]
    refine ⟨Real.exp_pos _, ?_⟩
    have aux_sym_1417 : (Ω.r : ℝ) ≤ t := by linarith [hut 1 (by norm_num), pow_one (U : ℝ)]
    have h_step_27763 : (2 : ℝ) ^ Ω.r ≤ Real.exp t :=
      calc (2 : ℝ) ^ Ω.r ≤ Real.exp 1 ^ Ω.r :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
        _ = Real.exp (Ω.r * 1) := (Real.exp_nat_mul 1 Ω.r).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 (by linarith)
    have h_step_928 : (Q : ℝ) ^ 80 ≤ Real.exp t :=
      (hqt 80 (by norm_num)).trans (by linarith [Real.add_one_le_exp t])
    have aux_sym_8385 : (n : ℝ) * (11 * t) - t ^ 2 ≤ -20 * t :=
      calc (n : ℝ) * (11 * t) - t ^ 2 = t * (11 * n - t) := by ring
        _ ≤ t * (-20) := mul_le_mul_of_nonneg_left (by linarith) aux_sym_9449
        _ = -20 * t := by ring
    calc (Q : ℝ) ^ 80 * 2 ^ Ω.r * Real.exp (n * (11 * t) - t ^ 2)
          ≤ Real.exp t * Real.exp t * Real.exp (-20 * t) := by
          gcongr
      _ = Real.exp (-18 * t) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-10 * t) := Real.exp_le_exp.2 (by linarith)
  ·
    change 1 ≤ t ^ 2 ∧ 0 ≤ S.aux_sym_8911 ∧ t ^ 2 + S.aux_sym_8911 ≤ J / (Q : ℝ) ^ 60 ∧
      J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + 2 * 0 * (Ω.r : ℝ) ≤ J / (Q : ℝ) ^ 12 + 3 * t ^ 2 ∧
        J / (Q : ℝ) ^ 12 + 3 * t ^ 2 ≤ 2 * (J / (Q : ℝ) ^ 12) ∧ (0 : ℝ) ≤ 0
    rw [h_step_26212, hP.num.aux_sym_8911]
    refine ⟨one_le_pow₀ aux_sym_799, by linarith, ?_, by simp, ?_, le_rfl⟩
    · rw [le_div_iff₀ (by positivity)]
      calc (t ^ 2 + 11 * t) * (Q : ℝ) ^ 60 ≤ (12 * t ^ 2) * (Q : ℝ) ^ 60 := by
            gcongr; linarith [le_self_pow₀ aux_sym_799 two_ne_zero]
        _ = t ^ 2 * (12 * (Q : ℝ) ^ 60) := by ring
        _ ≤ t ^ 2 * t := by
            gcongr
            calc 12 * (Q : ℝ) ^ 60 ≤ Q * (Q : ℝ) ^ 60 := by gcongr; linarith
              _ = (Q : ℝ) ^ 61 := by ring
              _ ≤ t := hqt 61 (by norm_num)
        _ = t ^ 3 := by ring
        _ ≤ J := (h_step_19990 3 (by norm_num)).trans h_step_34465
    · have h_step_2030 : 3 * t ^ 2 ≤ J / (Q : ℝ) ^ 12 := by
        rw [le_div_iff₀ (by positivity)]
        calc 3 * t ^ 2 * (Q : ℝ) ^ 12 = t ^ 2 * (3 * (Q : ℝ) ^ 12) := by ring
          _ ≤ t ^ 2 * (Q * (Q : ℝ) ^ 12) := by gcongr; linarith
          _ = t ^ 2 * (Q : ℝ) ^ 13 := by ring
          _ ≤ t ^ 2 * t := by gcongr; exact hqt 13 (by norm_num)
          _ = t ^ 3 := by ring
          _ ≤ J := (h_step_19990 3 (by norm_num)).trans h_step_34465
      linarith
  ·
    intro P h_step_42658
    obtain ⟨p1, p2⟩ := hP.num.aux_sym_3054 P.1 (hP.above.mem P h_step_42658)
    refine ⟨?_, p2⟩
    change (S.lam : ℝ) ^ 3 ≤ ((P.1 : ℕ) : ℝ)
    calc (S.lam : ℝ) ^ 3 ≤ J ^ 3 := pow_le_pow_left₀ h_step_41741 h_step_7242 3
      _ ≤ J ^ 10 := pow_le_pow_right₀ hJ1 (by norm_num)
      _ ≤ _ := p1
  ·
    change Q ^ 122 ≤ Q ^ 122 ∧ Q ^ 122 * (Q ^ 45 * (expDef_7 S V U J t).ρ) ≤ ⌊J ^ (1 / 10 : ℝ)⌋₊ ∧
      ((Q ^ 122 : ℕ) : ℝ) * J ^ (5 / 4 : ℝ) ≤ J ^ 2 ∧ 2 * Q ^ 122 < S.pmin ∧
      ((Q ^ 122 : ℕ) : ℝ) ≤ Real.exp (t ^ 2) ∧
      aux_sym_10964 S.c₀ (Q ^ 122) (Q ^ 45 * (expDef_7 S V U J t).ρ) (Q ^ 122) ≤ J ∧
      20 * (((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ)) ^ 2 * J ≤ J ^ 2 ∧ ((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) ≤ J
    rw [h_step_42554, h_step_37546]
    have h_step_16697 : (⌊v ^ 2⌋₊ : ℝ) ≤ J := hρ.trans h_step_34465
    refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, h_step_16697⟩
    · apply Nat.le_floor
      push_cast
      exact h_step_34656
    · push_cast
      have h_step_8262 : (Q : ℝ) ^ 122 ≤ v ^ 15 := hqv 122 (by norm_num) 15 (by norm_num)
      calc (Q : ℝ) ^ 122 * v ^ 25 ≤ v ^ 15 * v ^ 25 := by gcongr
        _ = J ^ 2 := by rw [h_step_19878]; ring
    · rw [h_step_15087]
      have hp : (2 * (Q : ℝ) ^ 122) < S₀.pmin :=
        calc 2 * (Q : ℝ) ^ 122 < Q * (Q : ℝ) ^ 122 := by gcongr; linarith
          _ = (Q : ℝ) ^ 123 := by ring
          _ ≤ J := h_step_43330 123 (by norm_num)
          _ ≤ J ^ 10 := le_self_pow₀ hJ1 (by norm_num)
          _ ≤ S₀.pmin := hP.num.pmin
      exact_mod_cast hp
    · push_cast
      calc (Q : ℝ) ^ 122 ≤ t := hqt 122 (by norm_num)
        _ ≤ t ^ 2 := le_self_pow₀ aux_sym_799 (by norm_num)
        _ ≤ Real.exp (t ^ 2) := by linarith [Real.add_one_le_exp (t ^ 2)]
    · rw [hc₀]
      unfold aux_sym_10964
      push_cast
      have h_step_54353 : (0 : ℝ) ≤ (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((expDef_7 S V U J t).ρ : ℝ)) := by
        positivity
      generalize (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((expDef_7 S V U J t).ρ : ℝ)) = X at h_step_54353 h_step_34656 ⊢
      have hc : 4000 * (Q : ℝ) ^ 122 ≤ v ^ 14 :=
        calc 4000 * (Q : ℝ) ^ 122 ≤ Q * Q * (Q : ℝ) ^ 122 := by gcongr; nlinarith
          _ = (Q : ℝ) ^ 124 := by ring
          _ ≤ v ^ 14 := hqv 124 (by norm_num) 14 (by norm_num)
      calc (2000 : ℝ) * X ^ 2 * Real.log (2 * (Q : ℝ) ^ 122 * X)
            ≤ 2000 * X ^ 2 * (2 * (Q : ℝ) ^ 122 * X) :=
            mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity)
        _ = (4000 * (Q : ℝ) ^ 122) * X ^ 3 := by ring
        _ ≤ v ^ 14 * (v ^ 2) ^ 3 := by gcongr
        _ = J := by rw [h_step_19878]; ring
    · calc 20 * (⌊v ^ 2⌋₊ : ℝ) ^ 2 * J ≤ 20 * (v ^ 2) ^ 2 * J := by gcongr
        _ ≤ v ^ 20 * J := by
            gcongr
            calc 20 * (v ^ 2) ^ 2 ≤ v * v ^ 4 := by rw [← pow_mul]; gcongr; linarith
              _ = v ^ 5 := by ring
              _ ≤ v ^ 20 := h_step_51869 (by norm_num)
        _ = J ^ 2 := by rw [← h_step_19878]; ring
  ·
    change Q ^ 45 * (expDef_7 S V U J t).ρ ≤ Q ^ 45 * (expDef_7 S V U J t).ρ ∧
      1 ≤ (expDef_7 S V U J t).ρ ∧ (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 * J ≤ J ^ (5 / 4 : ℝ) ∧
      6 * √(((Q ^ 45 * (expDef_7 S V U J t).ρ : ℕ) : ℝ)) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60
    refine ⟨le_rfl, h_step_20881, ?_, ?_⟩
    · rw [h_step_37546]
      have h4 : (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 ≤ v ^ 4 :=
        calc (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 ≤ t ^ 58 * (S.lam : ℝ) ^ 2 := by
              gcongr; exact (hqt 30 (by norm_num)).trans (le_self_pow₀ aux_sym_799 (by norm_num))
          _ = ((S.lam : ℝ) * t ^ 29) ^ 2 := by ring
          _ ≤ (v ^ 2) ^ 2 := by gcongr
          _ = v ^ 4 := by ring
      calc (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 * J ≤ v ^ 4 * v ^ 20 := by rw [h_step_19878]; gcongr
        _ = v ^ 24 := by ring
        _ ≤ v ^ 25 := h_step_51869 (by norm_num)
    · push_cast
      have h_step_1656 : (0 : ℝ) < 6 * (Q : ℝ) ^ 60 := by positivity
      have hs : √((Q : ℝ) ^ 45 * ((expDef_7 S V U J t).ρ : ℝ)) ≤
          (S.lam : ℝ) / (6 * (Q : ℝ) ^ 60) := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [div_pow, le_div_iff₀ (by positivity)]
        have h_step_31156 : 72 * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9 ≤ S.lam :=
          calc 72 * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9 ≤ Q * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9 := by
                gcongr; linarith
            _ = (Q : ℝ) ^ 166 * (U : ℝ) ^ 9 := by ring
            _ ≤ t * t := by gcongr; exacts [hqt 166 (by norm_num), hut 9 (by norm_num)]
            _ = t ^ 2 := by ring
            _ ≤ t ^ 20 := pow_le_pow_right₀ aux_sym_799 (by norm_num)
            _ ≤ S.lam := aux_sym_3877
        calc (Q : ℝ) ^ 45 * ((expDef_7 S V U J t).ρ : ℝ) * (6 * (Q : ℝ) ^ 60) ^ 2
              ≤ (Q : ℝ) ^ 45 * (2 * (U : ℝ) ^ 9 * S.lam) * (6 * (Q : ℝ) ^ 60) ^ 2 := by gcongr
          _ = S.lam * (72 * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9) := by ring
          _ ≤ S.lam * S.lam := by gcongr
          _ = (S.lam : ℝ) ^ 2 := by ring
      calc 6 * √((Q : ℝ) ^ 45 * ((expDef_7 S V U J t).ρ : ℝ))
            ≤ 6 * ((S.lam : ℝ) / (6 * (Q : ℝ) ^ 60)) := by gcongr
        _ = (S.lam : ℝ) / (Q : ℝ) ^ 60 := by field_simp
  ·
    change aux_sym_9469 A.F ≤ J ∧ (Ω.r : ℝ) ≤ J / (Q : ℝ) ∧ ∀ I, aux_sym_2211 (Ω.mon I) ≤ J / (Q : ℝ)
    refine ⟨h_step_23186.trans (div_le_self h_step_35628 aux_sym_1386), ?_, fun I => (Ω.le I).trans h_step_23186⟩
    rw [le_div_iff₀ aux_sym_2439]
    calc (Ω.r : ℝ) * Q ≤ U * U := by
          gcongr; exact_mod_cast (le_self_pow₀ aux_sym_1386 (by norm_num)).trans h_step_22354
      _ = (U : ℝ) ^ 2 := by ring
      _ ≤ J := (hut 2 (by norm_num)).trans htJ
end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
