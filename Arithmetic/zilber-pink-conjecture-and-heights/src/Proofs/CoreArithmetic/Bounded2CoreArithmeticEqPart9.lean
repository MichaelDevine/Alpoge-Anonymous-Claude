import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights NumberField WittSubspaceNs70

namespace CoreArithmeticNs1764

private theorem core_arithmetic_eq_lem_1046 {J : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast matrix_eq_zero_lem_168]
  congr 1
  ring

private theorem core_arithmetic_le_lem_2492 {J : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) :
    ∃ v : ℝ, 0 ≤ v ∧ J = v ^ 20 ∧ J ^ (1 / 10 : ℝ) = v ^ 2 ∧ J ^ (1 / 5 : ℝ) = v ^ 4 ∧
      J ^ (3 / 5 : ℝ) = v ^ 12 ∧ J ^ (5 / 4 : ℝ) = v ^ 25 := by
  refine ⟨J ^ (1 / 20 : ℝ), Real.rpow_nonneg matrix_eq_zero_lem_168 _, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [core_arithmetic_eq_lem_1046 matrix_eq_zero_lem_168] <;> norm_num

end CoreArithmeticNs1764

set_option maxHeartbeats 400000 in
theorem core_arithmetic_eq_lem_9942 : IsCoreArithmeticEqPred30 := by
  intro hf pb A n S₀ S b C Q V U p j₀ J t G Ω hP
  obtain ⟨core_arithmetic_prop_lem_1342, hlt, -, ⟨h_step_hyp_14244, -, h_step_hyp_19908⟩, ideal_iff_lem_88, h_step_hyp_62520, h_le_hyp_4226, matrix_linear_mem_lem_1702, hcard, h_le_hyp_14146, -, hnt⟩ := pb hP
  obtain ⟨h_le_hyp_14782, core_arithmetic_le_lem_1142, h_le_hyp_4534, h_le_hyp_2052, hUt⟩ := hP.par.prop_fld_278
  obtain ⟨hc₀, h_le_hyp_4142, h_le_hyp_7330, val_fld_4140, hκ, -, h_eq_hyp_8532, hη⟩ := hP.above.eq
  obtain ⟨-, -, -, h_step_hyp_22378⟩ := hP.par.size
  have h_le_hyp_14126 : (20 : ℝ) ≤ J := hP.matrix_linear_mem_of_mvpoly_poly_lem_134.combinatorics_graph_le_lem_480
  have h_lt_hyp_1466 : 0 ≤ J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  obtain ⟨v, abs_sum_le_lem_246, h_lt_hyp_794, h_step_hyp_48100, h5, h_step_hyp_20874, h_step_hyp_42530⟩ := CoreArithmeticNs1764.core_arithmetic_le_lem_2492 h_lt_hyp_1466
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast h_le_hyp_14782
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ Q := by linarith
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < Q := by linarith
  have h_eq_hyp_3954 : (Q : ℝ) ^ 100 ≤ U := by
    have h_le_hyp_1918 : Q ^ 100 ≤ U := (Nat.le_mul_of_pos_right _ (by omega)).trans h_step_hyp_14244
    exact_mod_cast h_le_hyp_1918
  have hu : (100 : ℝ) ≤ U := hq.trans ((le_self_pow₀ polynomial_rings_eq_lem_774 (by norm_num)).trans h_eq_hyp_3954)
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have hut : ∀ k ≤ 60, (U : ℝ) ^ k ≤ t := fun k hk => (pow_le_pow_right₀ hu1 hk).trans hUt
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := (one_le_pow₀ hu1).trans hUt
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by linarith
  have hqt : ∀ k ≤ 300, (Q : ℝ) ^ k ≤ t := fun k hk =>
    calc (Q : ℝ) ^ k ≤ (Q : ℝ) ^ 300 := pow_le_pow_right₀ polynomial_rings_eq_lem_774 hk
      _ = ((Q : ℝ) ^ 100) ^ 3 := by ring
      _ ≤ (U : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h_eq_hyp_3954 3
      _ ≤ t := hut 3 (by norm_num)
  rw [h_step_hyp_48100] at hlt
  have h_le_hyp_11608 : (0 : ℝ) ≤ S.lam := S.lam.2
  have h_le_hyp_9244 : (1 : ℝ) ≤ S.lam := (one_le_pow₀ core_arithmetic_eq_lem_1284).trans core_arithmetic_prop_lem_1342
  have h_le_hyp_5564 : ∀ k ≤ 49, t ^ k ≤ v ^ 2 := fun k hk =>
    calc t ^ k ≤ t ^ 49 := pow_le_pow_right₀ core_arithmetic_eq_lem_1284 hk
      _ = t ^ 20 * t ^ 29 := by ring
      _ ≤ S.lam * t ^ 29 := by gcongr
      _ ≤ v ^ 2 := hlt
  have h_le_hyp_4 : (S.lam : ℝ) ≤ v ^ 2 := (le_mul_of_one_le_right h_le_hyp_11608 (one_le_pow₀ core_arithmetic_eq_lem_1284)).trans hlt
  have htv : t ≤ v := by
    have h2 : t ^ 2 ≤ v ^ 2 := h_le_hyp_5564 2 (by norm_num)
    exact (pow_le_pow_iff_left₀ matrix_linear_exists_lem_1318 abs_sum_le_lem_246 (by norm_num)).1 h2
  have hv1 : 1 ≤ v := core_arithmetic_eq_lem_1284.trans htv
  have h_eq_hyp_9068 : ∀ {a c : ℕ}, a ≤ c → v ^ a ≤ v ^ c := fun h => pow_le_pow_right₀ hv1 h
  have hqv : ∀ k ≤ 300, ∀ m ≠ 0, (Q : ℝ) ^ k ≤ v ^ m := fun k hk m hm =>
    ((hqt k hk).trans htv).trans (le_self_pow₀ hv1 hm)
  have h_le_hyp_9666 : t ≤ v ^ 2 := by simpa using h_le_hyp_5564 1 (by norm_num)
  have h_le_hyp_9680 : v ^ 2 ≤ J := h_lt_hyp_794 ▸ h_eq_hyp_9068 (by norm_num)
  have htJ : t ≤ J := h_le_hyp_9666.trans h_le_hyp_9680
  have h_le_hyp_1962 : (S.lam : ℝ) ≤ J := h_le_hyp_4.trans h_le_hyp_9680
  have h_le_hyp_12064 : ∀ k ≤ 300, (Q : ℝ) ^ k ≤ J := fun k hk => (hqt k hk).trans htJ
  have hρ : (⌊v ^ 2⌋₊ : ℝ) ≤ v ^ 2 := Nat.floor_le (by positivity)
  have h_lt_hyp_894 : (0 : ℝ) ≤ ⌊v ^ 2⌋₊ := Nat.cast_nonneg _
  have h_le_hyp_7328 : 1 ≤ (U : ℝ) ^ 9 * S.lam := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu1) h_le_hyp_9244
  have h_step_hyp_37446 : ((expDef_8 S V U J t).ρ : ℝ) ≤ 2 * (U : ℝ) ^ 9 * S.lam := by
    have := Nat.ceil_lt_add_one (R := ℝ) (a := (U : ℝ) ^ 9 * S.lam) (by linarith)
    change ((⌈(U : ℝ) ^ 9 * S.lam⌉₊ : ℕ) : ℝ) ≤ _
    linarith
  have h_le_hyp_5814 : 1 ≤ (expDef_8 S V U J t).ρ := Nat.ceil_pos.2 (lt_of_lt_of_le one_pos h_le_hyp_7328)
  have h_step_hyp_39216 : (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((expDef_8 S V U J t).ρ : ℝ)) ≤ v ^ 2 :=
    calc (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((expDef_8 S V U J t).ρ : ℝ))
          ≤ (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * (2 * (U : ℝ) ^ 9 * S.lam)) := by gcongr
      _ = S.lam * ((Q : ℝ) ^ 167 * (2 * (U : ℝ) ^ 9)) := by ring
      _ ≤ S.lam * (t * t) := by
          gcongr
          · exact hqt 167 (by norm_num)
          · calc 2 * (U : ℝ) ^ 9 ≤ U * (U : ℝ) ^ 9 := by gcongr; linarith
              _ = (U : ℝ) ^ 10 := by ring
              _ ≤ t := hut 10 (by norm_num)
      _ ≤ S.lam * t ^ 29 := by
          rw [← sq]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by norm_num)) h_le_hyp_11608
      _ ≤ v ^ 2 := hlt
  have h_step_hyp_61992 : (Ω.r : ℝ) ≤ U := by exact_mod_cast h_step_hyp_19908
  obtain ⟨-, -, -, -, -, -, -, h_le_hyp_1410, -⟩ := hf (0 : 𝓞 A.F) 0
  have h_le_hyp_7850 : 0 ≤ coreArithmeticDef_722 A.F n := by unfold coreArithmeticDef_722; positivity
  have h_le_hyp_10800 : 0 ≤ logDef_62 A.F := hP.par.size.2.1
  have h_le_hyp_9658 : (Q : ℝ) * finrankLogDef_16 A.F ≤ J :=
    calc (Q : ℝ) * finrankLogDef_16 A.F ≤ (Q : ℝ) ^ 100 * finrankLogDef_16 A.F := by
          gcongr; exact le_self_pow₀ polynomial_rings_eq_lem_774 (by norm_num)
      _ ≤ (Q : ℝ) ^ 100 * (logDef_62 A.F + finrankLogDef_16 A.F + coreArithmeticDef_722 A.F n) := by
          gcongr; linarith
      _ ≤ J := h_step_hyp_22378
  have h_le_hyp_6464 : finrankLogDef_16 A.F ≤ J / Q := by
    rw [le_div_iff₀ polynomial_rings_eq_lem_1442, mul_comm]; exact h_le_hyp_9658
  refine
    { prop_fld_278 := h_le_hyp_14782
      core_arithmetic_le_lem_538 := core_arithmetic_le_lem_1142
      inj_le_lem_42 := h_le_hyp_4534
      combinatorics_graph_le_lem_480 := h_le_hyp_12064 60 (by norm_num)
      convex_measure_le_lem_2478 := ?_
      ackermannBound := ?_
      tr := ?_
      coreArithmeticDef_2634 := ?_
      low := ?_
      coreArithmeticDef_1400 := ?_
      exp_eventually_lem_18 := ?_
      normDef_24 := ?_
      IsSchemesCurvesNeZeroPred10 := ?_
      coreArithmeticDef_804 := ?_
      nodes := ?_
      card_eq_lem_318 := ?_
      field := ?_
      depth := hP.par.depth.2.2 }
  ·
    change (Q : ℝ) ^ 60 ≤ (S.lam : ℝ)
    exact (hqt 60 (by norm_num)).trans ((le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num)).trans core_arithmetic_prop_lem_1342)
  ·
    change (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ 2 / 5 * (S.lam : ℝ) ^ 2
    rw [hκ, val_fld_4140]
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -, linear_recurrence_eq_lem_844⟩ := hP.num.ackermannBound
    exact ⟨linear_recurrence_eq_lem_486.trans linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_844⟩
  ·
    change S.mvpoly_poly_eq_lem_4 ≤ 1 / (Q : ℝ) ^ 60 ∧ S.η ≤ 1 / (Q : ℝ) ^ 60
    refine ⟨matrix_linear_mem_lem_1702.trans (one_div_le_one_div_of_le (by positivity) (hqt 60 (by norm_num))), ?_⟩
    rw [hη, hP.num.η, inv_pow, one_div]
    exact inv_anti₀ (by positivity) ((h_le_hyp_12064 60 (by norm_num)).trans (le_self_pow₀ hJ1 (by norm_num)))
  ·
    change S.coreArithmeticDef_2634 ≤ J / (Q : ℝ) ^ 60
    rw [h_step_hyp_20874] at ideal_iff_lem_88
    rw [le_div_iff₀ (by positivity)]
    have h_dvd_hyp_98 : (Q : ℝ) ^ 60 ≤ v ^ 8 := hqv 60 (by norm_num) 8 (by norm_num)
    calc S.coreArithmeticDef_2634 * (Q : ℝ) ^ 60 ≤ v ^ 12 * v ^ 8 := mul_le_mul ideal_iff_lem_88 h_dvd_hyp_98 (by positivity) (by positivity)
      _ = J := by rw [h_lt_hyp_794]; ring
  ·
    change Q ^ 200 * ⌊J ^ (1 / 10 : ℝ)⌋₊ ≤ S.CombinatoricsGraphNs470 ∧
      (Q : ℝ) ^ 200 * ((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) * J ^ 2 ≤ S.AbelianHeightsNs490 ∧ J ≤ J ^ 2 ∧
        (S.lam : ℝ) ≤ ((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ)
    rw [h_step_hyp_48100]
    have h_le_hyp_10166 : (Q : ℝ) ^ 200 ≤ v ^ 2 := (hqt 200 (by norm_num)).trans h_le_hyp_9666
    have h4 : (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) ≤ v ^ 4 :=
      calc (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) ≤ v ^ 2 * v ^ 2 := mul_le_mul h_le_hyp_10166 hρ h_lt_hyp_894 (by positivity)
        _ = v ^ 4 := by ring
    refine ⟨?_, ?_, le_self_pow₀ hJ1 (by norm_num), ?_⟩
    · have : (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) ≤ S.CombinatoricsGraphNs470 := h4.trans (h5 ▸ h_le_hyp_14146)
      exact_mod_cast this
    · rw [h_eq_hyp_8532, hP.num.AbelianHeightsNs490]
      calc (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) * J ^ 2 ≤ v ^ 4 * J ^ 2 := by gcongr
        _ ≤ J * J ^ 2 := by gcongr; exact h_lt_hyp_794 ▸ h_eq_hyp_9068 (by norm_num)
        _ = J ^ 3 := by ring
    · have hN : (S.lam : ℝ) = ((⌈t ^ b⌉₊ : ℕ) : ℝ) := by rw [val_fld_4140]; exact hP.num.lam
      rw [hN]
      exact_mod_cast Nat.le_floor (hN ▸ h_le_hyp_4)
  ·
    change 0 ≤ S.coreArithmeticDef_1400 ∧ (Q : ℝ) ^ 20 * S.coreArithmeticDef_1400 ≤ J ^ 6 ∧
      (Q : ℝ) ^ 20 * (((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) * J ^ 2) ≤ S.η * J ^ 6
    rw [h_step_hyp_48100, hη, hP.num.η]
    have h21 : 24 * (Q : ℝ) ^ 20 ≤ J :=
      calc 24 * (Q : ℝ) ^ 20 ≤ Q * (Q : ℝ) ^ 20 := by gcongr; linarith
        _ = (Q : ℝ) ^ 21 := by ring
        _ ≤ J := h_le_hyp_12064 21 (by norm_num)
    have h_le_hyp_11598 : (Q : ℝ) ^ 20 ≤ v ^ 2 :=
      (hqt 20 (by norm_num)).trans h_le_hyp_9666
    refine ⟨h_step_hyp_62520, ?_, ?_⟩
    · calc (Q : ℝ) ^ 20 * S.coreArithmeticDef_1400 ≤ (Q : ℝ) ^ 20 * (24 * J ^ 5) := by gcongr
        _ = (24 * (Q : ℝ) ^ 20) * J ^ 5 := by ring
        _ ≤ J * J ^ 5 := by gcongr
        _ = J ^ 6 := by ring
    · have val_fld_6672 : J⁻¹ ^ 2 * J ^ 6 = J ^ 4 := by
        have : J ≠ 0 := by linarith
        field_simp
      rw [val_fld_6672]
      calc (Q : ℝ) ^ 20 * ((⌊v ^ 2⌋₊ : ℝ) * J ^ 2) ≤ v ^ 2 * (v ^ 2 * J ^ 2) := by gcongr
        _ = v ^ 4 * J ^ 2 := by ring
        _ ≤ J ^ 2 * J ^ 2 := by
            gcongr; rw [h_lt_hyp_794, ← pow_mul]; exact h_eq_hyp_9068 (by norm_num)
        _ = J ^ 4 := by ring
  ·
    change (Q : ℝ) ^ 60 * J ^ 6 < S.card
    calc (Q : ℝ) ^ 60 * J ^ 6 ≤ J * J ^ 6 := by gcongr; exact h_le_hyp_12064 60 (by norm_num)
      _ = J ^ 7 := by ring
      _ < J ^ 8 := pow_lt_pow_right₀ (by linarith) (by norm_num)
      _ ≤ S.card := hcard
  ·
    change 0 < Real.exp (-10 * t) ∧
      (Q : ℝ) ^ 80 * 2 ^ Ω.r * Real.exp (n * S.artinGaloisDef_1300 - t ^ 2) ≤ Real.exp (-10 * t)
    rw [h_le_hyp_7330, hP.num.artinGaloisDef_1300]
    refine ⟨Real.exp_pos _, ?_⟩
    have log_height_finrank_eq_zero_of_mvpoly_poly_lem : (Ω.r : ℝ) ≤ t := by linarith [hut 1 (by norm_num), pow_one (U : ℝ)]
    have h_le_hyp_7764 : (2 : ℝ) ^ Ω.r ≤ Real.exp t :=
      calc (2 : ℝ) ^ Ω.r ≤ Real.exp 1 ^ Ω.r :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
        _ = Real.exp (Ω.r * 1) := (Real.exp_nat_mul 1 Ω.r).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 (by linarith)
    have h_exp_le_hyp : (Q : ℝ) ^ 80 ≤ Real.exp t :=
      (hqt 80 (by norm_num)).trans (by linarith [Real.add_one_le_exp t])
    have matrixLinearDef_1242 : (n : ℝ) * (11 * t) - t ^ 2 ≤ -20 * t :=
      calc (n : ℝ) * (11 * t) - t ^ 2 = t * (11 * n - t) := by ring
        _ ≤ t * (-20) := mul_le_mul_of_nonneg_left (by linarith) matrix_linear_exists_lem_1318
        _ = -20 * t := by ring
    calc (Q : ℝ) ^ 80 * 2 ^ Ω.r * Real.exp (n * (11 * t) - t ^ 2)
          ≤ Real.exp t * Real.exp t * Real.exp (-20 * t) := by
          gcongr
      _ = Real.exp (-18 * t) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-10 * t) := Real.exp_le_exp.2 (by linarith)
  ·
    change 1 ≤ t ^ 2 ∧ 0 ≤ S.artinGaloisDef_1300 ∧ t ^ 2 + S.artinGaloisDef_1300 ≤ J / (Q : ℝ) ^ 60 ∧
      J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + 2 * 0 * (Ω.r : ℝ) ≤ J / (Q : ℝ) ^ 12 + 3 * t ^ 2 ∧
        J / (Q : ℝ) ^ 12 + 3 * t ^ 2 ≤ 2 * (J / (Q : ℝ) ^ 12) ∧ (0 : ℝ) ≤ 0
    rw [h_le_hyp_7330, hP.num.artinGaloisDef_1300]
    refine ⟨one_le_pow₀ core_arithmetic_eq_lem_1284, by linarith, ?_, by simp, ?_, le_rfl⟩
    · rw [le_div_iff₀ (by positivity)]
      calc (t ^ 2 + 11 * t) * (Q : ℝ) ^ 60 ≤ (12 * t ^ 2) * (Q : ℝ) ^ 60 := by
            gcongr; linarith [le_self_pow₀ core_arithmetic_eq_lem_1284 two_ne_zero]
        _ = t ^ 2 * (12 * (Q : ℝ) ^ 60) := by ring
        _ ≤ t ^ 2 * t := by
            gcongr
            calc 12 * (Q : ℝ) ^ 60 ≤ Q * (Q : ℝ) ^ 60 := by gcongr; linarith
              _ = (Q : ℝ) ^ 61 := by ring
              _ ≤ t := hqt 61 (by norm_num)
        _ = t ^ 3 := by ring
        _ ≤ J := (h_le_hyp_5564 3 (by norm_num)).trans h_le_hyp_9680
    · have h_eq_hyp_322 : 3 * t ^ 2 ≤ J / (Q : ℝ) ^ 12 := by
        rw [le_div_iff₀ (by positivity)]
        calc 3 * t ^ 2 * (Q : ℝ) ^ 12 = t ^ 2 * (3 * (Q : ℝ) ^ 12) := by ring
          _ ≤ t ^ 2 * (Q * (Q : ℝ) ^ 12) := by gcongr; linarith
          _ = t ^ 2 * (Q : ℝ) ^ 13 := by ring
          _ ≤ t ^ 2 * t := by gcongr; exact hqt 13 (by norm_num)
          _ = t ^ 3 := by ring
          _ ≤ J := (h_le_hyp_5564 3 (by norm_num)).trans h_le_hyp_9680
      linarith
  ·
    intro P h_step_hyp_48220
    obtain ⟨p1, p2⟩ := hP.num.coreArithmeticDef_804 P.1 (hP.above.mem P h_step_hyp_48220)
    refine ⟨?_, p2⟩
    change (S.lam : ℝ) ^ 3 ≤ ((P.1 : ℕ) : ℝ)
    calc (S.lam : ℝ) ^ 3 ≤ J ^ 3 := pow_le_pow_left₀ h_le_hyp_11608 h_le_hyp_1962 3
      _ ≤ J ^ 10 := pow_le_pow_right₀ hJ1 (by norm_num)
      _ ≤ _ := p1
  ·
    change Q ^ 122 ≤ Q ^ 122 ∧ Q ^ 122 * (Q ^ 45 * (expDef_8 S V U J t).ρ) ≤ ⌊J ^ (1 / 10 : ℝ)⌋₊ ∧
      ((Q ^ 122 : ℕ) : ℝ) * J ^ (5 / 4 : ℝ) ≤ J ^ 2 ∧ 2 * Q ^ 122 < S.pmin ∧
      ((Q ^ 122 : ℕ) : ℝ) ≤ Real.exp (t ^ 2) ∧
      logDef_84 S.c₀ (Q ^ 122) (Q ^ 45 * (expDef_8 S V U J t).ρ) (Q ^ 122) ≤ J ∧
      20 * (((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ)) ^ 2 * J ≤ J ^ 2 ∧ ((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) ≤ J
    rw [h_step_hyp_48100, h_step_hyp_42530]
    have h_le_hyp_4602 : (⌊v ^ 2⌋₊ : ℝ) ≤ J := hρ.trans h_le_hyp_9680
    refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, h_le_hyp_4602⟩
    · apply Nat.le_floor
      push_cast
      exact h_step_hyp_39216
    · push_cast
      have h_norm_lt_hyp_10 : (Q : ℝ) ^ 122 ≤ v ^ 15 := hqv 122 (by norm_num) 15 (by norm_num)
      calc (Q : ℝ) ^ 122 * v ^ 25 ≤ v ^ 15 * v ^ 25 := by gcongr
        _ = J ^ 2 := by rw [h_lt_hyp_794]; ring
    · rw [h_le_hyp_4142]
      have hp : (2 * (Q : ℝ) ^ 122) < S₀.pmin :=
        calc 2 * (Q : ℝ) ^ 122 < Q * (Q : ℝ) ^ 122 := by gcongr; linarith
          _ = (Q : ℝ) ^ 123 := by ring
          _ ≤ J := h_le_hyp_12064 123 (by norm_num)
          _ ≤ J ^ 10 := le_self_pow₀ hJ1 (by norm_num)
          _ ≤ S₀.pmin := hP.num.pmin
      exact_mod_cast hp
    · push_cast
      calc (Q : ℝ) ^ 122 ≤ t := hqt 122 (by norm_num)
        _ ≤ t ^ 2 := le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num)
        _ ≤ Real.exp (t ^ 2) := by linarith [Real.add_one_le_exp (t ^ 2)]
    · rw [hc₀]
      unfold logDef_84
      push_cast
      have h_step_hyp_61424 : (0 : ℝ) ≤ (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((expDef_8 S V U J t).ρ : ℝ)) := by
        positivity
      generalize (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((expDef_8 S V U J t).ρ : ℝ)) = X at h_step_hyp_61424 h_step_hyp_39216 ⊢
      have hc : 4000 * (Q : ℝ) ^ 122 ≤ v ^ 14 :=
        calc 4000 * (Q : ℝ) ^ 122 ≤ Q * Q * (Q : ℝ) ^ 122 := by gcongr; nlinarith
          _ = (Q : ℝ) ^ 124 := by ring
          _ ≤ v ^ 14 := hqv 124 (by norm_num) 14 (by norm_num)
      calc (2000 : ℝ) * X ^ 2 * Real.log (2 * (Q : ℝ) ^ 122 * X)
            ≤ 2000 * X ^ 2 * (2 * (Q : ℝ) ^ 122 * X) :=
            mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity)
        _ = (4000 * (Q : ℝ) ^ 122) * X ^ 3 := by ring
        _ ≤ v ^ 14 * (v ^ 2) ^ 3 := by gcongr
        _ = J := by rw [h_lt_hyp_794]; ring
    · calc 20 * (⌊v ^ 2⌋₊ : ℝ) ^ 2 * J ≤ 20 * (v ^ 2) ^ 2 * J := by gcongr
        _ ≤ v ^ 20 * J := by
            gcongr
            calc 20 * (v ^ 2) ^ 2 ≤ v * v ^ 4 := by rw [← pow_mul]; gcongr; linarith
              _ = v ^ 5 := by ring
              _ ≤ v ^ 20 := h_eq_hyp_9068 (by norm_num)
        _ = J ^ 2 := by rw [← h_lt_hyp_794]; ring
  ·
    change Q ^ 45 * (expDef_8 S V U J t).ρ ≤ Q ^ 45 * (expDef_8 S V U J t).ρ ∧
      1 ≤ (expDef_8 S V U J t).ρ ∧ (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 * J ≤ J ^ (5 / 4 : ℝ) ∧
      6 * √(((Q ^ 45 * (expDef_8 S V U J t).ρ : ℕ) : ℝ)) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60
    refine ⟨le_rfl, h_le_hyp_5814, ?_, ?_⟩
    · rw [h_step_hyp_42530]
      have h4 : (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 ≤ v ^ 4 :=
        calc (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 ≤ t ^ 58 * (S.lam : ℝ) ^ 2 := by
              gcongr; exact (hqt 30 (by norm_num)).trans (le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num))
          _ = ((S.lam : ℝ) * t ^ 29) ^ 2 := by ring
          _ ≤ (v ^ 2) ^ 2 := by gcongr
          _ = v ^ 4 := by ring
      calc (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 * J ≤ v ^ 4 * v ^ 20 := by rw [h_lt_hyp_794]; gcongr
        _ = v ^ 24 := by ring
        _ ≤ v ^ 25 := h_eq_hyp_9068 (by norm_num)
    · push_cast
      have h_lt_hyp_44 : (0 : ℝ) < 6 * (Q : ℝ) ^ 60 := by positivity
      have hs : √((Q : ℝ) ^ 45 * ((expDef_8 S V U J t).ρ : ℝ)) ≤
          (S.lam : ℝ) / (6 * (Q : ℝ) ^ 60) := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [div_pow, le_div_iff₀ (by positivity)]
        have h_step_hyp_35342 : 72 * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9 ≤ S.lam :=
          calc 72 * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9 ≤ Q * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9 := by
                gcongr; linarith
            _ = (Q : ℝ) ^ 166 * (U : ℝ) ^ 9 := by ring
            _ ≤ t * t := by gcongr; exacts [hqt 166 (by norm_num), hut 9 (by norm_num)]
            _ = t ^ 2 := by ring
            _ ≤ t ^ 20 := pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by norm_num)
            _ ≤ S.lam := core_arithmetic_prop_lem_1342
        calc (Q : ℝ) ^ 45 * ((expDef_8 S V U J t).ρ : ℝ) * (6 * (Q : ℝ) ^ 60) ^ 2
              ≤ (Q : ℝ) ^ 45 * (2 * (U : ℝ) ^ 9 * S.lam) * (6 * (Q : ℝ) ^ 60) ^ 2 := by gcongr
          _ = S.lam * (72 * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9) := by ring
          _ ≤ S.lam * S.lam := by gcongr
          _ = (S.lam : ℝ) ^ 2 := by ring
      calc 6 * √((Q : ℝ) ^ 45 * ((expDef_8 S V U J t).ρ : ℝ))
            ≤ 6 * ((S.lam : ℝ) / (6 * (Q : ℝ) ^ 60)) := by gcongr
        _ = (S.lam : ℝ) / (Q : ℝ) ^ 60 := by field_simp
  ·
    change finrankLogDef_16 A.F ≤ J ∧ (Ω.r : ℝ) ≤ J / (Q : ℝ) ∧ ∀ I, logHeightFinrankDef_2 (Ω.mon I) ≤ J / (Q : ℝ)
    refine ⟨h_le_hyp_6464.trans (div_le_self h_lt_hyp_1466 polynomial_rings_eq_lem_774), ?_, fun I => (Ω.le I).trans h_le_hyp_6464⟩
    rw [le_div_iff₀ polynomial_rings_eq_lem_1442]
    calc (Ω.r : ℝ) * Q ≤ U * U := by
          gcongr; exact_mod_cast (le_self_pow₀ polynomial_rings_eq_lem_774 (by norm_num)).trans h_eq_hyp_3954
      _ = (U : ℝ) ^ 2 := by ring
      _ ≤ J := (hut 2 (by norm_num)).trans htJ
end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
