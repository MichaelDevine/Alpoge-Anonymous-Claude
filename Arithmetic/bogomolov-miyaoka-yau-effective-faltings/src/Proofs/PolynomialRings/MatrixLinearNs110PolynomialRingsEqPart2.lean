import Proofs.ArtinGalois.MatrixLinearNs110ProdEqPred16

noncomputable section

namespace Arithmetic2.MilnorWood.MatrixLinearNs110

open NumberField Height Module Polynomial

theorem polynomial_rings_eq_lem_2392 : IsArtinGaloisEqPred1394 := by
  intro hsize h_eventually_hyp_76 h_step_hyp_45672 d hd ε hε
  obtain ⟨h_integral_hyp_2, log_height_finrank_log_le_lem_8⟩ := hsize
  obtain ⟨cs, h_le_hyp_8200, hcs⟩ := log_height_finrank_log_le_lem_8 d
  obtain ⟨ch, h_le_hyp_3038, hch⟩ := h_eventually_hyp_76 d
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < 2 * d := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set e : ℝ := ε / (2 * d) with he
  have he0 : 0 < e := div_pos hε core_arithmetic_exists_lem_828
  obtain ⟨coreArithmeticDef_2398, hBt⟩ := h_step_hyp_45672 d hd e he0
  set K : ℝ := cs ^ 2 * ch ^ (2 * d - 1) * ((d : ℝ) + 1) ^ d with hK
  refine ⟨((d : ℝ) + 1) ^ (d - 2) * max coreArithmeticDef_2398 0 * (√cs * ch ^ (2 * d - 3)) * K ^ e, ?_⟩
  intro G L hG hsq hL x y H hxy hV0 hH
  set V := MvPolynomial.eval ![x, y] G with h_step_hyp_56340
  obtain ⟨f, t, ht, core_arithmetic_eq_zero_lem_46, hfd, hD0, matrix_eq_lem_1888, hfG⟩ := hch G L hG hsq hL
  have hcop : IsCoprime x (y - t * x) := by
    have := hxy.add_mul_left_right (-(t : ℤ))
    convert this using 1
    ring
  have h_cont_hyp_40 : V = MvPolynomial.eval ![x, y - t * x] (f.homogenize d) := (hfG x y).symm
  have hT := hBt f hfd hD0 x (y - t * x) V hcop h_cont_hyp_40 hV0
  obtain ⟨hS1, -, h_step_hyp_52604, -, -, h_step_hyp_15584⟩ := hcs f core_arithmetic_eq_zero_lem_46 hfd
  set S := size f
  set D := f.discr
  set H1 : ℝ := max |(x : ℝ)| |((y - t * x : ℤ) : ℝ)| with h_le_hyp_1782
  have ht' : (t : ℝ) ≤ d := by exact_mod_cast ht
  have polynomial_rings_le_lem_1006 : ((y - t * x : ℤ) : ℝ) = (y : ℝ) - t * x := by push_cast; ring
  have h_abs_hyp_124 : |(x : ℝ)| ≤ H1 := le_max_left _ _
  have h_abs_hyp_94 : |((y - t * x : ℤ) : ℝ)| ≤ H1 := le_max_right _ _
  have hxH : |(x : ℝ)| ≤ H := hH ▸ le_max_left _ _
  have h_eq_hyp_1518 : |(y : ℝ)| ≤ H := hH ▸ le_max_right _ _
  have h_le_hyp_1636 : 0 ≤ H1 := (abs_nonneg _).trans h_abs_hyp_124
  have h_le_hyp_4650 : H ≤ ((d : ℝ) + 1) * H1 := by
    rw [hH]
    apply max_le
    · nlinarith [abs_nonneg (x : ℝ)]
    · have : (y : ℝ) = ((y - t * x : ℤ) : ℝ) + t * x := by rw [polynomial_rings_le_lem_1006]; ring
      rw [this]
      calc |((y - t * x : ℤ) : ℝ) + t * x|
          ≤ |((y - t * x : ℤ) : ℝ)| + |(t : ℝ) * x| := abs_add_le _ _
        _ = |((y - t * x : ℤ) : ℝ)| + t * |(x : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ t from Nat.cast_nonneg t)]
        _ ≤ H1 + d * H1 := by gcongr
        _ = ((d : ℝ) + 1) * H1 := by ring
  have h_le_hyp_4574 : H1 ≤ ((d : ℝ) + 1) * H := by
    have h_ne_zero_hyp_280 : 0 ≤ H := (abs_nonneg _).trans hxH
    apply max_le
    · nlinarith [abs_nonneg (x : ℝ)]
    · rw [polynomial_rings_le_lem_1006]
      calc |(y : ℝ) - t * x| ≤ |(y : ℝ)| + |(t : ℝ) * x| := abs_sub _ _
        _ = |(y : ℝ)| + t * |(x : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ t from Nat.cast_nonneg t)]
        _ ≤ H + d * H := by gcongr
        _ = ((d : ℝ) + 1) * H := by ring
  have h_le_hyp_12766 : 1 ≤ H := by
    by_cases hx : x = 0
    · subst hx
      have hu : IsUnit y := isCoprime_zero_left.mp hxy
      rcases Int.isUnit_iff.mp hu with h | h <;> subst h <;> simp at h_eq_hyp_1518 <;> linarith
    · have : (1 : ℝ) ≤ |(x : ℝ)| := by
        have := Int.one_le_abs hx
        exact_mod_cast this
      linarith
  have h_ne_zero_hyp_1506 : G ≠ 0 := by
    rintro rfl
    exact hV0 (by simp [h_step_hyp_56340])
  have val_fld_5668 : 1 ≤ L := by
    obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.mp h_ne_zero_hyp_1506
    have : (1 : ℝ) ≤ |(G.coeff s : ℝ)| := by
      have := Int.one_le_abs hs
      exact_mod_cast this
    exact this.trans (hL s)
  have val_fld_5846 : S ≤ ch * L := matrix_eq_lem_1888
  have hS0 : 0 ≤ S := by linarith
  have h_le_hyp_5492 : min (sum_mem_of_ideal_lem_10 D) √|(D : ℝ)| * S ^ (d - 2) ≤ √cs * ch ^ (2 * d - 3) * L ^ (2 * d - 3) := by
    have hsq : √|(D : ℝ)| ≤ √cs * S ^ (d - 1) := by
      calc √|(D : ℝ)| ≤ √(cs * S ^ (2 * d - 2)) := Real.sqrt_le_sqrt h_step_hyp_52604
        _ = √cs * S ^ (d - 1) := by
          rw [Real.sqrt_mul (by linarith)]
          congr 1
          have : S ^ (2 * d - 2) = (S ^ (d - 1)) ^ 2 := by
            rw [← pow_mul]; congr 1; omega
          rw [this, Real.sqrt_sq (pow_nonneg hS0 _)]
    calc min (sum_mem_of_ideal_lem_10 D) √|(D : ℝ)| * S ^ (d - 2) ≤ √cs * S ^ (d - 1) * S ^ (d - 2) := by
          gcongr
          exact (min_le_right _ _).trans hsq
      _ = √cs * S ^ (2 * d - 3) := by
          rw [mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ √cs * (ch * L) ^ (2 * d - 3) := by gcongr
      _ = √cs * ch ^ (2 * d - 3) * L ^ (2 * d - 3) := by rw [mul_pow]; ring
  have hR : sum_mem_of_ideal_lem_10 (V * D) ^ e ≤ K ^ e * (H * L) ^ ε := by
    have h_step_hyp_26468 : sum_mem_of_ideal_lem_10 (V * D) ≤ |(V : ℝ)| * |(D : ℝ)| := by
      have h1 := (h_integral_hyp_2 V).2.2 D
      have h2 := (h_integral_hyp_2 V).2.1 hV0
      have h3 := (h_integral_hyp_2 D).2.1 hD0
      have h4 := (h_integral_hyp_2 D).1
      calc sum_mem_of_ideal_lem_10 (V * D) ≤ sum_mem_of_ideal_lem_10 V * sum_mem_of_ideal_lem_10 D := h1
        _ ≤ |(V : ℝ)| * |(D : ℝ)| := mul_le_mul h2 h3 (by linarith) (abs_nonneg _)
    have h_abs_hyp_88 : |(V : ℝ)| ≤ cs * S * H1 ^ d := by
      have := h_step_hyp_15584 x (y - t * x)
      rw [← h_cont_hyp_40] at this
      simpa [h_le_hyp_1782] using this
    have hbound : sum_mem_of_ideal_lem_10 (V * D) ≤ K * (H * L) ^ (2 * d) := by
      have h_le_hyp_4022 : 0 ≤ L := by linarith
      calc sum_mem_of_ideal_lem_10 (V * D) ≤ |(V : ℝ)| * |(D : ℝ)| := h_step_hyp_26468
        _ ≤ (cs * S * H1 ^ d) * (cs * S ^ (2 * d - 2)) := by
          apply mul_le_mul h_abs_hyp_88 h_step_hyp_52604 (abs_nonneg _); positivity
        _ = cs ^ 2 * S ^ (2 * d - 1) * H1 ^ d := by
          have : S ^ (2 * d - 1) = S * S ^ (2 * d - 2) := by
            rw [← pow_succ']; congr 1; omega
          rw [this]; ring
        _ ≤ cs ^ 2 * (ch * L) ^ (2 * d - 1) * (((d : ℝ) + 1) * H) ^ d := by gcongr
        _ = K * (L ^ (2 * d - 1) * H ^ d) := by rw [hK, mul_pow, mul_pow]; ring
        _ ≤ K * (L ^ (2 * d) * H ^ (2 * d)) := by
          have hK0 : 0 ≤ K := by positivity
          gcongr
          · omega
          · omega
        _ = K * (H * L) ^ (2 * d) := by rw [mul_pow]; ring
    have hr0 : 0 ≤ sum_mem_of_ideal_lem_10 (V * D) := by linarith [(h_integral_hyp_2 (V * D)).1]
    have hK0 : 0 ≤ K := by positivity
    have hHL : 0 ≤ H * L := by positivity
    calc sum_mem_of_ideal_lem_10 (V * D) ^ e ≤ (K * (H * L) ^ (2 * d)) ^ e := Real.rpow_le_rpow hr0 hbound he0.le
      _ = K ^ e * (H * L) ^ ε := by
        rw [Real.mul_rpow hK0 (pow_nonneg hHL _), ← Real.rpow_natCast, ← Real.rpow_mul hHL]
        congr 2
        rw [he]; push_cast; field_simp
  have hB0 : 0 ≤ max coreArithmeticDef_2398 0 := le_max_right _ _
  have h_le_hyp_13622 : 0 ≤ sum_mem_of_ideal_lem_10 V := by linarith [(h_integral_hyp_2 V).1]
  have hm0 : 0 ≤ min (sum_mem_of_ideal_lem_10 D) √|(D : ℝ)| * S ^ (d - 2) := by
    have : 0 ≤ min (sum_mem_of_ideal_lem_10 D) √|(D : ℝ)| := le_min (by linarith [(h_integral_hyp_2 D).1]) (Real.sqrt_nonneg _)
    positivity
  have h_step_hyp_16610 : 0 ≤ sum_mem_of_ideal_lem_10 (V * D) ^ e := Real.rpow_nonneg (by linarith [(h_integral_hyp_2 (V * D)).1]) _
  have hT' : H1 ^ (d - 2) ≤ max coreArithmeticDef_2398 0 * sum_mem_of_ideal_lem_10 V * (min (sum_mem_of_ideal_lem_10 D) √|(D : ℝ)| * S ^ (d - 2)) *
      sum_mem_of_ideal_lem_10 (V * D) ^ e := by
    calc H1 ^ (d - 2) ≤ coreArithmeticDef_2398 * sum_mem_of_ideal_lem_10 V * min (sum_mem_of_ideal_lem_10 D) √|(D : ℝ)| * S ^ (d - 2) * sum_mem_of_ideal_lem_10 (V * D) ^ e := hT
      _ = coreArithmeticDef_2398 * (sum_mem_of_ideal_lem_10 V * (min (sum_mem_of_ideal_lem_10 D) √|(D : ℝ)| * S ^ (d - 2)) * sum_mem_of_ideal_lem_10 (V * D) ^ e) := by ring
      _ ≤ max coreArithmeticDef_2398 0 * (sum_mem_of_ideal_lem_10 V * (min (sum_mem_of_ideal_lem_10 D) √|(D : ℝ)| * S ^ (d - 2)) * sum_mem_of_ideal_lem_10 (V * D) ^ e) := by
        gcongr
        exact le_max_left _ _
      _ = _ := by ring
  have h_ne_zero_hyp_280 : 0 ≤ H := by linarith
  calc H ^ (d - 2) ≤ (((d : ℝ) + 1) * H1) ^ (d - 2) := pow_le_pow_left₀ h_ne_zero_hyp_280 h_le_hyp_4650 _
    _ = ((d : ℝ) + 1) ^ (d - 2) * H1 ^ (d - 2) := mul_pow _ _ _
    _ ≤ ((d : ℝ) + 1) ^ (d - 2) * (max coreArithmeticDef_2398 0 * sum_mem_of_ideal_lem_10 V * (√cs * ch ^ (2 * d - 3) * L ^ (2 * d - 3)) *
        (K ^ e * (H * L) ^ ε)) := by
      gcongr ((d : ℝ) + 1) ^ (d - 2) * ?_
      exact hT'.trans (by gcongr)
    _ = ((d : ℝ) + 1) ^ (d - 2) * max coreArithmeticDef_2398 0 * (√cs * ch ^ (2 * d - 3)) * K ^ e * sum_mem_of_ideal_lem_10 V *
        L ^ (2 * d - 3) * (H * L) ^ ε := by ring

end Arithmetic2.MilnorWood.MatrixLinearNs110
