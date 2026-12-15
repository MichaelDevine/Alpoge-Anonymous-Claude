import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmeticLePart2

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)

theorem core_arithmetic_lt_lem_214 [CharZero F] {c : Fin 4 → F} (coeff_ne_zero_of_val_lem : ∀ i, c i ≠ 0) (e : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h_cont_hyp_126 : ∀ i j, i ≠ j → mvpoly_poly_coeff_ne_zero_lem D c i j ≠ 0) (hR : ArtinGaloisNs1284.CombinatoricsGraphNs72 D v δ c) {i j : Fin 4} (hi : i = 0 ∨ i = 1)
    (hj : j = 2 ∨ j = 3) (hmi : v (c i) = max (v (c 0)) (v (c 1))) (h_le_hyp_3750 : v (c j) = max (v (c 2)) (v (c 3))) :
    (∀ l, v (c l) * v (mvpoly_poly_coeff_ne_zero_lem D c 0 1) < v (c i) * IsCoreArithmeticLePred494 D v c) ∧
      v (c i) * v (mvpoly_poly_coeff_ne_zero_lem D c 2 3) < v (c j) * IsCoreArithmeticLePred494 D v c := by
  set E := IsCoreArithmeticLePred494 D v c with h_step_hyp_46612
  set N := norm_le_lem v c with h_step_hyp_57466
  have core_arithmetic_eq_lem_15176 : ∀ k, v (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (coeff_ne_zero_of_val_lem k)
  have hle := core_arithmetic_le_lem_2832 v c
  have hN : N ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (core_arithmetic_eq_lem_15176 0)) (hle 0))
  have val_fld_4070 : (0 : Γ) < N := zero_lt_iff.2 hN
  have hE : E ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (h_cont_hyp_126 0 1 (by decide))))
    (core_arithmetic_le_lem_6696 D v c 0 1))
  have h_step_hyp_8088 : N = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := core_arithmetic_eq_lem_22686 v c
  have e2 : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -e
  have U : (∀ l, v (c l) * v (mvpoly_poly_coeff_ne_zero_lem D c 0 1) < v (c i) * E) ∧ v (c i) * v (mvpoly_poly_coeff_ne_zero_lem D c 2 3) < v (c j) * E ∧
      v (mvpoly_poly_coeff_ne_zero_lem D c 0 1) < E ∧ v (mvpoly_poly_coeff_ne_zero_lem D c 2 3) < E := by
    unfold ArtinGaloisNs1284.CombinatoricsGraphNs72 at hR
    split_ifs at hR with hem
    · have h_step_hyp_58120 : max (v (c 0)) (v (c 1)) < N := (div_lt_one₀ val_fld_4070).1 (by simpa [ArtinGaloisNs1284.IsCoreArithmeticEqPred] using hem)
      have h_le_hyp_10670 : max (v (c 2)) (v (c 3)) = N := by
        rw [h_step_hyp_8088] at h_step_hyp_58120 ⊢
        rcases max_choice (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) with h | h
        · rw [h] at h_step_hyp_58120; exact absurd h_step_hyp_58120 (lt_irrefl _)
        · rw [h]
      have hbe : v (c 2 ^ 8 - c 3 ^ 8) < N ^ 8 := by
        rw [e2]
        refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_) <;> rw [map_pow] <;>
          exact pow_lt_pow_left₀ (lt_of_le_of_lt (by simp) h_step_hyp_58120) zero_le (by norm_num)
      obtain ⟨p2, core_arithmetic_ne_zero_lem_70⟩ := core_arithmetic_eq_lem_1498 v hN h_le_hyp_10670 hbe
      have hp := hR.1
      simp only [ArtinGaloisNs1284.suppCoeffSumDef_2, ArtinGaloisNs1284.IsCoreArithmeticEqPred, tensor_liouville_eq_lem, ← h_step_hyp_46612, ← h_step_hyp_57466] at hp
      have hp' : v (mvpoly_poly_coeff_ne_zero_lem D c 0 1) < max (v (c 0)) (v (c 1)) / N * E := by
        have := (div_lt_iff₀ (pow_pos val_fld_4070 2)).1 hp
        rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hN)] at this
        exact this
      have h_eq_hyp_1912 : N * (max (v (c 0)) (v (c 1)) / N * E) = max (v (c 0)) (v (c 1)) * E := by
        rw [div_eq_mul_inv]
        calc N * (max (v (c 0)) (v (c 1)) * N⁻¹ * E) = (N * N⁻¹) * (max (v (c 0)) (v (c 1)) * E) := by ac_rfl
          _ = _ := by rw [mul_inv_cancel₀ hN, one_mul]
      have h_step_hyp_35230 : v (mvpoly_poly_coeff_ne_zero_lem D c 0 1) < E := lt_of_lt_of_le hp'
        (mul_le_of_le_one_left zero_le ((div_le_one₀ val_fld_4070).2 h_step_hyp_58120.le))
      have h23 : N ^ 7 * v (mvpoly_poly_coeff_ne_zero_lem D c 2 3) ≤ max (v (c 0)) (v (c 1)) ^ 7 * E := by
        have hq := congrArg v (core_arithmetic_eq_lem_18384 D c e)
        rw [map_mul, map_pow, p2] at hq
        rw [hq]
        refine (v.map_sub _ _).trans (max_le ?_ ?_) <;> rw [map_mul, map_pow] <;>
          exact mul_le_mul' (pow_le_pow_left₀ zero_le (by simp) 7) (core_arithmetic_le_lem_6696 D v c _ _)
      have h_dvd_hyp_98 : max (v (c 0)) (v (c 1)) ^ 8 * E < N ^ 8 * E :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_step_hyp_58120 zero_le (by norm_num)) (zero_lt_iff.2 hE)
      refine ⟨fun l => ?_, ?_, h_step_hyp_35230, ?_⟩
      · rw [hmi]
        calc v (c l) * v (mvpoly_poly_coeff_ne_zero_lem D c 0 1) ≤ N * v (mvpoly_poly_coeff_ne_zero_lem D c 0 1) := mul_le_mul_of_nonneg_right (hle l) zero_le
          _ < N * (max (v (c 0)) (v (c 1)) / N * E) := core_arithmetic_le_lem_704 hN hp'
          _ = _ := h_eq_hyp_1912
      · rw [hmi, h_le_hyp_3750, h_le_hyp_10670]
        apply core_arithmetic_ne_zero_lem_748 (a := N ^ 7)
        calc N ^ 7 * (max (v (c 0)) (v (c 1)) * v (mvpoly_poly_coeff_ne_zero_lem D c 2 3))
            = max (v (c 0)) (v (c 1)) * (N ^ 7 * v (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) := mul_left_comm _ _ _
          _ ≤ max (v (c 0)) (v (c 1)) * (max (v (c 0)) (v (c 1)) ^ 7 * E) := core_arithmetic_le_lem_3632 h23
          _ = max (v (c 0)) (v (c 1)) ^ 8 * E := by rw [← mul_assoc, ← pow_succ']
          _ < N ^ 8 * E := h_dvd_hyp_98
          _ = N ^ 7 * (N * E) := by rw [pow_succ, mul_assoc]
      · apply core_arithmetic_ne_zero_lem_748 (a := N ^ 7)
        calc N ^ 7 * v (mvpoly_poly_coeff_ne_zero_lem D c 2 3) ≤ max (v (c 0)) (v (c 1)) ^ 7 * E := h23
          _ < N ^ 7 * E := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_step_hyp_58120 zero_le (by norm_num))
              (zero_lt_iff.2 hE)
    · obtain ⟨hac, hnb, hnn, -⟩ := hR
      have h_step_hyp_40066 : max (v (c 0)) (v (c 1)) = N := le_antisymm (max_le (hle 0) (hle 1))
        ((one_le_div₀ val_fld_4070).1 (not_lt.1 (by simpa [ArtinGaloisNs1284.IsCoreArithmeticEqPred] using hem)))
      have hA := core_arithmetic_eq_lem_22292 v c
      have h_step_hyp_3360 : max (v (c 2)) (v (c 3)) = N := by
        have := hac
        simp only [ArtinGaloisNs1284.IsCoreArithmeticEqPred, hA] at this
        have h' := (div_eq_one_iff_eq hN).1 this
        simpa [core_arithmetic_prop_lem_170] using h'
      have hbe : v (c 0 ^ 8 - c 1 ^ 8) < N ^ 8 := by
        simp only [ArtinGaloisNs1284.absDef, ArtinGaloisNs1284.artinGaloisDef_44] at hnb
        exact (div_lt_one₀ (pow_pos val_fld_4070 8)).1 hnb
      obtain ⟨p0, p1⟩ := core_arithmetic_eq_lem_1498 v hN h_step_hyp_40066 hbe
      obtain ⟨p2, core_arithmetic_ne_zero_lem_70⟩ := core_arithmetic_eq_lem_1498 v hN h_step_hyp_3360 (by rw [e2]; exact hbe)
      simp only [polynomial_rings_eq_lem_2, tensor_liouville_eq_lem, ← h_step_hyp_46612, ← h_step_hyp_57466] at hnn
      have hlt := (div_lt_div_iff_of_pos_right (pow_pos val_fld_4070 2)).1 hnn
      have h_step_hyp_40050 : v (mvpoly_poly_coeff_ne_zero_lem D c 0 1) < E := lt_of_le_of_lt (le_max_left _ _) hlt
      have h_step_hyp_8356 : v (mvpoly_poly_coeff_ne_zero_lem D c 2 3) < E := lt_of_le_of_lt (le_max_right _ _) hlt
      have hci : v (c i) = N := by rw [hmi, h_step_hyp_40066]
      have hcj : v (c j) = N := by rw [h_le_hyp_3750, h_step_hyp_3360]
      have core_arithmetic_eq_lem_7230 : ∀ l, v (c l) = N := fun l => by fin_cases l <;> assumption
      refine ⟨fun l => ?_, ?_, h_step_hyp_40050, h_step_hyp_8356⟩
      · rw [core_arithmetic_eq_lem_7230 l, hci]; exact core_arithmetic_le_lem_704 hN h_step_hyp_40050
      · rw [hci, hcj]; exact core_arithmetic_le_lem_704 hN h_step_hyp_8356
  exact ⟨U.1, U.2.1⟩

theorem core_arithmetic_eq_lem_7848 (b : Fin 4 → F) (k l : Fin 4) :
    mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 b) k l = mvpoly_poly_coeff_ne_zero_lem D b (![2, 3, 0, 1] k) (![2, 3, 0, 1] l) := by
  fin_cases k <;> fin_cases l <;> rfl

theorem core_arithmetic_eq_lem_24850 (b : Fin 4 → F) : IsCoreArithmeticLePred494 D v (core_arithmetic_prop_lem_170 b) = IsCoreArithmeticLePred494 D v b := by
  apply le_antisymm
  · obtain ⟨k, l, h⟩ := core_arithmetic_exists_lem_198 D v (core_arithmetic_prop_lem_170 b)
    rw [← h, core_arithmetic_eq_lem_7848]; exact core_arithmetic_le_lem_6696 D v b _ _
  · obtain ⟨k, l, h⟩ := core_arithmetic_exists_lem_198 D v b
    rw [← h]
    have e : ∀ m : Fin 4, ![2, 3, 0, 1] (![2, 3, 0, 1] m) = m := fun m => by fin_cases m <;> rfl
    have := core_arithmetic_le_lem_6696 D v (core_arithmetic_prop_lem_170 b) (![2, 3, 0, 1] k) (![2, 3, 0, 1] l)
    rwa [core_arithmetic_eq_lem_7848, e, e] at this

theorem core_arithmetic_eq_zero_lem_562 [CharZero F] {b : Fin 4 → F} (s : ArtinGaloisNs1284.CoreArithmeticOneNs D b) (side : Bool)
    (hR : ArtinGaloisNs1284.CombinatoricsGraphNs72 D v δ (ArtinGaloisNs1284.fourCycleEndpoints side b)) :
    (∀ i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → v (b i) = max (v (b 0)) (v (b 1)) →
      v (b j) = max (v (b 2)) (v (b 3)) → v (mvpoly_poly_coeff_ne_zero_lem D b i j) = IsCoreArithmeticLePred494 D v b) ∧
    max (v (b 2)) (v (b 3)) * v (mvpoly_poly_coeff_ne_zero_lem D b 0 1) < max (v (b 0)) (v (b 1)) * IsCoreArithmeticLePred494 D v b ∧
    max (v (b 0)) (v (b 1)) * v (mvpoly_poly_coeff_ne_zero_lem D b 2 3) < max (v (b 2)) (v (b 3)) * IsCoreArithmeticLePred494 D v b := by
  obtain ⟨e, coeff_ne_zero_of_val_lem, -, h_cont_hyp_126⟩ := s
  have tot_deg_le_lem_164 : ∃ i, (i = 0 ∨ i = 1) ∧ v (b i) = max (v (b 0)) (v (b 1)) := by
    rcases max_choice (v (b 0)) (v (b 1)) with h | h
    · exact ⟨0, Or.inl rfl, h.symm⟩
    · exact ⟨1, Or.inr rfl, h.symm⟩
  have matrixDef_140 : ∃ j, (j = 2 ∨ j = 3) ∧ v (b j) = max (v (b 2)) (v (b 3)) := by
    rcases max_choice (v (b 2)) (v (b 3)) with h | h
    · exact ⟨2, Or.inl rfl, h.symm⟩
    · exact ⟨3, Or.inr rfl, h.symm⟩
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390, h_coeff_ne_zero_hyp_8⟩ := tot_deg_le_lem_164
  obtain ⟨ideal_zmod_eventually_lem, hj0, h_step_hyp_7868⟩ := matrixDef_140
  cases side
  · have hs : ArtinGaloisNs1284.fourCycleEndpoints false b = b := by simp [ArtinGaloisNs1284.fourCycleEndpoints]
    rw [hs] at hR
    obtain ⟨PolynomialRingsNs994, PolynomialRingsNs2000⟩ := core_arithmetic_lt_lem_214 D v δ coeff_ne_zero_of_val_lem e h_cont_hyp_126 hR matrix_linear_eq_zero_lem_1390 hj0 h_coeff_ne_zero_hyp_8 h_step_hyp_7868
    refine ⟨fun i j hi hj hmi h_le_hyp_3750 => core_arithmetic_eq_lem_17178 D v δ coeff_ne_zero_of_val_lem e h_cont_hyp_126 hR hi hj hmi h_le_hyp_3750, ?_, ?_⟩
    · have := PolynomialRingsNs994 ideal_zmod_eventually_lem; rwa [h_step_hyp_7868, h_coeff_ne_zero_hyp_8] at this
    · rwa [h_coeff_ne_zero_hyp_8, h_step_hyp_7868] at PolynomialRingsNs2000
  · have hs : ArtinGaloisNs1284.fourCycleEndpoints true b = core_arithmetic_prop_lem_170 b := by simp [ArtinGaloisNs1284.fourCycleEndpoints]
    rw [hs] at hR
    have hne' : ∀ i, core_arithmetic_prop_lem_170 b i ≠ 0 := fun i => by fin_cases i <;> simp [core_arithmetic_prop_lem_170, coeff_ne_zero_of_val_lem]
    have e' : core_arithmetic_prop_lem_170 b 0 ^ 8 + core_arithmetic_prop_lem_170 b 3 ^ 8 = core_arithmetic_prop_lem_170 b 1 ^ 8 + core_arithmetic_prop_lem_170 b 2 ^ 8 := by
      simp [core_arithmetic_prop_lem_170]; linear_combination -e
    have h_eq_hyp_5114 : ∀ i j, i ≠ j → mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 b) i j ≠ 0 := fun i j hij => by
      rw [core_arithmetic_eq_lem_7848]; apply h_cont_hyp_126
      fin_cases i <;> fin_cases j <;> simp_all
    have h_ne_zero_hyp_1368 : core_arithmetic_prop_lem_170 b 0 = b 2 := rfl
    have hA1 : core_arithmetic_prop_lem_170 b 1 = b 3 := rfl
    have hA2 : core_arithmetic_prop_lem_170 b 2 = b 0 := rfl
    have val_fld_2980 : core_arithmetic_prop_lem_170 b 3 = b 1 := rfl
    have tr : ∀ i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → v (b i) = max (v (b 0)) (v (b 1)) →
        v (b j) = max (v (b 2)) (v (b 3)) → v (mvpoly_poly_coeff_ne_zero_lem D b i j) = IsCoreArithmeticLePred494 D v b := by
      intro i j hi hj hmi h_le_hyp_3750
      have key : ∀ i' j', (i' = 0 ∨ i' = 1) → (j' = 2 ∨ j' = 3) → core_arithmetic_prop_lem_170 b i' = b j → core_arithmetic_prop_lem_170 b j' = b i →
          mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 b) i' j' = -mvpoly_poly_coeff_ne_zero_lem D b i j := by
        intro i' j' hi' hj' h1 h2
        simp only [mvpoly_poly_coeff_ne_zero_lem, h1, h2]; ring
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      all_goals first
        | (have h := core_arithmetic_eq_lem_17178 D v δ hne' e' h_eq_hyp_5114 hR (i := 0) (j := 2) (Or.inl rfl) (Or.inl rfl)
              (by simpa [h_ne_zero_hyp_1368, hA1] using h_le_hyp_3750) (by simpa [hA2, val_fld_2980] using hmi)
           rw [key 0 2 (Or.inl rfl) (Or.inl rfl) rfl rfl, Valuation.map_neg, core_arithmetic_eq_lem_24850] at h; exact h)
        | (have h := core_arithmetic_eq_lem_17178 D v δ hne' e' h_eq_hyp_5114 hR (i := 0) (j := 3) (Or.inl rfl) (Or.inr rfl)
              (by simpa [h_ne_zero_hyp_1368, hA1] using h_le_hyp_3750) (by simpa [hA2, val_fld_2980] using hmi)
           rw [key 0 3 (Or.inl rfl) (Or.inr rfl) rfl rfl, Valuation.map_neg, core_arithmetic_eq_lem_24850] at h; exact h)
        | (have h := core_arithmetic_eq_lem_17178 D v δ hne' e' h_eq_hyp_5114 hR (i := 1) (j := 2) (Or.inr rfl) (Or.inl rfl)
              (by simpa [h_ne_zero_hyp_1368, hA1] using h_le_hyp_3750) (by simpa [hA2, val_fld_2980] using hmi)
           rw [key 1 2 (Or.inr rfl) (Or.inl rfl) rfl rfl, Valuation.map_neg, core_arithmetic_eq_lem_24850] at h; exact h)
        | (have h := core_arithmetic_eq_lem_17178 D v δ hne' e' h_eq_hyp_5114 hR (i := 1) (j := 3) (Or.inr rfl) (Or.inr rfl)
              (by simpa [h_ne_zero_hyp_1368, hA1] using h_le_hyp_3750) (by simpa [hA2, val_fld_2980] using hmi)
           rw [key 1 3 (Or.inr rfl) (Or.inr rfl) rfl rfl, Valuation.map_neg, core_arithmetic_eq_lem_24850] at h; exact h)
    refine ⟨tr, ?_, ?_⟩
    ·
      have h_exists_hyp_182 : ∃ i', (i' = 0 ∨ i' = 1) ∧ v (core_arithmetic_prop_lem_170 b i') = max (v (core_arithmetic_prop_lem_170 b 0)) (v (core_arithmetic_prop_lem_170 b 1)) := by
        rcases max_choice (v (b 2)) (v (b 3)) with h | h
        · exact ⟨0, Or.inl rfl, by simpa [h_ne_zero_hyp_1368, hA1] using h.symm⟩
        · exact ⟨1, Or.inr rfl, by simpa [h_ne_zero_hyp_1368, hA1] using h.symm⟩
      have h_step_hyp_23508 : ∃ j', (j' = 2 ∨ j' = 3) ∧ v (core_arithmetic_prop_lem_170 b j') = max (v (core_arithmetic_prop_lem_170 b 2)) (v (core_arithmetic_prop_lem_170 b 3)) := by
        rcases max_choice (v (b 0)) (v (b 1)) with h | h
        · exact ⟨2, Or.inl rfl, by simpa [hA2, val_fld_2980] using h.symm⟩
        · exact ⟨3, Or.inr rfl, by simpa [hA2, val_fld_2980] using h.symm⟩
      obtain ⟨i', hi', h1⟩ := h_exists_hyp_182
      obtain ⟨j', hj', h2⟩ := h_step_hyp_23508
      have PolynomialRingsNs2000 := (core_arithmetic_lt_lem_214 D v δ hne' e' h_eq_hyp_5114 hR hi' hj' h1 h2).2
      rw [h1, h2, core_arithmetic_eq_lem_24850, core_arithmetic_eq_lem_7848] at PolynomialRingsNs2000
      simpa [h_ne_zero_hyp_1368, hA1, hA2, val_fld_2980] using PolynomialRingsNs2000
    · have h_exists_hyp_182 : ∃ i', (i' = 0 ∨ i' = 1) ∧ v (core_arithmetic_prop_lem_170 b i') = max (v (core_arithmetic_prop_lem_170 b 0)) (v (core_arithmetic_prop_lem_170 b 1)) := by
        rcases max_choice (v (b 2)) (v (b 3)) with h | h
        · exact ⟨0, Or.inl rfl, by simpa [h_ne_zero_hyp_1368, hA1] using h.symm⟩
        · exact ⟨1, Or.inr rfl, by simpa [h_ne_zero_hyp_1368, hA1] using h.symm⟩
      have h_step_hyp_23508 : ∃ j', (j' = 2 ∨ j' = 3) ∧ v (core_arithmetic_prop_lem_170 b j') = max (v (core_arithmetic_prop_lem_170 b 2)) (v (core_arithmetic_prop_lem_170 b 3)) := by
        rcases max_choice (v (b 0)) (v (b 1)) with h | h
        · exact ⟨2, Or.inl rfl, by simpa [hA2, val_fld_2980] using h.symm⟩
        · exact ⟨3, Or.inr rfl, by simpa [hA2, val_fld_2980] using h.symm⟩
      obtain ⟨i', hi', h1⟩ := h_exists_hyp_182
      obtain ⟨j', hj', h2⟩ := h_step_hyp_23508
      have PolynomialRingsNs994 := (core_arithmetic_lt_lem_214 D v δ hne' e' h_eq_hyp_5114 hR hi' hj' h1 h2).1 j'
      rw [h1, h2, core_arithmetic_eq_lem_24850, core_arithmetic_eq_lem_7848] at PolynomialRingsNs994
      simpa [h_ne_zero_hyp_1368, hA1, hA2, val_fld_2980] using PolynomialRingsNs994

end
end Arithmetic2.ArtinGaloisNs780
