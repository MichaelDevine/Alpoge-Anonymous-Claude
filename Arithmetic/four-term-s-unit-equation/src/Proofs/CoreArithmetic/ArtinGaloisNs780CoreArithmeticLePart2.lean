import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmeticEqPart8

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

theorem core_arithmetic_le_lem_5808 {a b c : Γ} (ha : a ≠ 0) (h : a * b ≤ a * c) : b ≤ c := by
  have := mul_le_mul_of_nonneg_left h (zero_le : (0 : Γ) ≤ a⁻¹)
  rwa [inv_mul_cancel_left₀ ha, inv_mul_cancel_left₀ ha] at this

theorem core_arithmetic_le_lem_704 {a b c : Γ} (ha : a ≠ 0) (h : b < c) : a * b < a * c :=
  mul_lt_mul_of_pos_left h (zero_lt_iff.2 ha)

theorem core_arithmetic_le_lem_3632 {a b c : Γ} (h : b ≤ c) : a * b ≤ a * c := mul_le_mul_of_nonneg_left h (zero_le : (0 : Γ) ≤ a)

section
variable {F : Type} [Field F] (v : Valuation F Γ)

theorem core_arithmetic_eq_lem_22686 (c : Fin 4 → F) : norm_le_lem v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := core_arithmetic_exists_lem_402 v c
    rw [← hi]
    fin_cases i <;> simp
  · exact max_le (max_le (core_arithmetic_le_lem_2832 v c 0) (core_arithmetic_le_lem_2832 v c 1)) (max_le (core_arithmetic_le_lem_2832 v c 2) (core_arithmetic_le_lem_2832 v c 3))

theorem abs_le_lem_2286 {x y : F} {T : Γ} (h : T ≤ v (x + y)) (hy : v y < T) : T ≤ v x := by
  rcases le_max_iff.1 (h.trans (v.map_add x y)) with h1 | h1
  · exact h1
  · exact absurd h1 (not_le.2 hy)

end


section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)

theorem core_arithmetic_le_lem_1000 {x y : F} {T : Γ} (h : T ≤ v (x + y)) (hx : v x < T) : T ≤ v y := by
  rw [add_comm] at h; exact abs_le_lem_2286 v h hx

theorem core_arithmetic_ne_zero_lem_748 {a b c : Γ} (h : a * b < a * c) : b < c :=
  not_le.1 fun h' => absurd h (not_lt.2 (core_arithmetic_le_lem_3632 h'))

theorem core_arithmetic_eq_lem_17178 [CharZero F] {c : Fin 4 → F} (coeff_ne_zero_of_val_lem : ∀ i, c i ≠ 0) (e : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h_cont_hyp_126 : ∀ i j, i ≠ j → mvpoly_poly_coeff_ne_zero_lem D c i j ≠ 0) (hR : ArtinGaloisNs1284.CombinatoricsGraphNs72 D v δ c) {i j : Fin 4} (hi : i = 0 ∨ i = 1)
    (hj : j = 2 ∨ j = 3) (hmi : v (c i) = max (v (c 0)) (v (c 1))) (h_le_hyp_3750 : v (c j) = max (v (c 2)) (v (c 3))) :
    v (mvpoly_poly_coeff_ne_zero_lem D c i j) = IsCoreArithmeticLePred494 D v c := by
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
  obtain ⟨PolynomialRingsNs994, PolynomialRingsNs2000, h_step_hyp_40050, h_step_hyp_8356⟩ := U
  have val_fld_2826 : ∀ k l, v (mvpoly_poly_coeff_ne_zero_lem D c k l) ≤ E := fun k l => core_arithmetic_le_lem_6696 D v c k l
  have hki : ∀ k, (k = 0 ∨ k = 1) → v (c k) ≤ v (c i) := fun k hk => by
    rw [hmi]; rcases hk with rfl | rfl; exacts [le_max_left _ _, le_max_right _ _]
  have hlj : ∀ l, (l = 2 ∨ l = 3) → v (c l) ≤ v (c j) := fun l hl => by
    rw [h_le_hyp_3750]; rcases hl with rfl | rfl; exacts [le_max_left _ _, le_max_right _ _]
  have S1 : ∀ k l, (k = 0 ∨ k = 1) → v (mvpoly_poly_coeff_ne_zero_lem D c k l) = E → v (mvpoly_poly_coeff_ne_zero_lem D c i l) = E := by
    intro k l hk artin_galois_exists_lem_838
    by_cases hki' : k = i
    · rw [← hki']; exact artin_galois_exists_lem_838
    have hp : v (mvpoly_poly_coeff_ne_zero_lem D c k i) = v (mvpoly_poly_coeff_ne_zero_lem D c 0 1) := by
      rcases hk with rfl | rfl <;> rcases hi with rfl | rfl
      · exact absurd rfl hki'
      · rfl
      · exact core_arithmetic_eq_lem_19642 D v c 1 0
      · exact absurd rfl hki'
    have h1 : v (c i) * E ≤ v (c k * mvpoly_poly_coeff_ne_zero_lem D c i l + c l * mvpoly_poly_coeff_ne_zero_lem D c k i) := by
      rw [← core_arithmetic_eq_lem_20610 D c k l i, map_mul, artin_galois_exists_lem_838]
    have h2 : v (c l * mvpoly_poly_coeff_ne_zero_lem D c k i) < v (c i) * E := by rw [map_mul, hp]; exact PolynomialRingsNs994 l
    have h3 := abs_le_lem_2286 v h1 h2
    rw [map_mul] at h3
    have h4 : v (c i) * E ≤ v (c i) * v (mvpoly_poly_coeff_ne_zero_lem D c i l) :=
      h3.trans (mul_le_mul_of_nonneg_right (hki k hk) zero_le)
    exact le_antisymm (val_fld_2826 _ _) (core_arithmetic_le_lem_5808 (core_arithmetic_eq_lem_15176 i) h4)
  have CoreArithmeticNs2740 : ∀ l, (l = 2 ∨ l = 3) → v (mvpoly_poly_coeff_ne_zero_lem D c i l) = E → v (mvpoly_poly_coeff_ne_zero_lem D c i j) = E := by
    intro l hl artin_galois_eq_lem_4524
    by_cases h_step_hyp_26434 : l = j
    · rw [← h_step_hyp_26434]; exact artin_galois_eq_lem_4524
    have hp : v (mvpoly_poly_coeff_ne_zero_lem D c j l) = v (mvpoly_poly_coeff_ne_zero_lem D c 2 3) := by
      rcases hl with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl h_step_hyp_26434
      · exact core_arithmetic_eq_lem_19642 D v c 3 2
      · rfl
      · exact absurd rfl h_step_hyp_26434
    have h1 : v (c j) * E ≤ v (c i * mvpoly_poly_coeff_ne_zero_lem D c j l + c l * mvpoly_poly_coeff_ne_zero_lem D c i j) := by
      rw [← core_arithmetic_eq_lem_20610 D c i l j, map_mul, artin_galois_eq_lem_4524]
    have h2 : v (c i * mvpoly_poly_coeff_ne_zero_lem D c j l) < v (c j) * E := by rw [map_mul, hp]; exact PolynomialRingsNs2000
    have h3 := core_arithmetic_le_lem_1000 v h1 h2
    rw [map_mul] at h3
    have h4 : v (c j) * E ≤ v (c j) * v (mvpoly_poly_coeff_ne_zero_lem D c i j) :=
      h3.trans (mul_le_mul_of_nonneg_right (hlj l hl) zero_le)
    exact le_antisymm (val_fld_2826 _ _) (core_arithmetic_le_lem_5808 (core_arithmetic_eq_lem_15176 j) h4)
  have key : ∀ k l, (k = 0 ∨ k = 1) → (l = 2 ∨ l = 3) → v (mvpoly_poly_coeff_ne_zero_lem D c k l) = E → v (mvpoly_poly_coeff_ne_zero_lem D c i j) = E :=
    fun k l hk hl h => CoreArithmeticNs2740 l hl (S1 k l hk h)
  have hdiag : ∀ k, v (mvpoly_poly_coeff_ne_zero_lem D c k k) = 0 := fun k => by simp [mvpoly_poly_coeff_ne_zero_lem]
  obtain ⟨k, l, artin_galois_exists_lem_838⟩ := core_arithmetic_exists_lem_198 D v c
  have h_le_hyp_14932 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  have h_lt_hyp_74 : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by fin_cases l <;> simp
  rcases h_le_hyp_14932 with rfl | rfl | rfl | rfl <;> rcases h_lt_hyp_74 with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd (artin_galois_exists_lem_838.symm.trans (hdiag _)) hE
    | exact key _ _ (by decide) (by decide) artin_galois_exists_lem_838
    | exact key _ _ (by decide) (by decide) ((core_arithmetic_eq_lem_19642 D v c _ _).symm.trans artin_galois_exists_lem_838)
    | exact absurd artin_galois_exists_lem_838 (ne_of_lt h_step_hyp_40050)
    | exact absurd artin_galois_exists_lem_838 (ne_of_lt h_step_hyp_8356)
    | exact absurd ((core_arithmetic_eq_lem_19642 D v c _ _).symm.trans artin_galois_exists_lem_838) (ne_of_lt h_step_hyp_40050)
    | exact absurd ((core_arithmetic_eq_lem_19642 D v c _ _).symm.trans artin_galois_exists_lem_838) (ne_of_lt h_step_hyp_8356)

end
end Arithmetic2.ArtinGaloisNs780
