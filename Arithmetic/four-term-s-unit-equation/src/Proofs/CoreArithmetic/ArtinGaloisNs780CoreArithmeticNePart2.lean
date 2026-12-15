import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmeticLt
import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmetic1752
import Proofs.CoreArithmetic.ArtinGaloisNs780NormStruct6

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

theorem core_arithmetic_ne_zero_lem_570 (X m N : Γ) (hm : m ≠ 0) (hN : N ≠ 0) : X / N ^ 2 / (m / N) = X / (m * N) := by
  have hmN : m / N ≠ 0 := div_ne_zero hm hN
  apply mul_right_cancel₀ (mul_ne_zero hm hN)
  rw [div_mul_cancel₀ X (mul_ne_zero hm hN)]
  rw [show m * N = m / N * N ^ 2 by rw [pow_two, ← mul_assoc, div_mul_cancel₀ m hN]]
  rw [← mul_assoc, div_mul_cancel₀ _ hmN, div_mul_cancel₀ X (pow_ne_zero 2 hN)]

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)

theorem core_arithmetic_eq_lem_10754 [CharZero F] {b : Fin 4 → F} (s : ArtinGaloisNs1284.CoreArithmeticOneNs D b) (side : Bool)
    (hR : ArtinGaloisNs1284.CombinatoricsGraphNs72 D v δ (ArtinGaloisNs1284.fourCycleEndpoints side b)) {i j : Fin 4} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3)
    (hmi : v (b i) = max (v (b 0)) (v (b 1))) (h_le_hyp_3750 : v (b j) = max (v (b 2)) (v (b 3))) :
    IsCoreArithmeticLePred494 D v b = ArtinGaloisNs1284.sumDef_20 D v b * (max (v (b 0)) (v (b 1)) * max (v (b 2)) (v (b 3))) := by
  have core_arithmetic_eq_lem_15176 : ∀ k, v (b k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (s.ne k)
  have hm1 : max (v (b 0)) (v (b 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (core_arithmetic_eq_lem_15176 0)) (le_max_left _ _))
  have matrix_linear_eq_zero_lem_508 : max (v (b 2)) (v (b 3)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (core_arithmetic_eq_lem_15176 2)) (le_max_left _ _))
  have hN := core_arithmetic_eq_lem_22686 v b
  have val_fld_4070 : norm_le_lem v b ≠ 0 := by rw [hN]; exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hm1) (le_max_left _ _))
  have artin_galois_exists_of_submodule_matrix_lem : min (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) ≠ 0 := by
    rcases min_choice (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) with h | h <;> rw [h] <;> assumption
  rw [ArtinGaloisNs1284.sumDef_20, core_arithmetic_eq_lem_14694, matrix_linear_eq_of_mvpoly_poly_lem_4, core_arithmetic_ne_zero_lem_570 _ _ _ artin_galois_exists_of_submodule_matrix_lem val_fld_4070, hN, min_mul_max, div_mul_cancel₀ _ (mul_ne_zero hm1 matrix_linear_eq_zero_lem_508)]

theorem core_arithmetic_eq_lem_9856 [CharZero F] {b : Fin 4 → F} (s : ArtinGaloisNs1284.CoreArithmeticOneNs D b) (side : Bool)
    (hR : ArtinGaloisNs1284.CombinatoricsGraphNs72 D v δ (ArtinGaloisNs1284.fourCycleEndpoints side b)) {linear_recurrence_eq_lem_476 : K} {L : Γ} (hL : ArtinGaloisNs1284.sumDef_20 D v b = L)
    (hk : v (algebraMap K F linear_recurrence_eq_lem_476) = L) {i j : Fin 4} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3)
    (hmi : v (b i) = max (v (b 0)) (v (b 1))) (h_le_hyp_3750 : v (b j) = max (v (b 2)) (v (b 3))) :
    v (coreArithmeticDef_1752 D b linear_recurrence_eq_lem_476 i j) = 1 := by
  have core_arithmetic_eq_lem_15176 : ∀ k, v (b k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (s.ne k)
  have hE := core_arithmetic_eq_lem_10754 D v δ s side hR hi hj hmi h_le_hyp_3750
  have htop := (core_arithmetic_eq_zero_lem_562 D v δ s side hR).1 i j hi hj hmi h_le_hyp_3750
  have hm1 : max (v (b 0)) (v (b 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (core_arithmetic_eq_lem_15176 0)) (le_max_left _ _))
  have matrix_linear_eq_zero_lem_508 : max (v (b 2)) (v (b 3)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (core_arithmetic_eq_lem_15176 2)) (le_max_left _ _))
  have h_step_hyp_4904 : IsCoreArithmeticLePred494 D v b ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (s.core_arithmetic_exists_lem_1016 0 1 (by decide)))) (core_arithmetic_le_lem_6696 D v b 0 1))
  have h_ne_zero_hyp_1978 : ArtinGaloisNs1284.sumDef_20 D v b ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hE; exact h_step_hyp_4904 hE
  rw [coreArithmeticDef_1752, map_div₀, map_mul, map_mul, core_arithmetic_eq_lem_19642 D v b j i, htop, hE, hmi, h_le_hyp_3750, hk, ← hL,
    mul_comm (ArtinGaloisNs1284.sumDef_20 D v b)]
  exact div_self (mul_ne_zero (mul_ne_zero hm1 matrix_linear_eq_zero_lem_508) h_ne_zero_hyp_1978)


theorem core_arithmetic_prop_lem_888 [CharZero F] {b : Fin 4 → F} (s : ArtinGaloisNs1284.CoreArithmeticOneNs D b) (side : Bool)
    (hR : ArtinGaloisNs1284.CombinatoricsGraphNs72 D v δ (ArtinGaloisNs1284.fourCycleEndpoints side b)) {linear_recurrence_eq_lem_476 : K} {L : Γ} (hL : ArtinGaloisNs1284.sumDef_20 D v b = L)
    (hk : v (algebraMap K F linear_recurrence_eq_lem_476) = L) {i j i' j' : Fin 4} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3)
    (hi' : i' = 0 ∨ i' = 1) (hj' : j' = 2 ∨ j' = 3)
    (hmi : v (b i) = max (v (b 0)) (v (b 1))) (h_le_hyp_3750 : v (b j) = max (v (b 2)) (v (b 3)))
    (h_exists_hyp_182 : v (b i') = max (v (b 0)) (v (b 1))) (h_step_hyp_23508 : v (b j') = max (v (b 2)) (v (b 3))) :
    v (coreArithmeticDef_1752 D b linear_recurrence_eq_lem_476 i j - coreArithmeticDef_1752 D b linear_recurrence_eq_lem_476 i' j') < 1 := by
  have core_arithmetic_eq_lem_15176 : ∀ k, v (b k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (s.ne k)
  have hE := core_arithmetic_eq_lem_10754 D v δ s side hR hi hj hmi h_le_hyp_3750
  rw [hL] at hE
  obtain ⟨-, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := core_arithmetic_eq_zero_lem_562 D v δ s side hR
  have hm1 : max (v (b 0)) (v (b 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (core_arithmetic_eq_lem_15176 0)) (le_max_left _ _))
  have matrix_linear_eq_zero_lem_508 : max (v (b 2)) (v (b 3)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (core_arithmetic_eq_lem_15176 2)) (le_max_left _ _))
  have h_step_hyp_4904 : IsCoreArithmeticLePred494 D v b ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (s.core_arithmetic_exists_lem_1016 0 1 (by decide)))) (core_arithmetic_le_lem_6696 D v b 0 1))
  have h_le_hyp_4022 : L ≠ 0 := by intro h0; rw [h0, zero_mul] at hE; exact h_step_hyp_4904 hE
  have core_arithmetic_exists_lem_758 : algebraMap K F linear_recurrence_eq_lem_476 ≠ 0 := by
    intro h0; rw [h0, map_zero] at hk; exact h_le_hyp_4022 hk.symm
  have e : coreArithmeticDef_1752 D b linear_recurrence_eq_lem_476 i j - coreArithmeticDef_1752 D b linear_recurrence_eq_lem_476 i' j' =
      mvpoly_poly_coeff_ne_zero_lem D b i' i / (b i * b i' * algebraMap K F linear_recurrence_eq_lem_476) - mvpoly_poly_coeff_ne_zero_lem D b j' j / (b j * b j' * algebraMap K F linear_recurrence_eq_lem_476) := by
    have h1 := s.ne i
    have h2 := s.ne j
    have h3 := s.ne i'
    have h4 := s.ne j'
    simp only [coreArithmeticDef_1752, mvpoly_poly_coeff_ne_zero_lem]
    field_simp
    ring
  rw [e]
  refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_)
  · by_cases hii : i' = i
    · rw [hii]; simp [mvpoly_poly_coeff_ne_zero_lem]
    have hp : v (mvpoly_poly_coeff_ne_zero_lem D b i' i) = v (mvpoly_poly_coeff_ne_zero_lem D b 0 1) := by
      rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl
      · exact absurd rfl hii
      · exact core_arithmetic_eq_lem_19642 D v b 1 0
      · rfl
      · exact absurd rfl hii
    rw [map_div₀, map_mul, map_mul, hp, hmi, h_exists_hyp_182, hk]
    apply (div_lt_one₀ (zero_lt_iff.2 (mul_ne_zero (mul_ne_zero hm1 hm1) h_le_hyp_4022))).2
    apply core_arithmetic_ne_zero_lem_748 (a := max (v (b 2)) (v (b 3)))
    calc max (v (b 2)) (v (b 3)) * v (mvpoly_poly_coeff_ne_zero_lem D b 0 1) < max (v (b 0)) (v (b 1)) * IsCoreArithmeticLePred494 D v b := matrix_linear_mem_lem_1776
      _ = max (v (b 2)) (v (b 3)) * (max (v (b 0)) (v (b 1)) * max (v (b 0)) (v (b 1)) * L) := by
        rw [hE]; ac_rfl
  · by_cases h_step_hyp_38906 : j' = j
    · rw [h_step_hyp_38906]; simp [mvpoly_poly_coeff_ne_zero_lem]
    have hp : v (mvpoly_poly_coeff_ne_zero_lem D b j' j) = v (mvpoly_poly_coeff_ne_zero_lem D b 2 3) := by
      rcases hj with rfl | rfl <;> rcases hj' with rfl | rfl
      · exact absurd rfl h_step_hyp_38906
      · exact core_arithmetic_eq_lem_19642 D v b 3 2
      · rfl
      · exact absurd rfl h_step_hyp_38906
    rw [map_div₀, map_mul, map_mul, hp, h_le_hyp_3750, h_step_hyp_23508, hk]
    apply (div_lt_one₀ (zero_lt_iff.2 (mul_ne_zero (mul_ne_zero matrix_linear_eq_zero_lem_508 matrix_linear_eq_zero_lem_508) h_le_hyp_4022))).2
    apply core_arithmetic_ne_zero_lem_748 (a := max (v (b 0)) (v (b 1)))
    calc max (v (b 0)) (v (b 1)) * v (mvpoly_poly_coeff_ne_zero_lem D b 2 3) < max (v (b 2)) (v (b 3)) * IsCoreArithmeticLePred494 D v b := matrix_linear_ne_zero_lem_38
      _ = max (v (b 0)) (v (b 1)) * (max (v (b 2)) (v (b 3)) * max (v (b 2)) (v (b 3)) * L) := by
        rw [hE]; ac_rfl

end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem core_arithmetic_eq_lem_11854 (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (c : K) :
    S.w d (algebraMap K F c) = S.polynomial_rings_lt_lem_158 (algebraMap K F c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have h0 : algebraMap K F c ≠ 0 := (map_ne_zero _).2 hc
  have n1 : S.w d (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  have polynomial_rings_not_lem_24 : S.polynomial_rings_lt_lem_158 (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  apply le_antisymm
  · rw [artin_galois_le_of_val_lem n1 polynomial_rings_not_lem_24]; exact Or.inr ⟨S.size d _, by rw [S.prop_fld_810, S.const d c]⟩
  · rw [artin_galois_le_of_val_lem polynomial_rings_not_lem_24 n1]; exact Or.inr ⟨(S.size d _).symm, by rw [S.prop_fld_810, S.const d c]⟩

theorem core_arithmetic_le_lem_5306 (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (b : Fin 4 → F) {i : Fin 4} (k : Fin 4)
    (h : S.w d (b i) = max (S.w d (b k)) (S.w d (b i)) ∨ S.w d (b i) = max (S.w d (b i)) (S.w d (b k))) :
    S.polynomial_rings_lt_lem_158 (b k) ≤ S.polynomial_rings_lt_lem_158 (b i) := by
  apply abs_ne_zero_lem_330 S d
  rcases h with h | h
  · rw [h]; exact le_max_left _ _
  · rw [h]; exact le_max_right _ _

end

theorem core_arithmetic_eq_lem_25310 : CoreArithmeticNs3856.NormStruct6 := by
  intro K F _ _ _ _ _ _ D S b X L linear_recurrence_eq_lem_476 s hN _ hF hSt hk
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨-, -, hF0, h_diff_hyp_104⟩ := hF
  obtain ⟨h_le_hyp_4022, h_eq_hyp_5348, -⟩ := hSt
  have abs_exists_lem_270 : ∀ d, S.w d (algebraMap K F linear_recurrence_eq_lem_476) = L := fun d => by rw [core_arithmetic_eq_lem_11854, hk]
  obtain ⟨⟨s0, h_step_hyp_14068, -⟩, -⟩ := hF0
  have h_step_hyp_33862 : ∀ d, ∃ sd, ArtinGaloisNs1284.CombinatoricsGraphNs72 D (S.w d) (S.δ d) (ArtinGaloisNs1284.fourCycleEndpoints sd b) := fun d => by
    obtain ⟨⟨sd, h_step_hyp_33862, -⟩, -⟩ := h_diff_hyp_104 d
    exact ⟨sd, h_step_hyp_33862⟩
  have ex : ∀ w : Valuation F Γ, ∃ i j, (i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3) ∧
      w (b i) = max (w (b 0)) (w (b 1)) ∧ w (b j) = max (w (b 2)) (w (b 3)) := by
    intro w
    obtain ⟨i, hi, hmi⟩ : ∃ i : Fin 4, (i = 0 ∨ i = 1) ∧ w (b i) = max (w (b 0)) (w (b 1)) := by
      rcases max_choice (w (b 0)) (w (b 1)) with h | h
      · exact ⟨0, Or.inl rfl, h.symm⟩
      · exact ⟨1, Or.inr rfl, h.symm⟩
    obtain ⟨j, hj, h_le_hyp_3750⟩ : ∃ j : Fin 4, (j = 2 ∨ j = 3) ∧ w (b j) = max (w (b 2)) (w (b 3)) := by
      rcases max_choice (w (b 2)) (w (b 3)) with h | h
      · exact ⟨2, Or.inl rfl, h.symm⟩
      · exact ⟨3, Or.inr rfl, h.symm⟩
    exact ⟨i, j, hi, hj, hmi, h_le_hyp_3750⟩
  have up : ∀ d i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → S.w d (b i) = max (S.w d (b 0)) (S.w d (b 1)) →
      S.w d (b j) = max (S.w d (b 2)) (S.w d (b 3)) →
      S.polynomial_rings_lt_lem_158 (b i) = max (S.polynomial_rings_lt_lem_158 (b 0)) (S.polynomial_rings_lt_lem_158 (b 1)) ∧ S.polynomial_rings_lt_lem_158 (b j) = max (S.polynomial_rings_lt_lem_158 (b 2)) (S.polynomial_rings_lt_lem_158 (b 3)) := by
    intro d i j hi hj hmi h_le_hyp_3750
    constructor
    · have a0 : S.polynomial_rings_lt_lem_158 (b 0) ≤ S.polynomial_rings_lt_lem_158 (b i) := abs_ne_zero_lem_330 S d (by rw [hmi]; exact le_max_left _ _)
      have a1 : S.polynomial_rings_lt_lem_158 (b 1) ≤ S.polynomial_rings_lt_lem_158 (b i) := abs_ne_zero_lem_330 S d (by rw [hmi]; exact le_max_right _ _)
      apply le_antisymm _ (max_le a0 a1)
      rcases hi with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    · have a2 : S.polynomial_rings_lt_lem_158 (b 2) ≤ S.polynomial_rings_lt_lem_158 (b j) := abs_ne_zero_lem_330 S d (by rw [h_le_hyp_3750]; exact le_max_left _ _)
      have a3 : S.polynomial_rings_lt_lem_158 (b 3) ≤ S.polynomial_rings_lt_lem_158 (b j) := abs_ne_zero_lem_330 S d (by rw [h_le_hyp_3750]; exact le_max_right _ _)
      apply le_antisymm _ (max_le a2 a3)
      rcases hj with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
  obtain ⟨i0, ideal_zmod_eventually_lem, matrix_linear_eq_zero_lem_1390, hj0, h_coeff_ne_zero_hyp_8, h_step_hyp_7868⟩ := ex S.polynomial_rings_lt_lem_158
  have matrixLinearDef_936 : S.polynomial_rings_lt_lem_158 (coreArithmeticDef_1752 D b linear_recurrence_eq_lem_476 i0 ideal_zmod_eventually_lem) = 1 := core_arithmetic_eq_lem_9856 D S.polynomial_rings_lt_lem_158 S.δ0 s s0 h_step_hyp_14068 h_le_hyp_4022 hk matrix_linear_eq_zero_lem_1390 hj0 h_coeff_ne_zero_hyp_8 h_step_hyp_7868
  have tac_step_4 : ∀ d, S.w d (coreArithmeticDef_1752 D b linear_recurrence_eq_lem_476 i0 ideal_zmod_eventually_lem) ≤ 1 := by
    intro d
    obtain ⟨i, j, hi, hj, hmi, h_le_hyp_3750⟩ := ex (S.w d)
    obtain ⟨sd, hR⟩ := h_step_hyp_33862 d
    obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := up d i j hi hj hmi h_le_hyp_3750
    have h1 : S.w d (coreArithmeticDef_1752 D b linear_recurrence_eq_lem_476 i j) = 1 := core_arithmetic_eq_lem_9856 D (S.w d) (S.δ d) s sd hR (h_eq_hyp_5348 d) (abs_exists_lem_270 d) hi hj hmi h_le_hyp_3750
    have h2 : S.w d (coreArithmeticDef_1752 D b linear_recurrence_eq_lem_476 i0 ideal_zmod_eventually_lem - coreArithmeticDef_1752 D b linear_recurrence_eq_lem_476 i j) < 1 :=
      core_arithmetic_lt_lem_446 S d (core_arithmetic_prop_lem_888 D S.polynomial_rings_lt_lem_158 S.δ0 s s0 h_step_hyp_14068 h_le_hyp_4022 hk matrix_linear_eq_zero_lem_1390 hj0 hi hj h_coeff_ne_zero_hyp_8 h_step_hyp_7868 u1 core_arithmetic_eq_lem_20322)
    calc S.w d (coreArithmeticDef_1752 D b linear_recurrence_eq_lem_476 i0 ideal_zmod_eventually_lem) = S.w d ((coreArithmeticDef_1752 D b linear_recurrence_eq_lem_476 i0 ideal_zmod_eventually_lem - coreArithmeticDef_1752 D b linear_recurrence_eq_lem_476 i j) + coreArithmeticDef_1752 D b linear_recurrence_eq_lem_476 i j) := by
          rw [sub_add_cancel]
      _ ≤ max (S.w d (coreArithmeticDef_1752 D b linear_recurrence_eq_lem_476 i0 ideal_zmod_eventually_lem - coreArithmeticDef_1752 D b linear_recurrence_eq_lem_476 i j)) (S.w d (coreArithmeticDef_1752 D b linear_recurrence_eq_lem_476 i j)) := (S.w d).map_add _ _
      _ ≤ 1 := max_le h2.le h1.le
  obtain ⟨c, hc⟩ := S.regular _ tac_step_4
  have hc1 : S.polynomial_rings_lt_lem_158 (algebraMap K F c) = 1 := by
    have e2 : algebraMap K F c = coreArithmeticDef_1752 D b linear_recurrence_eq_lem_476 i0 ideal_zmod_eventually_lem - (coreArithmeticDef_1752 D b linear_recurrence_eq_lem_476 i0 ideal_zmod_eventually_lem - algebraMap K F c) := by ring
    rw [e2, Valuation.map_sub_eq_of_lt_left S.polynomial_rings_lt_lem_158 (by rw [matrixLinearDef_936]; exact hc), matrixLinearDef_936]
  have core_arithmetic_mem_lem_832 : ‖c‖ = 1 := by
    have a := (hN c 1).1 (by rw [hc1, map_one, map_one])
    have b' := (hN 1 c).1 (by rw [hc1, map_one, map_one])
    simp at a b'
    exact le_antisymm a b'
  have abs_prod_exists_lem_2 : IsCoreArithmeticEqZeroPred42 D b linear_recurrence_eq_lem_476 c S.polynomial_rings_lt_lem_158 := by
    intro i j hi hj hmi h_le_hyp_3750
    have h2 := core_arithmetic_prop_lem_888 D S.polynomial_rings_lt_lem_158 S.δ0 s s0 h_step_hyp_14068 h_le_hyp_4022 hk hi hj matrix_linear_eq_zero_lem_1390 hj0 hmi h_le_hyp_3750 h_coeff_ne_zero_hyp_8 h_step_hyp_7868
    calc S.polynomial_rings_lt_lem_158 (coreArithmeticDef_1752 D b linear_recurrence_eq_lem_476 i j - algebraMap K F c)
        = S.polynomial_rings_lt_lem_158 ((coreArithmeticDef_1752 D b linear_recurrence_eq_lem_476 i j - coreArithmeticDef_1752 D b linear_recurrence_eq_lem_476 i0 ideal_zmod_eventually_lem) + (coreArithmeticDef_1752 D b linear_recurrence_eq_lem_476 i0 ideal_zmod_eventually_lem - algebraMap K F c)) := by ring_nf
      _ ≤ max _ _ := S.polynomial_rings_lt_lem_158.map_add _ _
      _ < 1 := max_lt h2 hc
  refine ⟨c, core_arithmetic_mem_lem_832, abs_prod_exists_lem_2, fun d i j hi hj hmi h_le_hyp_3750 => ?_⟩
  obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := up d i j hi hj hmi h_le_hyp_3750
  exact core_arithmetic_lt_lem_446 S d (abs_prod_exists_lem_2 i j hi hj u1 core_arithmetic_eq_lem_20322)

end Arithmetic2.ArtinGaloisNs780
