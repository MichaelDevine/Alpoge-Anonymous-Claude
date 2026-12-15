import Proofs.CoreArithmetic.ArtinGaloisNs780AbsEqZero

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

theorem abs_eq_lem_1104 (y N : Γ) : y * N ^ 9 = N * y * (N * N * N * N) ^ 2 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem abs_ne_zero_lem_6 (N : Γ) : N * N * N * N = N * N ^ 3 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem matrix_linear_le_lem_768 {a b c : Γ} (h : a * c ≤ b * c) (hc : c ≠ 0) : a ≤ b := by
  have h2 := mul_le_mul' h (le_refl c⁻¹)
  rwa [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at h2

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

theorem matrix_det_eq_lem_60 (a c : Fin 4 → F) :
    mvpolyPolyMvpolyDef D a c 1 = Matrix.det !![a 0, D (a 0), c 0; a 2, D (a 2), c 2; a 3, D (a 3), c 3] := by
  unfold mvpolyPolyMvpolyDef; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem matrix_linear_eq_lem_296 (x y : Fin 4 → F) :
    mvpolyPolyMvpolyDef D ![x 1, x 0, x 3, x 2] ![y 1, y 0, y 3, y 2] 0 = -mvpolyPolyMvpolyDef D x y 1 := by
  rw [matrix_det_eq_lem_244, matrix_det_eq_lem_60]; simp [Matrix.det_fin_three] <;> ring
theorem matrix_linear_eq_zero_lem_74 (δ : F → F) (b : Fin 4 → F) : ArtinGaloisNs1284.polynomial_rings_eq_lem D δ (ArtinGaloisNs1284.coreArithmeticDef_182 1 b) 0 = -ArtinGaloisNs1284.polynomial_rings_eq_lem D δ b 1 := by
  show 4 * mvpolyPolyMvpolyDef D ![b 1, b 0, b 3, b 2] (δ ∘ ![b 1, b 0, b 3, b 2]) 0 = -(4 * mvpolyPolyMvpolyDef D b (δ ∘ b) 1)
  rw [matrix_linear_eq_lem_13702 δ b 1 0 3 2, matrix_linear_eq_lem_296]; ring

theorem matrix_linear_eq_zero_lem_312 (δ : F → F) (a : Fin 4 → F) :
    a 0 * ArtinGaloisNs1284.polynomial_rings_eq_lem D δ a 0 - a 1 * ArtinGaloisNs1284.polynomial_rings_eq_lem D δ a 1 + a 2 * ArtinGaloisNs1284.polynomial_rings_eq_lem D δ a 2 - a 3 * ArtinGaloisNs1284.polynomial_rings_eq_lem D δ a 3 = 0 := by
  simp only [ArtinGaloisNs1284.polynomial_rings_eq_lem]
  rw [matrix_det_eq_lem_244, matrix_det_eq_lem_60, matrix_det_eq_lem_204, matrix_det_eq_lem_200]
  simp [Matrix.det_fin_three] <;> ring

theorem matrix_linear_eq_lem_11256 (a : Fin 4 → F) {i j : Fin 4} (hi : a i ≠ 0) (hj : a j ≠ 0) :
    la D a i j = D (a j) / a j - D (a i) / a i := by
  unfold la mvpoly_poly_coeff_ne_zero_lem
  first
  | (field_simp; ring)
  | field_simp
  | (rw [div_sub_div _ _ hj hi]; congr 1 <;> ring)

theorem matrix_linear_le_lem_2064 (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ) (h : ∀ i, w (c i) = N) : norm_le_lem w c = N := by
  apply le_antisymm
  · show (Finset.univ.sup fun i => w (c i)) ≤ N
    exact Finset.sup_le fun i _ => (h i).le
  · calc N = w (c 0) := (h 0).symm
      _ ≤ norm_le_lem w c := core_arithmetic_le_lem_2832 w c 0
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem matrix_linear_le_lem_1912 [CharZero F] (w : Valuation F Γ) (δ : F → F) {a : Fin 4 → F} {ζ : F} {X : Γ}
    (h2 : w 2 < 1) (hz : ζ ^ 8 = -1) (s : ArtinGaloisNs1284.CoreArithmeticOneNs D a) (hO : ArtinGaloisNs1284.CoreArithmeticNs96 D w δ a ζ X)
    (hu' : ∀ i, w (a i) = norm_le_lem w a) :
    ArtinGaloisNs1284.matrix_linear_ne_zero_lem_760 D w δ a ≤ tensor_liouville_eq_lem D w a ∧ tensor_liouville_eq_lem D w a ^ 2 = X ∧ w ((la D a 0 1 + la D a 2 3) ^ 2) ≤ w 2 * X := by
  obtain ⟨hc, -⟩ := core_arithmetic_le_lem_4978 w δ h2 hz s hO
  obtain ⟨hnR, hxi, abs_exists_lem_488⟩ := hO
  have hnc : ¬ ∃ q, ArtinGaloisNs1284.IsCoreArithmeticEqPred w (ArtinGaloisNs1284.complex_analytic_eq_lem_4 a ζ q) < 1 := fun ⟨q, h⟩ => hc q h
  unfold ArtinGaloisNs1284.IsCoreArithmeticExistsPred278 at hxi
  rw [dif_neg hnR, dif_neg hnc] at hxi
  unfold ArtinGaloisNs1284.matrix_linear_eq_lem_166 at abs_exists_lem_488
  rw [dif_neg hnR, dif_neg hnc] at abs_exists_lem_488
  have hX2 : max (tensor_liouville_eq_lem D w a) (ArtinGaloisNs1284.matrix_linear_ne_zero_lem_760 D w δ a) ^ 2 = X :=
    abs_eq_zero_lem_306 two_ne_zero (by rw [← pow_mul]; exact hxi)
  obtain ⟨N, hNe⟩ : ∃ N, norm_le_lem w a = N := ⟨_, rfl⟩
  have hu : ∀ i, w (a i) = N := fun i => (hu' i).trans hNe
  have hN : N ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).2 (s.ne 0)
  have h0 := s.ne 0
  have h1 := s.ne 1
  have h2' := s.ne 2
  have h3 := s.ne 3
  have hwP : w (a 0 * a 1 * a 2 * a 3) = N * N * N * N := by simp only [map_mul, hu]
  have val_fld_5996 : N * N * N * N ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hN hN) hN) hN
  have h_step_hyp_5446 : ∀ k, N * w (ArtinGaloisNs1284.coreArithmeticDef_394 D δ (ArtinGaloisNs1284.coreArithmeticDef_182 k a)) ≤ w 2 * X := by
    intro k
    have core_arithmetic_eq_lem_7230 : ∀ i, w (ArtinGaloisNs1284.coreArithmeticDef_182 k a i) = N := by
      fin_cases k <;> intro i <;> fin_cases i <;> first | exact hu _ | simp [ArtinGaloisNs1284.coreArithmeticDef_182, core_arithmetic_prop_lem_170, hu]
    have hA := matrix_linear_le_lem_2064 w _ N core_arithmetic_eq_lem_7230
    have h := (Finset.le_sup (f := fun k => ArtinGaloisNs1284.derivDef_100 D w δ (ArtinGaloisNs1284.coreArithmeticDef_182 k a)) (Finset.mem_univ k)).trans abs_exists_lem_488
    unfold ArtinGaloisNs1284.derivDef_100 at h
    rw [if_pos (by rw [hA]; exact core_arithmetic_eq_lem_7230 0), hA] at h
    exact h
  obtain ⟨E, h_le_hyp_11748⟩ : ∃ E, (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)) = E := ⟨_, rfl⟩
  have hep : tensor_liouville_eq_lem D w a = E / N ^ 2 := by unfold tensor_liouville_eq_lem; rw [h_le_hyp_11748, hNe]
  have hla : ∀ i j, w (la D a i j) ≤ tensor_liouville_eq_lem D w a := by
    intro i j
    have h_ne_zero_hyp_1314 : w (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ E := by
      rw [← h_le_hyp_11748]; exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)) (Finset.mem_univ (i, j))
    unfold la
    rw [map_div₀, map_mul, hu, hu, ← pow_two, hep]
    exact (div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hN))).2 (by rw [div_mul_cancel₀ E (pow_ne_zero 2 hN)]; exact h_ne_zero_hyp_1314)
  have hj : ∀ k, w (a k * ArtinGaloisNs1284.polynomial_rings_eq_lem D δ a k / (a 0 * a 1 * a 2 * a 3)) = ArtinGaloisNs1284.mvpolyPolySumDef_62 D w δ a k := by
    intro k
    unfold ArtinGaloisNs1284.mvpolyPolySumDef_62
    rw [map_div₀, map_mul, hu, hwP, hNe, abs_ne_zero_lem_6, mul_div_mul_left _ _ hN]
  have h_le_hyp_950 : ∀ k, w (a k * ArtinGaloisNs1284.polynomial_rings_eq_lem D δ a k / (a 0 * a 1 * a 2 * a 3)) ≤ ArtinGaloisNs1284.matrix_linear_ne_zero_lem_760 D w δ a := fun k => by
    rw [hj]; exact Finset.le_sup (f := ArtinGaloisNs1284.mvpolyPolySumDef_62 D w δ a) (Finset.mem_univ k)
  have hS : ∀ (k : Fin 4) (T : F), (a k * ArtinGaloisNs1284.polynomial_rings_eq_lem D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T =
      ArtinGaloisNs1284.coreArithmeticDef_394 D δ (ArtinGaloisNs1284.coreArithmeticDef_182 k a) * a k ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 →
      w ((a k * ArtinGaloisNs1284.polynomial_rings_eq_lem D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T) ≤ w 2 * X := by
    intro k T e
    rw [e, map_div₀, map_mul, map_pow, map_pow, hu, hwP]
    refine (div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 val_fld_5996))).2 ?_
    rw [abs_eq_lem_1104]
    exact mul_le_mul' (h_step_hyp_5446 k) le_rfl
  have e0 : (a 0 * ArtinGaloisNs1284.polynomial_rings_eq_lem D δ a 0 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 1 3 * la D a 2 3 =
      ArtinGaloisNs1284.coreArithmeticDef_394 D δ (ArtinGaloisNs1284.coreArithmeticDef_182 0 a) * a 0 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show ArtinGaloisNs1284.coreArithmeticDef_394 D δ (ArtinGaloisNs1284.coreArithmeticDef_182 0 a) = (ArtinGaloisNs1284.polynomial_rings_eq_lem D δ a 0 ^ 2 + a 1 * a 2 * mvpoly_poly_coeff_ne_zero_lem D a 1 3 * mvpoly_poly_coeff_ne_zero_lem D a 2 3) /
      a 0 ^ 7 from rfl]
    unfold la
    first | (field_simp; ring) | field_simp
  have e1 : (a 1 * ArtinGaloisNs1284.polynomial_rings_eq_lem D δ a 1 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 0 2 * la D a 3 2 =
      ArtinGaloisNs1284.coreArithmeticDef_394 D δ (ArtinGaloisNs1284.coreArithmeticDef_182 1 a) * a 1 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show ArtinGaloisNs1284.coreArithmeticDef_394 D δ (ArtinGaloisNs1284.coreArithmeticDef_182 1 a) = (ArtinGaloisNs1284.polynomial_rings_eq_lem D δ (ArtinGaloisNs1284.coreArithmeticDef_182 1 a) 0 ^ 2 +
      a 0 * a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 2 * mvpoly_poly_coeff_ne_zero_lem D a 3 2) / a 1 ^ 7 from rfl, matrix_linear_eq_zero_lem_74 D δ a]
    unfold la
    first | (field_simp; ring) | field_simp
  have e2 : (a 2 * ArtinGaloisNs1284.polynomial_rings_eq_lem D δ a 2 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 3 1 * la D a 0 1 =
      ArtinGaloisNs1284.coreArithmeticDef_394 D δ (ArtinGaloisNs1284.coreArithmeticDef_182 2 a) * a 2 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show ArtinGaloisNs1284.coreArithmeticDef_394 D δ (ArtinGaloisNs1284.coreArithmeticDef_182 2 a) = (ArtinGaloisNs1284.polynomial_rings_eq_lem D δ (ArtinGaloisNs1284.coreArithmeticDef_182 2 a) 0 ^ 2 +
      a 3 * a 0 * mvpoly_poly_coeff_ne_zero_lem D a 3 1 * mvpoly_poly_coeff_ne_zero_lem D a 0 1) / a 2 ^ 7 from rfl, matrix_linear_eq_lem_12466 D δ a]
    unfold la
    first | (field_simp; ring) | field_simp
  have matrix_linear_eq_lem_9940 : (a 3 * ArtinGaloisNs1284.polynomial_rings_eq_lem D δ a 3 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 2 0 * la D a 1 0 =
      ArtinGaloisNs1284.coreArithmeticDef_394 D δ (ArtinGaloisNs1284.coreArithmeticDef_182 3 a) * a 3 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show ArtinGaloisNs1284.coreArithmeticDef_394 D δ (ArtinGaloisNs1284.coreArithmeticDef_182 3 a) = (ArtinGaloisNs1284.polynomial_rings_eq_lem D δ (ArtinGaloisNs1284.coreArithmeticDef_182 3 a) 0 ^ 2 +
      a 2 * a 1 * mvpoly_poly_coeff_ne_zero_lem D a 2 0 * mvpoly_poly_coeff_ne_zero_lem D a 1 0) / a 3 ^ 7 from rfl, matrix_linear_eq_lem_2650 D δ a]
    unfold la
    first | (field_simp; ring) | field_simp
  have s0 := hS 0 _ e0
  have s1 := hS 1 _ e1
  have s2 := hS 2 _ e2
  have witt_subspace_eq_lem_2272 := hS 3 _ matrix_linear_eq_lem_9940
  have hjs : ∀ k, w (a k * ArtinGaloisNs1284.polynomial_rings_eq_lem D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 ≤ max (w 2 * X) (tensor_liouville_eq_lem D w a ^ 2) := by
    have g : ∀ (k : Fin 4) (T : F) (i j i' j' : Fin 4), T = la D a i j * la D a i' j' →
        w ((a k * ArtinGaloisNs1284.polynomial_rings_eq_lem D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T) ≤ w 2 * X →
        w (a k * ArtinGaloisNs1284.polynomial_rings_eq_lem D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 ≤ max (w 2 * X) (tensor_liouville_eq_lem D w a ^ 2) := by
      intro k T i j i' j' hT hs
      rw [← map_pow]
      have e : (a k * ArtinGaloisNs1284.polynomial_rings_eq_lem D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 =
          ((a k * ArtinGaloisNs1284.polynomial_rings_eq_lem D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T) - T := by ring
      rw [e]
      refine (w.map_sub _ _).trans (max_le_max hs ?_)
      rw [hT, map_mul, pow_two]
      exact mul_le_mul' (hla i j) (hla i' j')
    intro k
    fin_cases k
    · exact g 0 _ 1 3 2 3 rfl s0
    · exact g 1 _ 0 2 3 2 rfl s1
    · exact g 2 _ 3 1 0 1 rfl s2
    · exact g 3 _ 2 0 1 0 rfl witt_subspace_eq_lem_2272
  have hjm : ArtinGaloisNs1284.matrix_linear_ne_zero_lem_760 D w δ a ≤ tensor_liouville_eq_lem D w a := by
    by_contra hlt
    push_neg at hlt
    have h_step_hyp_25760 : X = ArtinGaloisNs1284.matrix_linear_ne_zero_lem_760 D w δ a ^ 2 := by rw [← hX2, max_eq_right hlt.le]
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (ArtinGaloisNs1284.mvpolyPolySumDef_62 D w δ a)
    have hk' : w (a k * ArtinGaloisNs1284.polynomial_rings_eq_lem D δ a k / (a 0 * a 1 * a 2 * a 3)) = ArtinGaloisNs1284.matrix_linear_ne_zero_lem_760 D w δ a := by
      rw [hj]; exact hk.symm
    have h_eq_hyp_6412 := hjs k
    rw [hk', ← h_step_hyp_25760] at h_eq_hyp_6412
    have h_step_hyp_61424 : X ≠ 0 := by
      rw [h_step_hyp_25760]; exact pow_ne_zero 2 (ne_of_gt (lt_of_le_of_lt zero_le' hlt))
    have h_lt_hyp_516 : w 2 * X < X := by simpa using matrix_linear_lt_lem_204 h2 h_step_hyp_61424
    have h_eq_hyp_4868 : tensor_liouville_eq_lem D w a ^ 2 < X := by rw [h_step_hyp_25760]; exact pow_lt_pow_left₀ hlt zero_le' two_ne_zero
    exact absurd h_eq_hyp_6412 (not_le.2 (max_lt h_lt_hyp_516 h_eq_hyp_4868))
  have h_step_hyp_28392 : tensor_liouville_eq_lem D w a ^ 2 = X := by rw [← hX2, max_eq_left hjm]
  refine ⟨hjm, h_step_hyp_28392, ?_⟩
  have hx : ∀ i j, la D a i j = D (a j) / a j - D (a i) / a i := fun i j => matrix_linear_eq_lem_11256 D a (s.ne i) (s.ne j)
  have h_step_hyp_46928 : ∀ k, w (a k * ArtinGaloisNs1284.polynomial_rings_eq_lem D δ a k / (a 0 * a 1 * a 2 * a 3)) ≤ tensor_liouville_eq_lem D w a := fun k => (h_le_hyp_950 k).trans hjm
  have hee : tensor_liouville_eq_lem D w a * tensor_liouville_eq_lem D w a = X := by rw [← pow_two]; exact h_step_hyp_28392
  set P := a 0 * a 1 * a 2 * a 3 with hP
  set ideal_zmod_eventually_lem := a 0 * ArtinGaloisNs1284.polynomial_rings_eq_lem D δ a 0 / P with hj0
  set mvpolyPolyDef_950 := a 1 * ArtinGaloisNs1284.polynomial_rings_eq_lem D δ a 1 / P with hj1
  set core_arithmetic_eq_lem_9840 := a 2 * ArtinGaloisNs1284.polynomial_rings_eq_lem D δ a 2 / P with hj2
  set prop_fld_68 := a 3 * ArtinGaloisNs1284.polynomial_rings_eq_lem D δ a 3 / P with h_step_hyp_19028
  have hrel : ideal_zmod_eventually_lem - mvpolyPolyDef_950 + core_arithmetic_eq_lem_9840 - prop_fld_68 = 0 := by
    rw [hj0, hj1, hj2, h_step_hyp_19028]
    linear_combination (1 / P) * matrix_linear_eq_zero_lem_312 D δ a
  have h_eq_hyp_1326 : (la D a 0 1 + la D a 2 3) ^ 2 =
      (ideal_zmod_eventually_lem ^ 2 + la D a 1 3 * la D a 2 3) + (mvpolyPolyDef_950 ^ 2 + la D a 0 2 * la D a 3 2) -
      (core_arithmetic_eq_lem_9840 ^ 2 + la D a 3 1 * la D a 0 1) - (prop_fld_68 ^ 2 + la D a 2 0 * la D a 1 0) -
      2 * (ideal_zmod_eventually_lem * mvpolyPolyDef_950 - core_arithmetic_eq_lem_9840 * prop_fld_68) + 2 * (la D a 0 1 * (la D a 0 1 - la D a 0 2 + la D a 0 3)) := by
    simp only [hx]
    linear_combination (-(ideal_zmod_eventually_lem - mvpolyPolyDef_950 - core_arithmetic_eq_lem_9840 + prop_fld_68)) * hrel
  rw [h_eq_hyp_1326]
  refine w.map_add_le (w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_add_le s0 s1) s2) witt_subspace_eq_lem_2272) ?_) ?_
  · rw [map_mul]
    refine mul_le_mul' le_rfl ((w.map_sub_le ?_ ?_).trans hee.le)
    · rw [map_mul]; exact mul_le_mul' (h_step_hyp_46928 0) (h_step_hyp_46928 1)
    · rw [map_mul]; exact mul_le_mul' (h_step_hyp_46928 2) (h_step_hyp_46928 3)
  · rw [map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, ← hee]
    exact mul_le_mul' (hla 0 1) (w.map_add_le (w.map_sub_le (hla 0 1) (hla 0 2)) (hla 0 3))

theorem matrix_linear_eq_lem_10722 : CoreArithmeticNs3856.BinaryPolynomial := by
  intro K F _ _ _ _ D w δ a ζ X h2 hz s hO hu
  exact matrix_linear_le_lem_1912 w δ h2 hz s hO hu

end
end Arithmetic2.ArtinGaloisNs780
